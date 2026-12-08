-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Combinatorics.Graph.Saturation.DegreeBoundaryCounterexample

open D5.S3.Combinatorics.Graph.Saturation.DegreeBoundaryCounterexample

private theorem familyOrderBlowUp_of_blowUp {V W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (horder : FamilyOrder (Fintype.card W))
    (h : LPR54.IsBlowUp G H) : FamilyOrderBlowUp G := by
  obtain ⟨q, hsurj, hadj⟩ := h
  let e := Fintype.equivFin W
  refine ⟨Fintype.card W, H.comap e.symm, horder, e ∘ q,
    e.surjective.comp hsurj, ?_⟩
  intro u v
  simpa only [Function.comp_apply, SimpleGraph.comap_adj, Equiv.symm_apply_apply]
    using hadj u v

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  intro n G _ hmax hmin hstrict
  obtain ⟨i, hi, hAndrasfai⟩ | ⟨i, mu, nu, hi, hmu, hnu, hVega⟩ :=
    h n G hmax hmin hstrict
  · exact familyOrderBlowUp_of_blowUp (Or.inl ⟨i, hi, Fintype.card_fin _⟩) hAndrasfai
  · apply familyOrderBlowUp_of_blowUp _ hVega
    refine Or.inr ⟨i, mu, nu, hi, hmu, hnu, ?_⟩
    change Fintype.card (Fin (3 * i - 1 - nu) ⊕ Fin (8 - mu)) = _
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
