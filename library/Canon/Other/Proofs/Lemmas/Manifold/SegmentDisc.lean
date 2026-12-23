import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody

/-!
# A segment times the disc

A segment times the closed disc is a ball.
-/

noncomputable section

open Set Metric

namespace Canon

/-- A segment times the closed disc is a ball. -/
theorem nonempty_Icc_prod_closedDisc_homeomorph {a b : ℝ} (hab : a < b) :
    Nonempty (Icc a b × ClosedDisc ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ × ℂ)
      (by rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin,
          Module.finrank_self])
  set S : Set (ℝ × ℂ) := Icc a b ×ˢ closedBall (0 : ℂ) 1
  have hbd : Bornology.IsBounded (L ⁻¹' S) := by
    rw [← L.image_symm_eq_preimage]
    exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image L.symm.continuous).isBounded
  have hint : (interior S).Nonempty := by
    rw [interior_prod_eq, interior_Icc, interior_closedBall _ one_ne_zero]
    exact (nonempty_Ioo.2 hab).prod (nonempty_ball.2 one_pos)
  obtain ⟨p, hp⟩ := hint
  obtain ⟨φ, -⟩ := exists_homeomorph_closedBall_of_convex
    (((convex_Icc a b).prod (convex_closedBall 0 1)).linear_preimage L.toLinearEquiv.toLinearMap)
    ((isClosed_Icc.prod isClosed_closedBall).preimage L.continuous)
    ⟨L.symm p, preimage_interior_subset_interior_preimage L.continuous (by
      show L (L.symm p) ∈ interior S
      rwa [L.apply_symm_apply])⟩ hbd
  exact ⟨(Homeomorph.Set.prod (Icc a b) (closedBall (0 : ℂ) 1)).symm.trans
    ((L.toHomeomorph.subtype (p := fun x => x ∈ L ⁻¹' S) fun _ => Iff.rfl).symm.trans φ)⟩

end Canon

end
