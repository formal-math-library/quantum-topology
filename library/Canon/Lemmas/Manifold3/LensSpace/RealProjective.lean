/-
The lens space L(2, 1) is real projective 3-space.
-/
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.Projective

/-!
# The lens space `L(2, 1)`

## Main results

* `Manifold3.nonempty_lensSpace_homeomorph_projectiveSpace`: it is real projective 3-space.
-/

open FinRealProjectiveSpace Function

namespace Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- **The lens space `L(2, 1)` is real projective 3-space.** -/
theorem nonempty_lensSpace_homeomorph_projectiveSpace :
    Nonempty (LensSpace 2 1 ≃ₜ FinRealProjectiveSpace 3) := by
  have key : ∀ x y, LensSpace.mk 2 1 x = LensSpace.mk 2 1 y ↔
      proj 3 (coordSphere x) = proj 3 (coordSphere y) := fun x y => by
    refine ((Quotient.eq (r := lensSetoid 2 1)).trans (ComplexSphere.exists_zpow_iff_eq_or_eq_neg
      Circle.coe_exp_two_pi_div_two odd_one x y)).trans ?_
    have h : coordSphere (-y) = -coordSphere y := Subtype.ext (map_neg coordIsometry _)
    rw [proj_eq_proj_iff, ← h, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq]
    exact or_congr eq_comm ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
  let f : LensSpace 2 1 → FinRealProjectiveSpace 3 :=
    Quotient.lift (fun x => proj 3 (coordSphere x)) fun x y h => (key x y).1 (Quotient.sound h)
  have hf : Continuous f :=
    continuous_quot_lift _ ((continuous_proj 3).comp coordSphere.continuous)
  have hb : Bijective f := ⟨fun p q h => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep p
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      exact (key x y).2 h, fun p => by
      obtain ⟨y, rfl⟩ := surjective_proj 3 p
      obtain ⟨x, rfl⟩ := coordSphere.surjective y
      exact ⟨LensSpace.mk 2 1 x, rfl⟩⟩
  have : CompactSpace (LensSpace 2 1) := Quotient.compactSpace
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)⟩

end Manifold3
