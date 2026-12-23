/-
The flat thickening of the two-sphere is a tube in the affine quadric.
-/
import Canon.Lemmas.Manifold3.Quadric.Basic
import Canon.Published3.Manifold3.AffineQuadric

/-!
# The thickened sphere in the complex quadric

The flat four-manifold of the proof consists of the pairs `(a, b)` of vectors of `ℝ³` with
`a ⬝ b = 0`, `|a|² = 1 + |b|²` and `|b| < 1/4`.  The points `a + i b` form the tube of radius `1/4`
about the sphere in the affine quadric.

## Main results

* `Published3.Links.AffineQuadric.exists_homeomorph_quadricTube`
-/

open Manifold3

namespace Published3.Links.AffineQuadric

/-- **The flat thickening of the sphere is the tube of radius `1/4` in the affine quadric**: its
point `(a, b)` goes to `a + i b`. -/
theorem exists_homeomorph_quadricTube :
    ∃ e : Quadric.Space ≃ₜ Published3.quadricTube (Fin 3) (1 / 4),
      ∀ x i, (e x).1 i = ⟨x.val.1 i, x.val.2 i⟩ := by
  let e : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 3 → ℂ) :=
    { toFun := fun p i => ⟨p.1 i, p.2 i⟩
      invFun := fun z => (WithLp.toLp 2 fun i => (z i).re, WithLp.toLp 2 fun i => (z i).im)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun i =>
        Complex.equivRealProdCLM.symm.continuous.comp
          (f := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => (p.1 i, p.2 i))
          (by fun_prop)
      continuous_invFun := by fun_prop }
  refine ⟨e.subtype (p := (· ∈ Quadric.region)) fun p => ?_, fun x i => rfl⟩
  rw [Quadric.mem_region_iff, Published3.quadricTube, Set.mem_ofPred_eq, Fin.sum_univ_three,
    Fin.sum_univ_three, Real.sqrt_lt' (by norm_num)]
  norm_num
  rfl

end Published3.Links.AffineQuadric
