/-
The maps (p, v) ↦ (p, p + k v) of the line as smooth partial homeomorphisms.
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The exponential map of the Euclidean line

* `Published3.Riemannian.mem_contDiffGroupoid_iff`: on a normed space the smooth groupoid consists
  of the partial homeomorphisms that are smooth with a smooth inverse.
* `Published3.Riemannian.exists_shear`: for `k ≠ 0` the map `(p, v) ↦ (p, p + k v)` is a smooth
  partial homeomorphism from the vectors of length less than `δ` at the points of an open set `W`
  onto the pairs `(p, q)` with `p` in `W` and `|q - p| < |k| δ`. For `k = 1` it is the exponential
  map of the Euclidean line.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Riemannian

/-- On a normed space the smooth groupoid consists of the partial homeomorphisms that are smooth
with a smooth inverse. -/
theorem mem_contDiffGroupoid_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : OpenPartialHomeomorph F F) :
    Φ ∈ contDiffGroupoid ∞ 𝓘(ℝ, F) ↔
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp [contDiffPregroupoid]

/-- The map `(p, v) ↦ (p, p + k v)` on the vectors of length less than `δ` at the points of `W`. -/
theorem exists_shear {k : ℝ} (hk : k ≠ 0) {W : Set ℝ} (hW : IsOpen W) (δ : ℝ) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), Φ ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℝ × ℝ) ∧
      Φ.source = {z | z.1 ∈ W ∧ √(innerSL ℝ z.2 z.2) < δ} ∧
      (∀ z, Φ z = (z.1, z.1 + k * z.2)) ∧
      Φ.target = {w | w.1 ∈ W ∧ |w.2 - w.1| < |k| * δ} := by
  have hl : ∀ v : ℝ, √(innerSL ℝ v v) = |v| := fun v => by
    simp [Real.sqrt_sq_eq_abs]
  simp only [hl]
  have hc : Continuous fun z : ℝ × ℝ => |z.2| := continuous_snd.abs
  refine ⟨{
    toFun := fun z => (z.1, z.1 + k * z.2)
    invFun := fun w => (w.1, k⁻¹ * (w.2 - w.1))
    source := {z | z.1 ∈ W ∧ |z.2| < δ}
    target := {w | w.1 ∈ W ∧ |w.2 - w.1| < |k| * δ}
    map_source' := fun z hz => ⟨hz.1, by
      rw [add_sub_cancel_left, abs_mul]
      exact mul_lt_mul_of_pos_left hz.2 (abs_pos.2 hk)⟩
    map_target' := fun w hw => ⟨hw.1, by
      rw [abs_mul, abs_inv, inv_mul_lt_iff₀ (abs_pos.2 hk)]
      exact hw.2⟩
    left_inv' := fun z _ => by ext <;> simp [hk]
    right_inv' := fun w _ => by ext <;> simp [hk]
    open_source := (hW.preimage continuous_fst).inter (isOpen_lt hc continuous_const)
    open_target := (hW.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.sub continuous_fst).abs continuous_const)
    continuousOn_toFun := by fun_prop
    continuousOn_invFun := by fun_prop }, ?_, rfl, fun _ => rfl, rfl⟩
  refine (mem_contDiffGroupoid_iff _).2 ⟨ContDiff.contDiffOn ?_, ContDiff.contDiffOn ?_⟩
  · exact contDiff_fst.prodMk (contDiff_fst.add (contDiff_const.mul contDiff_snd))
  · exact contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.sub contDiff_fst))

end Published3.Riemannian
