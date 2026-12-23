/-
The spiral homeomorphism of the cone over the circle.
-/
import Canon.Lemmas.Topology.OpenConeScale
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The spiral homeomorphism of the cone over the circle

The plane, seen as the cone over the circle, is turned around the origin by an angle which grows
without bound towards the origin.

* `Topology.OpenCone.spiral`: the homeomorphism `r e^{iθ} ↦ r e^{i(θ + log r)}`.
-/

open scoped NNReal

noncomputable section

namespace Topology

namespace OpenCone

/-- The map `r e^{iθ} ↦ r e^{i(θ + s log r)}` of the cone over the circle. -/
def spiralMap (s : ℝ) : OpenCone Circle → OpenCone Circle :=
  Quotient.map (Sum.map id fun p : ℝ≥0 × Circle => (p.1, Circle.exp (s * Real.log p.1) * p.2))
    fun a b h => by
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rcases a with _ | a <;> rcases b with _ | b <;> exact h)

theorem spiralMap_mk (s : ℝ) (r : ℝ≥0) (z : Circle) :
    spiralMap s (mk r z) = mk r (Circle.exp (s * Real.log r) * z) :=
  rfl

theorem spiralMap_neg (s : ℝ) (c : OpenCone Circle) : spiralMap (-s) (spiralMap s c) = c := by
  rcases eq_apex_or_eq_mk c with rfl | ⟨r, z, -, rfl⟩
  · rfl
  · rw [spiralMap_mk, spiralMap_mk, ← mul_assoc, ← Circle.exp_add, neg_mul, neg_add_cancel,
      Circle.exp_zero, one_mul]

theorem continuous_spiralMap (s : ℝ) : Continuous (spiralMap s) := by
  refine continuous_iff.2 (continuous_iff_continuousAt.2 fun p => ?_)
  rcases eq_or_ne p.1 0 with hp | hp
  · rw [ContinuousAt, show spiralMap s (mk p.1 p.2) = apex by rw [hp, spiralMap_mk, mk_zero]]
    exact tendsto_nhds_apex ((continuous_fst.tendsto' p 0 hp).congr fun q => rfl)
  · have h1 : ContinuousAt (fun q : ℝ≥0 × Circle => Real.log q.1) p :=
      (NNReal.continuous_coe.comp continuous_fst).continuousAt.log (NNReal.coe_ne_zero.2 hp)
    have h2 : ContinuousAt
        (fun q : ℝ≥0 × Circle => (q.1, Circle.exp (s * Real.log q.1) * q.2)) p :=
      continuousAt_fst.prodMk
        ((Circle.exp.continuous.continuousAt.comp (continuousAt_const.mul h1)).mul continuousAt_snd)
    exact continuous_mk.continuousAt.comp h2

/-- The homeomorphism `r e^{iθ} ↦ r e^{i(θ + log r)}` of the cone over the circle: a ray into the
apex becomes a spiral. -/
def spiral : OpenCone Circle ≃ₜ OpenCone Circle where
  toFun := spiralMap 1
  invFun := spiralMap (-1)
  left_inv := spiralMap_neg 1
  right_inv c := by simpa using spiralMap_neg (-1) c
  continuous_toFun := continuous_spiralMap 1
  continuous_invFun := continuous_spiralMap (-1)

theorem spiral_mk (r : ℝ≥0) (z : Circle) :
    spiral (mk r z) = mk r (Circle.exp (Real.log r) * z) := by
  rw [← one_mul (Real.log r)]
  rfl

@[simp]
theorem radius_spiral (c : OpenCone Circle) : radius (spiral c) = radius c := by
  rcases eq_apex_or_eq_mk c with rfl | ⟨r, z, -, rfl⟩
  · rfl
  · rw [spiral_mk, radius_mk, radius_mk]

end OpenCone

end Topology
