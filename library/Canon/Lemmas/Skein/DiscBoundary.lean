import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps of the disc to the circle

No continuous map from the closed disc to the circle is injective on the boundary circle: it
lifts to the line, and the lift takes the same value at two antipodal boundary points.
-/

noncomputable section

open Set Topology Real

namespace DiscBoundary

/-- The point `e^{iθ}` of the boundary circle of the closed unit disc. -/
def bdPt (θ : ℝ) : (Metric.closedBall (0 : ℂ) 1) :=
  ⟨Complex.exp (θ * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I]⟩

/-- The parametrisation `bdPt` of the boundary circle of the disc is continuous. -/
theorem continuous_bdPt : Continuous bdPt :=
  Continuous.subtype_mk (by fun_prop) _

/-- The point `bdPt θ` lies on the unit circle. -/
theorem bdPt_mem (θ : ℝ) :
    ((bdPt θ : (Metric.closedBall (0 : ℂ) 1)) : ℂ) ∈ (Metric.sphere (0 : ℂ) 1) := by
  simp [bdPt, Complex.norm_exp_ofReal_mul_I]

/-- Antipodal points of the boundary circle of the disc are different. -/
theorem bdPt_add_pi_ne (θ : ℝ) : bdPt (θ + π) ≠ bdPt θ := by
  intro h
  have h' := congrArg (fun z : (Metric.closedBall (0 : ℂ) 1) => (z : ℂ)) h
  simp only [bdPt, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I] at h'
  have hz := Complex.exp_ne_zero (θ * Complex.I)
  apply hz
  linear_combination -h' / 2

/-- The parametrisation `bdPt` has period `2π`. -/
theorem bdPt_add_two_pi (θ : ℝ) : bdPt (θ + 2 * π) = bdPt θ := by
  apply Subtype.ext
  simp only [bdPt, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

/-- No continuous map from the closed disc to the circle is injective on the boundary circle:
it lifts to the line, and the lift takes the same value at two antipodal boundary points. -/
theorem not_injOn_boundary_of_disc (F : (Metric.closedBall (0 : ℂ) 1) → Circle)
    (hF : Continuous F) :
    ¬∀ z w : (Metric.closedBall (0 : ℂ) 1), (z : ℂ) ∈ (Metric.sphere (0 : ℂ) 1) →
      (w : ℂ) ∈ (Metric.sphere (0 : ℂ) 1) → F z = F w → z = w := by
  intro hinj
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let z₀ : (Metric.closedBall (0 : ℂ) 1) := ⟨0, by simp⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (F z₀)
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨F, hF⟩ z₀ e₀ he₀
  have hGF : ∀ z, Circle.exp (G z) = F z := fun z => congrFun hG z
  let k : ℝ → ℝ := fun θ => G (bdPt θ) - G (bdPt (θ + π))
  have hk : Continuous k :=
    (G.continuous.comp continuous_bdPt).sub
      (G.continuous.comp (continuous_bdPt.comp (continuous_id.add continuous_const)))
  have hkπ : k π = -k 0 := by
    simp only [k, zero_add]
    rw [show π + π = 0 + 2 * π by ring, bdPt_add_two_pi]
    ring
  obtain ⟨θ, hθ⟩ : (0 : ℝ) ∈ range k := by
    apply mem_range_of_exists_le_of_exists_ge hk
    · rcases le_total (k 0) 0 with h | h
      · exact ⟨0, h⟩
      · exact ⟨π, by rw [hkπ]; linarith⟩
    · rcases le_total (k 0) 0 with h | h
      · exact ⟨π, by rw [hkπ]; linarith⟩
      · exact ⟨0, h⟩
  have hGeq : G (bdPt θ) = G (bdPt (θ + π)) := by
    have : k θ = 0 := hθ
    simp only [k] at this
    linarith
  have hFeq : F (bdPt (θ + π)) = F (bdPt θ) := by
    rw [← hGF, ← hGF, hGeq]
  exact bdPt_add_pi_ne θ (hinj _ _ (bdPt_mem _) (bdPt_mem _) hFeq)

/-- The parameter of a point of the circle: `t ↦ e^{2πit}` is injective on `[0, 1)`. -/
theorem injOn_exp_two_pi_mul : InjOn (fun t : ℝ => Circle.exp (2 * π * t)) (Ico 0 1) := by
  intro s hs t ht h1
  have hinj := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp)
  have hs' : 2 * π * s ∈ Ico 0 (2 * π) :=
    ⟨by nlinarith [hs.1, Real.pi_pos], by nlinarith [hs.2, Real.pi_pos]⟩
  have ht' : 2 * π * t ∈ Ico 0 (2 * π) :=
    ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  have hπ : (2 * π) ≠ 0 := by positivity
  exact mul_left_cancel₀ hπ (hinj hs' ht' h1)

/-- Every point of the circle is `e^{2πit}` for some `t ∈ [0, 1]`. -/
theorem exists_mem_Icc_exp_eq (z : Circle) :
    ∃ t ∈ Icc (0 : ℝ) 1, Circle.exp (2 * π * t) = z := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  refine ⟨Int.fract (x / (2 * π)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [Circle.exp_eq_exp]
  refine ⟨-⌊x / (2 * π)⌋, ?_⟩
  rw [Int.fract]
  have hπ : (2 * π) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

end DiscBoundary

end
