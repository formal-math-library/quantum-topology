/-
The closed two-form of the zeros of a solution for a moving field exists.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineForm
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurrent

/-!
# Existence of the two-form of the zeros

A moving field `w` gives a complex line of spinors `q` with `w q = |w| q n` at each point where it
is not zero. The zeros of the part of a smooth path along these lines are described by a two-form.

## Main result

* `SeibergWitten.MovingPath.exists_isZeroForm`: the two-form of the zeros.
-/

open EmbeddedContact Manifold FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

/-- The length of a vector is smooth off zero. -/
private theorem sqrt_dotProduct_self {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < √(x ⬝ᵥ x) ∧ ContDiffAt ℝ ∞ (fun x : Fin 3 → ℝ => √(x ⬝ᵥ x)) x := by
  have h : 0 < x ⬝ᵥ x := Matrix.dotProduct_self_star_pos_iff.2 hx
  refine ⟨Real.sqrt_pos.2 h, ContDiffAt.sqrt ?_ h.ne'⟩
  unfold dotProduct
  fun_prop

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {w : ℝ → Y → Fin 3 → ℝ}
  (hw : IsSmoothFunctionFamily w) {z : ℝ → MonopoleFloer.Field Y}
  (hz : MonopoleFloer.IsSmoothFamily z)

include hdir hn hw hz in
/-- **The two-form of the zeros** exists. -/
theorem exists_isZeroForm : ∃ τ, IsZeroForm he u w z τ := by
  have h1 (r : ℝ × Y) (hr : w r.1 r.2 ≠ 0) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun r : ℝ × Y => √(w r.1 r.2 ⬝ᵥ w r.1 r.2)) r :=
    ContMDiffAt.comp r (g := fun x : Fin 3 → ℝ => √(x ⬝ᵥ x))
      (sqrt_dotProduct_self hr).2.contMDiffAt (hw r)
  have h2 (r : ℝ × Y) (hr : w r.1 r.2 ≠ 0) := (sqrt_dotProduct_self hr).1
  obtain ⟨τ, hτ⟩ := exists_boxForm_eq_windingForm (a := fun t => (z t).1) hdir hn hz.1
    (O := {r | w r.1 r.2 ≠ 0}) (isOpen_ne_fun hw.continuous continuous_const)
    (v := fun r => (√(w r.1 r.2 ⬝ᵥ w r.1 r.2))⁻¹ • w r.1 r.2)
    (f := fun r => (√√(w r.1 r.2 ⬝ᵥ w r.1 r.2))⁻¹ • (z r.1).2 r.2)
    (fun r hr => (((h1 r hr).inv₀ (h2 r hr).ne').smul (hw r)).contMDiffWithinAt)
    fun r hr => ((ContMDiffAt.comp r (g := fun x : ℝ => (√x)⁻¹) ((contDiffAt_id.sqrt
      (h2 r hr).ne').inv (Real.sqrt_pos.2 (h2 r hr)).ne').contMDiffAt (h1 r hr)).smul
        (hz.2 r)).contMDiffWithinAt
  refine ⟨τ, fun Φ q W hW hΦ hq hq1 p hp => (hτ Φ q W hW (fun p hp => (hq1 p hp).1) hΦ hq
    (fun p hp => ⟨(hq1 p hp).2.1, ?_⟩) p hp).trans ?_⟩
  · obtain ⟨h3, -, h4⟩ := hq1 p hp
    rw [← imQCLM_apply, map_smul, imQCLM_apply, smul_mul_assoc, h4, inv_smul_smul₀ (h2 _ h3).ne']
  · refine congrArg (fun c => windingForm c _ p) (funext fun p => ?_)
    rw [fieldCoordinate, spinorInner_smul_left, Complex.ofReal_inv, div_eq_inv_mul]

end SeibergWitten.MovingPath
