/-
Circle-valued functions on the flat torus given by a coordinate.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Winding functions on the flat torus

The function `q ↦ exp (2 π i q_k)` is well defined and smooth on `ℝᵈ / ℤᵈ`, takes its values in
the unit circle and has logarithmic derivative `2 π i dq_k`.
-/

open Complex Set
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- The function `q ↦ exp (2 π i q_k)` on the torus. -/
def winding (k : Fin d) (q : FlatTorus d) : ℂ :=
  AddCircle.toCircle (T := (1 : ℝ)) (q k)

/-- On representatives the winding function is the exponential of the coordinate. -/
theorem winding_proj (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    winding k (proj z) = Complex.exp (2 * π * z k * I) := by
  simp [winding, proj, AddCircle.toCircle_apply_mk, Circle.coe_exp]

/-- The winding function has modulus one. -/
theorem norm_winding (k : Fin d) (q : FlatTorus d) : ‖winding k q‖ = 1 :=
  Circle.norm_coe _

/-- A function on the torus is smooth when its composite with the projection is. -/
theorem contMDiff_of_comp_proj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : FlatTorus d → F} (hf : ContDiff ℝ ∞ (f ∘ proj)) :
    ContMDiff (𝓡 d) 𝓘(ℝ, F) ∞ f := by
  intro q
  obtain ⟨z, rfl⟩ := proj_surjective q
  have hlocal := (isLocalDiffeomorph_proj (d := d) (∞ : WithTop ℕ∞)) z
  obtain ⟨Φ, hz, hΦ⟩ := hlocal
  have hq : proj z ∈ Φ.target := by rw [hΦ hz]; exact Φ.map_source hz
  refine (hf.contMDiff.contMDiffAt.comp (proj z)
    ((Φ.symm.contMDiffOn).contMDiffAt (Φ.open_target.mem_nhds hq))).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds hq] with y hy
  have h2 : Φ.symm y ∈ Φ.source := Φ.map_target hy
  exact congrArg f ((hΦ h2).trans (Φ.right_inv hy)).symm

/-- The winding function is smooth. -/
theorem contMDiff_winding (k : Fin d) : ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ (winding k) := by
  refine contMDiff_of_comp_proj ?_
  rw [show winding k ∘ proj = fun z : EuclideanSpace ℝ (Fin d) => Complex.exp (2 * π * z k * I) from
    funext (winding_proj k)]
  have hk : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin d) => (z k : ℂ) :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj k)).contDiff
  exact ((contDiff_const.mul hk).mul contDiff_const).cexp

/-- The logarithmic derivative of the winding function. -/
theorem mfderiv_winding (k : Fin d) (q : FlatTorus d) (v : EuclideanSpace ℝ (Fin d)) :
    (mfderiv (𝓡 d) 𝓘(ℝ, ℂ) (winding k) q v : ℂ) =
      2 * (π : ℂ) * I * (v k : ℂ) * winding k q := by
  obtain ⟨z, rfl⟩ := proj_surjective q
  have hu : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℂ) (winding k) (proj z) :=
    (contMDiff_winding k (proj z)).mdifferentiableAt (by norm_num)
  have hp : MDifferentiableAt (𝓡 d) (𝓡 d) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) z :=
    (contMDiff_proj 1 z).mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp z hu hp
  rw [mfderiv_proj, mfderiv_eq_fderiv,
    show winding k ∘ proj = fun w : EuclideanSpace ℝ (Fin d) => Complex.exp (2 * π * w k * I) from
      funext (winding_proj k)] at hc
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    ((2 * π * I : ℂ) • Complex.ofRealCLM).comp (EuclideanSpace.proj k)
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => Complex.exp (2 * π * w k * I))
      (Complex.exp (2 * π * z k * I) • L) z := by
    have h := (L.hasFDerivAt (x := z)).cexp
    have hL : ∀ w, L w = 2 * π * w k * I := fun w => by simp [L]; ring
    simpa [hL] using h
  rw [hd.fderiv] at hc
  have hv := DFunLike.congr_fun hc v
  rw [winding_proj]
  refine hv.symm.trans ?_
  change Complex.exp (2 * π * z k * I) • L v = _
  simp [L]
  ring

end Manifold.FlatTorus
