/-
Clocks that are given by two functions.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ClockForm
import Canon.Lemmas.SeibergWitten.MovingPath.FormValue

/-!
# Clocks of two functions

Two functions `G` and `g` on a three-manifold give the one-form `G dg`, and so a clock for paths of
pairs. In coordinates its values and their variation are determinants of derivatives.

## Main definition

* `SeibergWitten.MovingPath.gradientForm`: the one-form `G dg`.

## Main results

* `SeibergWitten.MovingPath.lineVolume_gradientForm`: the variation of the clock.
-/

open Complex EmbeddedContact Filter Manifold Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The components of the one-form `G dg` in a frame. -/
def gradientForm (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (G g : Y → ℝ) (y : Y) (k : Fin 3) :
    ℝ := G y * frameDeriv e k g y

theorem tsupport_gradientForm_subset (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (G g : Y → ℝ) :
    tsupport (gradientForm e G g) ⊆ tsupport G :=
  closure_mono fun y hy h0 => hy (funext fun k => by rw [gradientForm, h0, zero_mul, Pi.zero_apply])

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Ψ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ} {V : Set (ℂ × ℂ)}
  {G g : Y → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)

include hG hg

theorem contMDiff_gradientForm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (gradientForm e G g) :=
  hG.smul (FrameHodge.contMDiff_frameDeriv_pi he hg)

omit hG in
/-- The one-form in coordinates. -/
theorem pullForm_gradientForm (hΨ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ p) :
    pullForm he (fun _ => gradientForm e G g) Ψ p =
      G (Ψ p).2 • fderiv ℝ (fun q => g (Ψ q).2) p := by
  have h1 := (hasFDerivAt_comp_box he (f := fun _ => g)
    (LargeField.isSmoothFunctionFamily_const hg) hΨ).fderiv
  rw [h1, Fintype.sum_option, pullForm]
  refine ContinuousLinearMap.ext fun x => ?_
  simp [gradientForm, pathDeriv, Finset.mul_sum, mul_assoc, mul_comm (frameDeriv _ _ _ _)]

/-- **The variation of the clock** is the determinant of the derivatives of the time and of the two
functions. -/
theorem lineVolume_gradientForm [CompactSpace Y] [T2Space Y]
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hV : IsOpen V)
    (hΨ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Ψ V) (hp : p ∈ V) {v : Fin 3 → ℝ}
    (hv : boxQuaternion he Ψ p (I, 0) = imQ v * boxQuaternion he Ψ p (1, 0))
    {t' G' g' : ℂ × ℂ →L[ℝ] ℝ} (ht' : HasFDerivAt (fun q => (Ψ q).1) t' p)
    (hG' : HasFDerivAt (fun q => G (Ψ q).2) G' p)
    (hg' : HasFDerivAt (fun q => g (Ψ q).2) g' p) (c : ℂ) :
    lineVolume v (imQ fun k => frameCurl he (fun i y => gradientForm e G g y i) k (Ψ p).2)
        (boxQuaternion he Ψ p (0, c)) (boxQuaternion he Ψ p (1, 0)) =
      -Matrix.det !![t' (0, c), t' (1, 0), t' (I, 0); G' (0, c), G' (1, 0), G' (I, 0);
        g' (0, c), g' (1, 0), g' (I, 0)] := by
  have hd (q : ℂ × ℂ) (hq : q ∈ V) := (hΨ.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt
    (n := ∞) (by simp)
  have h1 := extDeriv_eq_lineVolume hdir hn (a := fun _ => gradientForm e G g)
    (LargeField.isSmoothFunctionFamily_const (contMDiff_gradientForm hG hg he)) hV hΨ hp hv c 0
  refine h1.symm.trans ?_
  have hs {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      ContDiffOn ℝ ∞ (fun q => f (Ψ q).2) V :=
    contDiffOn_comp_box (f := fun _ => f) (LargeField.isSmoothFunctionFamily_const hf) hΨ
  refine (extDeriv_wedgeForm (f := fun q => (Ψ q).1) hV
    (contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn hΨ)) (contDiffOn_pullForm
      (LargeField.isSmoothFunctionFamily_const (contMDiff_gradientForm hG hg he)) hV hΨ)
        hp _ _ _).trans ?_
  have h2 : HasFDerivAt (pullForm he (fun _ => gradientForm e G g) Ψ) (G (Ψ p).2 •
      fderiv ℝ (fderiv ℝ fun q => g (Ψ q).2) p +
        G'.smulRight (fderiv ℝ (fun q => g (Ψ q).2) p)) p := by
    have h3 := hG'.smul ((((hs hg).fderiv_of_isOpen hV (m := ∞) (by simp)).contDiffAt
      (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact h3.congr_of_eventuallyEq (eventually_of_mem (hV.mem_nhds hp) fun q hq =>
      pullForm_gradientForm hg (hd q hq))
  have h3 := ((hs hg).contDiffAt (hV.mem_nhds hp)).isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [ht'.fderiv]
  simp only [connectionCurvature, h2.fderiv, Matrix.det_fin_three]
  simp only [hg'.fderiv, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, h3 (1, 0) (0, c), h3 (I, 0) (0, c), h3 (I, 0) (1, 0), Matrix.of_apply,
    Matrix.cons_val]
  ring

omit hG in
/-- The values of the two-form of the clock along a surface. -/
theorem PathForm.apply_gradientForm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (b : ℝ → ℝ) {Φ : ℂ → ℝ × Y} {z : ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ z) (x y : ℂ) :
    PathForm.apply he (fun t y => b t • gradientForm e G g y, 0) (Φ z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ z x)
        (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ z y) = b (Φ z).1 * G (Φ z).2 *
      (fderiv ℝ (fun w => (Φ w).1) z x * fderiv ℝ (fun w => g (Φ w).2) z y -
        fderiv ℝ (fun w => (Φ w).1) z y * fderiv ℝ (fun w => g (Φ w).2) z x) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun w => (Φ w).1) z := hΦ.fst
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun w => (Φ w).2) z := hΦ.snd
  have h3 := mfderiv_prodMk h1 h2
  have h4 (x : ℂ) : fderiv ℝ (fun w => g (Φ w).2) z x =
      ∑ k, (he.toBasisAt (mem_univ (Φ z).2)).equivFun
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => (Φ w).2) z x) k * frameDeriv e k g (Φ z).2 := by
    let v := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => (Φ w).2) z x
    have h5 : fderiv ℝ (fun w => g (Φ w).2) z x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (Φ z).2 v := by
      rw [← mfderiv_eq_fderiv]
      exact DFunLike.congr_fun (mfderiv_comp z (hg.mdifferentiableAt (by simp)) h2) x
    have h6 := (he.toBasisAt (mem_univ (Φ z).2)).sum_equivFun v
    rw [h5, ← h6, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, IsLocalFrameOn.toBasisAt_coe]
    rfl
  have h5 (x : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ z x =
      (fderiv ℝ (fun w => (Φ w).1) z x, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => (Φ w).2) z x) := by
    rw [← mfderiv_eq_fderiv]
    exact DFunLike.congr_fun h3 x
  rw [h5, h5, h4, h4]
  simp only [apply, gradientForm, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.sum_univ_three]
  ring

end SeibergWitten.MovingPath
