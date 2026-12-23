/-
The zeros of gauge transforms of a path of pairs.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineConnection
import Canon.Lemmas.SeibergWitten.VortexLine.GaugedComponent

/-!
# The zeros of gauge transforms

The zeros of the part `α` of a path of pairs do not change under gauge transformations. Neither does
their two-form, since a gauge transformation acts like a change of the unit section of the line
bundle.

## Main results

* `SeibergWitten.VortexSurface.smallSet_gaugeField`: the set of zeros.
* `SeibergWitten.VortexSurface.isWindingForm_gaugeField`: the two-form.
-/

open scoped ComplexConjugate ContDiff Manifold Quaternion RealInnerProductSpace
open EmbeddedContact Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  {γ : Y → ℂ} (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hγ : γ ∈ gaugeGroup Y)
include hn hγ

/-- **The zeros** of a gauge transform. -/
theorem smallSet_gaugeField :
    smallSet he u v (fun t => gaugeField he u γ (z t)) = smallSet he u v z := by
  ext p
  have h1 := alphaPath_gaugeField (he := he) (u := u) (v := v) (z p.1) γ p.2
  set n := direction he u p.2
  have h2 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn p.2
  change ‖alphaPath he u v (fun _ => gaugeField he u γ (z p.1)) 0 p.2‖ ^ 2 < 3 / 4 ↔
    ‖alphaPath he u v (fun _ => z p.1) 0 p.2‖ ^ 2 < 3 / 4
  rw [h1, Cylinder.norm_spinorSMul_eq h2, hγ.2, one_mul]

/-- The connection of a gauge transform. -/
theorem lineConnection_gaugeField {Φ : ℂ × ℂ → ℝ × Y} {q : ℂ × ℂ → ℍ[ℝ]} {p : ℂ × ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) p) (hq : ‖q p‖ = 1) (x : ℂ × ℂ) :
    lineConnection he u (fun t => (gaugeField he u γ (z t)).1) Φ q p x =
      lineConnection he u (fun t => (z t).1) Φ q p x -
        (conj (γ (Φ p).2) * fderiv ℝ (fun p => γ (Φ p).2) p x).im := by
  rw [lineConnection_apply, lineConnection_apply,
    fderiv_comp_snd he (hγ.1.mdifferentiableAt (by simp)) hΦ]
  set c := (he.toBasisAt (mem_univ (Φ p).2)).equivFun (boxDeriv Φ p x).2
  set n := direction he u (Φ p).2
  set s : Fin 3 → ℝ := fun k => (conj (γ (Φ p).2) * frameDeriv e k γ (Φ p).2).im with hs
  have h1 (k : Fin 3) : rightForm he u (gaugeField he u γ (z (Φ p).1)).1 (some k) (Φ p).2 =
      rightForm he u (z (Φ p).1).1 (some k) (Φ p).2 + s k • imQ n := by
    have h2 : (γ (Φ p).2)⁻¹ = conj (γ (Φ p).2) := Complex.inv_eq_conj (hγ.2 _)
    simp only [rightForm, gaugeField, h2, hs]
    module
  have h2 : ⟪q p * imQ n, q p * imQ n⟫ = 1 := by
    have h3 := inner_mul_imQ n (q p) (q p * imQ n)
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self (hn _), mul_neg_one, inner_neg_right,
      neg_neg] at h3
    rw [h3, real_inner_self_eq_norm_sq, hq, one_pow]
  simp only [h1, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, mul_add,
    mul_smul_comm, ← add_assoc, inner_add_right, real_inner_smul_right, inner_neg_left, h2]
  have h3 : (conj (γ (Φ p).2) * ∑ k, c k • frameDeriv e k γ (Φ p).2).im = ∑ k, c k * s k := by
    rw [Finset.mul_sum, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, Complex.smul_im, smul_eq_mul]
  rw [h3, mul_one, ← sub_eq_add_neg]

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hz : IsSmoothFamily z)
include hdir hv hz

/-- **The two-form of the zeros** of a gauge transform. -/
theorem isWindingForm_gaugeField {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsWindingForm he u v z τ) :
    IsWindingForm he u v (fun t => gaugeField he u γ (z t)) τ := by
  intro Φ q W hW hΦ hq hq1 p hp
  have hY := contMDiff_snd.comp_contMDiffOn hΦ
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have h1 : lineCoordinate he u v (fun t => gaugeField he u γ (z t)) Φ q =
      fun p => γ (Φ p).2 * lineCoordinate he u v z Φ q p := by
    funext p
    have h1 := alphaPath_gaugeField (he := he) (u := u) (v := v) (z (Φ p).1) γ (Φ p).2
    rw [lineCoordinate, lineCoordinate, spinorInner_eq_spinorQuotient,
      spinorInner_eq_spinorQuotient, ← spinorQuotient_spinorSMul (hn _)]
    exact congrArg _ h1
  rw [h Φ q W hW hΦ hq hq1 p hp, h1]
  have h2 : ContDiffOn ℝ ∞ (fun p => γ (Φ p).2) W :=
    contMDiffOn_iff_contDiffOn.1 (hγ.1.comp_contMDiffOn hY)
  have h3 := contDiffOn_lineCoordinate hdir hΦ hq hv hz
  have h4 := contDiffOn_lineConnection hdir hW hΦ hq ha
  refine (windingForm_mul hW h3 h4 h2 (fun p _ => hγ.2 _) (fun p hp x => ?_) hp).symm
  exact lineConnection_gaugeField hn hγ
      ((hY.contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp)) (hq1 p hp).1 x

end SeibergWitten.VortexSurface
