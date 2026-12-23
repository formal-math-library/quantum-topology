/-
The fields of guides change slowly.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideFront
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckChange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckCutForm

/-!
# The fields of guides change slowly

A guide leads a moving curve from the edge of a holomorphic disc to a handle. The field that turns
the lines moves with the edge. Its speed is bounded, independently of the size of the handle and of
the width of the strip, and it falls exponentially.

## Main results

* `SeibergWitten.HeegaardPlug.fderiv_curlField`: the field of a moving one-form.
* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_stripNorm_fderiv_curlField_le`: the field of a guide.
-/

open Complex FloerAnalysis Filter Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The field of a moving one-form moves with the form. -/
theorem fderiv_curlField {φ : ℝ × ℂ × ℝ → ℝ × ℝ} {x : ℝ × ℂ × ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (v : ℝ × ℂ × ℝ) :
    fderiv ℝ (curlField φ) x v = curlField (fun y => fderiv ℝ φ y v) x - (0, 1) := by
  let A : (ℝ × ℂ × ℝ →L[ℝ] ℝ × ℝ) →ₗ[ℝ] ℂ × ℝ :=
    { toFun f := (⟨(f (0, I, 0)).2, (f (0, 0, 1)).1 - (f (0, 1, 0)).2⟩, -(f (0, I, 0)).1)
      map_add' f g := Prod.ext (Complex.ext rfl (by simp; ring)) (by simp; ring)
      map_smul' r f := Prod.ext (Complex.ext (by simp) (by simp; ring)) (by simp) }
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (curlField φ)
      (A.toContinuousLinearMap ∘L fderiv ℝ (fderiv ℝ φ) x) x := by
    refine ((A.toContinuousLinearMap.hasFDerivAt.comp x h1.hasFDerivAt).add_const
      (0, 1)).congr_of_eventuallyEq (.of_forall fun x => Prod.ext (add_zero _).symm ?_)
    simp [A, curlField]
    ring
  have h3 (u : ℝ × ℂ × ℝ) : fderiv ℝ (fun y => fderiv ℝ φ y v) x u =
      fderiv ℝ (fderiv ℝ φ) x v u := by
    rw [(h1.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv,
      ← (hφ.isSymmSndFDerivAt (by simp)) u v]
    simp
  rw [h2.fderiv, curlField, h3, h3, h3]
  refine Prod.ext (sub_zero _).symm ?_
  simp [A]

/-- The change of the field of a one-form with a factor that does not move. -/
theorem fderiv_curlField_smul {χ : ℝ × ℂ × ℝ → ℝ} {ψ : ℝ × ℂ × ℝ → ℝ × ℝ} {x v : ℝ × ℂ × ℝ}
    (hχ : ContDiffAt ℝ 2 χ x) (hψ : ContDiffAt ℝ 2 ψ x) (hv : ∀ᶠ y in 𝓝 x, fderiv ℝ χ y v = 0) :
    let a := fderiv ℝ ψ x v
    fderiv ℝ (curlField fun y => χ y • ψ y) x v = χ x • fderiv ℝ (curlField ψ) x v +
      (⟨fderiv ℝ χ x (0, I, 0) * a.2, fderiv ℝ χ x (0, 0, 1) * a.1 -
        fderiv ℝ χ x (0, 1, 0) * a.2⟩, -(fderiv ℝ χ x (0, I, 0) * a.1)) := by
  have h1 : (fun y => fderiv ℝ (fun y => χ y • ψ y) y v) =ᶠ[𝓝 x]
      fun y => χ y • fderiv ℝ ψ y v := by
    filter_upwards [hv, hχ.eventually (by simp), hψ.eventually (by simp)] with y hy h1 h2
    rw [fderiv_fun_smul (h1.differentiableAt two_ne_zero) (h2.differentiableAt two_ne_zero)]
    simp [hy]
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ ψ y v) x :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have h3 : curlField (fun y => fderiv ℝ (fun y => χ y • ψ y) y v) x =
      curlField (fun y => χ y • fderiv ℝ ψ y v) x := by
    simp only [curlField, h1.fderiv_eq]
  rw [fderiv_curlField (φ := fun y => χ y • ψ y) (hχ.smul hψ), fderiv_curlField hψ, h3,
    curlField_smul (hχ.differentiableAt two_ne_zero) h2]

/-- The change of a one-form in the neck, if the angle is `b`, its derivative in the neck is `g` and
the curve is `X + i Y`. -/
private theorem abs_deriv_neck_le {b g X Y : ℝ → ℝ} {s b' g' X' Y' B e m μ p q w x y : ℝ}
    (hw : 0 < w) (hm : 0 < m) (hμ : 0 < μ) (hb : HasDerivAt b b' s) (hg : HasDerivAt g g' s)
    (hX : HasDerivAt X X' s) (hY : HasDerivAt Y Y' s) (hB : |b s| ≤ B) (hgB : |g s| ≤ B)
    (he : |b'| ≤ e) (hge : |g'| ≤ e) (hXe : |X'| ≤ e) (hp : |Y s| ≤ p) (hq : |Y'| ≤ q) :
    let a := deriv (fun s => ((1 - Real.cos (b s)) * y, -Real.sin (b s) / m * y -
      Real.sin (b s) * g s / μ * Y s * (w / (2 * π) * Real.sin (2 * π * (x - X s) / w)))) s
    |a.1| ≤ B * e * |y| ∧
      |a.2| ≤ e * |y| / m + B * ((2 * e * p + B * q) * w + B * p * e) / μ := by
  have hB0 := (abs_nonneg _).trans hB
  have he0 := (abs_nonneg _).trans he
  have hp0 := (abs_nonneg _).trans hp
  have hq0 := (abs_nonneg _).trans hq
  have h1 := (hb.cos.const_sub 1).mul_const y
  have h2 := ((hb.sin.fun_neg.div_const m).mul_const y).fun_sub ((((hb.sin.fun_mul hg).div_const
    μ).fun_mul hY).fun_mul ((((hX.const_sub x).const_mul (2 * π)).div_const
      w).sin.const_mul (w / (2 * π))))
  intro a
  have h3 : a = _ := (h1.prodMk h2).deriv
  have h4 := Real.abs_sin_le_abs.trans hB
  have h5 := Real.abs_cos_le_one (b s)
  have h6 := Real.abs_sin_le_one (2 * π * (x - X s) / w)
  have h7 := Real.abs_cos_le_one (2 * π * (x - X s) / w)
  have hπ := Real.pi_pos
  have h8 : w / (2 * π) ≤ w := div_le_self hw.le (by linarith [Real.pi_gt_three])
  rw [h3]
  generalize Real.sin (2 * π * (x - X s) / w) = S, Real.cos (2 * π * (x - X s) / w) = C,
    Real.sin (b s) = S', Real.cos (b s) = C', Y s = Y₀ at *
  constructor
  · simp only [abs_mul, neg_mul, neg_neg]
    gcongr
  have e2 : |-(C' * b') / m * y| ≤ 1 * e / m * |y| := by
    rw [abs_mul, abs_div, abs_neg, abs_mul, abs_of_pos hm]
    gcongr
  have e3 : |((C' * b' * g s + S' * g') / μ * Y₀ + S' * g s / μ * Y') * (w / (2 * π) * S)| ≤
      ((1 * e * B + B * e) / μ * p + B * B / μ * q) * (w * 1) := by
    rw [abs_mul, abs_mul _ S, abs_of_pos (by positivity : 0 < w / (2 * π))]
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (S' * g s / μ), abs_div, abs_div, abs_mul S', abs_of_pos hμ]
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul C', abs_mul S']
    gcongr
  have e4 : |S' * g s / μ * Y₀ * (w / (2 * π) * (C * (2 * π * -X' / w)))| ≤
      B * B / μ * p * (1 * e) := by
    rw [show w / (2 * π) * (C * (2 * π * -X' / w)) = -(C * X') by field_simp]
    rw [abs_mul, abs_mul (S' * g s / μ), abs_div, abs_neg, abs_mul C, abs_mul S', abs_of_pos hμ]
    gcongr
  calc _ ≤ 1 * e / m * |y| + (((1 * e * B + B * e) / μ * p + B * B / μ * q) * (w * 1) +
          B * B / μ * p * (1 * e)) :=
        (abs_sub _ _).trans (add_le_add e2 ((abs_add_le _ _).trans (add_le_add e3 e4)))
    _ = _ := by ring

variable {w μ D B e p q η : ℝ} {S : ℝ → ℝ} {β X Y : ℝ × ℝ → ℝ} {s t : ℝ} {z : ℂ}

/-- The change of the angle in both directions. -/
private theorem abs_fderiv_fderiv_le {y : ℝ × ℝ} (hβ : ContDiffAt ℝ ∞ β y)
    (hβ' : JetLE e (fun y => fderiv ℝ β y (1, 0)) y) :
    |fderiv ℝ (fun y => fderiv ℝ β y (0, 1)) y (1, 0)| ≤ e ∧
      |fderiv ℝ (fderiv ℝ β) y (1, 0) (0, 1)| ≤ e := by
  have h1 := ((hβ.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 (u v : ℝ × ℝ) : fderiv ℝ (fun y => fderiv ℝ β y u) y v = fderiv ℝ (fderiv ℝ β) y v u := by
    rw [(h1.clm_apply (hasFDerivAt_const u y)).fderiv]
    simp
  have h3 := (hβ'.abs_fderiv_le (v := (0, 1)) (n := 1) (by simp)).trans_eq (mul_one _)
  rw [h2, ((contDiffAt_infty.1 hβ 2).isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)] at h3
  exact ⟨(h2 _ _).symm ▸ h3, h3⟩

/-- The change of the one-form in the neck. -/
private theorem abs_fderiv_neckForm_le (hw : 0 < w) (hμ : 0 < μ) (hS : ContDiff ℝ ∞ S)
    (hS0 : 0 < S ((D - t) / μ)) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hβ : JetLE B β (s, (D - t) / μ))
    (hβ' : JetLE e (fun y => fderiv ℝ β y (1, 0)) (s, (D - t) / μ))
    (hX' : |fderiv ℝ X (s, (D - t) / μ) (1, 0)| ≤ e) (hp : |Y (s, (D - t) / μ)| ≤ p)
    (hq : |fderiv ℝ Y (s, (D - t) / μ) (1, 0)| ≤ q) :
    let a := fderiv ℝ (neckForm w μ D S β X Y) (s, z, t) (1, 0)
    |a.1| ≤ B * e * |z.im| ∧ |a.2| ≤ e * |z.im| / (μ * S ((D - t) / μ)) +
      B * ((2 * e * p + B * q) * w + B * p * e) / μ := by
  intro a
  have hi : HasDerivAt (fun s : ℝ => (s, (D - t) / μ)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s _)
  have h {F : ℝ × ℝ → ℝ} (hF : DifferentiableAt ℝ F (s, (D - t) / μ)) :
      HasDerivAt (fun s => F (s, (D - t) / μ)) (fderiv ℝ F (s, (D - t) / μ) (1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt (l := F) (f := fun s => (s, (D - t) / μ)) s hF.hasFDerivAt hi
  have h1 : HasDerivAt (fun s => neckForm w μ D S β X Y (s, z, t)) a s :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => (s, z, t)) s
      ((contDiffAt_neckForm (x := (s, z, t)) hμ.ne' hS hS0.ne' hβ.1 hX.contDiffAt
        hY.contDiffAt).differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (z, t)))
  have h2 := (abs_fderiv_fderiv_le hβ.1 hβ').1
  have h3 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ β y (0, 1)) (s, (D - t) / μ) :=
    (hβ.1.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiffAt_const
  rw [← h1.deriv]
  exact abs_deriv_neck_le (x := z.re) (y := z.im) hw (mul_pos hμ hS0) hμ
    (h (hβ.1.differentiableAt (by simp))) (h (h3.differentiableAt (by simp)))
    (h (hX.differentiable (by simp) _))
    (h (hY.differentiable (by simp) _)) hβ.abs_le
    ((hβ.abs_fderiv_le (n := 1) (by simp)).trans_eq (mul_one _)) hβ'.abs_le h2 hX' hp hq

/-- The change of the field in the neck. -/
private theorem stripNorm_fderiv_curlField_neckForm_le (hw : 0 < w) (hμ : 0 < μ)
    (hS : ContDiff ℝ ∞ S) (hS0 : ∀ r, 0 < S r) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hβ1 : ∀ᶠ y in 𝓝 (s, (D - t) / μ), ContDiffAt ℝ ∞ β y)
    (hβ : JetLE B β (s, (D - t) / μ))
    (hβ' : JetLE e (fun y => fderiv ℝ β y (1, 0)) (s, (D - t) / μ))
    (hX' : |fderiv ℝ X (s, (D - t) / μ) (1, 0)| ≤ e) (hp : |Y (s, (D - t) / μ)| ≤ p)
    (hq : |fderiv ℝ Y (s, (D - t) / μ) (1, 0)| ≤ q) :
    let m := μ * S ((D - t) / μ)
    stripNorm (m ^ 2) (fderiv ℝ (curlField (neckForm w μ D S β X Y)) (s, z, t) (1, 0)) ≤
      2 * e + B * (2 * e * (p + |z.im|) + B * (q + p * (2 * π * e / w))) / (μ * m) := by
  intro m
  have hm : 0 < m := mul_pos hμ (hS0 _)
  have hB0 := hβ.nonneg
  have he0 := hβ'.nonneg
  have hp0 := (abs_nonneg _).trans hp
  have hq0 := (abs_nonneg _).trans hq
  have h1 : curlField (neckForm w μ D S β X Y) =ᶠ[𝓝 (s, z, t)] neckField w μ D S β X Y := by
    have h1 : ContinuousAt (fun x : ℝ × ℂ × ℝ => (x.1, (D - x.2.2) / μ)) (s, z, t) := by fun_prop
    filter_upwards [h1.eventually hβ1] with x hx
    exact curlField_neckForm hw.ne' hμ.ne' hS (hS0 _).ne' hx hX.contDiffAt hY.contDiffAt
  have h2 := (abs_fderiv_fderiv_le hβ.1 hβ').2
  have h3 : |fderiv ℝ β (s, (D - t) / μ) (0, 1)| ≤ B :=
    (hβ.abs_fderiv_le (n := 1) (by simp)).trans_eq (mul_one _)
  have h4 := Real.abs_sin_le_abs.trans hβ.abs_le
  have h5 := Real.abs_cos_le_one (β (s, (D - t) / μ))
  have h6 := Real.abs_sin_le_one (β (s, (D - t) / μ))
  have h7 : |fderiv ℝ β (s, (D - t) / μ) (1, 0)| ≤ e := hβ'.abs_le
  rw [h1.fderiv_eq, fderiv_neckField hμ.ne' hS (hS0 _).ne' hβ.1 hX.contDiffAt hY.contDiffAt]
  simp only [Prod.snd_zero, neg_zero, zero_div, mul_zero, add_zero, Prod.fst_zero, zero_re, zero_im,
    zero_sub, sub_zero, stripNorm, Real.sqrt_sq hm.le]
  have h8 := Real.abs_cos_le_one (2 * π * (z.re - X (s, (D - t) / μ)) / w)
  have h9 := Real.abs_sin_le_one (2 * π * (z.re - X (s, (D - t) / μ)) / w)
  change m * |-(Real.cos (β (s, (D - t) / μ)) * fderiv ℝ β (s, (D - t) / μ) (1, 0)) * m / m ^ 2| +
    _ / m + _ ≤ _
  generalize Real.sin (2 * π * (z.re - X (s, (D - t) / μ)) / w) = S₁,
    Real.cos (2 * π * (z.re - X (s, (D - t) / μ)) / w) = C₁, Real.sin (β (s, (D - t) / μ)) = S',
    Real.cos (β (s, (D - t) / μ)) = C', Y (s, (D - t) / μ) = Y₀,
    fderiv ℝ β (s, (D - t) / μ) (1, 0) = b₁, fderiv ℝ β (s, (D - t) / μ) (0, 1) = b₂,
    fderiv ℝ (fderiv ℝ β) (s, (D - t) / μ) (1, 0) (0, 1) = b₃,
    fderiv ℝ X (s, (D - t) / μ) (1, 0) = X₁, fderiv ℝ Y (s, (D - t) / μ) (1, 0) = Y₁ at *
  have e1 : m * |-(C' * b₁) * m / m ^ 2| ≤ e := by
    rw [abs_div, abs_mul, abs_neg, abs_mul, abs_of_pos hm, abs_of_pos (pow_pos hm 2)]
    calc _ ≤ m * (1 * e * m / m ^ 2) := by gcongr
      _ = e := by field_simp
  have e2 : |-(S' * b₁)| ≤ e := by
    rw [abs_neg, abs_mul]
    calc _ ≤ 1 * e := by gcongr
      _ = e := one_mul e
  have e3 : |(C' * b₁ * b₂ + S' * b₃) / μ * (Y₀ * C₁ - z.im)| ≤ 2 * B * e / μ * (p + |z.im|) := by
    rw [abs_mul, abs_div, abs_of_pos hμ]
    gcongr
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      calc _ ≤ 1 * e * B + B * e := by gcongr
        _ = _ := by ring
    · refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_mul]
      calc _ ≤ p * 1 := by gcongr
        _ = p := mul_one p
  have e4 : |S' * b₂ / μ * (Y₁ * C₁ - Y₀ * (S₁ * (2 * π * -X₁ / w)))| ≤
      B * B / μ * (q + p * (2 * π * e / w)) := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hμ]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos Real.two_pi_pos,
      abs_of_pos hw]
    calc _ ≤ q * 1 + p * (1 * (2 * π * e / w)) := by gcongr
      _ = _ := by ring
  calc _ ≤ e + (2 * B * e / μ * (p + |z.im|) + B * B / μ * (q + p * (2 * π * e / w))) / m + e := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add e3 e4)
    _ = _ := by
        field_simp
        ring

/-- The change of the field of a one-form that is cut off. -/
private theorem stripNorm_fderiv_neckFactor_smul_le {B₀ : ℝ} {ψ : ℝ × ℂ × ℝ → ℝ × ℝ}
    (hB₀ : ∀ q, |deriv Real.smoothTransition q| ≤ B₀) (hμ : 0 < μ) (hη : 0 < η)
    (hS : ContDiff ℝ ∞ S) (hS0 : ∀ r, 0 < S r) (hψ : ContDiffAt ℝ 2 ψ (s, z, t))
    (hz : |z.im| ≤ η * (μ * S ((D - t) / μ)) ^ 2) :
    let m := μ * S ((D - t) / μ)
    let a := fderiv ℝ ψ (s, z, t) (1, 0)
    stripNorm (m ^ 2) (fderiv ℝ (curlField fun x => neckFactor η (neckHeight S μ D) x • ψ x)
        (s, z, t) (1, 0)) ≤
      stripNorm (m ^ 2) (fderiv ℝ (curlField ψ) (s, z, t) (1, 0)) +
        8 * B₀ * (|a.2| / (η * m) + (1 / η + 2 * |deriv S ((D - t) / μ)|) * |a.1| / m ^ 2) := by
  intro m a
  have h0 := contDiffAt_neckFactor (D := D) (s := s) (z := z) (t := t) hμ.ne' hη.ne' hS
    (hS0 _).ne'
  have h1 (x : ℝ × ℂ × ℝ) := fderiv_neckFactor (D := D) (s := x.1) (z := x.2.1) (t := x.2.2) hμ.ne'
    hη.ne' hS (hS0 _).ne'
  have hm : 0 < m := mul_pos hμ (hS0 _)
  have hB0 := (abs_nonneg _).trans (hB₀ 0)
  have hρ : 0 < η * m ^ 2 / 2 := by positivity
  have hZ : |z.im / (η * m ^ 2 / 2)| ≤ 2 := by
    rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    exact hz.trans_eq (by ring)
  rw [fderiv_curlField_smul (contDiffAt_infty.1 h0 2) hψ (.of_forall fun x => by simp [h1 x 1 0])]
  have e1 : |fderiv ℝ (neckFactor η (neckHeight S μ D)) (s, z, t) (0, I, 0)| ≤
      8 * B₀ / (η * m ^ 2) := by
    refine (congrArg abs (h1 (s, z, t) 0 (I, 0))).trans_le ?_
    simp only [I_im, mul_zero, add_zero]
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_two, abs_div 1, abs_one]
    calc _ ≤ B₀ * (2 * 2 * (1 / |η * m ^ 2 / 2|)) := by
          gcongr
          exact hB₀ _
      _ = _ := by
          rw [abs_of_pos hρ]
          field_simp
          ring
  have e2 : fderiv ℝ (neckFactor η (neckHeight S μ D)) (s, z, t) (0, 1, 0) = 0 :=
    (h1 (s, z, t) 0 (1, 0)).trans (by simp)
  have e3 : |fderiv ℝ (neckFactor η (neckHeight S μ D)) (s, z, t) (0, 0, 1)| ≤
      16 * B₀ * |deriv S ((D - t) / μ)| / m := by
    refine (congrArg abs (h1 (s, z, t) 0 (0, 1))).trans_le ?_
    simp only [zero_im, mul_one, zero_add]
    rw [show 2 * z.im * (deriv S ((D - t) / μ) / (μ * S ((D - t) / μ))) /
      (η * (μ * S ((D - t) / μ)) ^ 2 / 2) = 2 * (z.im / (η * m ^ 2 / 2)) *
        (deriv S ((D - t) / μ) / m) by ring]
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_two, abs_mul, abs_mul, abs_two, abs_div _ m,
      abs_of_pos hm]
    calc _ ≤ B₀ * (2 * 2 * (2 * 2 * (|deriv S ((D - t) / μ)| / m))) := by
          gcongr
          exact hB₀ _
      _ = _ := by ring
  rw [e2]
  refine (stripNorm_add_le _ _ _).trans (add_le_add ?_ ?_)
  · rw [stripNorm_smul]
    refine mul_le_of_le_one_left ?_ ?_
    · unfold stripNorm
      positivity
    · exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
        (Real.smoothTransition.le_one _)
  · simp only [stripNorm, Real.sqrt_sq hm.le, zero_mul, sub_zero, abs_neg, abs_mul]
    calc _ ≤ m * (8 * B₀ / (η * m ^ 2) * |a.2|) +
          16 * B₀ * |deriv S ((D - t) / μ)| / m * |a.1| / m + 8 * B₀ / (η * m ^ 2) * |a.1| := by
          gcongr
      _ = _ := by
          field_simp
          ring

/-- The sum of the bounds in the neck. -/
private theorem neck_sum_le {B₀ B K K' e m p q w y η μ S' a₁ a₂ F : ℝ} (hw : 0 < w) (hμ : 0 < μ)
    (hm : 0 < m) (hη : η ≤ 1) (hμη : μ ≤ η) (he : 0 ≤ e) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B) (hBK : B ≤ K)
    (hBm : B * m ≤ K ^ 2 * μ) (hK' : 0 ≤ K') (hS' : |S'| ≤ K' * (m / μ)) (hy : |y| ≤ η * m ^ 2)
    (hp : p = K * K' * μ * m ^ 2) (hq : q = K' * μ * m ^ 2 * e) (h1 : |a₁| ≤ B * e * |y|)
    (h2 : |a₂| ≤ e * |y| / m + B * ((2 * e * p + B * q) * w + B * p * e) / μ)
    (h3 : F ≤ 2 * e + B * (2 * e * (p + |y|) + B * (q + p * (2 * π * e / w))) / (μ * m)) :
    F + 8 * B₀ * (|a₂| / (η * m) + (1 / η + 2 * |S'|) * |a₁| / m ^ 2) ≤
      (2 + K ^ 2 * (2 * (K * K' + 1) + K * (K' + K * K' * (2 * π / w))) +
        8 * B₀ * (1 + K ^ 2 * (3 * K * K' * w + K ^ 2 * K') + (K + 2 * K' * K ^ 2))) * e := by
  have hη0 := hμ.trans_le hμη
  have hK := hB.trans hBK
  have hμ1 := hμη.trans hη
  have hBm' : B * m / μ ≤ K ^ 2 := (div_le_iff₀ hμ).2 hBm
  have e1 : |a₂| / (η * m) ≤ (1 + K ^ 2 * (3 * K * K' * w + K ^ 2 * K')) * e := by
    calc _ ≤ (e * (η * m ^ 2) / m + B * ((2 * e * p + B * q) * w + B * p * e) / μ) / (η * m) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = e + B * m / μ * (μ / η) * (2 * K * K' * w + B * K' * w + B * (K * K')) * e := by
          rw [hp, hq]
          field_simp
      _ ≤ e + K ^ 2 * 1 * (2 * K * K' * w + K * K' * w + K * (K * K')) * e := by
          gcongr
          exact (div_le_one hη0).2 hμη
      _ = _ := by ring
  have e2 : (1 / η + 2 * |S'|) * |a₁| / m ^ 2 ≤ (K + 2 * K' * K ^ 2) * e := by
    calc _ ≤ (1 / η + 2 * (K' * (m / μ))) * (B * e * (η * m ^ 2)) / m ^ 2 := by
          gcongr
          exact h1.trans (by gcongr)
      _ = (B + 2 * K' * (B * m / μ) * η) * e := by field_simp
      _ ≤ (K + 2 * K' * K ^ 2 * 1) * e := by gcongr
      _ = _ := by ring
  have e3 : F ≤ (2 + K ^ 2 * (2 * (K * K' + 1) + K * (K' + K * K' * (2 * π / w)))) * e := by
    calc _ ≤ 2 * e + B * (2 * e * (p + η * m ^ 2) + B * (q + p * (2 * π * e / w))) / (μ * m) :=
          h3.trans (by gcongr)
      _ = (2 + B * m / μ * (2 * (K * K' * μ + η) + B * μ * (K' + K * K' * (2 * π / w)))) * e := by
          rw [hp, hq]
          field_simp
      _ ≤ (2 + K ^ 2 * (2 * (K * K' * 1 + 1) + K * 1 * (K' + K * K' * (2 * π / w)))) * e := by
          gcongr
      _ = _ := by ring
  calc _ ≤ (2 + K ^ 2 * (2 * (K * K' + 1) + K * (K' + K * K' * (2 * π / w)))) * e +
        8 * B₀ * ((1 + K ^ 2 * (3 * K * K' * w + K ^ 2 * K')) * e + (K + 2 * K' * K ^ 2) * e) := by
        gcongr
    _ = _ := by ring

variable {A : Type*} [TopologicalSpace A] [ChartedSpace ℂ A] {P : ℂ → A} {ν : ℂ × ℝ → ℂ}
  {δ σ κ ℓ d : ℝ}

/-- The change of the fields behind the front. -/
private theorem exists_neck (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ)
    (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) (hd : 3 ≤ d) (H : Handle w d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η ∈ Ioc 0 1, ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      let φ := (edgeGuide w σ μ d D ν h f).cutForm fun t => η * h t / 2
      ∀ s, ∀ p ∈ guideStrip η D h, μ < p.2 →
        stripNorm (h p.2) (fderiv ℝ (curlField φ) (s, p) (1, 0)) ≤ K * Real.exp (-κ * |s|) := by
  obtain ⟨B₀, hB₀1, hB₀, -⟩ := exists_jetLE_neckFade
  obtain ⟨K, hK1, hK⟩ := hν.exists_jetLE_neckAngle (σ := σ) hδ hκ hℓ C hd H
  obtain ⟨K', hK1', hK'⟩ := H.exists_jetLE_stretch hd
  refine ⟨(2 + K ^ 2 * (2 * (K * K' + 1) + K * (K' + K * K' * (2 * π / w))) +
    8 * B₀ * (1 + K ^ 2 * (3 * K * K' * w + K ^ 2 * K') + (K + 2 * K' * K ^ 2))) * K,
      by positivity, fun η hη => ?_⟩
  filter_upwards [hK, Ioc_mem_nhdsGT hη.1] with μ hK hμη D f hf hD
  have hμ : 0 < μ := hμη.1
  rintro h φ s ⟨z, t⟩ hp hpt
  have ht : t ∈ Ioo μ D := ⟨hpt, hp.1.2⟩
  have hS := H.contDiff_stretch
  have hS0 := H.stretch_pos
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hθ := hf.contDiff_re hℓ
  have hθ1 := (contDiff_infty_iff_deriv.1 hθ).2
  obtain ⟨h1, h2⟩ := hK D f hf hD s
  obtain ⟨h3, -, h5, h6, -⟩ := h2 t ht
  simp only at h1 h3 h5 h6
  set θ : ℝ → ℝ := fun s => (f (s, 0)).re
  set β := neckAngle H.stretch μ d θ
  set X : ℝ × ℝ → ℝ := fun y => neckFade d y.2 * θ y.1
  set Y : ℝ × ℝ → ℝ := fun y => σ * deriv θ y.1 * (μ ^ 3 * neckArea H.stretch d y.2)
  have hX : ContDiff ℝ ∞ X :=
    ((contDiff_neckFade d).comp contDiff_snd).mul (hθ.comp contDiff_fst)
  have hY : ContDiff ℝ ∞ Y := (contDiff_const.mul (hθ1.comp contDiff_fst)).mul
    (contDiff_const.mul ((contDiff_neckArea hS d).comp contDiff_snd))
  have h7 : φ =ᶠ[𝓝 (s, z, t)] fun x => neckFactor η h x • neckForm w μ D H.stretch β X Y x := by
    have h7 : Continuous fun x : ℝ × ℂ × ℝ => x.2.2 := by fun_prop
    filter_upwards [h7.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with x hx
    rw [← form_edgeGuide hf hℓ hσ2 hμ hS hS0
      (fun s t ht => ((hK D f hf hD s).2 t ht).2.1) hx]
    rfl
  set r := (D - t) / μ
  set B := if t ≤ D - μ * d then K * μ else K
  have hm : 0 < μ * H.stretch r := mul_pos hμ (hS0 r)
  have hh : h t = (μ * H.stretch r) ^ 2 := (mul_pow _ _ _).symm
  have e0 := Real.exp_pos (-κ * |s|)
  have hB : B ≤ K ∧ B * (μ * H.stretch r) ≤ K ^ 2 * μ := by
    simp only [B]
    split_ifs with h8
    · refine ⟨mul_le_of_le_one_right (by linarith) (hμη.2.trans hη.2), ?_⟩
      calc _ ≤ K * μ * K := by gcongr
        _ = _ := by ring
    · have h9 : r ≤ d := by
        rw [div_le_iff₀ hμ]
        linarith
      rw [H.stretch_eq_one r h9, mul_one]
      exact ⟨le_rfl, mul_le_mul_of_nonneg_right (le_self_pow₀ hK1 two_ne_zero) hμ.le⟩
  obtain ⟨h8, -, -, h9⟩ := hK' (s, r) (div_nonneg (by linarith [ht.2]) hμ.le)
  replace h9 : |neckArea H.stretch d r| ≤ K' * H.stretch r ^ 2 := h9.abs_le
  have hβ1 : ∀ᶠ y in 𝓝 (s, r), ContDiffAt ℝ ∞ β y := by
    have h10 : Continuous fun y : ℝ × ℝ => D - μ * y.2 := by fun_prop
    have h11 : D - μ * r = t := by
      rw [mul_div_cancel₀ _ hμ.ne', sub_sub_cancel]
    filter_upwards [h10.continuousAt.eventually (Ioo_mem_nhds (h11 ▸ ht.1) (h11 ▸ ht.2))] with y hy
    have h12 := ((hK D f hf hD y.1).2 _ hy).2.2.2.1.contDiffAt
    rwa [sub_sub_cancel, mul_div_cancel_left₀ _ hμ.ne'] at h12
  have hF {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {F' : ℝ}
      (hF' : HasDerivAt (fun s => F (s, r)) F' s) : fderiv ℝ F (s, r) (1, 0) = F' :=
    HasDerivAt.unique (HasFDerivAt.comp_hasDerivAt (l := F) (f := fun s => (s, r)) s
      (hF.differentiable (by simp) _).hasFDerivAt
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s r))) hF'
  have g0 := h1 0 (by norm_num)
  have g1 := h1 1 (by norm_num)
  rw [iteratedDeriv_zero] at g0
  rw [iteratedDeriv_one] at g1
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hY1 {a b : ℝ} (ha : |a| ≤ b) : |σ * a * (μ ^ 3 * neckArea H.stretch d r)| ≤
      b * (K' * μ * (μ * H.stretch r) ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, hσ1, one_mul, abs_of_pos (pow_pos hμ 3)]
    have := (abs_nonneg _).trans ha
    calc _ ≤ b * (μ ^ 3 * (K' * H.stretch r ^ 2)) := by gcongr
      _ = _ := by ring
  have hX' : |fderiv ℝ X (s, r) (1, 0)| ≤ K * Real.exp (-κ * |s|) := by
    rw [hF hX ((hθ.differentiable (by simp) s).hasDerivAt.const_mul (neckFade d r)), abs_mul]
    have h15 := neckFade_mem_Icc d r
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [h15.1], h15.2⟩)).trans g0
  have hY0 : |Y (s, r)| ≤ K * K' * μ * (μ * H.stretch r) ^ 2 := by
    refine (hY1 (g0.trans (mul_le_of_le_one_right (by linarith) ?_))).trans_eq (by ring)
    exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
  have hY' : |fderiv ℝ Y (s, r) (1, 0)| ≤
      K' * μ * (μ * H.stretch r) ^ 2 * (K * Real.exp (-κ * |s|)) := by
    rw [hF hY (((hθ1.differentiable (by simp) s).hasDerivAt.const_mul σ).mul_const
      (μ ^ 3 * neckArea H.stretch d r))]
    exact (hY1 g1).trans_eq (mul_comm _ _)
  have hz : |z.im| ≤ η * (μ * H.stretch r) ^ 2 := hh ▸ hp.2.le
  obtain ⟨k1, k2⟩ := abs_fderiv_neckForm_le (z := z) hw hμ hS (hS0 r) hX hY h6 h5 hX' hY0 hY'
  have k3 := stripNorm_fderiv_curlField_neckForm_le (z := z) hw hμ hS hS0 hX hY hβ1 h6 h5 hX' hY0
    hY'
  have k4 := stripNorm_fderiv_neckFactor_smul_le hB₀ hμ hη.1 hS hS0 (contDiffAt_infty.1
    (contDiffAt_neckForm (x := (s, z, t)) (w := w) hμ.ne' hS (hS0 r).ne' h6.1 hX.contDiffAt
      hY.contDiffAt) 2) hz
  have k5 : fderiv ℝ (curlField φ) (s, z, t) = fderiv ℝ (curlField fun x => neckFactor η h x •
      neckForm w μ D H.stretch β X Y x) (s, z, t) :=
    EventuallyEq.fderiv_eq ((h7.fderiv (𝕜 := ℝ)).mono fun x hx => by simp only [curlField, hx])
  rw [k5, hh, mul_assoc _ K]
  refine k4.trans (neck_sum_le hw hμ hm hη.2 hμη.2 (by positivity) (by linarith) h6.nonneg hB.1 hB.2
    (by linarith) ?_ hz rfl rfl k1 k2 k3)
  rwa [mul_div_cancel_left₀ _ hμ.ne']

/-- The change of the fields in the front. -/
private theorem exists_front (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) (hd : 2 < d) (H : Handle w d)
    (hη : η ∈ Ioc 0 1) :
    ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      let φ := (edgeGuide w σ μ d D ν h f).cutForm fun t => η * h t / 2
      ∀ s, ∀ p ∈ guideStrip η D h, p.2 ≤ μ →
        stripNorm (h p.2) (fderiv ℝ (curlField φ) (s, p) (1, 0)) ≤ Real.exp (-κ * |s|) := by
  obtain ⟨k, ε, hk, hε, A, hA, hE⟩ := hν.exists_form_edgeGuide_eq hw hδ hP hσ hκ hℓ C hd H
  have hη0 := hη.1
  have ho := isOpen_thinStrip (k + 1)
  -- the form, cut off
  let A' (i) (x : ℝ × ℂ × ℝ) : ℝ × ℝ := Real.smoothTransition
    (2 - (x.2.1.im / (η * (k * Real.exp (-2 * x.2.2)) / 2)) ^ 2) • A i x
  have hA' (c : ℝ) (hc : c ∈ Icc (-κ) κ) :
      HasUniformDerivBounds ⊤ (fun i x => Real.exp (c * x.1) • A' i x) (thinStrip (k + 1)) := by
    have h1 := Real.smoothTransition.contDiff (n := ⊤)
    refine (((bounds_thinStrip (k + 1)).prodMk (hA c hc) ho.uniqueDiffOn).comp_contDiff
      ho.uniqueDiffOn (φ := fun q : (ℝ × ℝ) × ℝ × ℝ => Real.smoothTransition
        (2 - (2 / (η * k) * Real.exp (2 * q.1.2) * q.1.1) ^ 2) • q.2) (by fun_prop)).congr
      fun i x _ => ?_
    rw [smul_comm]
    congr 5
    rw [neg_mul, Real.exp_neg]
    field_simp
  have hA0 : HasUniformDerivBounds ⊤ A' (thinStrip (k + 1)) := by
    simpa using hA' 0 ⟨by linarith, hκ.le⟩
  let φ (i : {q : ℝ × ℝ × (ℝ × ℝ → ℂ) // q.1 ∈ Ioo 0 ε ∧ IsEdge σ κ ℓ C ν q.2.2 ∧
      IsNeck H q.1 q.2.1 ν}) : ℝ × ℂ × ℝ → ℝ × ℝ :=
    let h := neckHeight H.stretch i.1.1 i.1.2.1
    (edgeGuide w σ i.1.1 d i.1.2.1 ν h i.1.2.2).cutForm fun t => η * h t / 2
  have hφ (i) (x) (hx : x ∈ thinStrip (k + 1)) : φ i (x.1, x.2.1, i.1.1 * x.2.2) =
      (i.1.1 ^ 2 * (A' i x).1, i.1.1 * (A' i x).2) := by
    simp only [φ, A', Guide.cutForm, (hE i).2.2.1 x hx, (hE i).2.1 _ hx.2.2.2]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
    exact Prod.ext (by ring) (by ring)
  have hμ1 (i : {q : ℝ × ℝ × (ℝ × ℝ → ℂ) // q.1 ∈ Ioo 0 ε ∧ IsEdge σ κ ℓ C ν q.2.2 ∧
      IsNeck H q.1 q.2.1 ν}) : i.1.1 ∈ Ioo 0 1 := ⟨i.2.1.1, (hE i).1⟩
  obtain ⟨K₀, -, h0⟩ := exists_norm_curlField_le hμ1 hA0 hφ
  have h1 (i) (x) (hx : x ∈ thinStrip (k + 1)) :
      fderiv ℝ (φ i) (x.1, x.2.1, i.1.1 * x.2.2) (1, 0) =
        (i.1.1 ^ 2 * (fderiv ℝ (A' i) x (1, 0)).1, i.1.1 * (fderiv ℝ (A' i) x (1, 0)).2) := by
    have h2 : HasDerivAt (fun s => A' i (s, x.2)) (fderiv ℝ (A' i) x (1, 0)) x.1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s => (s, x.2)) x.1
        (((hA0.1 i).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
    have h3 := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, x.2.1, i.1.1 * x.2.2)) x.1
      ((h0 i x hx).1.differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 (x.2.1, i.1.1 * x.2.2)))
    have h4 : φ i ∘ (fun s => (s, x.2.1, i.1.1 * x.2.2)) =
        fun s => (i.1.1 ^ 2 * (A' i (s, x.2)).1, i.1.1 * (A' i (s, x.2)).2) :=
      funext fun s => hφ i (s, x.2) ⟨trivial, hx.2⟩
    rw [h4] at h3
    exact h3.unique ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x.1 h2).const_mul
      (i.1.1 ^ 2)).prodMk (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x.1
        h2).const_mul i.1.1))
  have h2 (c : ℝ) (hc : c ∈ Icc (-κ) κ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ∀ x ∈ thinStrip (k + 1),
      ‖fderiv ℝ (curlField (φ i)) (x.1, x.2.1, i.1.1 * x.2.2) (1, 0)‖ ≤
        K * i.1.1 * Real.exp (-(c * x.1)) := by
    obtain ⟨K, hK, h2⟩ := exists_norm_curlField_le
      (φ := fun i x => Real.exp (c * x.1) • fderiv ℝ (φ i) x (1, 0)) hμ1
      (bounds_exp_smul_fderiv ho hA0 (hA' c hc)) fun i x hx => by
        simp only [h1 i x hx, Prod.smul_mk, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
        exact Prod.ext (by ring) (by ring)
    refine ⟨K, hK, fun i x hx => ?_⟩
    have h3 := (h2 i x hx).2.1
    have h4 : ContDiffAt ℝ 2 (φ i) (x.1, x.2.1, i.1.1 * x.2.2) := contDiffAt_infty.1 (h0 i x hx).1 2
    have h5 : HasFDerivAt (fun x : ℝ × ℂ × ℝ => Real.exp (c * x.1)) _ (x.1, x.2.1, i.1.1 * x.2.2) :=
      (hasFDerivAt_fst.const_mul c).exp
    rw [curlField_smul h5.differentiableAt (((h4.fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)),
      ← fderiv_curlField h4, h5.fderiv] at h3
    have h6 : ‖Real.exp (c * x.1) • fderiv ℝ (curlField (φ i)) (x.1, x.2.1, i.1.1 * x.2.2) (1, 0)‖ ≤
        K * i.1.1 := by
      have h6 : ((⟨0, 0⟩ : ℂ), (0 : ℝ)) = 0 := rfl
      simpa [h6] using h3
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp] at h6
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h6
  obtain ⟨K₁, hK₁, h3⟩ := h2 κ ⟨by linarith, le_rfl⟩
  obtain ⟨K₂, hK₂, h4⟩ := h2 (-κ) ⟨le_rfl, by linarith⟩
  set R := √k + (√(k * Real.exp (-2)))⁻¹ + 1
  filter_upwards [Ioo_mem_nhdsGT hε, eventually_le_of_continuous (g := fun μ => R * ((K₁ + K₂) * μ))
    (ε := 1) (by fun_prop) (by simp)] with μ hμ hμ2 D f hf hD
  intro h φ' s p hp hpt
  let i : {q : ℝ × ℝ × (ℝ × ℝ → ℂ) // q.1 ∈ Ioo 0 ε ∧ IsEdge σ κ ℓ C ν q.2.2 ∧
    IsNeck H q.1 q.2.1 ν} := ⟨(μ, D, f), hμ, hf, hD⟩
  have hμ0 : 0 < μ := hμ.1
  have h5 : p.2 / μ ∈ Ioc 0 1 := ⟨div_pos hp.1.1 hμ0, (div_le_one hμ0).2 hpt⟩
  have h6 : i.1.1 * (p.2 / μ) = p.2 := mul_div_cancel₀ _ hμ0.ne'
  have h7 : h p.2 = k * Real.exp (-2 * (p.2 / μ)) := by
    have h7 := (hE i).2.1 (p.2 / μ) (by linarith [h5.2])
    rwa [h6] at h7
  have h8 : h p.2 ≤ k ∧ k * Real.exp (-2) ≤ h p.2 := by
    rw [h7]
    refine ⟨mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.2 (by linarith [h5.1])), ?_⟩
    gcongr
    linarith [h5.2]
  have h9 : 0 < h p.2 := neckHeight_pos H.stretch_pos hμ0.ne' p.2
  have hx : (s, p.1, p.2 / μ) ∈ thinStrip (k + 1) := by
    refine ⟨trivial, ?_, h5.1, by linarith [h5.2]⟩
    have h10 : |p.1.im| < η * h p.2 := hp.2
    exact h10.trans_le ((mul_le_of_le_one_left h9.le hη.2).trans (by linarith [h8.1]))
  replace h3 := h3 i _ hx
  replace h4 := h4 i _ hx
  simp only [h6] at h3 h4
  change ‖fderiv ℝ (curlField φ') (s, p) (1, 0)‖ ≤ K₁ * μ * _ at h3
  change ‖fderiv ℝ (curlField φ') (s, p) (1, 0)‖ ≤ K₂ * μ * _ at h4
  generalize fderiv ℝ (curlField φ') (s, p) (1, 0) = v at *
  have h10 : ‖v‖ ≤ (K₁ + K₂) * μ * Real.exp (-κ * |s|) := by
    rcases abs_cases s with h10 | h10
    · rw [h10.1]
      refine h3.trans ?_
      rw [neg_mul]
      gcongr
      linarith
    · rw [h10.1, neg_mul_neg]
      refine h4.trans ?_
      rw [neg_mul, neg_neg]
      gcongr
      linarith
  have h11 : stripNorm (h p.2) v ≤ R * ‖v‖ := by
    have e1 : √(h p.2) ≤ √k := Real.sqrt_le_sqrt h8.1
    have e2 : (√(h p.2))⁻¹ ≤ (√(k * Real.exp (-2)))⁻¹ :=
      inv_anti₀ (by positivity) (Real.sqrt_le_sqrt h8.2)
    have e3 := (abs_re_le_norm v.1).trans (norm_fst_le v)
    have e4 := (abs_im_le_norm v.1).trans (norm_fst_le v)
    have e5 : |v.2| ≤ ‖v‖ := norm_snd_le v
    calc stripNorm (h p.2) v = √(h p.2) * |v.1.re| + (√(h p.2))⁻¹ * |v.1.im| + |v.2| := by
          rw [stripNorm, div_eq_inv_mul]
      _ ≤ √k * ‖v‖ + (√(k * Real.exp (-2)))⁻¹ * ‖v‖ + ‖v‖ := by gcongr
      _ = _ := by ring
  calc _ ≤ R * ((K₁ + K₂) * μ * Real.exp (-κ * |s|)) := h11.trans (by gcongr)
    _ = R * ((K₁ + K₂) * μ) * Real.exp (-κ * |s|) := by ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hμ2

/-- **The fields of guides change slowly.** -/
theorem IsSqueeze.exists_stripNorm_fderiv_curlField_le (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hw : 0 < w) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ)
    (hd : 3 ≤ d) (H : Handle w d) :
    ∃ K : ℝ, ∀ η ∈ Ioc 0 1, ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      let φ := (edgeGuide w σ μ d D ν h f).cutForm fun t => η * h t / 2
      ∀ s, ∀ p ∈ guideStrip η D h,
        stripNorm (h p.2) (fderiv ℝ (curlField φ) (s, p) (1, 0)) ≤ K * Real.exp (-κ * |s|) := by
  obtain ⟨K, hK, h1⟩ := exists_neck hν hw hδ hσ hκ hℓ C hd H
  refine ⟨K + 1, fun η hη => ?_⟩
  filter_upwards [h1 η hη, exists_front hν hw hδ hP hσ hκ hℓ C (by linarith) H hη]
    with μ h1 h2 D f hf hD h φ s p hp
  have h3 := Real.exp_pos (-κ * |s|)
  rcases le_or_gt p.2 μ with h4 | h4
  · exact (h2 D f hf hD s p hp h4).trans (le_mul_of_one_le_left h3.le (by linarith))
  · exact (h1 D f hf hD s p hp h4).trans (by gcongr; linarith)

end SeibergWitten.HeegaardPlug
