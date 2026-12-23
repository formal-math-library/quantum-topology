import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.GermExtension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Germs of plane maps as isotopies of space that keep heights

A smooth map near the origin of the plane with positive Jacobian determinant there is, near the
origin, the end of an isotopy of space that keeps all heights and moves each point of the plane as
one.

## Main results

* `exists_vertical_isotopy_of_germ`.
-/

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology

namespace Canon

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A diffeomorphism of space at each time, starting at the identity, that keeps heights and
moves the points over one point of the plane as one. -/
structure VerticalIsotopy where
  /-- The diffeomorphisms. -/
  toEquiv : ℝ → R3 ≃ R3
  smooth : ContDiff ℝ ∞ fun q : ℝ × R3 => toEquiv q.1 q.2
  smooth_symm : ContDiff ℝ ∞ fun q : ℝ × R3 => (toEquiv q.1).symm q.2
  apply_zero : ∀ x, toEquiv 0 x = x
  height : ∀ s x, toEquiv s x 2 = x 2
  shadow : ∀ s x y, x 0 = y 0 → x 1 = y 1 →
    toEquiv s x 0 = toEquiv s y 0 ∧ toEquiv s x 1 = toEquiv s y 1

namespace VerticalIsotopy

/-- Vertical isotopies compose. -/
def trans (P Q : VerticalIsotopy) : VerticalIsotopy where
  toEquiv s := (P.toEquiv s).trans (Q.toEquiv s)
  smooth := Q.smooth.comp (contDiff_fst.prodMk P.smooth)
  smooth_symm := P.smooth_symm.comp (contDiff_fst.prodMk Q.smooth_symm)
  apply_zero x := by simp [P.apply_zero, Q.apply_zero]
  height s x := by simp [Q.height, P.height]
  shadow s x y h₀ h₁ := Q.shadow s _ _ (P.shadow s x y h₀ h₁).1 (P.shadow s x y h₀ h₁).2

/-- The inverses of a vertical isotopy form one. -/
def symm (P : VerticalIsotopy) : VerticalIsotopy where
  toEquiv s := (P.toEquiv s).symm
  smooth := P.smooth_symm
  smooth_symm := P.smooth
  apply_zero x := (P.toEquiv 0).symm_apply_eq.2 (P.apply_zero x).symm
  height s x := by
    conv_rhs => rw [← (P.toEquiv s).apply_symm_apply x, P.height]
  shadow s x y h₀ h₁ := by
    set u := (P.toEquiv s).symm x
    set w := (P.toEquiv s).symm y
    let u' : R3 := !₂[w 0, w 1, u 2]
    obtain ⟨e₀, e₁⟩ := P.shadow s u' w (by simp [u']) (by simp [u'])
    have he : P.toEquiv s u' = x := by
      ext i
      fin_cases i
      · simp [e₀, w, h₀]
      · simp [e₁, w, h₁]
      · have hx : u 2 = x 2 := by
          conv_rhs => rw [← (P.toEquiv s).apply_symm_apply x, P.height]
        simp [P.height, u', hx]
    have hu : u = u' := (P.toEquiv s).symm_apply_eq.2 he.symm
    exact ⟨(congrArg (· 0) hu).trans (by simp [u']), (congrArg (· 1) hu).trans (by simp [u'])⟩

/-- A translation of the plane, reached linearly. -/
def translation (a b : ℝ) : VerticalIsotopy where
  toEquiv s := Equiv.addRight (s • !₂[a, b, 0] : R3)
  smooth := by
    show ContDiff ℝ ∞ fun q : ℝ × R3 => q.2 + q.1 • (!₂[a, b, 0] : R3)
    fun_prop
  smooth_symm := by
    show ContDiff ℝ ∞ fun q : ℝ × R3 => q.2 + -(q.1 • (!₂[a, b, 0] : R3))
    fun_prop
  apply_zero x := by simp
  height s x := by simp
  shadow s x y h₀ h₁ := by simp [h₀, h₁]

/-- An upper triangular map with positive diagonal, reached from the identity linearly. -/
def shear (p q r : ℝ) (hp : 0 < p) (hr : 0 < r) : VerticalIsotopy :=
  let t : ℝ → ℝ := Real.smoothTransition
  have hd : ∀ {c : ℝ}, 0 < c → ∀ s, 0 < 1 + t s * (c - 1) := fun {c} hc s => by
    have h₀ : 0 ≤ t s := Real.smoothTransition.nonneg s
    have h₁ : t s ≤ 1 := Real.smoothTransition.le_one s
    nlinarith [mul_nonneg h₀ hc.le]
  { toEquiv := fun s =>
      { toFun := fun x => !₂[(1 + t s * (p - 1)) * x 0 + t s * q * x 1,
          (1 + t s * (r - 1)) * x 1, x 2]
        invFun := fun x => !₂[(x 0 - t s * q * (x 1 / (1 + t s * (r - 1)))) / (1 + t s * (p - 1)),
          x 1 / (1 + t s * (r - 1)), x 2]
        left_inv := fun x => by
          have := (hd hp s).ne'; have := (hd hr s).ne'
          ext i; fin_cases i <;> simp <;> field_simp <;> ring
        right_inv := fun x => by
          have := (hd hp s).ne'; have := (hd hr s).ne'
          ext i; fin_cases i <;> simp <;> field_simp <;> ring }
    smooth := by
      have ht : ContDiff ℝ ∞ fun w : ℝ × R3 => t w.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    smooth_symm := by
      have ht : ContDiff ℝ ∞ fun w : ℝ × R3 => t w.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp <;>
        fun_prop (disch := exact fun w => by first | exact (hd hp w.1).ne' | exact (hd hr w.1).ne')
    apply_zero := fun x => by
      ext i; fin_cases i <;> simp [t, Real.smoothTransition.zero]
    height := fun s x => by simp
    shadow := fun s x y h₀ h₁ => by simp [h₀, h₁] }

/-- A rotation about the vertical axis. -/
def rotation (φ : ℝ) : VerticalIsotopy where
  toEquiv s :=
    { toFun := fun x => !₂[Real.cos (s * φ) * x 0 - Real.sin (s * φ) * x 1,
        Real.sin (s * φ) * x 0 + Real.cos (s * φ) * x 1, x 2]
      invFun := fun x => !₂[Real.cos (s * φ) * x 0 + Real.sin (s * φ) * x 1,
        -Real.sin (s * φ) * x 0 + Real.cos (s * φ) * x 1, x 2]
      left_inv := fun x => by
        ext i; fin_cases i <;> simp
        · linear_combination x 0 * Real.cos_sq_add_sin_sq (s * φ)
        · linear_combination x 1 * Real.cos_sq_add_sin_sq (s * φ)
      right_inv := fun x => by
        ext i; fin_cases i <;> simp
        · linear_combination x 0 * Real.cos_sq_add_sin_sq (s * φ)
        · linear_combination x 1 * Real.cos_sq_add_sin_sq (s * φ) }
  smooth := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  smooth_symm := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  apply_zero x := by ext i; fin_cases i <;> simp
  height s x := by simp
  shadow s x y h₀ h₁ := by simp [h₀, h₁]

/-- A linear map of positive determinant of the plane is the end of a vertical isotopy. -/
theorem exists_linear {a b c d : ℝ} (h : 0 < a * d - b * c) :
    ∃ P : VerticalIsotopy, ∀ x, P.toEquiv 1 x 0 = a * x 0 + c * x 1 ∧
      P.toEquiv 1 x 1 = b * x 0 + d * x 1 := by
  set z : ℂ := ⟨a, b⟩ with hz
  have hz0 : z ≠ 0 := fun h0 => by
    have ha : a = 0 := congrArg Complex.re h0
    have hb : b = 0 := congrArg Complex.im h0
    simp [ha, hb] at h
  set ρ := ‖z‖
  have hρ : 0 < ρ := norm_pos_iff.2 hz0
  set C := Real.cos z.arg
  set S := Real.sin z.arg
  have hC : a = ρ * C := (Complex.norm_mul_cos_arg z).symm
  have hS : b = ρ * S := (Complex.norm_mul_sin_arg z).symm
  have h1 : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hr : 0 < -S * c + C * d := by
    rw [hC, hS] at h
    exact pos_of_mul_pos_right (by linarith : 0 < ρ * (-S * c + C * d)) hρ.le
  refine ⟨(shear ρ (C * c + S * d) (-S * c + C * d) hρ hr).trans (rotation z.arg), fun x => ?_⟩
  constructor
  · simp [trans, shear, rotation, Real.smoothTransition.one, hC]
    linear_combination c * x 1 * h1
  · simp [trans, shear, rotation, Real.smoothTransition.one, hS]
    linear_combination d * x 1 * h1

end VerticalIsotopy

/-- A smooth map of the plane near the origin with positive Jacobian determinant there is, over a
small disc, what the end of a vertical isotopy does. -/
theorem exists_vertical_isotopy_of_germ {f : ℝ × ℝ → ℝ × ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (h0 : (0 : ℝ × ℝ) ∈ O) (hf : ContDiffOn ℝ ∞ f O)
    (hdet : 0 < (fderiv ℝ f 0 (1, 0)).1 * (fderiv ℝ f 0 (0, 1)).2 -
      (fderiv ℝ f 0 (1, 0)).2 * (fderiv ℝ f 0 (0, 1)).1) :
    ∃ (P : VerticalIsotopy) (r : ℝ), 0 < r ∧ ∀ x : R3, x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 →
      (x 0, x 1) ∈ O ∧ (P.toEquiv 1 x 0, P.toEquiv 1 x 1) = f (x 0, x 1) := by
  set J := fderiv ℝ f 0
  set a := (J (1, 0)).1
  set b := (J (1, 0)).2
  set c := (J (0, 1)).1
  set d := (J (0, 1)).2
  have hJ : ∀ v : ℝ × ℝ, J v = (a * v.1 + c * v.2, b * v.1 + d * v.2) := fun v => by
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp]
    rw [map_add, map_smul, map_smul]
    simp [Prod.ext_iff, a, b, c, d]
    constructor <;> ring
  obtain ⟨L, hL⟩ := VerticalIsotopy.exists_linear hdet
  -- the map in linear coordinates less the identity
  let shd : R3 →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  let back : ℝ × ℝ → R3 := fun u =>
    !₂[(d * u.1 - c * u.2) / (a * d - b * c), (a * u.2 - b * u.1) / (a * d - b * c), 0]
  let flat : R3 → R3 := fun x => !₂[x 0, x 1, 0]
  let R : R3 → R3 := fun x => back (f (shd x) - f 0) - flat x
  let V : Set R3 := shd ⁻¹' O
  have hV : IsOpen V := hO.preimage shd.continuous
  have hback : ContDiff ℝ ∞ back := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [back] <;> fun_prop
  have hflat : ContDiff ℝ ∞ flat := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [flat] <;> fun_prop
  have hR : ContDiffOn ℝ ∞ R V :=
    (hback.comp_contDiffOn ((hf.comp shd.contDiff.contDiffOn fun x hx => hx).sub
      contDiffOn_const)).sub hflat.contDiffOn
  have h0V : (0 : R3) ∈ V := by simpa [V] using h0
  have hR0 : R 0 = 0 := by
    ext i; fin_cases i <;> simp [R, back, flat, shd, Prod.mk_zero_zero]
  have hR1 : fderiv ℝ R 0 = 0 := by
    have hfd : HasFDerivAt (fun x => f (shd x) - f 0) (J.comp shd) 0 := by
      refine HasFDerivAt.sub_const _ (HasFDerivAt.comp _ ?_ shd.hasFDerivAt)
      rw [map_zero]
      exact ((hf.contDiffAt (hO.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    refine HasFDerivAt.fderiv (hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_piLp 2).2 fun i =>
      hasFDerivWithinAt_univ.2 ?_))
    simp only [ContinuousLinearMap.comp_zero]
    have hne : a * d - b * c ≠ 0 := hdet.ne'
    have hu : ∀ k : Fin 2 → ℝ, HasFDerivAt
        (fun x => k 0 * (f (shd x) - f 0).1 + k 1 * (f (shd x) - f 0).2)
        (k 0 • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (J.comp shd)) +
          k 1 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (J.comp shd))) 0 := fun k =>
      (hfd.fst.const_mul (k 0)).add (hfd.snd.const_mul (k 1))
    fin_cases i
    · refine (((hu ![d / (a * d - b * c), -c / (a * d - b * c)]).sub
        ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt)).congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [R, back, flat]; ring)
      refine ContinuousLinearMap.ext fun v => ?_
      simp [hJ, shd]
      linear_combination v 0 * mul_inv_cancel₀ hne
    · refine (((hu ![-b / (a * d - b * c), a / (a * d - b * c)]).sub
        ((EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt)).congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [R, back, flat]; ring)
      refine ContinuousLinearMap.ext fun v => ?_
      simp [hJ, shd]
      linear_combination v 1 * mul_inv_cancel₀ hne
    · exact (hasFDerivAt_const (0 : ℝ) (0 : R3)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [R, back, flat])
  obtain ⟨X, r, hr, hrV, hX, hXs, hXR, -⟩ := exists_small_cutoff hV h0V hR hR0 hR1
  -- the displacement taken in the plane alone
  let π : R3 →L[ℝ] R3 :=
    (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single 0 1) +
      (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 1 1)
  have hπ : ∀ x, π x = !₂[x 0, x 1, 0] := fun x => by
    ext i; fin_cases i <;> simp [π]
  have hπ1 : ∀ x, ‖π x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul, hπ, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    fin_cases i <;> simp [sq_nonneg]
  let X' : R3 → R3 := fun x => π (X (π x))
  have hX' : ContDiff ℝ ∞ X' := π.contDiff.comp (hX.comp π.contDiff)
  have hX's : ∀ x, ‖fderiv ℝ X' x‖₊ ≤ 1 / 2 := fun x => by
    have h : fderiv ℝ X' x = π.comp ((fderiv ℝ X (π x)).comp π) :=
      (π.hasFDerivAt.comp x
        ((hX.differentiable (by simp) _).hasFDerivAt.comp x π.hasFDerivAt)).fderiv
    have hn : ‖π‖₊ ≤ 1 := NNReal.coe_le_coe.1
      (by simpa using π.opNorm_le_bound zero_le_one hπ1)
    rw [h]
    calc ‖π.comp ((fderiv ℝ X (π x)).comp π)‖₊ ≤ ‖π‖₊ * (‖fderiv ℝ X (π x)‖₊ * ‖π‖₊) :=
          (π.opNNNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left ((fderiv ℝ X (π x)).opNNNorm_comp_le π) zero_le)
      _ ≤ 1 * (1 / 2 * 1) := mul_le_mul' hn (mul_le_mul' (hXs _) hn)
      _ = 1 / 2 := by norm_num
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hmul⟩ := exists_displacement_isotopy hX' hX's
  have hflatX : ∀ x, X' x 2 = 0 := fun x => by simp [X', hπ]
  let Q : VerticalIsotopy :=
    { toEquiv := fun s => ⟨T s, U s, hUT s, hTU s⟩
      smooth := hT
      smooth_symm := hU
      apply_zero := hT0
      height := fun s x => by
        obtain ⟨k, hk⟩ := hmul s
        simp [hk, hflatX]
      shadow := fun s x y h₀ h₁ => by
        obtain ⟨k, hk⟩ := hmul s
        have he : X' x = X' y := by simp [X', hπ, h₀, h₁]
        simp [hk, he, h₀, h₁] }
  refine ⟨(Q.trans L).trans (VerticalIsotopy.translation (f 0).1 (f 0).2), r, hr, fun x hx => ?_⟩
  have hball : π x ∈ closedBall (0 : R3) r := by
    rw [mem_closedBall_zero_iff, hπ, EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_left hr.le).2 ?_
    simpa [Fin.sum_univ_three] using hx
  have hπV := hrV hball
  have hpx : shd (π x) = (x 0, x 1) := by simp [shd, hπ]
  refine ⟨by simpa [V, hpx] using hπV, ?_⟩
  have hX1 : X' x = π (R (π x)) := by simp [X', hXR _ hball]
  have he : T 1 x = x + X' x := hT1 x
  have hne : a * d - b * c ≠ 0 := hdet.ne'
  obtain ⟨l₀, l₁⟩ := hL (T 1 x)
  simp only [VerticalIsotopy.trans, VerticalIsotopy.translation, Q, Equiv.trans_apply,
    Equiv.coe_fn_mk, Equiv.coe_addRight, one_smul]
  ext
  · show L.toEquiv 1 (T 1 x) 0 + _ = _
    rw [l₀]
    simp [he, hX1, hπ, R, back, flat, shd]
    linear_combination ((f (x 0, x 1)).1 - (f 0).1) * mul_inv_cancel₀ hne
  · show L.toEquiv 1 (T 1 x) 1 + _ = _
    rw [l₁]
    simp [he, hX1, hπ, R, back, flat, shd]
    linear_combination ((f (x 0, x 1)).2 - (f 0).2) * mul_inv_cancel₀ hne

end Canon
