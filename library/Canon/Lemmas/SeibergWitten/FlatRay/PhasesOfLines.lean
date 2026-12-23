/-
Phases of the solutions on a line near a flat zero of the field.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.FieldPart
import Canon.Lemmas.SeibergWitten.FlatRay.LinesAlongRay
import Canon.Lemmas.SeibergWitten.FlatRay.LongNearStart
import Canon.Lemmas.SeibergWitten.FlatRay.PhasesNearStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxTangent
import Canon.Lemmas.SeibergWitten.VortexPosition.NearPoints
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatCalculus

/-!
# Phases near a flat zero of the field

Two solutions on the product of the line with a three-manifold are close to each other near a flat
zero of the field, up to a gauge transformation, if their zeros come in near the ray that starts at
this point.

## Main results

* `SeibergWitten.MovingField.exists_isPhaseAt_coordinates`: phases in flat coordinates as phases on
  the product.
* `SeibergWitten.MovingField.exists_hasPhaseNear_zero`: phases near a flat zero of the field.
-/

open Complex EmbeddedContact Filter Manifold Metric FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.FlatRay SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open FurtherProofs.InstantonKnot (cylinderFrame)
open scoped ComplexConjugate ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingField

/-- Products of spinors are linear over the complex numbers. -/
private theorem spinorInner_spinorSMul_sub {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (c : ℂ)
    (φ ψ q : ℍ[ℝ]) : spinorInner n (spinorSMul n c φ - ψ) q =
      c * spinorInner n φ q - spinorInner n ψ q := by
  have h1 : spinorSMul n c φ - ψ = c.re • φ + (-c.im) • (φ * imQ n) + (-1 : ℝ) • ψ := by
    rw [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm]
    module
  rw [h1, spinorInner_add_left, spinorInner_add_left, spinorInner_smul_left, spinorInner_smul_left,
    spinorInner_smul_left, (spinorInner_mul_imQ hn φ q).1]
  nth_rw 3 [← re_add_im c]
  push_cast
  ring

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y}

/-- **Phases in flat coordinates** as phases on the product of the line and the three-manifold. -/
theorem exists_isPhaseAt_coordinates {D : Set (ℝ × ℂ)} (hf : IsFlatRegion e v m D f)
    (hi : InjOn f D) (hw : IsFlatFrame v n 1 (imQ m) w) (hn : ∀ q ∈ D, direction he u (f q) = n)
    {κ : ℝ} (hκ : 0 < κ) {z : Fin 2 → ℝ → MonopoleFloer.Field Y} {B : Set (ℂ × ℂ)} (hB : IsOpen B)
    (hBD : ∀ q ∈ B, (q.1.im, q.2) ∈ D) {g : ℂ × ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g B) {ε δ : ℝ}
    (h : ∀ q ∈ B, ‖g q‖ = 1 ∧
      ‖g q * coordinatePart κ n w f (z 0) q - coordinatePart κ n w f (z 1) q‖ ≤ ε ∧
      ‖g q * coordinatePart κ n (-(imQ m * w)) f (z 0) q -
        coordinatePart κ n (-(imQ m * w)) f (z 1) q‖ ≤ ε ∧
      ∀ x, |coordinateForm v m f (z 0) q x - (conj (g q) * fderiv ℝ g q x).im -
        coordinateForm v m f (z 1) q x| ≤ δ * ‖x‖) (hε : 2 * √κ * ε ≤ δ) :
    ∃ G : ℝ × Y → ℂ, ∀ q ∈ B, IsPhaseAt he u (fun t => (z 0 t).2) (fun t => (z 1 t).2) δ 1 (z 0)
      (z 1) G (q.1.re, f (q.1.im, q.2)) := by
  obtain ⟨F, hF, rfl, rfl⟩ := HeegaardPlug.exists_isSmoothChart (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓡 3)
    hf.isOpen hi fun q hq => hf.isLocalDiffeomorphAt (he := he) hq
  let Θ (x : ℝ × Y) : ℂ × ℂ := (x.1 + (F.symm x.2).1 * I, (F.symm x.2).2)
  refine ⟨fun x => g (Θ x), fun q hq => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h q hq
  have hqD := hBD q hq
  have hΘ : Θ (q.1.re, F (q.1.im, q.2)) = q := by
    simp only [Θ, F.left_inv hqD, re_add_im]
  have hG : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun x => g (Θ x))
      (q.1.re, F (q.1.im, q.2)) := by
    have h5 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => ((x.1 + x.2.1 * I, x.2.2) : ℂ × ℂ) :=
      ((ofRealCLM.contDiff.comp contDiff_fst).add ((ofRealCLM.contDiff.comp
        (contDiff_fst.comp contDiff_snd)).mul contDiff_const)).prodMk
          (contDiff_snd.comp contDiff_snd)
    have h6 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℂ) ∞ (fun x : ℝ × Y => F.symm x.2)
        (q.1.re, F (q.1.im, q.2)) :=
      (hF.contMDiffOn_symm.contMDiffAt (F.open_target.mem_nhds (F.map_source hqD))).comp
        (q.1.re, F (q.1.im, q.2)) (f := Prod.snd) contMDiffAt_snd
    have h7 : ContDiffAt ℝ ∞ g (Θ (q.1.re, F (q.1.im, q.2))) :=
      hΘ.symm ▸ hg.contDiffAt (hB.mem_nhds hq)
    exact h7.contMDiffAt.comp _ (h5.contMDiff.contMDiffAt.comp _ (contMDiffAt_fst.prodMk_space h6))
  refine ⟨hG, by rw [hΘ, h1], ?_, fun k => ?_⟩
  · have h5 (x : ℍ[ℝ]) (a : Fin 2 → ℂ)
        (ha : ∀ j, spinorInner n ((z j q.1.re).2 (F (q.1.im, q.2))) x = √(2 * κ) * a j)
        (hε : ‖g q * a 0 - a 1‖ ≤ ε) : ‖spinorInner n (spinorSMul n (g q)
          ((z 0 q.1.re).2 (F (q.1.im, q.2))) - (z 1 q.1.re).2 (F (q.1.im, q.2))) x‖ ^ 2 ≤
            2 * κ * ε ^ 2 := by
      rw [spinorInner_spinorSMul_sub hw.spinorDirection, ha, ha, mul_left_comm, ← mul_sub, norm_mul,
        mul_pow, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
      gcongr
    have h6 : (√(2 * κ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have h7 := h5 w _ (fun j => (mul_div_cancel₀ _ h6).symm) h2
    have h8 := h5 (-(imQ m * w)) _ (fun j => (mul_div_cancel₀ _ h6).symm) h3
    have h9 : 0 ≤ ε := (norm_nonneg _).trans h2
    rw [hn _ hqD, hΘ]
    refine le_trans ?_ hε
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, hw.norm_sq_eq_add,
      mul_pow, mul_pow, Real.sq_sqrt hκ.le]
    linarith
  · let X : Fin 4 → ℂ × ℂ := Fin.cons (1, 0) fun k => (v k * I, ⟨m k, (v ⨯₃ m) k⟩)
    let Λ : ℂ × ℂ →L[ℝ] ℝ × ℂ := (imCLM.comp (.fst ℝ ℂ ℂ)).prod (.snd ℝ ℂ ℂ)
    have h5 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun q : ℂ × ℂ => (q.1.re, F (q.1.im, q.2))) q
        ((reCLM.comp (.fst ℝ ℂ ℂ)).prod
          ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (q.1.im, q.2)).comp Λ)) :=
      (reCLM.comp (.fst ℝ ℂ ℂ)).hasMFDerivAt.prodMk
        (((hf.contMDiffAt hqD).mdifferentiableAt (by simp)).hasMFDerivAt.comp q Λ.hasMFDerivAt)
    have h6 : (fun x => g (Θ x)) ∘ (fun q : ℂ × ℂ => (q.1.re, F (q.1.im, q.2))) =ᶠ[𝓝 q] g := by
      filter_upwards [hB.mem_nhds hq] with p hp
      simp only [Function.comp_apply, Θ, F.left_inv (hBD p hp), re_add_im]
    have h7 := ((hG.mdifferentiableAt (by simp)).hasMFDerivAt.comp q h5).congr_of_eventuallyEq
      h6.symm
    have h8 : frameDeriv (cylinderFrame e) k (fun x => g (Θ x)) (q.1.re, F (q.1.im, q.2)) =
        fderiv ℝ g q (X k) := by
      rw [← mfderiv_eq_fderiv, h7.mfderiv]
      refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun x => g (Θ x))
        (q.1.re, F (q.1.im, q.2))) ?_
      refine Fin.cases ?_ (fun i => ?_) k
      · exact Prod.ext rfl (map_zero (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (q.1.im, q.2))).symm
      · exact Prod.ext (show (0 : ℝ) = ((v i : ℂ) * I).re by simp)
          ((hf.mfderiv_frame hqD i).symm.trans
            (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (q.1.im, q.2))
              (Prod.ext (show v i = ((v i : ℂ) * I).im by simp) rfl)))
    have h9 : ‖X k‖ ≤ 1 ∧ coordinateForm v m F (z 0) q (X k) - coordinateForm v m F (z 1) q (X k) =
        halfDifference (z 0) (z 1) k (q.1.re, F (q.1.im, q.2)) := by
      refine Fin.cases ?_ (fun i => ?_) k
      · simp [X, coordinateForm_apply, halfDifference]
      · have h10 := hf.sum_mul_eq i i
        have h11 : v i • v + m i • m + (v ⨯₃ m) i • (v ⨯₃ m) = Pi.single i 1 := by
          funext l
          simpa [Pi.single_apply] using (hf.sum_mul_eq i l).trans (if_congr eq_comm rfl rfl)
        rw [if_pos rfl] at h10
        refine ⟨?_, ?_⟩
        · change ‖((v i * I, ⟨m i, (v ⨯₃ m) i⟩) : ℂ × ℂ)‖ ≤ 1
          rw [Prod.norm_mk, max_le_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← sq_le_one_iff₀
            (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
          constructor
          · simp
            nlinarith [mul_self_nonneg (m i), mul_self_nonneg ((v ⨯₃ m) i)]
          · nlinarith [mul_self_nonneg (v i)]
        · have h12 : (X i.succ).1.im • v + (X i.succ).2.re • m + (X i.succ).2.im • (v ⨯₃ m) =
              Pi.single i 1 := by simpa [X] using h11
          rw [coordinateForm_apply, coordinateForm_apply, h12, dotProduct_single_one,
            dotProduct_single_one, ← sub_div]
          rfl
    have h10 := re_conj_mul_fderiv_eq_zero hB hg (fun p hp => (h p hp).1) hq (X k)
    have h11 := h4 (X k)
    rw [sub_right_comm, h9.2] at h11
    rw [h8, hΘ, mul_one]
    set D := fderiv ℝ g q (X k)
    set a := halfDifference (z 0) (z 1) k (q.1.re, F (q.1.im, q.2))
    have h12 : conj (g q) * (D - a * I * g q) = ((conj (g q) * D).im - a : ℝ) * I := by
      have h13 : conj (g q) * g q = 1 := by
        rw [mul_comm, mul_conj, normSq_eq_norm_sq, h1, one_pow, ofReal_one]
      have h14 : conj (g q) * D = (conj (g q) * D).im * I := by
        apply Complex.ext
        · simpa using h10
        · simp
      rw [mul_sub, h14]
      push_cast
      simp
      linear_combination -a * I * h13
    have h13 := congrArg norm h12
    rw [norm_mul, RCLike.norm_conj, h1, one_mul, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_sub_comm] at h13
    rw [h13]
    exact h11.trans (mul_le_of_le_one_right (hε.trans' (by
      have := (norm_nonneg _).trans h2
      positivity)) h9.1)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The length of a vector in terms of its components. -/
private theorem dotProduct_self_eq {D : Set (ℝ × ℂ)} (hf : IsFlatRegion e v m D f) (a b c : ℝ) :
    (a • v + b • m + c • (v ⨯₃ m)) ⬝ᵥ (a • v + b • m + c • (v ⨯₃ m)) = a ^ 2 + b ^ 2 + c ^ 2 := by
  have h1 := hf.dotProduct_line
  have h2 := hf.dotProduct_plane
  have h3 := hf.dotProduct_eq_zero
  have h4 : m ⬝ᵥ v = 0 := by rw [dotProduct_comm, h3]
  have h5 : (v ⨯₃ m) ⬝ᵥ (v ⨯₃ m) = 1 := by
    rw [cross_dot_cross, h1, h2, h3, h4]
    norm_num
  have h6 : v ⬝ᵥ (v ⨯₃ m) = 0 := dot_self_cross v m
  have h7 : m ⬝ᵥ (v ⨯₃ m) = 0 := dot_cross_self v m
  have h6' : (v ⨯₃ m) ⬝ᵥ v = 0 := by rw [dotProduct_comm, h6]
  have h7' : (v ⨯₃ m) ⬝ᵥ m = 0 := by rw [dotProduct_comm, h7]
  simp only [smul_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_add, h1, h2, h3, h4, h5,
    h6, h7, h6', h7', smul_eq_mul]
  ring

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The length of the field in flat coordinates. -/
private theorem dotProduct_self_field {D : Set (ℝ × ℂ)} (hf : IsFlatRegion e v m D f) {b c : ℝ}
    {X : Fin 3 → ℝ} {p : ℝ × ℂ} (hX : X = b • ((c * p.1 ^ 3) • v +
      ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m))) (t : ℝ) :
    X ⬝ᵥ X = (b * rayLength (fun t => c * t ^ 3) (t + p.1 * I, p.2)) ^ 2 := by
  have h1 : deriv (fun t : ℝ => c * t ^ 3) p.1 = 3 * c * p.1 ^ 2 := by
    simp only [deriv_const_mul_field, deriv_pow_field]
    push_cast
    ring
  have h2 : 4 * ‖raySnd (fun t => c * t ^ 3) (t + p.1 * I, p.2)‖ ^ 2 =
      ((1 - 3 * c * p.1 ^ 2) * p.2.re) ^ 2 + p.2.im ^ 2 := by
    have h3 : ((t + p.1 * I : ℂ)).im = p.1 := by simp
    rw [raySnd, norm_mul, mul_pow, norm_neg, norm_div, norm_I, h3, h1, Complex.sq_norm (_ - _),
      normSq_apply, Complex.norm_two]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  rw [mul_pow, rayLength, h2, Real.sq_sqrt (by positivity), hX, sub_eq_add_neg, ← neg_smul,
    smul_dotProduct, dotProduct_smul, dotProduct_self_eq hf, rayFst]
  simp
  ring

/-- The product of the line with flat coordinates is an isometry. -/
private theorem norm_sq_boxQuaternion {D : Set (ℝ × ℂ)} (hf : IsFlatRegion e v m D f) {y : ℂ × ℂ}
    (hy : (y.1.im, y.2) ∈ D) (x : ℂ × ℂ) :
    ‖LargeField.boxQuaternion he (fun q => (q.1.re, f (q.1.im, q.2))) y x‖ ^ 2 =
      ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  let a := x.1.im • v + x.2.re • m + x.2.im • (v ⨯₃ m)
  let h : ℍ[ℝ] := ⟨x.1.re, a 0, a 1, a 2⟩
  have h1 : LargeField.boxQuaternion he (fun q => (q.1.re, f (q.1.im, q.2))) y x = h := by
    refine injective_tangentVector he (p := (y.1.re, f (y.1.im, y.2)))
      ((tangentVector_boxQuaternion _ _ _).trans ?_)
    let Λ : ℂ × ℂ →L[ℝ] ℝ × ℂ := (imCLM.comp (.fst ℝ ℂ ℂ)).prod (.snd ℝ ℂ ℂ)
    refine Prod.ext (congrArg (· x) (reCLM.comp (.fst ℝ ℂ ℂ)).fderiv) ?_
    refine (congrArg (· x) (((hf.contMDiffAt hy).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      Λ.hasMFDerivAt).mfderiv).trans ((hf.mfderiv_apply _ hy (Λ x)).trans (Fin.sum_univ_three _))
  have h2 : a ⬝ᵥ a = _ := dotProduct_self_eq hf x.1.im x.2.re x.2.im
  rw [dotProduct, Fin.sum_univ_three] at h2
  rw [h1, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
    Complex.sq_norm, normSq_apply, normSq_apply]
  change x.1.re ^ 2 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = _
  linarith

/-- The unit of length near a zero of the field, in terms of the coordinates. -/
private theorem exists_localScale_bounds {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {κ ρ r s : ℝ}, 0 < κ → 0 ≤ ρ → r * a = 2 * κ → 0 ≤ s →
      s ^ 4 = (2 * κ * ρ) ^ 2 + r ^ (4 / 3 : ℝ) → s ≤ C * √(κ * ρ + κ ^ (2 / 3 : ℝ)) ∧
        √(κ * ρ + κ ^ (2 / 3 : ℝ)) ≤ C * s := by
  set b := (2 / a) ^ (4 / 3 : ℝ)
  have hb : 0 < b := by positivity
  refine ⟨4 + b + 2 / b, by linarith [show 0 < 2 / b by positivity], ?_⟩
  intro κ ρ r s hκ hρ hr hs h
  set C := 4 + b + 2 / b with hC
  have hC1 : 1 ≤ C := by linarith [show 0 < 2 / b by positivity]
  have hC4 : C ≤ C ^ 4 := le_self_pow₀ hC1 four_ne_zero
  set x := κ * ρ
  set y := κ ^ (2 / 3 : ℝ)
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  have h1 : r ^ (4 / 3 : ℝ) = b * y ^ 2 := by
    rw [show r = 2 / a * κ by field_simp; linarith, Real.mul_rpow (by positivity) hκ.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hκ.le]
    norm_num
    exact .inl rfl
  have h2 : √(x + y) ^ 4 = (x + y) ^ 2 := by
    rw [show √(x + y) ^ 4 = (√(x + y) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
  rw [h1, show 2 * κ * ρ = 2 * x by ring] at h
  refine ⟨?_, ?_⟩
  · rw [← pow_le_pow_iff_left₀ hs (by positivity) four_ne_zero, mul_pow, h2, h]
    have h3 : 4 + b ≤ C ^ 4 := hC4.trans' (by linarith [show 0 < 2 / b by positivity])
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (x + y))
    nlinarith [mul_nonneg hx hy, mul_nonneg hb.le (sq_nonneg x),
      mul_nonneg hb.le (mul_nonneg hx hy)]
  · rw [← pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) four_ne_zero, mul_pow, h2, h]
    have h3 : 2 ≤ C ^ 4 * b := by
      have h4 : 2 / b ≤ C ^ 4 := hC4.trans' (by linarith)
      rwa [div_le_iff₀ hb] at h4
    have h4 : 1 ≤ C ^ 4 := one_le_pow₀ hC1
    nlinarith [sq_nonneg (x - y), mul_le_mul_of_nonneg_right h3 (sq_nonneg y),
      mul_le_mul_of_nonneg_right h4 (sq_nonneg x)]

section Near

variable {R : ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The product of the line with flat coordinates is smooth. -/
private theorem contMDiffOn_box {D : Set (ℝ × ℂ)} (hf : IsFlatRegion e v m D f) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℂ × ℂ => (q.1.re, f (q.1.im, q.2))) {q | (q.1.im, q.2) ∈ D} := fun q hq =>
  ((reCLM.contDiff.comp contDiff_fst).contDiffAt.contMDiffAt.prodMk ((hf.contMDiffAt hq).comp q
    ((imCLM.contDiff.comp contDiff_fst).prodMk
      contDiff_snd).contDiffAt.contMDiffAt)).contMDiffWithinAt

/-- Near points are near in flat coordinates. -/
private theorem exists_mem_of_isWithin [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : IsFlatRegion e v m (ball 0 R) f) (hR : 0 < R) (hi : InjOn f (ball 0 R)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ x : ℂ × ℂ, |x.1.im| ≤ R / 4 → ‖x.2‖ ≤ R / 4 → ∀ ρ ≤ δ, ∀ q,
      IsWithin e ρ (x.1.re, f (x.1.im, x.2)) q → ∃ y : ℂ × ℂ, (y.1.im, y.2) ∈ ball (0 : ℝ × ℂ) R ∧
        ‖y - x‖ ≤ C * ρ ∧ (y.1.re, f (y.1.im, y.2)) = q := by
  let Φ (q : ℂ × ℂ) : ℝ × Y := (q.1.re, f (q.1.im, q.2))
  let V : Set (ℂ × ℂ) := {q | (q.1.im, q.2) ∈ ball 0 R}
  have hV : IsOpen V := isOpen_ball.preimage (by fun_prop)
  have hinj : InjOn Φ V := fun p hp q hq h => by
    have h1 := Prod.mk.inj (hi hp hq (congrArg Prod.snd h))
    exact Prod.ext (Complex.ext (congrArg Prod.fst h) h1.1) h1.2
  have hd (p) (hp : p ∈ V) : Function.Injective (boxDeriv Φ p) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h0 : tangentVector e (Φ p) 0 = (0 : ℝ × Space) := by
      simp [tangentVector]
      rfl
    have h1 : LargeField.boxQuaternion he Φ p x = 0 := injective_tangentVector he
      ((tangentVector_boxQuaternion _ _ _).trans (hx.trans h0.symm))
    have h2 := norm_sq_boxQuaternion (he := he) hf hp x
    rw [h1, norm_zero, zero_pow two_ne_zero, eq_comm, add_eq_zero_iff_of_nonneg (by positivity)
      (by positivity), sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero] at h2
    exact Prod.ext h2.1 h2.2
  obtain ⟨C, δ, hC, hδ, h⟩ := exists_norm_sub_le_of_isWithin he hV (contMDiffOn_box hf) hinj hd
    (K := ({0} ×ℂ Icc (-(R / 4)) (R / 4)) ×ˢ closedBall 0 (R / 4))
    ((isCompact_singleton.reProdIm isCompact_Icc).prod (isCompact_closedBall _ _)) fun x hx => by
      have h1 : |x.1.im| ≤ R / 4 := abs_le.2 hx.1.2
      have h2 := mem_closedBall_zero_iff.1 hx.2
      refine mem_ball_zero_iff.2 (max_lt ?_ ?_)
      · exact h1.trans_lt (by linarith)
      · exact h2.trans_lt (by linarith)
  refine ⟨C, δ, hC, hδ, fun x hx hx' ρ hρ q hq => ?_⟩
  obtain ⟨y, hy, hyx, rfl⟩ := h x.1.re (x.1.im * I, x.2)
    ⟨⟨by simp, by simpa using abs_le.1 hx⟩, mem_closedBall_zero_iff.2 hx'⟩ ρ hρ q
      (by simpa [raise, Φ] using hq)
  refine ⟨(y.1 + x.1.re, y.2), by simpa [V] using hy, ?_, by simp [raise]⟩
  convert hyx using 2
  refine Prod.ext ?_ rfl
  simp only [Prod.fst_sub]
  nth_rw 2 [← re_add_im x.1]
  ring

/-- Points that are near in flat coordinates are near. -/
private theorem isWithin_of_norm_sub_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : IsFlatRegion e v m (ball 0 R) f) {P Q : ℂ × ℂ} {ρ : ℝ} (hP : |P.1.im| ≤ R / 4)
    (hP' : ‖P.2‖ ≤ R / 4) (hR : 0 < R) (hρ : ρ ≤ R / 4) (hQ : ‖Q - P‖ ≤ ρ) :
    IsWithin e (2 * ρ) (P.1.re, f (P.1.im, P.2)) (Q.1.re, f (Q.1.im, Q.2)) := by
  have h1 : (P.1.im, P.2) ∈ ball (0 : ℝ × ℂ) R :=
    mem_ball_zero_iff.2 (max_lt (hP.trans_lt (by linarith)) (hP'.trans_lt (by linarith)))
  have h2 : (Q.1.im, Q.2) ∈ ball (0 : ℝ × ℂ) R := by
    have h3 : |Q.1.im - P.1.im| ≤ ‖Q - P‖ :=
      (abs_im_le_norm (Q.1 - P.1)).trans (norm_fst_le (Q - P))
    have h4 : ‖Q.2 - P.2‖ ≤ ‖Q - P‖ := norm_snd_le (Q - P)
    have h5 := abs_add_le (Q.1.im - P.1.im) P.1.im
    have h6 := norm_add_le (Q.2 - P.2) P.2
    rw [sub_add_cancel] at h5 h6
    exact mem_ball_zero_iff.2 (max_lt (h5.trans_lt (by linarith)) (h6.trans_lt (by linarith)))
  refine fun g hg h => (isWithin_of_chart (he := he) (isOpen_ball.preimage (by fun_prop))
    (contMDiffOn_box hf) ((convex_ball (0 : ℝ × ℂ) R).linear_preimage
      ((imCLM.comp (.fst ℝ ℂ ℂ)).prod (.snd ℝ ℂ ℂ)).toLinearMap) subset_rfl (C := 2)
    (fun x hx w => ?_) h1 h2 g hg h).trans (by linarith)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_sq_boxQuaternion hf hx]
  have h7 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le w) 2
  have h8 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le w) 2
  nlinarith [sq_nonneg ‖w‖]

/-- **Phases in flat coordinates** as phases near a point of the product of the line with the
three-manifold. -/
private theorem exists_hasPhaseNear_of_hasPhase [T2Space Y]
    (hf : IsFlatRegion e v m (ball 0 R) f) (hR : 0 < R) (hi : InjOn f (ball 0 R))
    (hw : IsFlatFrame v n 1 (imQ m) w) (hn : ∀ q ∈ ball 0 R, direction he u (f q) = n) {C : ℝ}
    (hC : 0 < C) : ∃ C₁ δ : ℝ, 0 < C₁ ∧ 0 < δ ∧ ∀ {κ l s ε X K : ℝ}
      {z : Fin 2 → ℝ → MonopoleFloer.Field Y} {P : ℂ × ℂ}, 0 < κ → 0 < l → 0 < s → 0 < ε → 0 < X →
      0 ≤ K → |P.1.im| ≤ R / 4 → ‖P.2‖ ≤ R / 4 → s ≤ C * √(κ * l) → √(κ * l) ≤ C * s →
      X / δ ≤ s → C * K / (R / 4) ≤ s →
      HasPhase (ε / (2 * C)) (C₁ * X) κ l (fun j => coordinateForm v m f (z j))
        (fun j => coordinatePart κ n w f (z j))
        (fun j => coordinatePart κ n (-(imQ m * w)) f (z j)) P →
      (∃ Q ∈ ball P (K / √(κ * l)), l ≤ K * (‖coordinatePart κ n w f (z 0) Q‖ ^ 2 +
        ‖coordinatePart κ n (-(imQ m * w)) f (z 0) Q‖ ^ 2)) →
      ‖coordinatePart κ n w f (z 0) P‖ ^ 2 +
        ‖coordinatePart κ n (-(imQ m * w)) f (z 0) P‖ ^ 2 ≤ K * l →
      HasPhaseNear he u (2 * C * (1 + K)) X ε s (z 0) (z 1) (P.1.re, f (P.1.im, P.2)) := by
  obtain ⟨C₁, δ, hC₁, hδ, hN⟩ := exists_mem_of_isWithin he hf hR hi
  refine ⟨2 * C * C₁, δ, by positivity, hδ, ?_⟩
  intro κ l s ε X K z P hκ hl hs hε hX hK hP hP' hsT hTs hXs hKs h1 h2 h3
  set T := √(κ * l) with hT
  have hT0 : 0 < T := Real.sqrt_pos.2 (by positivity)
  have hTκ : T ^ 2 = κ * l := Real.sq_sqrt (by positivity)
  have hεT : ε / (2 * C) * T ≤ ε * s / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_le_mul_of_nonneg_left hTs hε.le]
  have hεT' : 2 * √κ * (ε / (2 * C) * √l) ≤ ε * s := by
    have h4 : √κ * √l = T := (Real.sqrt_mul hκ.le _).symm
    calc 2 * √κ * (ε / (2 * C) * √l) = 2 * (ε / (2 * C) * (√κ * √l)) := by ring
      _ ≤ ε * s := by
        rw [h4]
        linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g, hg, hgq⟩ := h1
    obtain ⟨G, hG⟩ := exists_isPhaseAt_coordinates (he := he) (u := u) hf hi hw hn hκ (z := z)
      (B := ball P (2 * C * C₁ * X / T) ∩ {q | (q.1.im, q.2) ∈ ball (0 : ℝ × ℂ) R})
      (isOpen_ball.inter (isOpen_ball.preimage (by fun_prop))) (fun q hq => hq.2)
      (hg.mono inter_subset_left) (ε := ε / (2 * C) * √l) (δ := ε * s)
      (fun q hq => ⟨(hgq q hq.1).1, (hgq q hq.1).2.1, (hgq q hq.1).2.2.1, fun x =>
        ((hgq q hq.1).2.2.2 x).trans (mul_le_mul_of_nonneg_right (hεT.trans
          (by linarith [mul_pos hε hs])) (norm_nonneg x))⟩) hεT'
    refine ⟨G, fun q hq => ?_⟩
    obtain ⟨y, hyR, hy, rfl⟩ := hN P hP hP' (X / s)
      (by rwa [div_le_iff₀ hs, ← div_le_iff₀' hδ]) q hq
    refine hG y ⟨mem_ball_iff_norm.2 (hy.trans_lt ?_), hyR⟩
    rw [← mul_div_assoc, div_lt_div_iff₀ hs hT0]
    have h4 : 0 < C₁ * X := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hTs h4.le, mul_pos h4 (mul_pos hC hs)]
  · obtain ⟨Q, hQ, hQ'⟩ := h2
    rw [norm_sq_coordinatePart_add hw hκ] at hQ'
    set φ := ‖(z 0 Q.1.re).2 (f (Q.1.im, Q.2))‖
    have h3 : ‖Q - P‖ ≤ C * K / s := by
      refine (mem_ball_iff_norm.1 hQ).le.trans ?_
      rw [div_le_div_iff₀ hT0 hs]
      nlinarith
    refine ⟨(Q.1.re, f (Q.1.im, Q.2)), fun g hg h => (isWithin_of_norm_sub_le he hf hP hP' hR ?_ h3
      g hg h).trans ?_, ?_⟩
    · rwa [div_le_iff₀ hs, ← div_le_iff₀' (by positivity)]
    · calc 2 * (C * K / s) = 2 * C * K / s := by ring
        _ ≤ 2 * C * (1 + K) / s := by gcongr; linarith
    · have h4 : 2 * T ^ 2 ≤ K * φ ^ 2 := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hQ'
        rw [hTκ]
        linarith
      refine (pow_le_pow_iff_left₀ hs.le (by positivity) two_ne_zero).1 ?_
      calc s ^ 2 ≤ (C * T) ^ 2 := by gcongr
        _ = C ^ 2 * T ^ 2 := by ring
        _ ≤ C ^ 2 * (4 * (1 + K) ^ 2 * φ ^ 2) := by
          gcongr
          nlinarith [mul_nonneg hK (sq_nonneg φ), mul_nonneg (sq_nonneg K) (sq_nonneg φ),
            sq_nonneg φ]
        _ = (2 * C * (1 + K) * φ) ^ 2 := by ring
  · rw [norm_sq_coordinatePart_add hw hκ, div_le_iff₀ (by positivity)] at h3
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h3.trans ?_)
    calc K * l * (2 * κ) = 2 * K * T ^ 2 := by
          rw [hTκ]
          ring
      _ ≤ 2 * K * (C * s) ^ 2 := by gcongr
      _ = C ^ 2 * (2 * K * s ^ 2) := by ring
      _ ≤ C ^ 2 * (4 * (1 + K) ^ 2 * s ^ 2) := by
        gcongr ?_ * (?_ * _)
        nlinarith [sq_nonneg K]
      _ = (2 * C * (1 + K) * s) ^ 2 := by ring

end Near

section Zero

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {R a c : ℝ}
  (hf : IsFlatRegion e v m (ball 0 R) f) (hR : 0 < R) (hi : InjOn f (ball 0 R))
  (hw : IsFlatFrame v n 1 (imQ m) w) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ q ∈ ball 0 R, direction he u (f q) = n) (ha : 0 < a) (hc : 0 < c)
  {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ i t, ∀ p ∈ ball 0 R, W i t (f p) = (r i * a) •
    ((c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m)))
  {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R,
    η ≤ ‖p.2‖ ∨ p.1 ≤ -η → δ ≤ ‖σ t (f p)‖)
  {d : ℝ → Y → Fin 3 → ℝ} (hd : ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R, 0 < p.1 →
    d t (f p) ⬝ᵥ d t (f p) = 1 ∧ ∃ ρ : ℝ, 0 < ρ ∧
      (c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m) = ρ • d t (f p))

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hf ha hc in
/-- The unit of length near a zero of the field, in terms of the coordinates of a scale. -/
private theorem exists_localScale_zoom : ∃ C : ℝ, 1 ≤ C ∧ ∀ {b l t : ℝ} {V : ℝ → Y → Fin 3 → ℝ}
    {p : ℝ × ℂ}, 0 < b → 0 < l → V t (f p) = (b * a) • ((c * p.1 ^ 3) • v +
      ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m)) → ∀ q : ℂ × ℂ,
    l • q = (t + p.1 * I, p.2) → ∀ T, T = √(b * a / 2 * (l * (rayLength (fun t => c * l ^ 2 * t ^ 3)
      q + (l ^ 3 * (b * a / 2)) ^ (-(1 / 3) : ℝ)))) →
    localScale V b t (f p) ≤ C * T ∧ T ≤ C * localScale V b t (f p) := by
  obtain ⟨C, hC, hs⟩ := exists_localScale_bounds ha
  refine ⟨C, hC, fun {b l t V p} hb hl hV q hq T hT => ?_⟩
  have hκ0 : 0 < b * a / 2 := by positivity
  have h3 : b * a / 2 * (l * (rayLength (fun t => c * l ^ 2 * t ^ 3) q +
      (l ^ 3 * (b * a / 2)) ^ (-(1 / 3) : ℝ))) =
        b * a / 2 * rayLength (fun t => c * t ^ 3) (t + p.1 * I, p.2) +
          (b * a / 2) ^ (2 / 3 : ℝ) := by
    have h4 := rayLength_zoomProfile (k := fun t => c * t ^ 3) 0 q hl
    have h4' : zoomProfile (0 : ℂ).im l (fun t => c * t ^ 3) = fun t => c * l ^ 2 * t ^ 3 := by
      funext t
      rw [zoomProfile, zero_im, zero_add]
      field_simp
    have h5 : (l ^ 3 * (b * a / 2)) ^ (-(1 / 3) : ℝ) = l⁻¹ * (b * a / 2) ^ (-(1 / 3) : ℝ) := by
      rw [Real.mul_rpow (by positivity) hκ0.le, ← Real.rpow_natCast, ← Real.rpow_mul hl.le]
      norm_num [Real.rpow_neg_one]
    have h6 : (b * a / 2) ^ (2 / 3 : ℝ) = b * a / 2 * (b * a / 2) ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_one_add' hκ0.le (by norm_num)]
      norm_num
    rw [h4', Prod.mk_zero_zero, zero_add, hq] at h4
    rw [h4, h5, h6]
    field_simp
  rw [hT, h3]
  refine hs (r := b) hκ0 (Real.sqrt_nonneg _) (by ring) (localScale_pos hb).le ?_
  rw [localScale_pow_four hb.le, dotProduct_self_field hf hV t]
  ring

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hf hw hn ha hc hd in
/-- The zeros near the ray, in the coordinates of a scale. -/
private theorem norm_snd_le_of_zoom {l b η : ℝ} {z : ℝ → MonopoleFloer.Field Y} (hl : 0 < l)
    (hlR : l ≤ R / 8) (hb : 0 < b) (h : ∀ t, ∀ p : ℝ × ℂ, l / 2 ≤ p.1 → p.1 ≤ l → ‖p.2‖ < 2 * l →
      MovingPath.alphaField he u d z t (f p) = 0 → ‖p.2‖ ≤ η / (√l * √(a / 2)) / √b) {q : ℂ × ℂ}
    (hq₁ : 1 / 2 ≤ q.1.im) (hq₂ : q.1.im ≤ 1) (hq₃ : ‖q.2‖ < 2)
    (hq₄ : rayPart (fun t => c * l ^ 2 * t ^ 3)
      (zoomSection 0 l (coordinatePart (b * a / 2) n w f z))
      (zoomSection 0 l (coordinatePart (b * a / 2) n (-(imQ m * w)) f z)) q = 0) :
    ‖q.2‖ ≤ η / √(l ^ 3 * (b * a / 2)) := by
  have h4 : (l • q).1.im = l * q.1.im := by simp
  have h5 : ‖(l • q).2‖ = l * ‖q.2‖ := by
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hl.le]
  have h6 : l / 2 ≤ (l • q).1.im ∧ (l • q).1.im ≤ l ∧ ‖(l • q).2‖ < 2 * l := by
    rw [h4, h5]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have h7 : ((l • q).1.im, (l • q).2) ∈ ball (0 : ℝ × ℂ) R := by
    refine mem_ball_zero_iff.2 (max_lt ?_ ?_)
    · rw [Real.norm_of_nonneg (by linarith [h6.1])]
      linarith [h6.2.1]
    · linarith [h6.2.2]
  have h8 := h (l • q).1.re ((l • q).1.im, (l • q).2) h6.1 h6.2.1 h6.2.2
    ((alphaField_eq_zero_iff hf hw hn hc hd (κ := b * a / 2) (by positivity) hl h7
      (by linarith [h6.1]) z).2 (by rwa [re_add_im, Prod.mk.eta, inv_smul_smul₀ hl.ne']))
  have h9 : √(l ^ 3 * (b * a / 2)) = l * (√l * √(a / 2) * √b) := by
    rw [show l ^ 3 * (b * a / 2) = l ^ 2 * (l * (a / 2) * b) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le, Real.sqrt_mul (by positivity),
      Real.sqrt_mul hl.le]
  rw [h9, le_div_iff₀ (by positivity)]
  simp only at h8
  rw [h5, div_div, le_div_iff₀ (by positivity)] at h8
  linarith

include hf hR hi hw hu hn ha hc hr hW hσ hd

/-- **Phases near a flat zero of the field**, for two lines whose zeros come in near the ray. -/
theorem exists_hasPhaseNear_zero {E : ℝ} {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ j, HasZeroLimitOver he u (f '' ball 0 R) E r W σ (z j)) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ K, ∀ ε X : ℝ, 0 < ε → 0 < X → ∃ η > 0,
      ∀ᶠ i in atTop, (∀ j t, ∀ p : ℝ × ℂ, l / 2 ≤ p.1 → p.1 ≤ l → ‖p.2‖ < 2 * l →
        MovingPath.alphaField he u d (z j i) t (f p) = 0 → ‖p.2‖ ≤ η / √(r i)) →
      ∀ t, ∀ p : ℝ × ℂ, |p.1| ≤ l / 2 → ‖p.2‖ ≤ l →
        HasPhaseNear he u K X ε (localScale (W i) (r i) t (f p)) (z 0 i) (z 1 i) (t, f p) := by
  choose D₁ H₁ using fun j => exists_forall_isAlongRay hf hR hi hw hu hn ha hc hr hW hσ (hz j)
  obtain ⟨D₂, H₂⟩ := exists_hasPhase_near_start
  obtain ⟨D₃, H₃⟩ := exists_le_norm_sq_near_start
  set D := max (max (D₁ 0) (D₁ 1)) (max D₂ D₃)
  have hD (j) : D₁ j ≤ D := by
    fin_cases j <;> simp [D]
  obtain ⟨L₂, H₂⟩ := H₂ D (by simp [D])
  obtain ⟨L₃, H₃⟩ := H₃ D (by simp [D])
  obtain ⟨c₂, hc₂, H₂⟩ := H₂ (max L₂ L₃) (le_max_left _ _)
  obtain ⟨c₃, hc₃, H₃⟩ := H₃ (max L₂ L₃) (le_max_right _ _)
  choose l₁ hl₁ H₁ using fun j => H₁ j D (hD j) (max L₂ L₃)
  obtain ⟨C, hC, hs⟩ := exists_localScale_zoom hf ha hc
  have hC0 : 0 < C := by linarith
  obtain ⟨C₁, δ, hC₁, hδ, hN⟩ := exists_hasPhaseNear_of_hasPhase (he := he) (u := u) hf hR hi hw
    hn hC0
  refine ⟨min (min (l₁ 0) (l₁ 1)) (min (R / 8) √(min c₂ c₃ / c)), ?_, fun l hl hl' => ?_⟩
  · have := hl₁ 0
    have := hl₁ 1
    positivity
  have hlj (j) : l ≤ l₁ j := by
    have h := hl'.trans (min_le_left _ _)
    fin_cases j
    exacts [h.trans (min_le_left _ _), h.trans (min_le_right _ _)]
  have hlR : l ≤ R / 8 := (hl'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hlc : c * l ^ 2 ≤ min c₂ c₃ := by
    have h := pow_le_pow_left₀ hl.le ((hl'.trans (min_le_right _ _)).trans (min_le_right _ _)) 2
    rwa [Real.sq_sqrt (by positivity), le_div_iff₀ hc, mul_comm] at h
  obtain ⟨K₃, hK₃, H₃⟩ := H₃ (c * l ^ 2) (by positivity) (hlc.trans (min_le_right _ _))
  refine ⟨2 * C * (1 + K₃), fun ε X hε hX => ?_⟩
  obtain ⟨η, K₂, hη, H₂⟩ := H₂ (c * l ^ 2) (by positivity) (hlc.trans (min_le_left _ _))
    (ε / (2 * C)) (C₁ * X) (by positivity) (by positivity)
  refine ⟨η / (√l * √(a / 2)), by positivity, ?_⟩
  have h1 : Tendsto (fun i => l ^ 3 * (r i * a / 2)) atTop atTop :=
    ((hr.atTop_mul_const ha).atTop_div_const two_pos).const_mul_atTop (by positivity)
  have h2 : Tendsto (fun i => r i ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hr
  filter_upwards [H₁ 0 l hl (hlj 0), H₁ 1 l hl (hlj 1), hr.eventually_gt_atTop 0,
    h1.eventually_ge_atTop K₂, h1.eventually_ge_atTop K₃, h2.eventually_ge_atTop (X / δ),
    h2.eventually_ge_atTop (C * K₃ / (R / 4))] with i hA₀ hA₁ hri hK₂i hK₃i hXδ hKR hzero t p hp hp'
  have hκ0 : 0 < r i * a / 2 := by positivity
  have hsr : r i ^ (1 / 3 : ℝ) ≤ localScale (W i) (r i) t (f p) := rpow_le_localScale hri.le
  obtain ⟨q, hq⟩ : ∃ q : ℂ × ℂ, l • q = (t + p.1 * I, p.2) := ⟨_, smul_inv_smul₀ hl.ne' _⟩
  have hq₁ : |q.1.im| ≤ 1 / 2 := by
    have h : l * q.1.im = p.1 := by simpa using congrArg (fun x : ℂ × ℂ => x.1.im) hq
    rw [← h, abs_mul, abs_of_pos hl] at hp
    nlinarith
  have hq₂ : ‖q.2‖ ≤ 1 := by
    have h : l • q.2 = p.2 := congrArg Prod.snd hq
    rw [← h, norm_smul, Real.norm_of_nonneg hl.le] at hp'
    nlinarith
  set lam := rayLength (fun t => c * l ^ 2 * t ^ 3) q + (l ^ 3 * (r i * a / 2)) ^ (-(1 / 3) : ℝ)
    with hlam
  have hlam0 : 0 < lam :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨hsT, hTs⟩ := hs hri hl (hW i t p (mem_ball_zero_iff.2 (max_lt (hp.trans_lt (by linarith))
    (hp'.trans_lt (by linarith))))) q hq _ rfl
  have hT0 : 0 < √(r i * a / 2 * (l * lam)) := Real.sqrt_pos.2 (by positivity)
  have hA (j) : IsAlongRay D (max L₂ L₃) (l ^ 3 * (r i * a / 2)) {b | |b.im| ≤ 1}
      (fun t => c * l ^ 2 * t ^ 3) (zoomForm 0 l (coordinateForm v m f (z j i)))
      (zoomSection 0 l (coordinatePart (r i * a / 2) n w f (z j i)))
      (zoomSection 0 l (coordinatePart (r i * a / 2) n (-(imQ m * w)) f (z j i))) := by
    fin_cases j
    exacts [hA₀, hA₁]
  have hL (q : ℂ × ℂ) (α : ℂ × ℂ → ℂ) : ‖zoomSection 0 l α q‖ ^ 2 = l⁻¹ * ‖α (l • q)‖ ^ 2 := by
    rw [norm_zoomSection_sq _ _ hl, Prod.mk_zero_zero, zero_add]
  obtain ⟨⟨q', hq', hK⟩, hK'⟩ := H₃ hK₃i hA₀ q hq₁ hq₂
  have h3 := hasPhase_of_zoom hl (H₂ hK₂i hA (fun j _ => norm_snd_le_of_zoom hf hw hn ha hc hd hl
    hlR hri (hzero j)) q hq₁ hq₂)
  rw [Prod.mk_zero_zero, zero_add, hq] at h3
  have h4 := hN (z := fun j => z j i) (P := (t + p.1 * I, p.2)) hκ0 (mul_pos hl hlam0)
    (localScale_pos hri) hε hX hK₃.le (by simpa using hp.trans (by linarith))
    (hp'.trans (by linarith)) hsT hTs (hXδ.trans hsr) (hKR.trans hsr) h3 ⟨l • q', ?_, ?_⟩ ?_
  · simpa using h4
  · have h5 : √(l ^ 3 * (r i * a / 2) * lam) = l * √(r i * a / 2 * (l * lam)) := by
      rw [show l ^ 3 * (r i * a / 2) * lam = l ^ 2 * (r i * a / 2 * (l * lam)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le]
    rw [mem_ball_iff_norm, h5, lt_div_iff₀ (by positivity)] at hq'
    rw [mem_ball_iff_norm, lt_div_iff₀ hT0, ← hq, ← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]
    linarith
  · rw [hL, hL, ← mul_add, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀' hl] at hK
    exact hK
  · rw [hL, hL, ← mul_add, ← div_eq_inv_mul, div_le_iff₀' hl, mul_left_comm, hq] at hK'
    exact hK'

end Zero

end SeibergWitten.MovingField
