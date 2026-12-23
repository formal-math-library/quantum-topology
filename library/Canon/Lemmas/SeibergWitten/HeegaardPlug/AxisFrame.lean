/-
Complex frames of the planes across the axis of a field on three-space.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisChart

/-!
# Frames along an axis

A field on three-space runs along an axis. The planes across the axis have complex frames in which
the derivative of the flow is determined by two real functions.

## Main results

* `SeibergWitten.HeegaardPlug.exists_complexFrame`: the frames.
* `SeibergWitten.HeegaardPlug.ExactField.crossMul_crossMul`: the planes are complex lines.
* `SeibergWitten.HeegaardPlug.ExactField.fderiv_crossArea`: the area is invariant under the flow.
-/

open Complex Filter Manifold Set SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A function which is constant on an interval can be continued by the constant. -/
theorem exists_extension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ}
    (hab : a < b) {f : ℝ → V} (hf : ContDiffOn ℝ ∞ f (Ioi a)) {c : V}
    (hc : ∀ t ∈ Ioo a b, f t = c) :
    ∃ g : ℝ → V, ContDiff ℝ ∞ g ∧ (∀ t > a, g t = f t) ∧ ∀ t < b, g t = c := by
  classical
  let g (t : ℝ) : V := if t ≤ a then c else f t
  have h1 (t : ℝ) (ht : a < t) : g t = f t := if_neg ht.not_ge
  have h2 (t : ℝ) (ht : t < b) : g t = c := by
    rcases le_or_gt t a with h | h
    exacts [if_pos h, (h1 t h).trans (hc t ⟨h, ht⟩)]
  refine ⟨g, contDiff_iff_contDiffAt.2 fun t => ?_, h1, h2⟩
  rcases lt_or_ge t b with ht | ht
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds ht) h2)
  · exact (hf.contDiffAt (Ioi_mem_nhds (hab.trans_le ht))).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds (hab.trans_le ht)) h1)

/-- **Complex frames of a moving plane.** -/
theorem exists_complexFrame {a b σ : ℝ} (hab : a < b) (hσ : σ * σ = 1) {j Y : ℝ → ℂ →L[ℝ] ℂ}
    {κ : ℝ → ℝ} (hj : ContDiff ℝ ∞ j) (hY : ContDiff ℝ ∞ Y) (hκ : ContDiff ℝ ∞ κ)
    (hab' : ∀ t ∈ Ioo a b, (∀ z, j t z = I * z) ∧ Y t = 0 ∧ κ t = 1)
    (h : ∀ t > a, 0 < κ t ∧ 0 < κ t * (j t 1).im ∧ (∀ z, j t (j t z) = -z) ∧ (Y t 1).im = 0 ∧
      deriv κ t = -(κ t * ((Y t 1).re + (Y t I).im))) :
    ∃ (E : ℝ → ℂ →L[ℝ] ℂ) (m c : ℝ → ℝ), ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ c ∧
      (∀ t < b, (∀ y, E t y = y.re + σ * y.im * I) ∧ m t = 0 ∧ c t = 0) ∧
      ∀ t > a, Function.Injective (E t) ∧ (∀ y, j t (E t y) = σ * E t (I * y)) ∧
        (∀ y, Y t (E t y) = deriv E t y - E t (2 * c t * y.im - m t * conj y)) ∧
        ∃ r : ℝ, 0 < r ∧ κ t * (r * (j t r).im) = 1 ∧ ∀ y, E t y = r * y.re + σ * y.im * j t r := by
  -- the length of the first vector
  let φ (t : ℝ) : ℝ := (√(κ t * (j t 1).im))⁻¹
  have hφ0 (t : ℝ) (ht : a < t) : 0 < φ t := inv_pos.2 (Real.sqrt_pos.2 (h t ht).2.1)
  have hφ1 (t : ℝ) (ht : a < t) : φ t ^ 2 * (κ t * (j t 1).im) = 1 := by
    rw [inv_pow, Real.sq_sqrt (h t ht).2.1.le, inv_mul_cancel₀ (h t ht).2.1.ne']
  have hφ : ContDiffOn ℝ ∞ φ (Ioi a) := by
    have h1 : ContDiff ℝ ∞ fun t => κ t * (j t 1).im :=
      hκ.mul (imCLM.contDiff.comp (hj.clm_apply contDiff_const))
    exact (h1.contDiffOn.sqrt fun t ht => (h t ht).2.1.ne').inv fun t ht =>
      (Real.sqrt_pos.2 (h t ht).2.1).ne'
  let L (x y : ℂ) : ℂ →L[ℝ] ℂ := reCLM.smulRight x + imCLM.smulRight y
  have hL (x y z : ℂ) : L x y z = z.re * x + z.im * y := by simp [L]
  let E₀ (t : ℝ) : ℂ →L[ℝ] ℂ := φ t • L 1 (σ * j t 1)
  have hE₀ : ContDiffOn ℝ ∞ E₀ (Ioi a) := by
    refine hφ.smul (ContDiff.contDiffOn ?_)
    exact contDiff_const.add ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ imCLM).contDiff.comp
      (contDiff_const.mul (hj.clm_apply contDiff_const)))
  obtain ⟨E, hE, hEa, hEb⟩ := exists_extension hab hE₀ (c := L 1 (σ * I)) fun t ht => by
    obtain ⟨h1, -, h2⟩ := hab' t ht
    simp [E₀, φ, h1, h2]
  have hE1 (t : ℝ) (ht : a < t) : E t 1 = φ t := by
    rw [hEa t ht, smul_apply, hL]
    simp
  have hEI (t : ℝ) (ht : a < t) : E t I = σ * j t (φ t) := by
    have h1 : ((φ t : ℝ) : ℂ) = φ t • (1 : ℂ) := by simp
    rw [hEa t ht, smul_apply, hL, h1, map_smul]
    simp
    ring
  have hz (A : ℂ →L[ℝ] ℂ) (z : ℂ) : A z = z.re * A 1 + z.im * A I := by
    have h1 : z = z.re • (1 : ℂ) + z.im • I := by simp
    nth_rw 1 [h1]
    rw [map_add, map_smul, map_smul, real_smul, real_smul]
  have hE' : ContDiff ℝ ∞ (deriv E) := contDiff_infty_iff_deriv.1 hE |>.2
  have hEb' (t : ℝ) (ht : t < b) : deriv E t = 0 := by
    have h1 : E =ᶠ[𝓝 t] fun _ => L 1 (σ * I) := eventually_of_mem (Iio_mem_nhds ht) hEb
    rw [h1.deriv_eq, deriv_const]
  have hre {f : ℝ → ℂ →L[ℝ] ℂ} (hf : ContDiff ℝ ∞ f) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) :
      ContDiffOn ℝ ∞ (fun t => (f t (z t)).re) (Ioi a) :=
    (reCLM.contDiff.comp (hf.clm_apply hz)).contDiffOn
  have hE1r (t : ℝ) (ht : a < t) : (E t 1).re = φ t := by rw [hE1 t ht, ofReal_re]
  -- the coefficients
  let m₀ (t : ℝ) : ℝ := ((Y t (E t 1)).re - (deriv E t 1).re) / (E t 1).re
  have hm₀ : ContDiffOn ℝ ∞ m₀ (Ioi a) := ((hre hY (hE.clm_apply contDiff_const)).sub
    (hre hE' contDiff_const)).div (hre hE contDiff_const) fun t ht => by
      rw [hE1r t ht]
      exact (hφ0 t ht).ne'
  let c₀ (t : ℝ) : ℝ := ((deriv E t I).re - (Y t (E t I)).re - m₀ t * (E t I).re) / (2 * (E t 1).re)
  have hc₀ : ContDiffOn ℝ ∞ c₀ (Ioi a) := (((hre hE' contDiff_const).sub
    (hre hY (hE.clm_apply contDiff_const))).sub (hm₀.mul (hre hE contDiff_const))).div
      (contDiffOn_const.mul (hre hE contDiff_const)) fun t ht => by
        rw [hE1r t ht]
        exact (mul_pos two_pos (hφ0 t ht)).ne'
  obtain ⟨m, hm, hma, hmb⟩ := exists_extension hab hm₀ (c := 0) fun t ht => by
    simp [m₀, hEb' t ht.2, (hab' t ht).2.1]
  obtain ⟨c, hc, hca, hcb⟩ := exists_extension hab hc₀ (c := 0) fun t ht => by
    simp [c₀, m₀, hEb' t ht.2, (hab' t ht).2.1]
  refine ⟨E, m, c, hE, hm, hc, fun t ht => ⟨fun y => ?_, hmb t ht, hcb t ht⟩, fun t ht => ?_⟩
  · rw [hEb t ht, hL]
    ring
  obtain ⟨h1, h2, h3, h4, h5⟩ := h t ht
  have h6 (t : ℝ) : j t (φ t) = φ t * j t 1 := by
    rw [hz (j t)]
    simp
  have h7 (t : ℝ) (ht : a < t) : (E t I).im = σ * (φ t * (j t 1).im) := by
    rw [hEI t ht, h6]
    simp
  have h8 : 0 < (j t 1).im := (pos_iff_pos_of_mul_pos h2).1 h1
  have h9 : (E t I).im ≠ 0 := by
    rw [h7 t ht]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hσ) (mul_pos (hφ0 t ht) h8).ne'
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_, fun y => ?_,
    φ t, hφ0 t ht, ?_, fun y => ?_⟩
  · rw [hz (E t), hE1 t ht] at hy
    have h10 : y.im = 0 := by simpa [h9] using congrArg im hy
    have h11 : y.re = 0 := by simpa [h10, (hφ0 t ht).ne'] using congrArg re hy
    exact Complex.ext h11 h10
  · have h10 : j t (E t I) = -σ * φ t := by
      rw [hEI t ht, ← real_smul, map_smul, h3, real_smul]
      ring
    have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
    rw [hz (E t), hz (E t) (I * y), ← real_smul, ← real_smul, map_add, map_smul, map_smul,
      hE1 t ht, h10, hEI t ht, I_mul_re, I_mul_im, real_smul, real_smul, ofReal_neg]
    linear_combination -y.re * j t (φ t) * hσ'
  · have h10 (z : ℂ) : HasDerivAt (fun s => E s z) (deriv E t z) t := by
      simpa using ((hE.differentiable (by simp) t).hasDerivAt).clm_apply (hasDerivAt_const t z)
    have h11 : (deriv E t 1).im = 0 :=
      (imCLM.hasFDerivAt.comp_hasDerivAt t (h10 1)).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds ht)
          fun s hs => by simp [hE1 s hs]))
    have h12 := (((reCLM.hasFDerivAt.comp_hasDerivAt t (h10 1)).mul
      (imCLM.hasFDerivAt.comp_hasDerivAt t (h10 I))).mul
        (hκ.differentiable (by simp) t).hasDerivAt).unique
          ((hasDerivAt_const t σ).congr_of_eventuallyEq
            (eventually_of_mem (Ioi_mem_nhds ht) fun s hs => by
              simp [hE1 s hs, h7 s hs]
              linear_combination σ * hφ1 s hs))
    have h15 : (E t 1).re ≠ 0 := by
      rw [hE1r t ht]
      exact (hφ0 t ht).ne'
    have h16 : m t = ((Y t (E t 1)).re - (deriv E t 1).re) / (E t 1).re := hma t ht
    have h13 : Y t (E t 1) = deriv E t 1 + m t * E t 1 := by
      refine Complex.ext ?_ ?_
      · simp [h16, div_mul_cancel₀ _ h15]
      · rw [hE1 t ht, hz (Y t)]
        simp [h4, h11]
    have h14 : Y t (E t I) = deriv E t I - 2 * c t * E t 1 - m t * E t I := by
      refine Complex.ext ?_ ?_
      · have h17 : c t * (2 * (E t 1).re) =
            (deriv E t I).re - (Y t (E t I)).re - m t * (E t I).re := by
          rw [hca t ht, hma t ht]
          exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h15)
        simp
        linear_combination h17
      · have h17 : m t * (E t 1).re = (E t 1).re * (Y t 1).re - (deriv E t 1).re := by
          rw [h16, div_mul_cancel₀ _ h15, hz (Y t) (E t 1)]
          simp [hE1 t ht]
        rw [hz (Y t)]
        simp [h4, hE1 t ht]
        simp [h5] at h12
        refine mul_left_cancel₀ (mul_ne_zero h15 h1.ne') ?_
        linear_combination -h12 + κ t * (E t I).im * h17
    rw [hz (E t), hz (deriv E t), hz (E t) (2 * c t * y.im - m t * conj y), ← real_smul,
      ← real_smul, map_add, map_smul, map_smul, h13, h14]
    simp
    ring
  · rw [h6]
    simp
    linear_combination hφ1 t ht
  · rw [hz (E t), hE1 t ht, hEI t ht]
    ring

namespace ExactField

variable (N : ExactField (Manifold.Orientation.euclidean 3)) (p : EuclideanSpace ℝ (Fin 3))

/-- The value of the two-form on the planes across the axis. -/
def crossArea : ℝ :=
  extDeriv (𝓡 3) N.form p ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 2 (1 : ℝ)]

variable {p}

/-- The almost complex structure on the planes across the axis is a positive quarter turn. -/
theorem crossMul_crossMul {r : ℝ} (hr : 0 < r) (h1 : N.field p ⬝ᵥ N.field p = 1)
    (hX : N.spaceField p = spacePoint (r, 0)) : 0 < N.crossArea p ∧
      0 < N.crossArea p * (N.crossMul p 1).im ∧ ∀ z, N.crossMul p (N.crossMul p z) = -z := by
  have h3 : crossPart (N.spaceField p) = 0 := by rw [hX, crossPart_spacePoint]
  have h4 (u : EuclideanSpace ℝ (Fin 3)) :
      crossVector (crossPart u) = u - (u 0 / r) • N.spaceField p := by
    rw [hX, crossVector_apply, crossPart_apply]
    ext k
    fin_cases k <;> simp [spacePoint, hr.ne']
  let C : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] (Fin 3 → ℝ) := N.coord p
  have h5 : N.spaceField p = C.symm (N.field p) := (N.coord_symm_apply p _).symm
  have h6 (z : ℂ) : N.crossMul p z = crossPart (C.symm (N.field p ⨯₃ C (crossVector z))) := by
    refine congrArg crossPart ((congrArg Prod.snd (N.leftMul_eq p (0, crossVector z))).trans
      ((N.coord_symm_apply p _).symm.trans (congrArg C.symm ?_)))
    simp only [zero_smul, zero_add]
    rfl
  have h7 (z : ℂ) : N.crossMul p (N.crossMul p z) = -z := by
    set a := C (crossVector z) with ha
    have h8 : N.field p ⨯₃ C (crossVector (N.crossMul p z)) = (N.field p ⬝ᵥ a) • N.field p - a := by
      rw [h6, h4, h5, map_sub, map_smul, C.apply_symm_apply, C.apply_symm_apply, map_sub, map_smul,
        cross_self, smul_zero, sub_zero, cross_cross_eq_smul_sub_smul', h1, one_smul]
    rw [h6, h8, map_sub, map_smul, map_sub, map_smul, ← h5, h3, smul_zero, zero_sub, ha,
      C.symm_apply_apply, crossPart_crossVector]
  -- the two-form
  obtain ⟨c, hc, h8⟩ := N.exists_vector_eq_smul p
  replace h8 := hX.symm.trans h8
  let b (k : Fin 3) : ℝ := extDeriv (𝓡 3) N.form p ![EuclideanSpace.single (k + 1) (1 : ℝ),
    EuclideanSpace.single (k + 2) (1 : ℝ)]
  have h9 : 0 < b 0 := by
    have h9 : r = c * b 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h8
    exact pos_of_mul_pos_right (h9 ▸ hr) hc.le
  have h10 : 0 = c * b 1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h8
  have h11 : 0 = c * b 2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h8
  refine ⟨h9, ?_, h7⟩
  set a := C (crossVector 1) with ha
  have h12 : N.crossArea p * (N.crossMul p 1).im = (N.field p ⨯₃ a) ⬝ᵥ (N.field p ⨯₃ a) := by
    have h12 := N.extDeriv_apply p a (N.field p ⨯₃ a)
    rw [triple_product_permutation, triple_product_permutation] at h12
    have h13 : (∑ k, a k • N.frame k p) = EuclideanSpace.single 1 (1 : ℝ) := by
      refine (N.coord_symm_apply p a).symm.trans ((C.symm_apply_apply _).trans ?_)
      ext k
      fin_cases k <;> simp [crossVector_apply, spacePoint]
    have h14 : (∑ k, (N.field p ⨯₃ a) k • N.frame k p) = C.symm (N.field p ⨯₃ a) :=
      (N.coord_symm_apply p _).symm
    rw [← h12, h13, h14, h6, ← ha, crossPart_apply]
    refine Eq.trans ?_ (twoForm_apply _ _ _).symm
    change b 0 * _ = b ⬝ᵥ _
    rw [Matrix.vec3_dotProduct, (mul_eq_zero.1 h10.symm).resolve_left hc.ne',
      (mul_eq_zero.1 h11.symm).resolve_left hc.ne', zero_mul, zero_mul, add_zero, add_zero]
    generalize C.symm (N.field p ⨯₃ a) = q
    simp [cross_apply]
  rw [h12]
  refine (Finset.sum_nonneg fun k _ => mul_self_nonneg _).lt_of_ne' fun h => ?_
  have h13 := h7 1
  rw [h6 1, dotProduct_self_eq_zero.1 h, map_zero, map_zero, map_zero] at h13
  simp at h13

/-- A closed two-form has no divergence. -/
private theorem sum_fderiv_eq_zero : ∑ k : Fin 3, fderiv ℝ (fun q => extDeriv (𝓡 3) N.form q
    ![EuclideanSpace.single (k + 1) (1 : ℝ), EuclideanSpace.single (k + 2) (1 : ℝ)]) p
      (EuclideanSpace.single k 1) = 0 := by
  let e (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k (1 : ℝ)
  let α (k : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) : ℝ := N.form q ![e k]
  have h1 := (isSmoothForm_self_iff N.form).1 N.isSmoothForm
  have hα (k : Fin 3) : ContDiff ℝ ∞ (α k) :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ ![e k]).contDiff.comp h1
  have h2 (i j k : Fin 3) : fderiv ℝ (fun q => extDeriv (𝓡 3) N.form q ![e i, e j]) p (e k) =
      fderiv ℝ (fderiv ℝ (α j)) p (e k) (e i) - fderiv ℝ (fderiv ℝ (α i)) p (e k) (e j) := by
    have h3 (i j : Fin 3) := (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp p
      (((hα j).fderiv_right (m := ∞) le_rfl).differentiable (by simp) p).hasFDerivAt
    rw [funext fun q => extDeriv_oneForm_apply (h1.differentiable (by simp) q) (e i) (e j)]
    exact congrArg (· (e k)) ((h3 i j).sub (h3 j i)).fderiv
  have h3 (k i j : Fin 3) : fderiv ℝ (fderiv ℝ (α k)) p (e i) (e j) =
      fderiv ℝ (fderiv ℝ (α k)) p (e j) (e i) :=
    ((hα k).contDiffAt.isSymmSndFDerivAt (by simpa using ENat.LEInfty.out)) _ _
  refine (Finset.sum_congr rfl fun k _ => h2 (k + 1) (k + 2) k).trans ?_
  simp only [Fin.sum_univ_three, Fin.isValue, zero_add, Fin.reduceAdd]
  linear_combination h3 2 0 1 + h3 0 1 2 + h3 1 2 0

/-- The two-form is invariant under the flow, on the axis. -/
theorem fderiv_crossArea {r : ℝ} (hX : N.spaceField p = spacePoint (r, 0)) :
    fderiv ℝ N.crossArea p (spacePoint (r, 0)) =
      -(N.crossArea p * ((N.crossDeriv p 1).re + (N.crossDeriv p I).im)) := by
  let e (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k (1 : ℝ)
  let b (k : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    extDeriv (𝓡 3) N.form q ![e (k + 1), e (k + 2)]
  have hb (k : Fin 3) : ContDiff ℝ ∞ (b k) := contDiff_twoForm N.isSmoothForm.extDeriv _ _
  have h1 (q) : ∃ c : ℝ, 0 < c ∧ ∀ k, N.spaceField q k = c * b k q := by
    obtain ⟨c, hc, h1⟩ := N.exists_vector_eq_smul q
    exact ⟨c, hc, fun k => congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u k) h1⟩
  have h2 (k : Fin 3) (hk : N.spaceField p k = 0) :
      r * fderiv ℝ (b k) p (e k) = b 0 p * fderiv ℝ N.spaceField p (e k) k := by
    have h3 (j : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp p
      (N.contDiff_spaceField.differentiable (by simp) p).hasFDerivAt
    have h4 (j : Fin 3) := ((hb j).differentiable (by simp) p).hasFDerivAt
    have h5 : (fun q => N.spaceField q k * b 0 q) = fun q => N.spaceField q 0 * b k q := by
      funext q
      obtain ⟨c, -, h5⟩ := h1 q
      rw [h5, h5]
      ring
    have h6 : HasFDerivAt (fun q => N.spaceField q k * b 0 q) _ p := (h3 k).mul (h4 0)
    have h7 : HasFDerivAt (fun q => N.spaceField q 0 * b k q) _ p := (h3 0).mul (h4 k)
    rw [h5] at h6
    have h8 := congrArg (· (e k)) (h6.unique h7)
    obtain ⟨c, hc, h9⟩ := h1 p
    have h10 : b k p = 0 := (mul_eq_zero.1 ((h9 k).symm.trans hk)).resolve_left hc.ne'
    have h11 : N.spaceField p 0 = r := by simp [hX, spacePoint]
    simpa [hk, h10, h11, eq_comm] using h8
  have h3 := N.sum_fderiv_eq_zero (p := p)
  have h4 : spacePoint (r, 0) = r • e 0 := by
    ext k
    fin_cases k <;> simp [spacePoint, e]
  have h5 : crossVector 1 = e 1 := by
    ext k
    fin_cases k <;> simp [crossVector_apply, spacePoint, e]
  have h6 : crossVector I = e 2 := by
    ext k
    fin_cases k <;> simp [crossVector_apply, spacePoint, e]
  have h7 := h2 1 (by simp [hX, spacePoint])
  have h8 := h2 2 (by simp [hX, spacePoint])
  rw [Fin.sum_univ_three] at h3
  rw [h4, map_smul, smul_eq_mul]
  simp only [crossDeriv, ContinuousLinearMap.comp_apply, h5, h6, crossPart_apply]
  change r * fderiv ℝ (b 0) p (e 0) = -(b 0 p * _)
  linear_combination r * h3 - h7 - h8

end ExactField

end SeibergWitten.HeegaardPlug
