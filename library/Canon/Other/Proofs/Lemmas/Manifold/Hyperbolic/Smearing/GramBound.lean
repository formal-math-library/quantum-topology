import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.GramVolume
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The signed volumes of straight simplices are bounded

Pushing the vertices out from the centre puts every straight simplex inside an ideal one. For an
ideal simplex, with the products of the first vertex scaled to one and the other three products
`α`, `β`, `γ`, the determinant is at most `4 √(β γ)`, and the weights below the shell whose
largest of the last three is the first of them fill a volume of at most a constant times
`1 / √(β γ)`.

## Main results

* `Canon.UpperHalfSpace3.exists_abs_straightVolume_le`
-/

noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace Canon.UpperHalfSpace3

/-- The weights with the second the largest of the last three and their products small. -/
def cornerRegion (K : ℝ) : Set (Fin 4 → ℝ) :=
  {s | (∀ i, 0 < s i) ∧ 2 * (s 0 * s 1) < 1 ∧ s 2 ≤ s 1 ∧ s 3 ≤ s 1 ∧
    s 1 ^ 2 * (s 2 * s 3) < K}

/-- The corner regions have volume at most a constant times the root of their bound. -/
theorem exists_volume_cornerRegion_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, 0 < K → volume (cornerRegion K) ≤ ENNReal.ofReal (C * √K) := by
  let f : Fin 3 → ℝ → ℝ :=
    ![(Ioo 0 (1 / 2)).indicator fun _ => 1, (Ioc 0 1).indicator fun x => x ^ (-(1 / 2) : ℝ),
      (Ioc 0 1).indicator fun x => x ^ (-(1 / 2) : ℝ)]
  have hf : ∀ i, Integrable (f i) := fun i => by
    fin_cases i
    · exact (integrableOn_const (μ := volume) (C :=
        (1 : ℝ)) (measure_Ioo_lt_top).ne).integrable_indicator measurableSet_Ioo
    all_goals
      exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by norm_num)).1).integrable_indicator measurableSet_Ioc
  have hf0 : ∀ i x, 0 ≤ f i x := fun i x => by
    fin_cases i
    · exact indicator_nonneg (fun _ _ => zero_le_one) x
    all_goals
      show 0 ≤ indicator _ (fun y : ℝ => y ^ (-(1 / 2) : ℝ)) x
      exact indicator_nonneg (fun y hy => Real.rpow_nonneg hy.1.le _) x
  have hint : Integrable fun v : Fin 3 → ℝ => ∏ i, f i (v i) := Integrable.fintype_prod hf
  refine ⟨(∫ v : Fin 3 → ℝ, ∏ i, f i (v i)) / 2, div_nonneg (integral_nonneg fun v =>
    Finset.prod_nonneg fun i _ => hf0 i _) two_pos.le, fun K hK => ?_⟩
  let ψ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun u => ![u 0 / u 1, u 1, u 1 * u 2, u 1 * u 3]
  let M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun u =>
    !![(u 1)⁻¹, -(u 0 / u 1 ^ 2), 0, 0; 0, 1, 0, 0; 0, u 2, u 1, 0; 0, u 3, 0, u 1]
  let ψ' : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ :=
    fun u => (Matrix.toLin' (M u)).toContinuousLinearMap
  let D : Set (Fin 4 → ℝ) := {u | u 0 ∈ Ioo 0 (1 / 2) ∧ 0 < u 1 ∧ u 2 ∈ Ioc 0 1 ∧
    u 3 ∈ Ioc 0 1 ∧ u 1 ^ 4 * (u 2 * u 3) < K}
  have hD : MeasurableSet D :=
    (measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
        ((measurableSet_Ioc.preimage (measurable_pi_apply 2)).inter
          ((measurableSet_Ioc.preimage (measurable_pi_apply 3)).inter
            (measurableSet_lt (((measurable_pi_apply 1).pow_const 4).mul
              ((measurable_pi_apply 2).mul (measurable_pi_apply 3))) measurable_const))))
  have hψ : ∀ u ∈ D, HasFDerivWithinAt ψ (ψ' u) D u := by
    intro u hu
    have hu1 : u 1 ≠ 0 := hu.2.1.ne'
    have h := fun i : Fin 4 => hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) i u
    refine (hasFDerivAt_pi'' fun i => ?_).hasFDerivWithinAt
    fin_cases i
    · refine ((h 0).mul ((hasFDerivAt_inv hu1).comp u (h 1))).congr_fderiv ?_
      ext v
      simp [ψ', M, dotProduct, Fin.sum_univ_four]
      ring
    · refine (h 1).congr_fderiv ?_
      ext v
      simp [ψ', M, dotProduct, Fin.sum_univ_four]
    · refine ((h 1).mul (h 2)).congr_fderiv ?_
      ext v
      simp [ψ', M, dotProduct, Fin.sum_univ_four]
      ring
    · refine ((h 1).mul (h 3)).congr_fderiv ?_
      ext v
      simp [ψ', M, dotProduct, Fin.sum_univ_four]
      ring
  have hdet : ∀ u ∈ D, (ψ' u).det = u 1 := fun u hu => by
    have hu1 : u 1 ≠ 0 := hu.2.1.ne'
    simp [ψ', M, ContinuousLinearMap.det, LinearMap.det_toLin', Matrix.det_succ_row_zero,
      Fin.sum_univ_succ, Fin.succAbove]
    field_simp
  have hsub : cornerRegion K ⊆ ψ '' D := by
    rintro s ⟨hs, h01, h2, h3, hK'⟩
    have h1 : s 1 ≠ 0 := (hs 1).ne'
    refine ⟨![s 0 * s 1, s 1, s 2 / s 1, s 3 / s 1],
      ⟨⟨mul_pos (hs 0) (hs 1), by simp; linarith⟩, hs 1,
        ⟨div_pos (hs 2) (hs 1), (div_le_one (hs 1)).2 h2⟩,
        ⟨div_pos (hs 3) (hs 1), (div_le_one (hs 1)).2 h3⟩, ?_⟩, ?_⟩
    · simp
      field_simp
      linarith
    · ext i
      fin_cases i <;> simp [ψ] <;> field_simp
  refine (measure_mono hsub).trans ((addHaar_image_le_lintegral_abs_det_fderiv volume hD hψ).trans
    (le_of_eq_of_le (setLIntegral_congr_fun hD (g := fun u => ENNReal.ofReal (u 1))
      fun u hu => by rw [hdet u hu, abs_of_pos hu.2.1]) ?_))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 1
  rw [← lintegral_indicator hD,
    ← (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 1).symm.lintegral_comp_emb
      e.symm.measurableEmbedding, Measure.volume_eq_prod, lintegral_prod_symm' _ ?_,
    show (∫ v : Fin 3 → ℝ, ∏ i, f i (v i)) / 2 * √K =
      ∫ v : Fin 3 → ℝ, √K / 2 * ∏ i, f i (v i) by rw [integral_const_mul]; ring,
    ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (.of_forall fun v => mul_nonneg
      (by positivity) (Finset.prod_nonneg fun i _ => hf0 i _))]
  swap
  · exact ((ENNReal.measurable_ofReal.comp (measurable_pi_apply 1)).indicator hD).comp
      e.symm.measurable
  refine lintegral_mono fun v => ?_
  have hv : ∀ a : ℝ, e.symm (a, v) = ![v 0, a, v 1, v 2] := fun a => by
    ext i
    fin_cases i <;> rfl
  by_cases hv' : v 0 ∈ Ioo 0 (1 / 2) ∧ v 1 ∈ Ioc 0 1 ∧ v 2 ∈ Ioc 0 1
  · obtain ⟨h0, h1, h2⟩ := hv'
    set B := √(√(K / (v 1 * v 2)))
    have hxy : 0 < v 1 * v 2 := mul_pos h1.1 h2.1
    refine (lintegral_mono (g := (Ioc 0 B).indicator fun a => ENNReal.ofReal a) fun a => ?_).trans
      (le_of_eq ?_)
    · by_cases ha : e.symm (a, v) ∈ D
      · rw [indicator_of_mem ha]
        rw [hv] at ha ⊢
        obtain ⟨-, ha1, -, -, ha4⟩ := ha
        simp at ha1 ha4
        have hsq : a ^ 2 ≤ √(K / (v 1 * v 2)) := Real.le_sqrt_of_sq_le <| by
          rw [le_div_iff₀ hxy]
          nlinarith
        rw [indicator_of_mem (show a ∈ Ioc 0 B from ⟨ha1, Real.le_sqrt_of_sq_le hsq⟩)]
        simp
      · rw [indicator_of_notMem ha]
        exact zero_le
    · rw [lintegral_indicator measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal (f := fun a : ℝ => a)
        (continuous_id.integrableOn_Ioc : IntegrableOn (fun a : ℝ => a) (Ioc 0 B) volume)
        ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun a ha => ha.1.le)),
        ← intervalIntegral.integral_of_le (Real.sqrt_nonneg _), integral_id]
      congr 1
      simp only [Real.sq_sqrt (Real.sqrt_nonneg _), Fin.prod_univ_three, f]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, indicator_of_mem h0,
        indicator_of_mem h1]
      simp [Real.sqrt_div hK.le, Real.sqrt_mul h1.1.le, indicator_of_mem h2,
        Real.rpow_neg h1.1.le, Real.rpow_neg h2.1.le]
      field_simp
      simp only [Real.sqrt_eq_rpow]
  · refine le_of_eq_of_le ((lintegral_congr fun a => indicator_of_notMem (fun ha => hv' ?_) _).trans
      lintegral_zero) zero_le
    rw [hv] at ha
    exact ⟨ha.1, ha.2.2.1, ha.2.2.2.1⟩

/-- Permuting the last three weights keeps the volume of a set of weights. -/
theorem volume_preimage_comp_perm (σ : Equiv.Perm (Fin 4)) (A : Set (Fin 4 → ℝ)) :
    volume ((fun s : Fin 4 → ℝ => s ∘ σ) ⁻¹' A) = volume A :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) σ.symm).measure_preimage_equiv
    A |>.symm ▸ (by congr 1; ext s; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
      Equiv.piCongrLeft']; rfl)

/-- Three numbers bound the quadratic form of their squares by the product of two. -/
theorem sq_det_le {a b c : ℝ} :
    -(a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c) ≤ 4 * (b * c) := by
  nlinarith [sq_nonneg (a - b - c)]

/-- Two independent forms on the boundary of the cone have a positive product. -/
theorem formInner_pos_of_null {u : Fin 4 → Fin 4 → ℝ} (hu : ∀ k, IsConeForm (u k))
    (hnull : ∀ k, formInner (u k) (u k) = 0) (hdet : (Matrix.of u).det ≠ 0) {k l : Fin 4}
    (hkl : k ≠ l) : 0 < formInner (u k) (u l) := by
  refine (formInner_nonneg (hu k) (hu l)).lt_of_ne fun h => hdet ?_
  obtain ⟨⟨hk0, hk1, hk2, hk3⟩, hktr⟩ := (hu k).normalize
  obtain ⟨⟨hl0, hl1, hl2, hl3⟩, hltr⟩ := (hu l).normalize
  have hzero : formInner (normalizeForm (u k)) (normalizeForm (u l)) = 0 := by
    have : formInner (normalizeForm (u k)) (normalizeForm (u l)) =
        (formTrace (u k))⁻¹ * (formTrace (u l))⁻¹ * formInner (u k) (u l) := by
      simp [formInner, normalizeForm]
      ring
    rw [this, ← h, mul_zero]
  have hnk : formInner (normalizeForm (u k)) (normalizeForm (u k)) = 0 := by
    have h := hnull k
    simp only [formInner, normalizeForm, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination (formTrace (u k))⁻¹ * (formTrace (u k))⁻¹ * h
  have hnl : formInner (normalizeForm (u l)) (normalizeForm (u l)) = 0 := by
    have h := hnull l
    simp only [formInner, normalizeForm, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination (formTrace (u l))⁻¹ * (formTrace (u l))⁻¹ * h
  set x := normalizeForm (u k)
  set y := normalizeForm (u l)
  simp only [formTrace, LinearMap.add_apply, LinearMap.proj_apply] at hktr hltr
  simp only [formInner] at hzero hnk hnl
  have e0 : x 0 = y 0 := by
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  have e1 : x 1 = y 1 := by linarith
  have e23 : (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 = 0 := by nlinarith
  have e2 : x 2 = y 2 := by nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  have e3 : x 3 = y 3 := by nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  have exy : x = y := by ext i; fin_cases i <;> assumption
  have hul : u l = (formTrace (u l) / formTrace (u k)) • u k := by
    calc u l = formTrace (u l) • y := by
          simp [y, normalizeForm, smul_smul, mul_inv_cancel₀ (hu l).2.2.2.ne']
      _ = _ := by rw [← exy]; simp [x, normalizeForm, smul_smul, div_eq_mul_inv]
  refine Matrix.det_eq_zero_of_not_linearIndependent_rows fun hli => ?_
  have := Fintype.linearIndependent_iff.1 hli (fun i => (if i = l then (1 : ℝ) else 0) -
    if i = k then formTrace (u l) / formTrace (u k) else 0) ?_ l
  · simp [hkl.symm] at this
  · change ∑ i : Fin 4, (_ : ℝ) • u i = 0
    simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact sub_eq_zero.2 hul

/-- The weights below the shell of an ideal simplex with first products one lie in three
corners. -/
theorem gramBody_subset_corners {B : Matrix (Fin 4) (Fin 4) ℝ} (hdiag : ∀ k, B k k = 0)
    (hfirst : ∀ k, k ≠ 0 → B 0 k = 1) (hsym : ∀ k l, B k l = B l k) (hα : 0 < B 2 3)
    (hβ : 0 < B 1 3) (hγ : 0 < B 1 2) :
    gramBody B ⊆ cornerRegion (16 * (B 1 3 * B 1 2))⁻¹ ∪
      ((fun s : Fin 4 → ℝ => s ∘ Equiv.swap 1 2) ⁻¹' cornerRegion (16 * (B 2 3 * B 1 2))⁻¹) ∪
      ((fun s : Fin 4 → ℝ => s ∘ Equiv.swap 1 3) ⁻¹' cornerRegion (16 * (B 2 3 * B 1 3))⁻¹) := by
  rintro s ⟨hp, hq'⟩
  set α := B 2 3
  set β := B 1 3
  set γ := B 1 2
  have hq : 2 * (s 0 * (s 1 + s 2 + s 3)) +
      2 * (γ * (s 1 * s 2) + β * (s 1 * s 3) + α * (s 2 * s 3)) < 1 := by
    refine lt_of_eq_of_lt ?_ hq'
    simp only [Fin.sum_univ_four, hdiag, hfirst 1 (by decide), hfirst 2 (by decide),
      hfirst 3 (by decide), hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2, α, β, γ]
    ring
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have key : ∀ {x y z b g : ℝ}, 0 < x → 0 < y → 0 < z → 0 < b → 0 < g →
      2 * (g * (x * y) + b * (x * z)) < 1 → x ^ 2 * (y * z) < (16 * (b * g))⁻¹ := by
    intro x y z b g hx hy hz hb hg h
    rw [← one_div, lt_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (g * (x * y) - b * (x * z)), mul_pos (mul_pos hg hx) hy,
      mul_pos (mul_pos hb hx) hz]
  have hP1 := mul_pos hγ (mul_pos h1 h2)
  have hP2 := mul_pos hβ (mul_pos h1 h3)
  have hP3 := mul_pos hα (mul_pos h2 h3)
  have h01 := mul_pos h0 h1
  have h02 := mul_pos h0 h2
  have h03 := mul_pos h0 h3
  by_cases c1 : s 2 ≤ s 1 ∧ s 3 ≤ s 1
  · exact Or.inl (Or.inl ⟨hp, by linarith, c1.1, c1.2, key h1 h2 h3 hβ hγ (by linarith)⟩)
  by_cases c2 : s 1 ≤ s 2 ∧ s 3 ≤ s 2
  · refine Or.inl (Or.inr ⟨fun i => hp _, ?_, ?_, ?_, ?_⟩) <;>
      simp [Equiv.swap_apply_of_ne_of_ne]
    · linarith
    · exact c2.1
    · exact c2.2
    · simpa using key h2 h1 h3 hα hγ (by linarith)
  have c3 : s 1 ≤ s 3 ∧ s 2 ≤ s 3 := by
    push Not at c1 c2
    rcases le_total (s 2) (s 1) with h | h
    · have := c1 h
      constructor <;> linarith
    · have := c2 h
      constructor <;> linarith
  refine Or.inr ⟨fun i => hp _, ?_, ?_, ?_, ?_⟩ <;> simp [Equiv.swap_apply_of_ne_of_ne]
  · linarith
  · exact c3.2
  · exact c3.1
  · simpa [mul_comm, mul_left_comm] using key h3 h2 h1 hβ hα (by linarith)

/-- The positive combinations below the shell of an ideal simplex have bounded volume. -/
theorem exists_volume_posCone_le_of_null :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ u : Fin 4 → Fin 4 → ℝ, (∀ k, IsConeForm (u k)) →
      (∀ k, formInner (u k) (u k) = 0) → (Matrix.of u).det ≠ 0 →
      volume (posCone u ∩ belowShell) ≤ ENNReal.ofReal S := by
  obtain ⟨C, hC, hcorner⟩ := exists_volume_cornerRegion_le
  refine ⟨3 * C, by positivity, fun u hu hnull hdet => ?_⟩
  have hoff : ∀ k l, k ≠ l → 0 < formInner (u k) (u l) :=
    fun k l => formInner_pos_of_null hu hnull hdet
  -- the products of the first vertex scaled to one
  let c : Fin 4 → ℝ := ![1, (formInner (u 0) (u 1))⁻¹, (formInner (u 0) (u 2))⁻¹,
    (formInner (u 0) (u 3))⁻¹]
  have hc : ∀ k, 0 < c k := fun k => by
    fin_cases k <;> simp [c] <;> exact hoff 0 _ (by decide)
  set u' : Fin 4 → Fin 4 → ℝ := fun k => c k • u k with hu'
  have hsmul : ∀ k l, formGram u' k l = c k * c l * formInner (u k) (u l) := fun k l => by
    simp [formGram, formInner, hu']
    ring
  have hdiag : ∀ k, formGram u' k k = 0 := fun k => by rw [hsmul, hnull, mul_zero]
  have hfirst : ∀ k, k ≠ 0 → formGram u' 0 k = 1 := fun k hk => by
    rw [hsmul]
    have := (hoff 0 k (Ne.symm hk)).ne'
    fin_cases k
    · exact absurd rfl hk
    all_goals (simp [c] at this ⊢; field_simp)
  have hsym : ∀ k l, formGram u' k l = formGram u' l k := fun k l => by
    simp [formGram, formInner]; ring
  have hpos : ∀ k l, k ≠ l → 0 < formGram u' k l := fun k l hkl => by
    rw [hsmul]
    exact mul_pos (mul_pos (hc _) (hc _)) (hoff _ _ hkl)
  set α := formGram u' 2 3 with hα'
  set β := formGram u' 1 3 with hβ'
  set γ := formGram u' 1 2 with hγ'
  have hα : 0 < α := hpos _ _ (by decide)
  have hβ : 0 < β := hpos _ _ (by decide)
  have hγ : 0 < γ := hpos _ _ (by decide)
  have hdet' : (Matrix.of u').det ^ 2 ≤ 16 * (β * γ) ∧ (Matrix.of u').det ^ 2 ≤ 16 * (α * γ) ∧
      (Matrix.of u').det ^ 2 ≤ 16 * (α * β) := by
    have h := det_formGram u'
    have hval : (formGram u').det =
        α ^ 2 + β ^ 2 + γ ^ 2 - 2 * α * β - 2 * α * γ - 2 * β * γ := by
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, hdiag,
        hfirst 1 (by decide), hfirst 2 (by decide), hfirst 3 (by decide), hsym 1 0, hsym 2 0,
        hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2, ← hα', ← hβ', ← hγ']
      ring
    rw [hval] at h
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [sq_det_le (a := α) (b := β) (c := γ)]
    · nlinarith [sq_det_le (a := β) (b := α) (c := γ)]
    · nlinarith [sq_det_le (a := γ) (b := α) (c := β)]
  have hcone : posCone u' = posCone u := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨fun k => s k * c k, fun k => mul_pos (hs k) (hc k), by simp [hu', smul_smul]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨fun k => s k / c k, fun k => div_pos (hs k) (hc k), by
        simp [hu', smul_smul, div_mul_cancel₀ _ (hc _).ne']⟩
  have hne : (Matrix.of u').det ≠ 0 := by
    have e := Matrix.det_mul_column c (Matrix.of u)
    rw [show (Matrix.of fun k l => c k * Matrix.of u k l) = Matrix.of u' from rfl] at e
    rw [e]
    exact mul_ne_zero (Finset.prod_pos fun k _ => hc k).ne' hdet
  have hle : volume (gramBody (formGram u')) ≤ ENNReal.ofReal (C * √(16 * (β * γ))⁻¹ +
      C * √(16 * (α * γ))⁻¹ + C * √(16 * (α * β))⁻¹) := by
    refine (measure_mono (gramBody_subset_corners hdiag hfirst hsym hα hβ hγ)).trans
      ((measure_union_le _ _).trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((measure_union_le _ _).trans (add_le_add (hcorner _ (by positivity)) ?_)) ?_
    all_goals
      rw [volume_preimage_comp_perm]
      exact hcorner _ (by positivity)
  rw [← hcone, volume_posCone_inter_belowShell (fun k => (hu k).smul (hc k)) hne]
  refine (mul_le_mul_of_nonneg_left hle zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm : ∀ x : ℝ, 0 < x → (Matrix.of u').det ^ 2 ≤ x →
      |(Matrix.of u').det| * (C * √x⁻¹) ≤ C := fun x hx hd => by
    rw [Real.sqrt_inv, ← mul_assoc, mul_comm |_| C, mul_assoc]
    refine mul_le_of_le_one_right hC ?_
    rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 hx)]
    exact Real.abs_le_sqrt hd
  rw [mul_add, mul_add]
  have t1 := hterm _ (by positivity) hdet'.1
  have t2 := hterm _ (by positivity) hdet'.2.1
  have t3 := hterm _ (by positivity) hdet'.2.2
  linarith

/-- Every straight simplex lies in an ideal one with the same centre. -/
theorem exists_null_posCone_subset {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, IsConeForm (w k))
    (hdet : (Matrix.of w).det ≠ 0) : ∃ u : Fin 4 → Fin 4 → ℝ, (∀ k, IsConeForm (u k)) ∧
      (∀ k, formInner (u k) (u k) = 0) ∧ (Matrix.of u).det ≠ 0 ∧ posCone w ⊆ posCone u := by
  set n : Fin 4 → Fin 4 → ℝ := fun k => normalizeForm (w k) with hn
  have hnc : ∀ k, IsConeForm (n k) ∧ formTrace (n k) = 1 := fun k => (hw k).normalize
  set m : Fin 4 → ℝ := ∑ k, (1 / 4 : ℝ) • n k with hm
  have hndet : (Matrix.of n).det ≠ 0 := by
    have e := Matrix.det_mul_column (fun k => (formTrace (w k))⁻¹) (Matrix.of w)
    rw [show (Matrix.of fun k l => (formTrace (w k))⁻¹ * Matrix.of w k l) = Matrix.of n from rfl]
      at e
    rw [e]
    exact mul_ne_zero (Finset.prod_pos fun k _ => inv_pos.2 (hw k).2.2.2).ne' hdet
  have hmt : m ∈ timelike := timelike_sum (fun k => (hnc k).1) hndet fun _ => by norm_num
  have hmtr : formTrace m = 1 := by simp [hm, map_sum, (hnc _).2]
  have hexit : ∀ k, ∃ t : ℝ, 1 ≤ t ∧ IsConeForm (m + t • (n k - m)) ∧
      formInner (m + t • (n k - m)) (m + t • (n k - m)) = 0 := by
    intro k
    set d := n k - m with hd
    have hdtr : d 0 + d 1 = 0 := by
      have h1 := (hnc k).2
      simp [formTrace] at h1 hmtr
      simp [hd]
      linarith
    have hd0 : d ≠ 0 := fun h => by
      refine hndet (Matrix.det_eq_zero_of_not_linearIndependent_rows fun hli => ?_)
      have := Fintype.linearIndependent_iff.1 hli
        (fun l => (if l = k then 1 else 0) - 1 / 4) ?_ k
      · norm_num at this
      · change ∑ i : Fin 4, (_ : ℝ) • n i = 0
        simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact h
    have hneg : formInner d d < 0 := by
      simp only [formInner]
      have h1 : d 1 = -d 0 := by linarith
      rw [h1]
      by_contra h
      apply hd0
      have e0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 2), sq_nonneg (d 3)]
      have e2 : d 2 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 2), sq_nonneg (d 3)]
      have e3 : d 3 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 2), sq_nonneg (d 3)]
      ext i
      fin_cases i <;> simp [e0, e2, e3]
      linarith
    have hq : ∀ t : ℝ, formInner (m + t • d) (m + t • d) =
        formInner m m + 2 * t * formInner m d + t ^ 2 * formInner d d := fun t => by
      simp [formInner]; ring
    have h1 : 0 ≤ formInner (m + (1 : ℝ) • d) (m + (1 : ℝ) • d) := by
      rw [one_smul, hd, add_sub_cancel]
      exact formInner_nonneg (hnc k).1 (hnc k).1
    obtain ⟨T, hT1, hT⟩ : ∃ T : ℝ, 1 ≤ T ∧ formInner (m + T • d) (m + T • d) ≤ 0 := by
      refine ⟨max 1 ((|formInner m m| + 2 * |formInner m d|) / -formInner d d), le_max_left _ _,
        ?_⟩
      set T := max 1 ((|formInner m m| + 2 * |formInner m d|) / -formInner d d)
      have hT1 : 1 ≤ T := le_max_left _ _
      have hT2 : |formInner m m| + 2 * |formInner m d| ≤ T * -formInner d d :=
        (div_le_iff₀ (neg_pos.2 hneg)).1 (le_max_right 1
          ((|formInner m m| + 2 * |formInner m d|) / -formInner d d))
      rw [hq]
      have hT0 : 0 < T := lt_of_lt_of_le one_pos hT1
      nlinarith [mul_le_mul_of_nonneg_left hT2 hT0.le,
        mul_le_mul_of_nonneg_left (le_abs_self (formInner m d)) hT0.le,
        mul_le_mul_of_nonneg_right hT1 (abs_nonneg (formInner m m)),
        le_abs_self (formInner m m)]
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hT1
      (f := fun t => formInner (m + t • d) (m + t • d))
      (by simp only [formInner]; fun_prop) ⟨hT, h1⟩
    refine ⟨t, ht.1, ?_, ht0⟩
    set x := m + t • d
    have hxtr : x 0 + x 1 = 1 := by
      simp [formTrace] at hmtr
      simp [x]
      linear_combination hmtr + t * hdtr
    simp only [formInner] at ht0
    refine ⟨?_, ?_, by nlinarith, by show 0 < x 0 + x 1; linarith⟩ <;>
      nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  choose t ht htc htn using hexit
  set u : Fin 4 → Fin 4 → ℝ := fun k => m + t k • (n k - m) with hu
  -- the centre and the vertices are combinations of the ideal vertices
  set μ : Fin 4 → ℝ := fun k => (t k)⁻¹ with hμ
  have hμ0 : ∀ k, 0 < μ k := fun k => inv_pos.2 (lt_of_lt_of_le one_pos (ht k))
  have hμ1 : ∀ k, μ k ≤ 1 := fun k => inv_le_one_of_one_le₀ (ht k)
  have hnk : ∀ k, n k = (1 - μ k) • m + μ k • u k := fun k => by
    have : t k ≠ 0 := (lt_of_lt_of_le one_pos (ht k)).ne'
    simp only [hu, hμ, smul_add, smul_smul, inv_mul_cancel₀ this, one_smul, sub_smul]
    abel
  have hMpos : 0 < ∑ l, μ l := Finset.sum_pos (fun l _ => hμ0 l) Finset.univ_nonempty
  have hmu : m = ∑ l, (μ l / ∑ j, μ j) • u l := by
    have h : ∑ l, μ l • u l = (∑ l, μ l) • m := by
      have h4 : (4 : ℝ) • m = ∑ l, n l := by simp [hm, Finset.smul_sum, smul_smul]
      rw [Finset.sum_congr rfl fun l _ => hnk l, Finset.sum_add_distrib, ← Finset.sum_smul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        sub_smul] at h4
      norm_num at h4
      linear_combination (norm := module) -h4
    rw [show ∑ l, (μ l / ∑ j, μ j) • u l = (∑ j, μ j)⁻¹ • ∑ l, μ l • u l by
      rw [Finset.smul_sum]; simp only [smul_smul, div_eq_inv_mul], h, smul_smul,
      inv_mul_cancel₀ hMpos.ne', one_smul]
  have hwk : ∀ k, w k = ∑ l, (formTrace (w k) * ((1 - μ k) * (μ l / ∑ j, μ j) +
      if l = k then μ k else 0)) • u l := fun k => by
    have h := hnk k
    conv_rhs at h => rw [hmu, Finset.smul_sum]
    have e : w k = formTrace (w k) • n k := by
      simp [hn, normalizeForm, smul_smul, mul_inv_cancel₀ (hw k).2.2.2.ne']
    conv_lhs => rw [e, h, smul_add, Finset.smul_sum]
    simp [smul_smul, mul_add, add_smul, Finset.sum_add_distrib, ite_smul, mul_ite]
  refine ⟨u, htc, htn, fun h => hdet ?_, ?_⟩
  · have hrow : Matrix.of w = (Matrix.of fun k l => formTrace (w k) *
        ((1 - μ k) * (μ l / ∑ j, μ j) + if l = k then μ k else 0)) * Matrix.of u := by
      ext k i
      rw [Matrix.mul_apply]
      simpa [Finset.sum_apply] using congrFun (hwk k) i
    rw [hrow, Matrix.det_mul, h, mul_zero]
  · rintro x ⟨s, hs, rfl⟩
    refine ⟨fun l => ∑ k, s k * (formTrace (w k) * ((1 - μ k) * (μ l / ∑ j, μ j) +
      if l = k then μ k else 0)), fun l => ?_, ?_⟩
    · refine Finset.sum_pos' (fun k _ => mul_nonneg (hs k).le (mul_nonneg (hw k).2.2.2.le ?_)) ⟨l,
        Finset.mem_univ l, mul_pos (hs l) (mul_pos (hw l).2.2.2 ?_)⟩
      · exact add_nonneg (mul_nonneg (sub_nonneg.2 (hμ1 k)) (div_pos (hμ0 l) hMpos).le) (by
          split_ifs <;> [exact (hμ0 k).le; exact le_rfl])
      · rw [if_pos rfl]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.2 (hμ1 l)) (div_pos (hμ0 l) hMpos).le) (hμ0 l)
    · simp only [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.smul_sum]
      congr 1
      conv_rhs => rw [hwk k]
      simp only [mul_smul]

/-- The signed volumes of straight simplices are bounded. -/
theorem exists_abs_straightVolume_le : ∃ S : ℝ, 0 < S ∧
    ∀ w : Fin 4 → Fin 4 → ℝ, (∀ k, IsConeForm (w k)) → |straightVolume w| ≤ S := by
  obtain ⟨S, hS, hle⟩ := exists_volume_posCone_le_of_null
  refine ⟨2 * S + 1, by linarith, fun w hw => ?_⟩
  rw [straightVolume_eq_det_mul hw, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  by_cases hdet : (Matrix.of w).det = 0
  · simp [hdet]
    linarith
  obtain ⟨u, hu, hnull, hudet, hsub⟩ := exists_null_posCone_subset hw hdet
  have h := ENNReal.toReal_le_of_le_ofReal hS
    ((measure_mono (inter_subset_inter_left belowShell hsub)).trans (hle u hu hnull hudet))
  rw [volume_posCone_inter_belowShell hw hdet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at h
  have e : |gramVolume (formGram w)| = (volume (gramBody (formGram w))).toReal :=
    abs_of_nonneg measureReal_nonneg
  rw [e, mul_assoc]
  linarith

end Canon.UpperHalfSpace3

end
