import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient

/-!
# Cyclic groups of isometries have infinite covolume

A set that meets every orbit of a cyclic group of isometries of hyperbolic three-space has
infinite measure, when the square of the generator has no fixed point or is the identity.
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3

/-- A set whose translates under the powers of `e` are disjoint is no larger than a set that
meets every orbit. -/
theorem measure_le_of_zpow (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {D A : Set UpperHalfSpace3}
    (hD : MeasurableSet D) (hA : MeasurableSet A)
    (hdisj : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ D, (e ^ n) x ∉ D) (hcov : ∀ x, ∃ n : ℤ, (e ^ n) x ∈ A) :
    hyperbolicMeasure D ≤ hyperbolicMeasure A := by
  set T : ℤ → Set UpperHalfSpace3 := fun n => ⇑(e ^ (-n)) ⁻¹' D ∩ A with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n =>
    (hD.preimage (e ^ (-n)).continuous.measurable).inter hA
  calc hyperbolicMeasure D ≤ hyperbolicMeasure (⋃ n : ℤ, ⇑(e ^ n) ⁻¹' T n) := by
        refine measure_mono fun x hx => ?_
        obtain ⟨n, hn⟩ := hcov x
        refine mem_iUnion.2 ⟨n, ?_, hn⟩
        change (e ^ (-n) * e ^ n) x ∈ D
        rwa [← zpow_add, neg_add_cancel, zpow_zero]
    _ ≤ ∑' n, hyperbolicMeasure (⇑(e ^ n) ⁻¹' T n) := measure_iUnion_le _
    _ = ∑' n, hyperbolicMeasure (T n) := by
        simp_rw [(measurePreserving_isometryEquiv _).measure_preimage (hTm _).nullMeasurableSet]
    _ = hyperbolicMeasure (⋃ n, T n) := by
        refine (measure_iUnion (fun m n hmn => ?_) hTm).symm
        refine Set.disjoint_left.2 fun x hm hn => hdisj (m - n) (sub_ne_zero.2 hmn) _ hm.1 ?_
        change (e ^ (m - n) * e ^ (-m)) x ∈ D
        rw [← zpow_add, show m - n + -m = -n by ring]
        exact hn.1
    _ ≤ hyperbolicMeasure A := measure_mono (iUnion_subset fun _ => inter_subset_right)

/-- A region containing infinitely many disjoint translates of a set of positive measure has
infinite measure. -/
theorem measure_eq_top_of_translates {D B : Set UpperHalfSpace3} (w : ℂ) (hB : MeasurableSet B)
    (hpos : hyperbolicMeasure B ≠ 0)
    (hdisj : Pairwise fun j k : ℕ => Disjoint
      (toIsometryEquiv (translationMatrix (j * w)) ⁻¹' B)
      (toIsometryEquiv (translationMatrix (k * w)) ⁻¹' B))
    (hsub : ∀ k : ℕ, toIsometryEquiv (translationMatrix (k * w)) ⁻¹' B ⊆ D) :
    hyperbolicMeasure D = ⊤ := by
  refine top_le_iff.1 (le_trans ?_ (measure_mono (iUnion_subset hsub)))
  rw [measure_iUnion hdisj fun k => hB.preimage (IsometryEquiv.continuous _).measurable]
  simp_rw [(measurePreserving_isometryEquiv _).measure_preimage hB.nullMeasurableSet]
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hpos]

theorem hyperbolicMeasure_strip :
    hyperbolicMeasure {p : UpperHalfSpace3 | p.base.re ∈ Ico 0 1} = ⊤ := by
  refine measure_eq_top_of_translates Complex.I (B := cuspBox 0 (1 / 2) 0 (1 / 2) 1)
    (isClosed_cuspBox _ _ _ _ _).measurableSet ?_ (fun j k hjk => ?_) fun k x hx => ?_
  · rw [hyperbolicMeasure_cuspBox one_pos]
    norm_num
  · refine Set.disjoint_left.2 fun x hj hk => hjk ?_
    simp [cuspBox, toIsometryEquiv_apply] at hj hk
    have h1 : (j : ℝ) < k + 1 := by linarith [hj.2.1, hk.2.1]
    have h2 : (k : ℝ) < j + 1 := by linarith [hj.2.1, hk.2.1]
    norm_cast at h1 h2
    omega
  · simp [cuspBox, toIsometryEquiv_apply] at hx
    exact ⟨hx.1.1, lt_of_le_of_lt hx.1.2 (by norm_num)⟩

theorem hyperbolicMeasure_band {h₁ h₂ : ℝ} (h0 : 0 < h₁) (h : h₁ < h₂) :
    hyperbolicMeasure {p : UpperHalfSpace3 | p.height ∈ Ico h₁ h₂} = ⊤ := by
  refine measure_eq_top_of_translates 1
    (B := cuspBox 0 (1 / 2) 0 1 h₁ \ cuspBox 0 (1 / 2) 0 1 h₂)
    ((isClosed_cuspBox _ _ _ _ _).measurableSet.diff (isClosed_cuspBox _ _ _ _ _).measurableSet)
    ?_ (fun j k hjk => ?_) fun k x hx => ?_
  · intro hzero
    have hle := le_measure_sdiff (μ := hyperbolicMeasure) (s₁ := cuspBox 0 (1 / 2) 0 1 h₁)
      (s₂ := cuspBox 0 (1 / 2) 0 1 h₂)
    rw [hzero, le_zero_iff, tsub_eq_zero_iff_le, hyperbolicMeasure_cuspBox h0,
      hyperbolicMeasure_cuspBox (h0.trans h)] at hle
    simp only [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 2 - 0 by norm_num)] at hle
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    have h3 : (2 * h₁ ^ 2)⁻¹ ≤ (2 * h₂ ^ 2)⁻¹ := by linarith
    rw [inv_le_inv₀ (by positivity) (by nlinarith)] at h3
    nlinarith
  · refine Set.disjoint_left.2 fun x hj hk => hjk ?_
    simp [cuspBox, toIsometryEquiv_apply] at hj hk
    have h1 : (j : ℝ) < k + 1 := by linarith [hj.1.1, hk.1.1]
    have h2 : (k : ℝ) < j + 1 := by linarith [hj.1.1, hk.1.1]
    norm_cast at h1 h2
    omega
  · simp [cuspBox, toIsometryEquiv_apply] at hx
    exact ⟨hx.1.2.2, hx.2 hx.1.1.1 hx.1.1.2 hx.1.2.1.1 hx.1.2.1.2⟩

theorem measure_eq_top_of_translation {A : Set UpperHalfSpace3} (hA : MeasurableSet A)
    (hcov : ∀ x, ∃ n : ℤ, (toIsometryEquiv (translationMatrix 1) ^ n) x ∈ A) :
    hyperbolicMeasure A = ⊤ := by
  have hpow : ∀ (n : ℤ) p, ((toIsometryEquiv (translationMatrix 1) ^ n) p).base.re =
      p.base.re + n := fun n p => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one, ← (Commute.self_zpow _ _).eq]
      change (toIsometryEquiv (translationMatrix 1) (_)).base.re = _
      rw [toIsometryEquiv_apply, translationMatrix_smul_base, Complex.add_re]
      erw [ih]
      push_cast
      simp
      ring
    | pred k ih =>
      set q := (toIsometryEquiv (translationMatrix 1) ^ (-(k : ℤ) - 1)) p with hq
      have h : toIsometryEquiv (translationMatrix 1) q =
          (toIsometryEquiv (translationMatrix 1) ^ (-(k : ℤ))) p := by
        change (toIsometryEquiv (translationMatrix 1) *
          toIsometryEquiv (translationMatrix 1) ^ (-(k : ℤ) - 1)) p = _
        rw [(Commute.self_zpow _ _).eq, ← zpow_add_one, sub_add_cancel]
      rw [toIsometryEquiv_apply] at h
      have h' := congrArg (fun r : UpperHalfSpace3 => r.base.re) h
      simp only [translationMatrix_smul_base, Complex.add_re, Complex.one_re, ih] at h'
      push_cast
      push_cast at h'
      linarith
  refine top_le_iff.1 (hyperbolicMeasure_strip ▸ measure_le_of_zpow _ ?_ hA ?_ hcov)
  · exact measurableSet_Ico.preimage (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
      continuous_toEuclidean).measurable)
  · intro n hn x ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
    rw [hpow] at hy0 hy1
    have h1 : (n : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < n := by linarith
    norm_cast at h1
    have h2' : (-1 : ℤ) < n := by exact_mod_cast h2
    omega

theorem measure_eq_top_of_dilation {a : ℂˣ} (ha : Complex.normSq a ≠ 1) {A : Set UpperHalfSpace3}
    (hA : MeasurableSet A)
    (hcov : ∀ x, ∃ n : ℤ, (toIsometryEquiv (dilationMatrix a) ^ n) x ∈ A) :
    hyperbolicMeasure A = ⊤ := by
  have hr0 : 0 < Complex.normSq a := Complex.normSq_pos.2 a.ne_zero
  set r := Complex.normSq a with hr
  have hpow : ∀ (n : ℤ) p, ((toIsometryEquiv (dilationMatrix a) ^ n) p).height =
      r ^ n * p.height := fun n p => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one, ← (Commute.self_zpow _ _).eq, zpow_add_one₀ hr0.ne']
      change (toIsometryEquiv (dilationMatrix a) (_)).height = _
      rw [toIsometryEquiv_apply, dilationMatrix_smul_height]
      erw [ih]
      ring
    | pred k ih =>
      set q := (toIsometryEquiv (dilationMatrix a) ^ (-(k : ℤ) - 1)) p with hq
      have h : toIsometryEquiv (dilationMatrix a) q =
          (toIsometryEquiv (dilationMatrix a) ^ (-(k : ℤ))) p := by
        change (toIsometryEquiv (dilationMatrix a) *
          toIsometryEquiv (dilationMatrix a) ^ (-(k : ℤ) - 1)) p = _
        rw [(Commute.self_zpow _ _).eq, ← zpow_add_one, sub_add_cancel]
      rw [toIsometryEquiv_apply] at h
      have h' := congrArg UpperHalfSpace3.height h
      rw [dilationMatrix_smul_height, ih, ← hr] at h'
      rw [zpow_sub_one₀ hr0.ne']
      field_simp
      linarith
  have key : ∀ h₁ h₂ : ℝ, 0 < h₁ → h₁ < h₂ →
      (∀ (n : ℤ) t, n ≠ 0 → t ∈ Ico h₁ h₂ → r ^ n * t ∉ Ico h₁ h₂) →
      hyperbolicMeasure A = ⊤ := fun h₁ h₂ h0 h hdisj =>
    top_le_iff.1 (hyperbolicMeasure_band h0 h ▸ measure_le_of_zpow _
      (measurableSet_Ico.preimage continuous_height.measurable) hA
      (fun n hn x hx hx' => hdisj n x.height hn hx (hpow n x ▸ hx')) hcov)
  rcases lt_or_gt_of_ne ha with h | h
  · refine key r 1 hr0 h fun n t hn ⟨ht0, ht1⟩ ⟨hy0, hy1⟩ => ?_
    rcases lt_or_gt_of_ne hn with hn | hn
    · have : r⁻¹ ≤ r ^ n := by
        rw [← zpow_neg_one]; exact zpow_le_zpow_right_of_le_one₀ hr0 h.le (by omega)
      have h2 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
      nlinarith [mul_le_mul this ht0 hr0.le (zpow_pos hr0 n).le]
    · have : r ^ n ≤ r := by
        nth_rw 2 [← zpow_one r]; exact zpow_le_zpow_right_of_le_one₀ hr0 h.le (by omega)
      nlinarith [mul_lt_mul_of_pos_left ht1 hr0, mul_le_mul_of_nonneg_right this (hr0.le.trans ht0)]
  · refine key 1 r one_pos h fun n t hn ⟨ht0, ht1⟩ ⟨hy0, hy1⟩ => ?_
    rcases lt_or_gt_of_ne hn with hn | hn
    · have : r ^ n ≤ r⁻¹ := by
        rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ h.le (by omega)
      have h2 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
      nlinarith [mul_lt_mul_of_pos_left ht1 (inv_pos.2 hr0),
        mul_le_mul_of_nonneg_right this (zero_le_one.trans ht0)]
    · have : r ≤ r ^ n := by
        nth_rw 1 [← zpow_one r]; exact zpow_le_zpow_right₀ h.le (by omega)
      nlinarith [mul_le_mul this ht0 zero_le_one (zpow_pos hr0 n).le]

theorem measure_eq_top_of_conj {k e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (key : ∀ A : Set UpperHalfSpace3, MeasurableSet A →
      (∀ x, ∃ n : ℤ, ((k * e * k⁻¹) ^ n) x ∈ A) → hyperbolicMeasure A = ⊤)
    {A : Set UpperHalfSpace3} (hA : MeasurableSet A) (hcov : ∀ x, ∃ n : ℤ, (e ^ n) x ∈ A) :
    hyperbolicMeasure A = ⊤ := by
  have hm := (k⁻¹).continuous.measurable
  rw [← (measurePreserving_isometryEquiv k⁻¹).measure_preimage hA.nullMeasurableSet]
  refine key _ (hA.preimage hm) fun x => ?_
  obtain ⟨n, hn⟩ := hcov (k⁻¹ x)
  refine ⟨n, ?_⟩
  change (k⁻¹ * (k * e * k⁻¹) ^ n) x ∈ A
  rwa [conj_zpow, ← mul_assoc, inv_mul_cancel_left]

theorem measure_eq_top_of_triangular {g : SL(2, ℂ)} (hg : g 1 0 = 0)
    (hfree : toIsometryEquiv g = 1 ∨ ∀ p : UpperHalfSpace3, g • p ≠ p)
    {A : Set UpperHalfSpace3} (hA : MeasurableSet A)
    (hcov : ∀ x, ∃ n : ℤ, (toIsometryEquiv g ^ n) x ∈ A) : hyperbolicMeasure A = ⊤ := by
  rcases hfree with h1 | hfree
  · have : A = univ := eq_univ_of_forall fun x => by
      obtain ⟨n, hn⟩ := hcov x
      rwa [h1, one_zpow] at hn
    rw [this]
    exact top_le_iff.1 ((hyperbolicMeasure_strip).symm.le.trans (measure_mono (subset_univ _)))
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, hg] at hdet
  have ha : g 0 0 ≠ 0 := fun h => by simp [h] at hdet
  set a := Units.mk0 _ ha
  have hd : g 1 1 = ((a⁻¹ : ℂˣ) : ℂ) := by
    simp [a]; field_simp; linear_combination hdet
  by_cases hsq : g 0 0 * g 0 0 = 1
  · have hb : g 0 1 ≠ 0 := fun hb => by
      refine hfree default ((smul_default_iff g).2 ?_)
      have hd' : g 1 1 = g 0 0 := by linear_combination g 0 0 * hdet - g 1 1 * hsq
      have hns : g 0 0 * conj (g 0 0) = 1 := by
        rcases mul_self_eq_one_iff.1 hsq with h | h <;> simp [h]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hb, hg, hd', hns]
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) (g 0 1 / g 0 0)⁻¹ two_pos
    have hs0 : s ≠ 0 := fun h => by
      rw [h, zero_pow two_ne_zero] at hs
      exact inv_ne_zero (div_ne_zero hb ha) hs.symm
    refine measure_eq_top_of_conj (k := toIsometryEquiv (dilationMatrix (Units.mk0 s hs0)))
      ?_ hA hcov
    have hconj : toIsometryEquiv (dilationMatrix (Units.mk0 s hs0)) * toIsometryEquiv g *
        (toIsometryEquiv (dilationMatrix (Units.mk0 s hs0)))⁻¹ =
        toIsometryEquiv (translationMatrix 1) := by
      rw [mul_inv_eq_iff_eq_mul]
      refine IsometryEquiv.ext fun p => ?_
      change dilationMatrix _ • g • p = translationMatrix 1 • dilationMatrix _ • p
      have hgp : g • p = ⟨p.base + g 0 1 / g 0 0, p.height, p.height_pos⟩ := by
        have hd' : g 1 1 = g 0 0 := by linear_combination g 0 0 * hdet - g 1 1 * hsq
        have hns : g 0 0 * conj (g 0 0) = 1 := by
          rcases mul_self_eq_one_iff.1 hsq with h | h <;> simp [h]
        have hns' : Complex.normSq (g 0 0) = 1 := by
          rw [Complex.mul_conj] at hns; exact_mod_cast hns
        rw [smul_def]
        ext1
        · simp [poincareExtension, heightFactor, hg, hd', hns']
          field_simp
          linear_combination (g 0 0 * p.base + g 0 1) * hns
        · simp [poincareExtension, heightFactor, hg, hd', hns']
      ext1
      · simp [hgp, dilationMatrix_smul_base, mul_add, hs, ha, hb]
      · simp [hgp, dilationMatrix_smul_height]
    rw [hconj]
    exact fun A hA' h => measure_eq_top_of_translation hA' h
  · have hne : g 0 0 - g 1 1 ≠ 0 := fun h => hsq (by linear_combination hdet + g 0 0 * h)
    refine measure_eq_top_of_conj
      (k := toIsometryEquiv (translationMatrix (g 0 1 / (g 0 0 - g 1 1)))) ?_ hA hcov
    have hconj : toIsometryEquiv (translationMatrix (g 0 1 / (g 0 0 - g 1 1))) *
        toIsometryEquiv g * (toIsometryEquiv (translationMatrix (g 0 1 / (g 0 0 - g 1 1))))⁻¹ =
          toIsometryEquiv (dilationMatrix a) := by
      rw [mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul]
      congr 1
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [translationMatrix, dilationMatrix, a, hg, hd, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two]
      have he : g 0 0 ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (by rwa [sq])
      field_simp
      ring
    rw [hconj]
    refine fun A hA' h => measure_eq_top_of_dilation (fun hn => ?_) hA' h
    refine hfree ((translationMatrix (g 0 1 / (g 0 0 - g 1 1)))⁻¹ • (default : UpperHalfSpace3))
      ?_
    have hfix : toIsometryEquiv (dilationMatrix a) default = default := by
      rw [toIsometryEquiv_apply]
      ext1 <;> simp [dilationMatrix_smul_base, dilationMatrix_smul_height, hn, default]
    rw [← hconj] at hfix
    simp only [IsometryEquiv.mul_apply, ← map_inv, toIsometryEquiv_apply] at hfix
    exact eq_inv_smul_iff.2 hfix

/-- A set meeting every orbit of a fixed-point-free Poincaré extension, or of the identity, has
infinite measure. -/
theorem measure_eq_top_of_smul {g : SL(2, ℂ)}
    (hfree : toIsometryEquiv g = 1 ∨ ∀ p : UpperHalfSpace3, g • p ≠ p)
    {A : Set UpperHalfSpace3} (hA : MeasurableSet A)
    (hcov : ∀ x, ∃ n : ℤ, (toIsometryEquiv g ^ n) x ∈ A) : hyperbolicMeasure A = ⊤ := by
  by_cases hc : g 1 0 = 0
  · exact measure_eq_top_of_triangular hc hfree hA hcov
  obtain ⟨z, hz⟩ : ∃ z : ℂ, g 1 0 * (z * z) + (g 1 1 - g 0 0) * z + -g 0 1 = 0 :=
    let ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ)
      (discrim (g 1 0) (g 1 1 - g 0 0) (-g 0 1)) two_pos
    exists_quadratic_eq_zero hc ⟨s, by rw [← hs, sq]⟩
  set h : SL(2, ℂ) := inversionMatrix * translationMatrix (-z)
  refine measure_eq_top_of_conj (k := toIsometryEquiv h) ?_ hA hcov
  rw [← map_inv, ← map_mul, ← map_mul]
  refine fun A hA' => measure_eq_top_of_triangular ?_ ?_ hA'
  · simp only [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    simp [inversionMatrix, translationMatrix, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination hz
  · rcases hfree with h1 | hfree
    · exact Or.inl (by rw [map_mul, map_mul, h1, mul_one, map_inv, mul_inv_cancel])
    · refine Or.inr fun p hp => hfree (h⁻¹ • p) ?_
      rw [mul_smul, mul_smul] at hp
      exact eq_inv_smul_iff.2 hp

theorem conjugation_smul (g : SL(2, ℂ)) (p : UpperHalfSpace3) :
    conjugation (g • p) = Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g • conjugation p := by
  have hN : (conjugation p).heightFactor (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g) =
      p.heightFactor g := by
    simp [heightFactor, conjugation, ← map_mul, ← map_add, Complex.normSq_conj]
  ext1
  · change conj _ = _
    simp only [smul_def, poincareExtension, map_div₀, Complex.conj_ofReal, hN]
    simp [conjugation]
  · simp only [smul_def, poincareExtension, hN]
    rfl

/-- The square of an isometry is a Poincaré extension. -/
theorem exists_sq_eq_toIsometryEquiv (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    ∃ g : SL(2, ℂ), e ^ 2 = toIsometryEquiv g := by
  obtain ⟨g, hg | hg⟩ := exists_eq_smul_or_eq_smul_conjugation e.isometry
  · exact ⟨g * g, IsometryEquiv.ext fun p => by
      rw [sq, toIsometryEquiv_apply, mul_smul, IsometryEquiv.mul_apply, hg, hg]⟩
  · refine ⟨g * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g, IsometryEquiv.ext fun p => ?_⟩
    have hcc : conjugation (conjugation p) = p := by ext1 <;> simp [conjugation]
    rw [sq, toIsometryEquiv_apply, mul_smul, IsometryEquiv.mul_apply, hg, hg, conjugation_smul,
      hcc]

end Canon.UpperHalfSpace3

namespace Canon.IsUniformizingGroup

open UpperHalfSpace3

/-- A cyclic uniformizing group has infinite covolume. -/
theorem not_hasFiniteCovolume_zpowers {X : Type*} [TopologicalSpace X]
    {e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (h : IsUniformizingGroup (Subgroup.zpowers e) X)
    {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain (Subgroup.zpowers e) s hyperbolicMeasure) :
    hyperbolicMeasure s = ⊤ := by
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℂ), e ^ (2 : ℤ) = toIsometryEquiv g := by
    obtain ⟨g, hg⟩ := exists_sq_eq_toIsometryEquiv e
    exact ⟨g, by rw [← hg]; rfl⟩
  have hfree : toIsometryEquiv g = 1 ∨ ∀ p : UpperHalfSpace3, g • p ≠ p := by
    by_cases hone : toIsometryEquiv g = 1
    · exact Or.inl hone
    refine Or.inr fun p hp => hone ?_
    have := h.eq_one_of_smul_eq ⟨toIsometryEquiv g, 2, hg⟩ p hp
    exact congrArg Subtype.val this
  obtain ⟨t, htm, ht⟩ := h.exists_isFundamentalDomain
  have := h.countable
  obtain ⟨t', ht'm, ht'cov, ht'eq⟩ : ∃ t' : Set UpperHalfSpace3, MeasurableSet t' ∧
      (∀ x, ∃ γ : Subgroup.zpowers e, γ • x ∈ t') ∧
      hyperbolicMeasure t' = hyperbolicMeasure s := by
    set N := {x | ∀ γ : Subgroup.zpowers e, γ • x ∉ t}
    have hN : MeasurableSet N := by
      simp only [N, Set.ofPred_forall]
      exact .iInter fun γ => (htm.preimage (measurable_const_smul γ)).compl
    refine ⟨t ∪ N, htm.union hN, fun x => ?_, ?_⟩
    · by_cases hx : x ∈ N
      · exact ⟨1, Or.inr (by rwa [one_smul])⟩
      · simp only [N, mem_ofPred_eq, not_forall, not_not] at hx
        obtain ⟨γ, hγ⟩ := hx
        exact ⟨γ, Or.inl hγ⟩
    · have hN0 : hyperbolicMeasure N = 0 := by
        simpa [N, ae_iff] using ht.ae_covers
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hN0, add_zero, h.measure_eq ht hs]))
        ((h.measure_eq hs ht).le.trans (measure_mono subset_union_left))
  have htop : hyperbolicMeasure (t' ∪ ⇑(e ^ (-1 : ℤ)) ⁻¹' t') = ⊤ := by
    refine measure_eq_top_of_smul hfree
      (ht'm.union (ht'm.preimage (IsometryEquiv.continuous _).measurable)) fun x => ?_
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := ht'cov x
    rw [← hg]
    simp only [← zpow_mul]
    rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact ⟨k, Or.inl hm⟩
    · refine ⟨k + 1, Or.inr ?_⟩
      change (e ^ (-1 : ℤ) * e ^ (2 * (k + 1))) x ∈ t'
      rw [← zpow_add, show -1 + 2 * (k + 1) = 2 * k + 1 by ring]
      exact hm
  have hle := measure_union_le (μ := hyperbolicMeasure) t' (⇑(e ^ (-1 : ℤ)) ⁻¹' t')
  rw [htop, (measurePreserving_isometryEquiv _).measure_preimage ht'm.nullMeasurableSet,
    top_le_iff, ENNReal.add_eq_top, or_self, ht'eq] at hle
  exact hle

end Canon.IsUniformizingGroup
