import Canon.NumberTheory.ModularForms.EichlerShimura.Basic
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Matrix MeasureTheory ModularGroup CongruenceSubgroup
open scoped MatrixGroups UpperHalfPlane ENNReal NNReal Pointwise

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.EichlerShimura.Basic

/-- The Chebyshev-type sequence `u₀ = 0`, `u₁ = 1`, `u_{m+2} = t u_{m+1} - u_m`. -/
def cheb (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 => t * cheb t (m + 1) - cheb t m

lemma cheb_abs_lt (t : ℤ) (ht : 3 ≤ |t|) : ∀ m, |cheb t m| < |cheb t (m + 1)|
  | 0 => by simp [cheb]
  | m + 1 => by
    have ih := cheb_abs_lt t ht m
    have h1 : |t * cheb t (m + 1)| ≤ |cheb t (m + 2)| + |cheb t m| := by
      have : t * cheb t (m + 1) = cheb t (m + 2) + cheb t m := by simp [cheb]
      rw [this]; exact abs_add_le _ _
    rw [abs_mul] at h1
    have h0 := abs_nonneg (cheb t m)
    nlinarith

lemma cheb_two : ∀ m, cheb 2 m = m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by simp only [cheb, cheb_two (m + 1), cheb_two m]; push_cast; ring

/-- Cayley–Hamilton in `SL(2, ℤ)`: `M² = t M - 1`. -/
lemma sq_eq (g : SL(2, ℤ)) :
    (g : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = (trace (g : Matrix (Fin 2) (Fin 2) ℤ)) •
      (g : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
  have hd := g.det_coe
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] <;> simp <;> linarith

lemma pow_eq (g : SL(2, ℤ)) : ∀ m : ℕ,
    (g : Matrix (Fin 2) (Fin 2) ℤ) ^ (m + 1) =
      cheb (trace (g : Matrix (Fin 2) (Fin 2) ℤ)) (m + 1) • (g : Matrix (Fin 2) (Fin 2) ℤ) -
        cheb (trace (g : Matrix (Fin 2) (Fin 2) ℤ)) m • 1
  | 0 => by simp [cheb]
  | m + 1 => by
    rw [pow_succ, pow_eq g m, sub_mul, smul_mul_assoc, smul_mul_assoc, ← sq, sq_eq, one_mul]
    change _ = (trace (g : Matrix (Fin 2) (Fin 2) ℤ) * cheb _ (m + 1) - cheb _ m) • _ - _
    simp only [smul_sub, sub_smul, smul_smul, mul_comm]
    abel

/-- A finite-order element of `Γ(3)` is `1`. -/
theorem eq_one_of_mem_gamma_three {g : SL(2, ℤ)} (hg : g ∈ Gamma 3) {n : ℕ} (hn : 0 < n)
    (hgn : g ^ n = 1) : g = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Gamma_mem] at hg
  obtain ⟨ha, hb, hc, hd⟩ := hg
  have hdet := g.det_coe
  rw [det_fin_two] at hdet
  have hpow : (g : Matrix (Fin 2) (Fin 2) ℤ) ^ (m + 1) = 1 := by
    simpa using congrArg (fun A : SL(2, ℤ) => (A : Matrix (Fin 2) (Fin 2) ℤ)) hgn
  set M := (g : Matrix (Fin 2) (Fin 2) ℤ) with hM
  rw [pow_eq] at hpow
  set t := trace M with ht
  have htr : t = M 0 0 + M 1 1 := by rw [ht, trace_fin_two]
  obtain ⟨x, hx⟩ : (3 : ℤ) ∣ M 0 0 - 1 := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ 3).1
    (by simpa using ha.symm)
  obtain ⟨y, hy⟩ : (3 : ℤ) ∣ M 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hb
  obtain ⟨z, hz⟩ : (3 : ℤ) ∣ M 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hc
  obtain ⟨w, hw⟩ : (3 : ℤ) ∣ M 1 1 - 1 := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ 3).1
    (by simpa using hd.symm)
  have e00 := congrFun (congrFun hpow 0) 0
  have e01 := congrFun (congrFun hpow 0) 1
  have e10 := congrFun (congrFun hpow 1) 0
  have e11 := congrFun (congrFun hpow 1) 1
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
    one_apply_ne (by decide : (0 : Fin 2) ≠ 1), one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, sub_zero]
    at e00 e01 e10 e11
  by_cases h3 : 3 ≤ |t|
  ·
    have hlt := cheb_abs_lt t h3 m
    have hne : cheb t (m + 1) ≠ 0 := fun h => by
      rw [h, abs_zero] at hlt; exact absurd hlt (not_lt.2 (abs_nonneg _))
    have hb0 : M 0 1 = 0 := (mul_eq_zero.1 e01).resolve_left hne
    have hc0 : M 1 0 = 0 := (mul_eq_zero.1 e10).resolve_left hne
    have had : M 0 0 = M 1 1 := mul_left_cancel₀ hne (by linarith)
    rw [hb0, hc0, had] at hdet
    rw [had] at htr
    have : M 1 1 = 1 ∨ M 1 1 = -1 := by
      have : M 1 1 * M 1 1 = 1 := by linarith
      exact Int.eq_one_or_neg_one_of_mul_eq_one this
    rcases this with h | h <;> rw [h] at htr <;> rw [htr] at h3 <;> norm_num at h3
  · push Not at h3
    rw [abs_lt] at h3
    have htmod : t = 2 ∨ t = -1 := by omega
    rcases htmod with h2 | h2
    · simp only [h2, cheb_two] at e00 e01 e10 e11
      have hm : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      ext i j
      fin_cases i <;> fin_cases j
      · change M 0 0 = 1
        push_cast at e00 hm
        have : ((m : ℤ) + 1) * (M 0 0 - 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_left hm]
      · simpa using (mul_eq_zero.1 e01).resolve_left hm
      · simpa using (mul_eq_zero.1 e10).resolve_left hm
      · change M 1 1 = 1
        push_cast at e11 hm
        have : ((m : ℤ) + 1) * (M 1 1 - 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_left hm]
    ·
      exfalso
      have ha' : M 0 0 = 1 + 3 * x := by linarith
      have hd' : M 1 1 = 1 + 3 * w := by linarith
      rw [ha', hd', hy, hz] at hdet
      rw [ha', hd'] at htr
      have hxw : x + w = -1 := by omega
      have : 9 * (x * w - y * z) = 3 := by nlinarith
      omega

/-- The principal congruence subgroup `Γ(3)`, as a subgroup of `SL(2, ℝ)`. -/
def gammaThree : Subgroup SL(2, ℝ) :=
  (Gamma 3).map (SpecialLinearGroup.map (Int.castRingHom ℝ))

lemma map_int_injective :
    Function.Injective (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)) := by
  intro a b h
  ext i j
  have := congrArg (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ) i j) h
  simpa using this

lemma map_int_smul (g : SL(2, ℤ)) (z : ℍ) :
    SpecialLinearGroup.map (Int.castRingHom ℝ) g • z = g • z := by
  change (SpecialLinearGroup.mapGL ℝ (SpecialLinearGroup.map (Int.castRingHom ℝ) g)) • z =
    (SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) • z
  congr 1

instance : DiscreteTopology gammaThree := by
  have h : gammaThree ≤ (SpecialLinearGroup.map (Int.castRingHom ℝ)).range :=
    Subgroup.map_le_range _ _
  exact DiscreteTopology.of_continuous_injective
    (f := Subgroup.inclusion h) (continuous_subtype_val.subtype_mk _)
    (Subgroup.inclusion_injective h)

theorem gammaThree_eq_one_of_isOfFinOrder : ∀ γ ∈ gammaThree, IsOfFinOrder γ → γ = 1 := by
  rintro _ ⟨g, hg, rfl⟩ hfin
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  rw [← map_pow, ← map_one (SpecialLinearGroup.map (Int.castRingHom ℝ))] at hgn
  rw [eq_one_of_mem_gamma_three hg hn (map_int_injective hgn), map_one]

lemma continuous_int_smul (g : SL(2, ℤ)) : Continuous fun z : ℍ => g • z :=
  continuous_const_smul (SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ)

lemma volume_int_smul (g : SL(2, ℤ)) (s : Set ℍ) : volume (g • s) = volume s :=
  measure_smul (μ := volume) (SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) s

instance countable_sl2z : Countable (SL(2, ℤ)) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Subtype.countable

instance : Countable gammaThree := by
  exact (MonoidHom.subgroupMap_surjective _ (Gamma 3)).countable

instance : MeasurableConstSMul gammaThree ℍ :=
  ⟨fun γ => (continuous_const_smul
    (SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)) : GL (Fin 2) ℝ)).measurable⟩

instance : SMulInvariantMeasure gammaThree ℍ volume :=
  ⟨fun γ _ hs => SMulInvariantMeasure.measure_preimage_smul
    (SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)) : GL (Fin 2) ℝ) hs⟩

lemma gammaThree_smul (g : SL(2, ℤ)) (hg : g ∈ Gamma 3) (z : ℍ) :
    (⟨_, Subgroup.mem_map_of_mem _ hg⟩ : gammaThree) • z = g • z :=
  map_int_smul g z

lemma volume_eq_zero_of_coe {s : Set ℍ} (h : volume ((↑) '' s : Set ℂ) = 0) : volume s = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral, Measure.restrict_eq_zero.2 h, lintegral_zero_measure]

lemma volume_re_eq (a : ℝ) : volume {z : ℂ | z.re = a} = 0 := by
  have he : {z : ℂ | z.re = a} = Complex.measurableEquivRealProd ⁻¹' ({a} ×ˢ Set.univ) := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

lemma volume_fd_diff_fdo : volume (fd \ fdo) = 0 := by
  refine volume_eq_zero_of_coe (measure_mono_null ?_ (measure_union_null
    (Measure.addHaar_sphere volume (0 : ℂ) 1) (measure_union_null (volume_re_eq (1 / 2))
      (volume_re_eq (-(1 / 2))))))
  rintro _ ⟨z, ⟨⟨h1, h2⟩, hz⟩, rfl⟩
  simp only [fdo, Set.mem_ofPred_eq, not_and_or, not_lt] at hz
  rcases hz with hz | hz
  · left
    have : Complex.normSq (z : ℂ) = 1 := le_antisymm hz h1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, this, Real.sqrt_one]
  · right
    have : |z.re| = 1 / 2 := le_antisymm h2 hz
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 this with h | h
    · left; exact h
    · right; exact h

lemma lintegral_Ioi_lt_top :
    ∫⁻ y in Set.Ioi (1 / 2 : ℝ), ((1 / ‖y‖₊) ^ 2 : ℝ≥0) < ∞ := by
  have hint := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_)
    hint.lintegral_lt_top
  have hy : (0 : ℝ) < y := lt_trans (by norm_num) hy
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  push_cast
  rw [Real.norm_of_nonneg hy.le, Real.rpow_neg hy.le, Real.rpow_two, one_div, inv_pow]

lemma volume_fdo_lt_top : volume fdo < ∞ := by
  let S : Set ℂ := Complex.measurableEquivRealProd ⁻¹'
    (Set.Icc (-(1 / 2)) (1 / 2) ×ˢ Set.Ioi (1 / 2))
  have hsub : ((↑) '' fdo : Set ℂ) ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := abs_two_mul_re_lt_one_of_mem_fdo hz
    have h2 := three_lt_four_mul_im_sq_of_mem_fdo hz
    have h3 := z.im_pos
    rw [abs_lt] at h1
    change ((z : ℂ).re, (z : ℂ).im) ∈ Set.Icc _ _ ×ˢ Set.Ioi _
    simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Ioi, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
  have hS : MeasurableSet (Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Ioi (1 / 2 : ℝ)) :=
    measurableSet_Icc.prod measurableSet_Ioi
  change ∫⁻ x in S, (fun p : ℝ × ℝ => (((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞))
    (Complex.measurableEquivRealProd x) < ∞
  rw [Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage hS
    (f := fun p : ℝ × ℝ => (((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) (by fun_prop)]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have := lintegral_prod_mul (μ := volume.restrict (Set.Icc (-(1 / 2) : ℝ) (1 / 2)))
    (ν := volume.restrict (Set.Ioi (1 / 2 : ℝ))) (f := fun _ => 1)
    (g := fun y : ℝ => (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) aemeasurable_const (by fun_prop)
  simp only [one_mul] at this
  rw [this]
  refine ENNReal.mul_lt_top ?_ lintegral_Ioi_lt_top
  simp

/-- `±Γ(3)`. -/
def pmGamma : Subgroup SL(2, ℤ) where
  carrier := {g | g ∈ Gamma 3 ∨ -g ∈ Gamma 3}
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (mul_mem ha hb)
    · exact Or.inr (by rw [← mul_neg]; exact mul_mem ha hb)
    · exact Or.inr (by rw [← neg_mul]; exact mul_mem ha hb)
    · exact Or.inl (by rw [← neg_mul_neg]; exact mul_mem ha hb)
  one_mem' := Or.inl (one_mem _)
  inv_mem' := by
    rintro g (hg | hg)
    · exact Or.inl (inv_mem hg)
    · exact Or.inr (by simpa using inv_mem hg)

instance : pmGamma.FiniteIndex := Subgroup.finiteIndex_of_le fun _ hg => Or.inl hg

/-- The fundamental domain `⋃ₛ s⁻¹ 𝒟ᵒ` of `Γ(3)`, `s` over representatives of `SL(2, ℤ) / ±Γ(3)`. -/
def domain : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ pmGamma, (q.out)⁻¹ • fdo

lemma isOpen_domain : IsOpen domain := by
  refine isOpen_iUnion fun q => ?_
  rw [← Set.preimage_smul]
  exact isOpen_fdo.preimage (continuous_int_smul _)

lemma volume_domain_lt_top : volume domain < ∞ := by
  have : Fintype (SL(2, ℤ) ⧸ pmGamma) := Fintype.ofFinite _
  refine lt_of_le_of_lt (measure_iUnion_fintype_le _ _) (ENNReal.sum_lt_top.2 fun q _ => ?_)
  rw [volume_int_smul]
  exact volume_fdo_lt_top

lemma neg_one_notMem_gamma_three : (-1 : SL(2, ℤ)) ∉ Gamma 3 := by
  rw [Gamma_mem]
  simp only [SpecialLinearGroup.coe_neg, neg_apply]
  intro h
  have := h.1
  revert this
  decide

theorem isFundamentalDomain : IsFundamentalDomain gammaThree domain volume where
  nullMeasurableSet := isOpen_domain.measurableSet.nullMeasurableSet
  ae_covers := by
    have hnull : volume {x : ℍ | ∀ g : SL(2, ℤ), g • x ∉ fdo} = 0 := by
      refine measure_mono_null (t := ⋃ g : SL(2, ℤ), g⁻¹ • (fd \ fdo)) ?_
        (measure_iUnion_null fun g => by rw [volume_int_smul]; exact volume_fd_diff_fdo)
      intro x hx
      obtain ⟨g, hg⟩ := exists_smul_mem_fd x
      exact Set.mem_iUnion.2 ⟨g, Set.mem_smul_set_iff_inv_smul_mem.2 (by
        rw [inv_inv]; exact ⟨hg, hx g⟩)⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    simp only [not_forall, not_not] at hx
    obtain ⟨g, hg⟩ := hx
    obtain ⟨⟨h, hh⟩, hq⟩ := QuotientGroup.mk_out_eq_mul pmGamma g
    have key : ∀ γ₀ ∈ Gamma 3, (g * h * γ₀) • x = g • x →
        ∃ γ : gammaThree, γ • x ∈ domain := fun γ₀ hγ₀ he =>
      ⟨⟨_, Subgroup.mem_map_of_mem _ hγ₀⟩, Set.mem_iUnion.2 ⟨QuotientGroup.mk g,
        Set.mem_smul_set_iff_inv_smul_mem.2 (by
          rw [inv_inv, gammaThree_smul _ hγ₀, hq, ← mul_smul, he]; exact hg)⟩⟩
    rcases hh with hh | hh
    · exact key _ (inv_mem hh) (by rw [mul_inv_cancel_right])
    · refine key _ (inv_mem hh) ?_
      rw [inv_neg, mul_neg, mul_inv_cancel_right, ModularGroup.SL_neg_smul]
  aedisjoint := by
    rintro ⟨_, g₁, hg₁, rfl⟩ ⟨_, g₂, hg₂, rfl⟩ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun z hz₁ hz₂ => hne ?_)
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hz₁ hz₂
    obtain ⟨q₁, hq₁⟩ := Set.mem_iUnion.1 hz₁
    obtain ⟨q₂, hq₂⟩ := Set.mem_iUnion.1 hz₂
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hq₁ hq₂
    have e₁ : (⟨_, Subgroup.mem_map_of_mem _ hg₁⟩ : gammaThree)⁻¹ • z = g₁⁻¹ • z := by
      rw [← gammaThree_smul _ (inv_mem hg₁)]; congr 1; ext1; simp
    have e₂ : (⟨_, Subgroup.mem_map_of_mem _ hg₂⟩ : gammaThree)⁻¹ • z = g₂⁻¹ • z := by
      rw [← gammaThree_smul _ (inv_mem hg₂)]; congr 1; ext1; simp
    rw [e₁, ← mul_smul] at hq₁
    rw [e₂, ← mul_smul] at hq₂
    set a := g₂⁻¹ * g₁ with ha
    have haΓ : a ∈ Gamma 3 := mul_mem (inv_mem hg₂) hg₁
    have hk : (q₂.out * g₂⁻¹ * g₁ * q₁.out⁻¹) • ((q₁.out * g₁⁻¹) • z) = (q₂.out * g₂⁻¹) • z := by
      rw [← mul_smul]; congr 1; group
    rw [← hk] at hq₂
    have hq : ∀ ε : SL(2, ℤ), (ε = 1 ∨ ε = -1) → q₂.out * a = ε * q₁.out → q₁ = q₂ := by
      intro ε hε he
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
      have : q₁.out = ε * (q₂.out * a) := by
        rcases hε with rfl | rfl <;> simp [he]
      rw [this]
      rcases hε with rfl | rfl
      · rw [one_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
        exact Or.inl (inv_mem haΓ)
      · rw [neg_one_mul, inv_neg, neg_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
        exact Or.inr (by rw [neg_neg]; exact inv_mem haΓ)
    rcases eq_one_or_neg_one_of_mem_fdo_mem_fdo hq₁ hq₂ with h | h
    · have he : q₂.out * a = 1 * q₁.out := by
        rw [one_mul, ← mul_inv_eq_one, ha, ← mul_assoc]; exact h
      obtain rfl := hq 1 (Or.inl rfl) he
      rw [one_mul, mul_eq_left] at he
      rw [ha, inv_mul_eq_one] at he
      subst he; rfl
    · have he : q₂.out * a = -1 * q₁.out := by
        rw [← mul_inv_eq_iff_eq_mul, ha, ← mul_assoc]; exact h
      obtain rfl := hq (-1) (Or.inr rfl) he
      rw [neg_one_mul, ← mul_neg_one, mul_right_inj] at he
      exact absurd (he ▸ haΓ) neg_one_notMem_gamma_three

/-- `Γ(3)`, the principal congruence subgroup of level `3`, is a torsion-free lattice in
`SL(2, ℝ)`: discrete, torsion-free, with the finite-volume fundamental domain `⋃ₛ s⁻¹ 𝒟ᵒ`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.4). -/
theorem isTorsionFreeLattice_gammaThree : gammaThree.IsTorsionFreeLattice where
  discreteTopology := inferInstance
  eq_one_of_isOfFinOrder := gammaThree_eq_one_of_isOfFinOrder
  hasFundamentalDomain := isFundamentalDomain.hasFundamentalDomain volume
  covolume_ne_top := by
    rw [isFundamentalDomain.covolume_eq_volume]
    exact volume_domain_lt_top.ne

end NT.Witnesses.NumberTheory.ModularForms.EichlerShimura.Basic
