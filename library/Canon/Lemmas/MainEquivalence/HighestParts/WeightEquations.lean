import Canon.Lemmas.MainEquivalence.HighestParts.SubspaceParameters
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Equations of the fixed points of an action with weights

Let the multiplicative group act on an affine space with coordinates of given weights, and let a
closed subset be stable and lie where the coordinates of negative weight vanish. Its points flow to
the fixed points. If the points that flow to the origin have dimension at most `a`, then near the
origin `a` equations cut out the fixed points.

## Main results

* `MainEquivalence.exists_equations_of_weights`
-/

namespace MainEquivalence

open MvPolynomial

variable {k ι : Type*} [Field k] (w : ι → ℤ)

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The weight of an exponent. -/
theorem finsupp_weight_eq_sum [Fintype ι] (d : ι →₀ ℕ) :
    Finsupp.weight w d = ∑ i, (d i : ℤ) * w i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

/-- If only variables of positive weight occur, the weight bounds the exponents. -/
theorem le_finsupp_weight [Finite ι] {d : ι →₀ ℕ} (hd : ∀ i, w i ≤ 0 → d i = 0) (i : ι) :
    (d i : ℤ) ≤ Finsupp.weight w d := by
  have := Fintype.ofFinite ι
  have h (j : ι) : (d j : ℤ) ≤ d j * w j := by
    rcases le_or_gt (w j) 0 with hj | hj
    · simp [hd j hj]
    · exact le_mul_of_one_le_right (Int.natCast_nonneg _) hj
  rw [finsupp_weight_eq_sum]
  exact (h i).trans (Finset.single_le_sum (f := fun j => (d j : ℤ) * w j)
    (fun j _ => (Int.natCast_nonneg _).trans (h j)) (Finset.mem_univ i))

/-- **Equations of the fixed points from weights.** An ideal that is stable under the action and
contains the variables of negative weight needs only `a` more equations near the origin for the
fixed points, if the points that flow to the origin have dimension at most `a`. -/
theorem exists_equations_of_weights [Infinite k] [Finite ι] {I : Ideal (MvPolynomial ι k)}
    (hI : ∀ p ∈ I, ∀ n, weightedHomogeneousComponent w n p ∈ I) (hneg : ∀ i, w i < 0 → X i ∈ I)
    {a : ℕ} (ha : ringKrullDim (MvPolynomial ι k ⧸ I ⊔ Ideal.span (X '' {i | w i ≤ 0})) ≤ a) :
    ∃ f : Fin a → MvPolynomial ι k, (∀ j, f j ∈ I ⊔ Ideal.span (X '' {i | w i ≠ 0})) ∧
      ∃ g : MvPolynomial ι k, constantCoeff g ≠ 0 ∧
        ∀ i, w i ≠ 0 → ∃ n : ℕ, g * X i ^ n ∈ I ⊔ Ideal.span (Set.range f) := by
  classical
  have := Fintype.ofFinite ι
  let 𝒜 := weightedHomogeneousSubmodule k w
  let M : ℕ := ∏ i, max 1 (w i).toNat
  have hM : 0 < M := Finset.prod_pos fun i _ => lt_max_of_lt_left one_pos
  let e (i : ι) : ℕ := M / (w i).toNat
  have he (i : ι) (hi : 0 < w i) : e i * w i = M := by
    have h₁ : (w i).toNat ∣ M := by
      have : max 1 (w i).toNat = (w i).toNat := max_eq_right (by omega)
      exact this ▸ Finset.dvd_prod_of_mem (fun i => max 1 (w i).toNat) (Finset.mem_univ i)
    have h₂ : e i * (w i).toNat = M := Nat.div_mul_cancel h₁
    rw [← h₂, Nat.cast_mul, Int.toNat_of_nonneg hi.le]
  let V := Submodule.span k {p : MvPolynomial ι k | ∃ i, 0 < w i ∧ p = X i ^ e i}
  have hV : V ≤ 𝒜 M := Submodule.span_le.2 fun p ⟨i, hi, h⟩ => by
    have := (isWeightedHomogeneous_X k w i).pow (e i)
    rw [nsmul_eq_mul, he i hi] at this
    exact h ▸ this
  let m := RingHom.ker (constantCoeff : MvPolynomial ι k →+* k)
  have hm : m.IsPrime := RingHom.ker_isPrime _
  have hVm : (V : Set (MvPolynomial ι k)) ⊆ m := fun v hv =>
    RingHom.mem_ker.2 (by_contra fun h => by
      have := hV hv h
      rw [map_zero] at this
      exact hM.ne (by exact_mod_cast this))
  obtain ⟨f, hf, h⟩ := exists_parameters_of_ringKrullDim_le hVm ha
  have hI' : I.IsHomogeneous 𝒜 := fun n p hp => by
    have := hI p hp n
    rwa [← weightedDecomposition.decompose'_apply] at this
  have hX (s : Set ι) : (Ideal.span (X '' s : Set (MvPolynomial ι k))).IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 _ fun _ ⟨i, _, h⟩ => ⟨_, h ▸ isWeightedHomogeneous_X k w i⟩
  have hf' : (Ideal.span (Set.range f)).IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 _ fun _ ⟨i, h⟩ => ⟨_, h ▸ hV (hf i)⟩
  have hK' := (hI'.sup (hX {i | w i ≤ 0})).sup hf'
  -- powers of the variables of positive weight
  have hp (i : ι) (hi : 0 < w i) : ∃ n, X i ^ n ∈ (I ⊔ Ideal.span (X '' {i | w i ≤ 0})) ⊔
      Ideal.span (Set.range f) := by
    obtain ⟨g, hg, n, hn⟩ := h (X i ^ e i) (Submodule.subset_span ⟨i, hi, rfl⟩)
    have h₁ := weightedHomogeneousComponent_mem_of_mem k w hK' hn (0 + n • (M : ℤ))
    have h₀ : weightedHomogeneousComponent w (0 + n • (M : ℤ)) (g * (X i ^ e i) ^ n) =
        weightedHomogeneousComponent w 0 g * (X i ^ e i) ^ n := by
      rw [← weightedDecomposition.decompose'_apply, ← weightedDecomposition.decompose'_apply]
      exact DirectSum.coe_decompose_mul_add_of_right_mem 𝒜
        ((hV (Submodule.subset_span ⟨i, hi, rfl⟩)).pow n)
    rw [h₀] at h₁
    have h₂ : weightedHomogeneousComponent w 0 g - C (constantCoeff g) ∈
        Ideal.span (X '' {i | w i ≤ 0}) := by
      refine mem_ideal_span_X_image.2 fun d hd => ?_
      by_contra! hc
      have hd₀ : d ≠ 0 := by
        rintro rfl
        rw [mem_support_iff, coeff_sub, coeff_weightedHomogeneousComponent, map_zero, if_pos rfl,
          coeff_zero_C] at hd
        exact hd (sub_self _)
      rw [mem_support_iff, coeff_sub, coeff_weightedHomogeneousComponent, coeff_C,
        if_neg hd₀.symm, sub_zero] at hd
      have hw : Finsupp.weight w d = 0 := by_contra fun h => hd (if_neg h)
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hd₀
      have := le_finsupp_weight w hc j
      rw [hw] at this
      exact hj (by simpa using this)
    have h₃ : C (constantCoeff g) * (X i ^ e i) ^ n ∈ (I ⊔ Ideal.span (X '' {i | w i ≤ 0})) ⊔
        Ideal.span (Set.range f) := by
      have := Ideal.sub_mem _ h₁ (Ideal.mul_mem_right ((X i ^ e i) ^ n) _
        (Ideal.mem_sup_left (Ideal.mem_sup_right h₂)))
      rwa [← sub_mul, sub_sub_cancel] at this
    have h₄ := Ideal.mul_mem_left _ (C (constantCoeff g)⁻¹) h₃
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (fun h => hg (RingHom.mem_ker.2 h)), C_1, one_mul,
      ← pow_mul] at h₄
    exact ⟨_, h₄⟩
  choose! N hN using hp
  -- polynomials of large weight
  let n₀ : ℕ := ∑ i, N i * (w i).toNat + 1
  have hbig {n : ℤ} (hn : n₀ ≤ n) {p} (hp : IsWeightedHomogeneous w p n) :
      p ∈ (I ⊔ Ideal.span (X '' {i | w i ≤ 0})) ⊔ Ideal.span (Set.range f) := by
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun d hd => ?_
    by_cases hc : ∃ i, w i ≤ 0 ∧ d i ≠ 0
    · refine Ideal.mem_sup_left (Ideal.mem_sup_right (mem_ideal_span_X_image.2 fun d' hd' => ?_))
      obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hd')
      exact hc
    · obtain ⟨i, hi, hi'⟩ : ∃ i, 0 < w i ∧ N i ≤ d i := by
        push Not at hc
        by_contra! h
        have h₁ : Finsupp.weight w d = n := hp (mem_support_iff.1 hd)
        rw [finsupp_weight_eq_sum] at h₁
        have h₂ : (∑ i, (d i : ℤ) * w i) ≤ ∑ i, (N i : ℤ) * (w i).toNat := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases le_or_gt (w i) 0 with hi | hi
          · rw [hc i hi, Nat.cast_zero, zero_mul]
            positivity
          · rw [Int.toNat_of_nonneg hi.le]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h i hi).le) hi.le
        rw [h₁] at h₂
        simp only [n₀] at hn
        push_cast at hn
        omega
      have h₁ : monomial d (coeff d p) = monomial (d - Finsupp.single i (N i)) (coeff d p) *
          X i ^ N i := by
        rw [X_pow_eq_monomial, monomial_mul, mul_one, tsub_add_cancel_of_le]
        exact Finsupp.single_le_iff.2 hi'
      exact h₁ ▸ Ideal.mul_mem_left _ _ (hN i hi)
  -- Nakayama's lemma
  have hr (i : ι) (hi : 0 < w i) : ∃ r : MvPolynomial ι k, constantCoeff r = 1 ∧
      r * X i ^ n₀ ∈ I ⊔ Ideal.span (Set.range f) := by
    let n : ℤ := n₀ • w i
    have hn : n₀ ≤ n := by
      simp only [n, nsmul_eq_mul]
      exact le_mul_of_one_le_right (Int.natCast_nonneg _) hi
    let W := Ideal.span {p : MvPolynomial ι k | IsWeightedHomogeneous w p n}
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (I := Ideal.span (X '' {i | w i = 0})) (N := I ⊔ Ideal.span (Set.range f)) (N' := W)
      (P := (I ⊔ Ideal.span (Set.range f)) ⊔ W) (IsNoetherian.noetherian W) le_sup_right
      (sup_le le_sup_left (Ideal.span_le.2 fun p hp => by
        have h₁ := hbig hn hp
        rw [sup_right_comm] at h₁
        obtain ⟨q, hq, q', hq', h⟩ := Submodule.mem_sup.1 h₁
        have h₂ : p = weightedHomogeneousComponent w n q + weightedHomogeneousComponent w n q' := by
          rw [← map_add, h]
          exact (IsWeightedHomogeneous.weightedHomogeneousComponent_same hp).symm
        rw [SetLike.mem_coe, h₂]
        refine add_mem (Submodule.mem_sup_left (weightedHomogeneousComponent_mem_of_mem k w
          (hI'.sup hf') hq n)) ?_
        rw [(weightedHomogeneousComponent w n q').as_sum]
        refine sum_mem fun d hd => ?_
        have hd' : Finsupp.weight w d = n := weightedHomogeneousComponent_isWeightedHomogeneous n q'
          (mem_support_iff.1 hd)
        obtain ⟨j, hj, hj'⟩ := mem_ideal_span_X_image.1 hq' d (by
          classical
          rw [mem_support_iff, coeff_weightedHomogeneousComponent, if_pos hd'] at hd
          exact mem_support_iff.2 hd)
        generalize coeff d (weightedHomogeneousComponent w n q') = c
        have h₃ : monomial d c = X j * monomial (d - Finsupp.single j 1) c := by
          rw [X, monomial_mul, one_mul, add_tsub_cancel_of_le]
          exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj')
        rw [h₃]
        rcases lt_or_eq_of_le (show w j ≤ 0 from hj) with hj | hj
        · exact Submodule.mem_sup_left (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (hneg j hj)))
        · refine Submodule.mem_sup_right (Submodule.smul_mem_smul (Ideal.subset_span ⟨j, hj, rfl⟩)
            (Ideal.subset_span (isWeightedHomogeneous_monomial w _ _ ?_)))
          rw [← hd', ← add_tsub_cancel_of_le (Finsupp.single_le_iff.2
            (Nat.one_le_iff_ne_zero.2 hj')), map_add]
          simp [Finsupp.weight_single, hj]))
    refine ⟨r, ?_, hr' (Submodule.smul_mem_pointwise_smul _ _ _ (Ideal.mem_sup_right
      (Ideal.subset_span ((isWeightedHomogeneous_X k w i).pow n₀))))⟩
    have h₁ : Ideal.span (X '' {i | w i = 0}) ≤ m := Ideal.span_le.2 fun _ ⟨i, _, h⟩ =>
      RingHom.mem_ker.2 (h ▸ constantCoeff_X k i)
    have h₂ := RingHom.mem_ker.1 (h₁ hr)
    rwa [map_sub, map_one, sub_eq_zero] at h₂
  choose! r hr hr' using hr
  refine ⟨f, fun j => ?_, ∏ i, if 0 < w i then r i else 1, ?_, fun i hi => ?_⟩
  · refine (Submodule.span_le (p := (I ⊔ Ideal.span (X '' {i | w i ≠ 0})).restrictScalars k)).2
      ?_ (hf j)
    rintro _ ⟨i, hi, rfl⟩
    refine Ideal.mem_sup_right (Ideal.pow_mem_of_mem _ (Ideal.subset_span
      (Set.mem_image_of_mem X (show i ∈ {i | w i ≠ 0} from hi.ne'))) _
        (Nat.pos_of_ne_zero fun h => hM.ne ?_))
    have := he i hi
    rw [h] at this
    exact_mod_cast (zero_mul (w i)).symm.trans this
  · rw [map_prod, Finset.prod_eq_one]
    · exact one_ne_zero
    · intro i _
      split_ifs with hi
      exacts [hr i hi, map_one _]
  · rcases lt_or_gt_of_ne hi with hi | hi
    · exact ⟨1, Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (by simpa using hneg i hi))⟩
    · refine ⟨n₀, ?_⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos hi, mul_comm (r i), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hr' i hi)

end MainEquivalence
