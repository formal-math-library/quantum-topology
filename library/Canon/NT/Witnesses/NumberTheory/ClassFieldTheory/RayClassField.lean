import Canon.NumberTheory.ClassFieldTheory.RayClassField
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section

open NumberField Module
open scoped QuadraticAlgebra
open scoped nonZeroDivisors

namespace NT.Witnesses.NumberTheory.ClassFieldTheory.RayClassField

/-- `ℚ(√-5)`. -/
abbrev K5 : Type := QuadraticAlgebra ℚ (-5) 0

instance fact_K5 : Fact (∀ r : ℚ, r ^ 2 ≠ -5 + 0 * r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

instance charZero_K5 : CharZero K5 :=
  charZero_of_injective_algebraMap (QuadraticAlgebra.algebraMap_injective (a := (-5 : ℚ)) (b := 0))

instance numberField_K5 : NumberField K5 where

theorem re_add_star (x : K5) : x + star x = algebraMap ℚ K5 (2 * x.re) := by
  ext <;> simp [two_mul]

theorem mul_star_eq (x : K5) : x * star x = algebraMap ℚ K5 (x.re ^ 2 + 5 * x.im ^ 2) := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, QuadraticAlgebra.norm_def]
  congr 1
  ring

theorem isIntegral_rat_iff (q : ℚ) : IsIntegral ℤ (algebraMap ℚ K5 q) ↔ ∃ n : ℤ, (n : ℚ) = q := by
  change IsIntegral ℤ ((algebraMap ℚ K5).toIntAlgHom q) ↔ _
  rw [isIntegral_algHom_iff (algebraMap ℚ K5).toIntAlgHom
    (QuadraticAlgebra.algebraMap_injective (a := (-5 : ℚ)) (b := 0)),
    IsIntegrallyClosed.isIntegral_iff]
  simp

theorem int_of_five_mul_sq {q : ℚ} {m : ℤ} (h : 5 * q ^ 2 = m) : ∃ n : ℤ, (n : ℚ) = q := by
  have h5 : IsIntegral ℤ (5 * q) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ((5 : ℤ) * m), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ two_ne_zero
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simp only [eq_intCast]
      push_cast
      rw [← h]
      ring
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp h5
  simp only [algebraMap_int_eq, eq_intCast] at hk
  have hk2 : k ^ 2 = 5 * m := by
    have : ((k ^ 2 : ℤ) : ℚ) = ((5 * m : ℤ) : ℚ) := by push_cast; rw [hk, ← h]; ring
    exact_mod_cast this
  have h5k : (5 : ℤ) ∣ k := by
    have : (5 : ℤ) ∣ k ^ 2 := ⟨m, hk2⟩
    exact ((Int.prime_iff_natAbs_prime (k := 5)).mpr Nat.prime_five).dvd_of_dvd_pow this
  obtain ⟨n, rfl⟩ := h5k
  refine ⟨n, ?_⟩
  push_cast at hk
  linarith

theorem sq_mod_four_of_odd {z : ℤ} (hz : Odd z) : z ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hz
  ring_nf
  omega

theorem isIntegral_iff (x : K5) : IsIntegral ℤ x ↔ ∃ a b : ℤ, x = ⟨a, b⟩ := by
  constructor
  · intro hx
    have hs : IsIntegral ℤ (star x) := hx.map (starRingEnd K5).toIntAlgHom
    obtain ⟨A, hA⟩ := (isIntegral_rat_iff _).mp (re_add_star x ▸ hx.add hs)
    obtain ⟨N, hN⟩ := (isIntegral_rat_iff _).mp (mul_star_eq x ▸ hx.mul hs)
    obtain ⟨B, hB⟩ := int_of_five_mul_sq (q := 2 * x.im) (m := 4 * N - A ^ 2)
      (by push_cast; rw [hA, hN]; ring)
    have hAB : A ^ 2 + 5 * B ^ 2 = 4 * N := by
      have : ((A ^ 2 + 5 * B ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
        push_cast; rw [hA, hB, hN]; ring
      exact_mod_cast this
    have hsq : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ (Odd z ∧ z ^ 2 % 4 = 1) := by
      intro z
      rcases Int.even_or_odd z with ⟨k, rfl⟩ | hz
      · left; ring_nf; omega
      · exact Or.inr ⟨hz, sq_mod_four_of_odd hz⟩
    have hAe : Even A := by
      rcases hsq A with h | ⟨-, h⟩
      · have : (2 : ℤ) ∣ A := by
          by_contra hn
          exact absurd (sq_mod_four_of_odd (Int.not_even_iff_odd.mp
            (by rwa [even_iff_two_dvd]))) (by omega)
        exact even_iff_two_dvd.mpr this
      · rcases hsq B with h' | ⟨-, h'⟩ <;> omega
    have hBe : Even B := by
      obtain ⟨a, rfl⟩ := hAe
      rcases hsq B with h' | ⟨-, h'⟩
      · by_contra hn
        have := sq_mod_four_of_odd (Int.not_even_iff_odd.mp hn)
        omega
      · ring_nf at hAB; omega
    obtain ⟨a, rfl⟩ := hAe
    obtain ⟨b, rfl⟩ := hBe
    refine ⟨a, b, ?_⟩
    ext
    · simp only; push_cast at hA; linarith
    · simp only; push_cast at hB; linarith
  · rintro ⟨a, b, rfl⟩
    have hω : IsIntegral ℤ (QuadraticAlgebra.omega : K5) :=
      ⟨Polynomial.X ^ 2 + Polynomial.C 5, Polynomial.monic_X_pow_add_C _ two_ne_zero, by
        simp [Polynomial.eval₂_add, sq, QuadraticAlgebra.omega_mul_omega_eq_mk]
        ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]⟩
    have : (⟨a, b⟩ : K5) = algebraMap ℤ K5 a + algebraMap ℤ K5 b * QuadraticAlgebra.omega := by
      ext <;> simp
    rw [this]
    exact (isIntegral_algebraMap).add ((isIntegral_algebraMap).mul hω)

/-- `√-5`. -/
abbrev ω5 : K5 := QuadraticAlgebra.omega

/-- The `ℚ`-basis `1, √-5` of `K5` (for the `ℚ`-algebra structure of the field). -/
def b5 : Basis (Fin 2) ℚ K5 := QuadraticAlgebra.basis (-5 : ℚ) 0

theorem b5_repr (x : K5) : ⇑(b5.repr x) = ![x.re, x.im] := rfl

theorem b5_zero : b5 0 = 1 := by
  show QuadraticAlgebra.basis (-5 : ℚ) 0 0 = 1
  simp [QuadraticAlgebra.basis, Basis.coe_ofEquivFun]
  ext <;> simp

theorem b5_one : b5 1 = ω5 := by
  show QuadraticAlgebra.basis (-5 : ℚ) 0 1 = ω5
  simp [QuadraticAlgebra.basis, Basis.coe_ofEquivFun]
  ext <;> simp

theorem trace_K5 (x : K5) : Algebra.trace ℚ K5 x = 2 * x.re := by
  rw [Algebra.trace_eq_matrix_trace b5, Matrix.trace_fin_two,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, b5_zero, b5_one,
    b5_repr, b5_repr]
  simp [two_mul]

theorem discr_b5 : Algebra.discr ℚ b5 = -20 := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b5_zero, b5_one, trace_K5]
  simp [QuadraticAlgebra.omega_mul_omega_eq_mk]
  norm_num

theorem discr_K5 : discr K5 = -20 := by
  have h : (discr K5 : ℚ) = -20 := by
    rw [coe_discr, ← discr_b5]
    refine Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K5 (fun i j => ?_) (fun i j => ?_)
    · have hj : b5 j ∈ integralClosure ℤ K5 := by
        rw [mem_integralClosure_iff, isIntegral_iff]
        fin_cases j
        · exact ⟨1, 0, by simp only [Fin.zero_eta, b5_zero]; ext <;> simp⟩
        · exact ⟨0, 1, by simp only [Fin.mk_one, b5_one]; ext <;> simp⟩
      let y : 𝓞 K5 := ⟨b5 j, hj⟩
      have hy : algebraMap (𝓞 K5) K5 y = b5 j := rfl
      rw [Basis.toMatrix_apply, ← hy, integralBasis_repr_apply]
      exact isIntegral_algebraMap
    · have hj : IsIntegral ℤ (integralBasis K5 j) := by
        rw [integralBasis_apply]
        exact (RingOfIntegers.basis K5 j).2
      obtain ⟨a, b, hab⟩ := (isIntegral_iff _).mp hj
      rw [Basis.toMatrix_apply, b5_repr, hab]
      fin_cases i
      · exact ⟨Polynomial.X - Polynomial.C a, Polynomial.monic_X_sub_C _, by simp⟩
      · exact ⟨Polynomial.X - Polynomial.C b, Polynomial.monic_X_sub_C _, by simp⟩
  exact_mod_cast h

theorem ω5_mul_self : ω5 * ω5 = -5 := by
  ext <;> simp [QuadraticAlgebra.omega_mul_omega_eq_mk]

instance isTotallyComplex_K5 : IsTotallyComplex K5 where
  isComplex v := by
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hv
    rw [InfinitePlace.isReal_iff] at hv
    have h := congrArg (ComplexEmbedding.IsReal.embedding hv) ω5_mul_self
    rw [map_mul, map_neg, map_ofNat] at h
    nlinarith [mul_self_nonneg (ComplexEmbedding.IsReal.embedding hv ω5)]

theorem finrank_K5 : finrank ℚ K5 = 2 := by
  rw [finrank_eq_card_basis b5, Fintype.card_fin]

theorem nrComplexPlaces_K5 : InfinitePlace.nrComplexPlaces K5 = 1 := by
  have := IsTotallyComplex.finrank (K := K5)
  rw [finrank_K5] at this
  omega

theorem exists_ideal_absNorm_le_two (C : ClassGroup (𝓞 K5)) :
    ∃ I : (Ideal (𝓞 K5))⁰, ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 K5)) ≤ 2 := by
  obtain ⟨I, hI, hn⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I, hI, ?_⟩
  rw [nrComplexPlaces_K5, finrank_K5, discr_K5] at hn
  norm_num at hn
  have hs : √20 < 9 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi := Real.pi_gt_three
  have h3 : 4 / Real.pi * (1 / 2 * √20) < 3 := by
    rw [show 4 / Real.pi * (1 / 2 * √20) = 2 * √20 / Real.pi by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith
  have : Ideal.absNorm (I : Ideal (𝓞 K5)) < 3 := by exact_mod_cast hn.trans_lt h3
  omega

theorem norm_K5 (y : K5) : Algebra.norm ℚ y = y.re ^ 2 + 5 * y.im ^ 2 := by
  rw [Algebra.norm_eq_matrix_det b5, Matrix.det_fin_two,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, b5_zero, b5_one,
    b5_repr, b5_repr]
  simp
  ring

theorem norm_int (x : 𝓞 K5) :
    (Algebra.norm ℤ x : ℚ) = (x : K5).re ^ 2 + 5 * (x : K5).im ^ 2 := by
  rw [Algebra.coe_norm_int, norm_K5]

theorem mem_ω5 : ω5 ∈ integralClosure ℤ K5 := by
  rw [mem_integralClosure_iff, isIntegral_iff]
  exact ⟨0, 1, by ext <;> simp⟩

/-- `√-5 ∈ 𝓞 K5`. -/
def w5 : 𝓞 K5 := ⟨ω5, mem_ω5⟩

theorem w5_mul_self : w5 * w5 = -5 := by
  apply RingOfIntegers.ext
  change ω5 * ω5 = ((-5 : 𝓞 K5) : K5)
  rw [ω5_mul_self]
  simp only [map_neg]
  rw [map_ofNat (algebraMap (𝓞 K5) K5) 5]

/-- The prime `𝔭 = (2, 1 + √-5)` above `2`. -/
def P5 : Ideal (𝓞 K5) := Ideal.span {2, 1 + w5}

theorem P5_mul_self : P5 * P5 = Ideal.span {2} := by
  rw [P5, Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨1 + w5, rfl⟩
    · exact ⟨1 + w5, mul_comm _ _⟩
    · exact ⟨w5 - 2, by linear_combination w5_mul_self⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have : (2 : 𝓞 K5) = 2 * (1 + w5) - (1 + w5) * (1 + w5) - 2 * 2 := by
      linear_combination w5_mul_self
    have key : 2 * (1 + w5) - (1 + w5) * (1 + w5) - 2 * 2 ∈
        Ideal.span {(2 : 𝓞 K5) * 2, 2 * (1 + w5), (1 + w5) * 2, (1 + w5) * (1 + w5)} :=
      Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.subset_span (by simp))) (Ideal.subset_span (by simp))
    rwa [← this] at key

theorem absNorm_two : Ideal.absNorm (Ideal.span {(2 : 𝓞 K5)}) = 4 := by
  rw [Ideal.absNorm_span_singleton]
  have h : (Algebra.norm ℤ (2 : 𝓞 K5) : ℚ) = 4 := by
    have h2 : ((2 : 𝓞 K5) : K5) = 2 := map_ofNat (algebraMap (𝓞 K5) K5) 2
    rw [norm_int, h2]
    simp
    norm_num
  have h' : Algebra.norm ℤ (2 : 𝓞 K5) = 4 := by exact_mod_cast h
  rw [h']
  rfl

theorem absNorm_P5 : Ideal.absNorm P5 = 2 := by
  have h := congrArg Ideal.absNorm P5_mul_self
  rw [map_mul, absNorm_two] at h
  nlinarith [Nat.zero_le (Ideal.absNorm P5)]

theorem eq_P5 {I : Ideal (𝓞 K5)} (hI : Ideal.absNorm I = 2) : I = P5 := by
  have hp : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [hI]; exact Nat.prime_two)
  have h2 : (2 : 𝓞 K5) ∈ I := by
    have := Ideal.absNorm_mem I
    rwa [hI, Nat.cast_ofNat] at this
  have h1w : 1 + w5 ∈ I := by
    have h6 : (1 + w5) * (w5 - 1) ∈ I := by
      rw [show (1 + w5) * (w5 - 1) = -3 * 2 by linear_combination w5_mul_self]
      exact I.mul_mem_left _ h2
    rcases hp.mem_or_mem h6 with h | h
    · exact h
    · rw [show 1 + w5 = (w5 - 1) + 2 by ring]
      exact I.add_mem h h2
  have hle : P5 ≤ I := Ideal.span_le.mpr
    (Set.insert_subset_iff.mpr ⟨h2, Set.singleton_subset_iff.mpr h1w⟩)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hn := congrArg Ideal.absNorm hJ
  rw [map_mul, absNorm_P5, hI] at hn
  have hJ1 : J = ⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  rw [hJ, hJ1, Ideal.mul_top]

theorem sq_add_five_sq_ne_two (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 2 := by
  intro h
  rcases eq_or_ne b 0 with rfl | hb
  swap
  · have := Int.one_le_abs hb
    nlinarith [sq_abs b, sq_nonneg a]
  have h1 : a ≤ 1 := by nlinarith
  have h2 : -1 ≤ a := by nlinarith
  interval_cases a <;> simp at h

theorem P5_not_principal : ¬ P5.IsPrincipal := by
  rintro ⟨γ, hγ⟩
  have hn := absNorm_P5
  rw [hγ] at hn
  change Ideal.absNorm (Ideal.span {γ}) = 2 at hn
  rw [Ideal.absNorm_span_singleton] at hn
  obtain ⟨a, b, hab⟩ := (isIntegral_iff _).mp γ.2
  have hq := norm_int γ
  rw [show ((γ : 𝓞 K5) : K5) = ⟨a, b⟩ from hab] at hq
  simp only at hq
  have hz : Algebra.norm ℤ γ = a ^ 2 + 5 * b ^ 2 := by exact_mod_cast hq
  rw [hz] at hn
  have hnn : 0 ≤ a ^ 2 + 5 * b ^ 2 := by positivity
  apply sq_add_five_sq_ne_two a b
  omega

theorem P5_mem : P5 ∈ (Ideal (𝓞 K5))⁰ := by
  refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
  have := absNorm_P5
  rw [h, Ideal.zero_eq_bot, Ideal.absNorm_bot] at this
  exact absurd this (by norm_num)

/-- `𝔭` as a unit fractional ideal. -/
def frac5 : (FractionalIdeal (𝓞 K5)⁰ K5)ˣ := FractionalIdeal.mk0 K5 ⟨P5, P5_mem⟩

/-- The class `[𝔭] ∈ Cl(K5)`. -/
def cls5 : ClassGroup (𝓞 K5) := ClassGroup.mk K5 frac5

theorem cls5_eq : cls5 = ClassGroup.mk0 ⟨P5, P5_mem⟩ := ClassGroup.mk_mk0 K5 _

theorem cls5_ne_one : cls5 ≠ 1 := by
  rw [cls5_eq, Ne, ClassGroup.mk0_eq_one_iff]
  exact P5_not_principal

theorem cls5_sq : cls5 ^ 2 = 1 := by
  have h2 : Ideal.span {(2 : 𝓞 K5)} ∈ (Ideal (𝓞 K5))⁰ := by
    rw [← P5_mul_self]; exact mul_mem P5_mem P5_mem
  rw [cls5_eq, ← map_pow, sq]
  have : (⟨P5, P5_mem⟩ * ⟨P5, P5_mem⟩ : (Ideal (𝓞 K5))⁰) = ⟨Ideal.span {2}, h2⟩ :=
    Subtype.ext P5_mul_self
  rw [this, ClassGroup.mk0_eq_one_iff]
  exact ⟨2, rfl⟩

theorem orderOf_cls5 : orderOf cls5 = 2 := orderOf_eq_prime cls5_sq cls5_ne_one

theorem cls5_cases (c : ClassGroup (𝓞 K5)) : c = 1 ∨ c = cls5 := by
  obtain ⟨I, rfl, hI⟩ := exists_ideal_absNorm_le_two c
  have h0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  rcases (show Ideal.absNorm (I : Ideal (𝓞 K5)) = 1 ∨ Ideal.absNorm (I : Ideal (𝓞 K5)) = 2 by
    omega) with h | h
  · left
    have hI1 : (I : Ideal (𝓞 K5)) = ⊤ := Ideal.absNorm_eq_one_iff.mp h
    obtain ⟨I, hImem⟩ := I
    simp only at hI1
    subst hI1
    rw [ClassGroup.mk0_eq_one_iff]
    exact ⟨1, by simp⟩
  · right
    rw [cls5_eq]
    congr 1
    exact Subtype.ext (eq_P5 h)

theorem existsUnique_repr5 (c : ClassGroup (𝓞 K5)) :
    ∃! e : Unit → Fin (orderOf cls5), c = ∏ i, cls5 ^ (e i : ℕ) := by
  have ho : 1 < orderOf cls5 := by rw [orderOf_cls5]; norm_num
  simp only [Finset.univ_unique, Finset.prod_singleton]
  have huniq : ∀ e e' : Unit → Fin (orderOf cls5),
      cls5 ^ (e default : ℕ) = cls5 ^ (e' default : ℕ) → e = e' := by
    intro e e' h
    funext u
    obtain rfl : u = default := Subsingleton.elim _ _
    exact Fin.ext (pow_injOn_Iio_orderOf (e default).2 (e' default).2 h)
  rcases cls5_cases c with rfl | rfl
  · refine ⟨fun _ => ⟨0, by omega⟩, by simp, fun e he => huniq _ _ ?_⟩
    rw [← he]; simp
  · refine ⟨fun _ => ⟨1, ho⟩, by simp, fun e he => huniq _ _ ?_⟩
    rw [← he]; simp

/-- The generator `α = 2` of `𝔭² = (2)`. -/
def gen5 : K5ˣ := Units.mk0 2 two_ne_zero

theorem frac5_sq : frac5 ^ 2 = toPrincipalIdeal (𝓞 K5) K5 gen5 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, frac5, FractionalIdeal.coe_mk0, coe_toPrincipalIdeal]
  simp only
  rw [← FractionalIdeal.coeIdeal_pow, sq, P5_mul_self, FractionalIdeal.coeIdeal_span_singleton]
  congr 1

/-- A square root of `2` in `K5^al`. -/
def sqrtTwo : AlgebraicClosure K5 :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (algebraMap K5 (AlgebraicClosure K5) 2)
    two_pos)

theorem sqrtTwo_sq : sqrtTwo ^ 2 = algebraMap K5 (AlgebraicClosure K5) 2 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap K5 (AlgebraicClosure K5) 2)
    two_pos)

/-- Milne's Remark 3.20 for `K = ℚ(√-5)`, `Ω = K^al`: `Cl(K) = ⟨[𝔭]⟩ ≅ ℤ/2`,
`𝔭 = (2, 1 + √-5)`, `𝔭² = (2)`, `α = 2`, root `√2`; the field is `K(√2)`.
Original citation: Milne (2020), Class Field Theory, Remark 3.20.
See more: Sharifi, Algebraic Number Theory, §7.6, Example 7.6.5. -/
def principalizingRadicals_sqrtNeg5 :
    PrincipalizingRadicals K5 (AlgebraicClosure K5) where
  ι := Unit
  ideal _ := frac5
  existsUnique_repr c := existsUnique_repr5 c
  gen _ := gen5
  pow_eq _ := by
    change frac5 ^ orderOf cls5 = _
    rw [orderOf_cls5]
    exact frac5_sq
  root _ := sqrtTwo
  root_pow _ := by
    change sqrtTwo ^ orderOf cls5 = _
    rw [orderOf_cls5, sqrtTwo_sq]
    rfl

end NT.Witnesses.NumberTheory.ClassFieldTheory.RayClassField

