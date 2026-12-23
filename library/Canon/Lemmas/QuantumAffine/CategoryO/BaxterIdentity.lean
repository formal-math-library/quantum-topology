import Canon.Lemmas.QuantumAffine.Borel.PrefundamentalTwist
import Canon.Lemmas.QuantumAffine.CategoryO.Existence
import Canon.Lemmas.QuantumAffine.CategoryO.Finite
import Canon.Lemmas.QuantumAffine.CategoryO.TensorList
import Canon.Lemmas.QuantumAffine.MonomialSeries

/-!
# The identity behind Baxter's relations

The ℓ-weight of a monomial times those of the prefundamental modules at the two shifts of its
points is a constant ℓ-weight times prefundamental ones with shifted exponents, and the characters
of the positive prefundamental modules differ only by their highest ℓ-weights.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.exists_hasCharacter_prefundamental`.
* `QuantumGroup.QuantumAffine.CategoryO.hasCharacter_constant`.
* `QuantumGroup.QuantumAffine.CategoryO.character_identity`.
-/

open Module
open scoped ModuleCat

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The invertible ℓ-weight of `L⁺_{i,a}`. -/
noncomputable def prefundamentalUnit (i : I) (a : ℂˣ) : I → (PowerSeries ℂ)ˣ :=
  Pi.mulSingle i (linearUnit a)

omit [Fintype I] in
/-- Its series. -/
theorem series_prefundamentalUnit (i : I) (a : ℂˣ) :
    series (prefundamentalUnit i a) = Borel.prefundamentalLWeight i a 1 := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [series, prefundamentalUnit, Borel.prefundamentalLWeight]
  · simp [series, prefundamentalUnit, Borel.prefundamentalLWeight, h]

/-- The invertible constant ℓ-weight of a weight. -/
noncomputable def constantUnit (ω : I → ℂˣ) : I → (PowerSeries ℂ)ˣ :=
  fun i => constUnit (ω i)

omit [Fintype I] [DecidableEq I] in
/-- Its series. -/
theorem series_constantUnit (ω : I → ℂˣ) : series (constantUnit ω) = Borel.constantLWeight ω :=
  rfl

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- A simple module of rational highest ℓ-weight lies in category `O`. -/
theorem isCategoryO_of_isSimpleOfLWeight {M : ModuleCat.{0} (borel C q)} {Ψ : I → PowerSeries ℂ}
    (hM : Borel.IsSimpleOfLWeight C q M Ψ) (hΨ : Borel.IsRationalLWeight Ψ) :
    Borel.IsCategoryO C q M := by
  have := hM.1
  obtain ⟨v, h0, hv⟩ := exists_isHighestVector hM
  exact isCategoryO_of_isRational (borelModes (not_isOfFinOrder_qPow hq) hC hind) hC
    (not_isOfFinOrder_qPow hq) hv h0 hΨ

omit hC hind hq [Fintype I] in
/-- The positive prefundamental ℓ-weights are rational. -/
theorem isRational_prefundamental (i : I) (a : ℂˣ) :
    Borel.IsRationalLWeight (Borel.prefundamentalLWeight i a 1) := fun j => by
  rw [← series_prefundamentalUnit]
  refine ⟨(seriesWeight (prefundamentalUnit i a) j).ne_zero,
    if j = i then 1 - Polynomial.C (a : ℂ) * Polynomial.X else 1, 1, by simp, ?_⟩
  rw [series_prefundamentalUnit]
  rcases eq_or_ne j i with rfl | h
  · simp [Borel.prefundamentalLWeight]
  · simp [Borel.prefundamentalLWeight, h]

omit hC hind hq [Fintype I] [DecidableEq I] in
/-- The constant ℓ-weights are rational. -/
theorem isRational_constant (ω : I → ℂˣ) : Borel.IsRationalLWeight (Borel.constantLWeight ω) :=
  fun i => ⟨by simp [Borel.constantLWeight], Polynomial.C (ω i : ℂ), 1, by simp,
    by simp [Borel.constantLWeight]⟩

/-- **The characters of the positive prefundamental modules**: one series for each node. -/
theorem exists_hasCharacter_prefundamental (hB : BorelModes C q)
    {L : I → ℂˣ → ModuleCat.{0} (borel C q)}
    (hL : ∀ i a, Borel.IsSimpleOfLWeight C q (L i a) (Borel.prefundamentalLWeight i a 1)) :
    ∃ P : I → MvPowerSeries I ℕ, ∀ i a,
      Borel.IsCategoryO C q (L i a) ∧ HasCharacter hB (L i a : Type)
        (MonoidAlgebra.single (prefundamentalUnit i a) (P i)) := by
  refine ⟨fun i => weightDims C q (L i 1) 1, fun i a =>
    ⟨isCategoryO_of_isSimpleOfLWeight hC hind hq (hL i a) (isRational_prefundamental i a), ?_⟩⟩
  have hw : seriesWeight (prefundamentalUnit i a) = 1 := funext fun j => Units.ext (by
    rw [seriesWeight_coe]
    rcases eq_or_ne j i with rfl | h
    · simp [prefundamentalUnit]
    · simp [prefundamentalUnit, h])
  have h := hasCharacter_of_polynomial (M := (L i a : Type)) hB hC (not_isOfFinOrder_qPow hq)
    (L := prefundamentalUnit i a) (by rw [series_prefundamentalUnit]; exact hL i a)
    (d := fun _ => 1) fun j m hm => by
      rw [series_prefundamentalUnit]
      rcases eq_or_ne j i with rfl | h
      · simp [Borel.prefundamentalLWeight, PowerSeries.coeff_one, show m ≠ 0 by omega,
          PowerSeries.coeff_X, show m ≠ 1 by omega]
      · simp [Borel.prefundamentalLWeight, h, PowerSeries.coeff_one, show m ≠ 0 by omega]
  rw [hw] at h
  convert h using 3
  ext β
  exact finrank_weightSpace_prefundamental_eq hC hind hq i 1 a (hL i 1) (hL i a) _

/-- **The character of a one-dimensional module.** -/
theorem hasCharacter_constant (hB : BorelModes C q) {M : ModuleCat.{0} (borel C q)} {ω : I → ℂˣ}
    (hM : Borel.IsSimpleOfLWeight C q M (Borel.constantLWeight ω)) :
    Borel.IsCategoryO C q M ∧
      HasCharacter hB (M : Type) (MonoidAlgebra.single (constantUnit ω) 1) := by
  classical
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  refine ⟨isCategoryO_of_isSimpleOfLWeight hC hind hq hM (isRational_constant ω), ?_⟩
  have hw : seriesWeight (constantUnit ω) = ω := funext fun i => Units.ext (by
    simp [seriesWeight_coe, constantUnit])
  have h := hasCharacter_of_polynomial (M := (M : Type)) hB hC hqi (L := constantUnit ω)
    (by rw [series_constantUnit]; exact hM) (d := fun _ => 0) fun i m hm => by
      simp [series, constantUnit, PowerSeries.coeff_C, hm.ne']
  rw [hw] at h
  convert h using 3
  obtain ⟨v, h0, hv⟩ := exists_isHighestVector hM
  have hfin := finrank_eq_one_of_isSimpleOfLWeight_constant hC hind hq hM
  have hvw : v ∈ Borel.weightSpace C q M ω :=
    hv.mem_weightSpace hB fun i => by simp [Borel.constantLWeight]
  have htop : Borel.weightSpace C q M ω = ⊤ := eq_top_iff.2 fun u _ => by
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hfin h0 u
    exact Submodule.smul_mem _ c hvw
  ext β
  rw [MvPowerSeries.coeff_one, coeff_weightDims]
  split_ifs with hβ
  · subst hβ
    rw [Finsupp.coe_zero, lowerWeight_zero, htop, finrank_top, hfin]
  · have hne : lowerWeight C q ω β ≠ ω := fun he => hβ (DFunLike.coe_injective
      (lowerWeight_injective hC hqi ω (a₁ := (β : I → ℕ)) (a₂ := 0) (by rw [he, lowerWeight_zero])))
    have := (iSupIndep_weightSpace (C := C) (q := q) (V := (M : Type))).pairwiseDisjoint hne
    simp only [Function.onFun, htop, disjoint_top] at this
    rw [this, finrank_bot]

omit hC hind hq

/-- **The ℓ-weight of a monomial against the prefundamental ones.** -/
theorem monomialUnit_mul {m : I × ℂˣ →₀ ℤ} {S : Finset (I × ℂˣ)}
    (hS : ∀ x, m x ≠ 0 → x ∈ S) (N : ℕ) (hN : ∀ x, |m x| ≤ N) :
    (fun i => (monomialSeries (qPow C q) i m).toMul) *
        ∏ x ∈ S, (prefundamentalUnit x.1 (x.2 * (q ^ C.d x.1)⁻¹) ^ N *
          prefundamentalUnit x.1 (x.2 * q ^ C.d x.1) ^ N) =
      constantUnit (Borel.weightCharacter C q fun i => ∑ x ∈ S, if x.1 = i then m x else 0) *
        ∏ x ∈ S, (prefundamentalUnit x.1 (x.2 * (q ^ C.d x.1)⁻¹) ^ ((N : ℤ) + m x).toNat *
          prefundamentalUnit x.1 (x.2 * q ^ C.d x.1) ^ ((N : ℤ) - m x).toNat) := by
  funext i
  have hm : (monomialSeries (qPow C q) i m).toMul =
      ∏ x ∈ S, (if x.1 = i then variableSeries (qPow C q x.1) x.2 else 1) ^ m x := by
    conv_lhs => rw [← Finsupp.sum_single m, Finsupp.sum_of_support_subset m
      (s := S) (fun x hx => hS x (Finsupp.mem_support_iff.1 hx)) _ (by simp)]
    rw [map_sum, toMul_sum]
    exact Finset.prod_congr rfl fun x _ => by rw [monomialSeries_single]; rfl
  have hconst : constUnit (qPow C q i ^ (∑ x ∈ S, if x.1 = i then m x else 0)) =
      ∏ x ∈ S, if x.1 = i then constUnit (qPow C q i) ^ m x else 1 := by
    classical
    clear hS hm
    induction S using Finset.induction_on with
    | empty => simp [constUnit_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, constUnit_mul, ih]
      congr 1
      split_ifs
      · exact map_zpow _ _ _
      · rw [zpow_zero, constUnit_one]
  simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, constantUnit, Borel.weightCharacter,
    hm, hconst]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rcases eq_or_ne x.1 i with rfl | h
  · have h1 : 0 ≤ (N : ℤ) + m x := by have := abs_le.1 (hN x); omega
    have h2 : 0 ≤ (N : ℤ) - m x := by have := abs_le.1 (hN x); omega
    simp only [prefundamentalUnit, Pi.mulSingle_eq_same, if_true]
    rw [← zpow_natCast _ N, ← zpow_natCast _ N, ← zpow_natCast _ ((N : ℤ) + m x).toNat,
      ← zpow_natCast _ ((N : ℤ) - m x).toNat, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2,
      variableSeries, mul_zpow, mul_zpow, inv_zpow', qPow, zpow_add, zpow_sub, ← zpow_neg]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  · simp [prefundamentalUnit, Ne.symm h, h]

/-- **The identity of characters.** -/
theorem character_identity {m : I × ℂˣ →₀ ℤ} {S : Finset (I × ℂˣ)} (P : I → MvPowerSeries I ℕ)
    (hS : ∀ x, m x ≠ 0 → x ∈ S) (N : ℕ) (hN : ∀ x, |m x| ≤ N) :
    MonoidAlgebra.single (fun i => (monomialSeries (qPow C q) i m).toMul) (1 : MvPowerSeries I ℕ) *
        ∏ x ∈ S, (MonoidAlgebra.single (prefundamentalUnit x.1 (x.2 * (q ^ C.d x.1)⁻¹))
            (P x.1) ^ N *
          MonoidAlgebra.single (prefundamentalUnit x.1 (x.2 * q ^ C.d x.1)) (P x.1) ^ N) =
      MonoidAlgebra.single (constantUnit (Borel.weightCharacter C q fun i =>
          ∑ x ∈ S, if x.1 = i then m x else 0)) (1 : MvPowerSeries I ℕ) *
        ∏ x ∈ S,
          (MonoidAlgebra.single (prefundamentalUnit x.1 (x.2 * (q ^ C.d x.1)⁻¹)) (P x.1) ^
              ((N : ℤ) + m x).toNat *
            MonoidAlgebra.single (prefundamentalUnit x.1 (x.2 * q ^ C.d x.1)) (P x.1) ^
              ((N : ℤ) - m x).toNat) := by
  have hsingle : ∀ (G : I × ℂˣ → I → (PowerSeries ℂ)ˣ) (R : I × ℂˣ → MvPowerSeries I ℕ),
      ∏ x ∈ S, MonoidAlgebra.single (G x) (R x) =
        MonoidAlgebra.single (∏ x ∈ S, G x) (∏ x ∈ S, R x) := fun G R => by
    simpa [Prod.fst_prod, Prod.snd_prod] using
      (map_prod MonoidAlgebra.singleHom (fun x => (R x, G x)) S).symm
  simp only [MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, ← pow_add, hsingle]
  rw [monomialUnit_mul hS N hN]
  congr 2
  refine Finset.prod_congr rfl fun x _ => congrArg _ ?_
  have := abs_le.1 (hN x)
  omega

end QuantumGroup.QuantumAffine.CategoryO
