/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean
  Copyright (c) 2020 Anne Baanen. Authors: Anne Baanen, Wen Yang
-/
import Canon.NumberTheory.ModularForms.ModularSymbols.Algorithm
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic

open Matrix CongruenceSubgroup SubgroupModularSymbols ModularSymbols
open scoped MatrixGroups TensorProduct

noncomputable section

namespace ModularSymbols.AlgorithmSanity

/-- With one coset (`g Γ' g⁻¹ ⊆ Γ`), the double coset operator is `x ↦ g x`.
Catalogue: nt-def-new-and-old-subspaces. -/
theorem doubleCosetMap_mk_of_conj (k : ℕ) (Γ Γ' : Subgroup SL(2, ℤ)) (g : GL (Fin 2) ℚ)
    (h : ∀ b ∈ Γ'.map (SpecialLinearGroup.mapGL ℚ),
      g * b * g⁻¹ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ))
    (y : WeightModularSymbols.OverRat k) :
    doubleCosetMap k Γ Γ' g (Representation.Coinvariants.mk _ y) =
      Representation.Coinvariants.mk _ (WeightModularSymbols.ratRep k g y) := by
  have hS : doubleCosets Γ Γ' g = {Quotient.mk'' g} := by
    ext c
    constructor
    · rintro ⟨h', hh', rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hh'
      refine Set.mem_singleton_iff.2 (Quotient.sound' (QuotientGroup.rightRel_apply.2 ?_))
      have := Subgroup.mul_mem _ (h _ (Subgroup.inv_mem _ hb)) (Subgroup.inv_mem _ ha)
      convert this using 1
      group
    · rintro rfl
      exact ⟨g, DoubleCoset.mem_doubleCoset_self _ _ g, rfl⟩
  have hfin : (doubleCosets Γ Γ' g).Finite := hS ▸ Set.finite_singleton _
  simp only [doubleCosetMap, Representation.Coinvariants.lift_mk, dif_pos hfin,
    LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem (Quotient.mk'' g)
    ((Set.Finite.mem_toFinset _).2 (by rw [hS]; exact Set.mem_singleton _))
    fun c hc hne => (hne (by have := (Set.Finite.mem_toFinset _).1 hc; rwa [hS] at this)).elim]
  rfl

/-- `α_t(x) = (t 0; 0 1) x` whenever `(t 0; 0 1) Γ₁(N) (t 0; 0 1)⁻¹ ⊆ Γ₁(M)` (true for `M t ∣ N`).
Catalogue: nt-def-new-and-old-subspaces. -/
theorem degeneracyAlpha_mk (k : ℕ) (M N t : ℕ+)
    (h : ∀ b ∈ (Gamma1 N).map (SpecialLinearGroup.mapGL ℚ),
      GeneralLinearGroup.mkOfDetNeZero !![(t : ℚ), 0; 0, 1] (by simp [det_fin_two_of]) * b *
        (GeneralLinearGroup.mkOfDetNeZero !![(t : ℚ), 0; 0, 1] (by simp [det_fin_two_of]))⁻¹ ∈
          (Gamma1 M).map (SpecialLinearGroup.mapGL ℚ))
    (y : WeightModularSymbols.OverRat k) :
    degeneracyAlpha k M N t (Representation.Coinvariants.mk _ y) =
      Representation.Coinvariants.mk _ (WeightModularSymbols.ratRep k
        (GeneralLinearGroup.mkOfDetNeZero !![(t : ℚ), 0; 0, 1] (by simp [det_fin_two_of])) y) :=
  doubleCosetMap_mk_of_conj k _ _ _ h y

/-- `T = (1 0; 0 2)`, the matrix of `β₂` from level `1` to level `2`. -/
def betaTwo : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (((2 : ℕ+) : ℕ) : ℚ)] (by
    simp only [det_fin_two_of]; norm_num)

/-- The representative `T S = (0 -1; 2 0)`. -/
def betaTwoS : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, -1; 2, 0] (by simp only [det_fin_two_of]; norm_num)

/-- The representative `T U = (1 1; 0 2)`. -/
def betaTwoU : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 2] (by simp only [det_fin_two_of]; norm_num)

/-- `T m T⁻¹ ∈ Γ₁(2)` iff the upper right entry of `m ∈ SL(2, ℤ)` is even. -/
theorem betaTwo_conj_mem_iff (m : SL(2, ℤ)) :
    betaTwo * SpecialLinearGroup.mapGL ℚ m * betaTwo⁻¹ ∈
      (Gamma1 ((2 : ℕ+) : ℕ)).map (SpecialLinearGroup.mapGL ℚ) ↔ Even (m 0 1) := by
  have hm (i j : Fin 2) : SpecialLinearGroup.mapGL ℚ m i j = (m i j : ℚ) := by simp
  constructor
  · rintro ⟨δ, -, hδ⟩
    have hδ' (i j : Fin 2) : SpecialLinearGroup.mapGL ℚ δ i j = (δ i j : ℚ) := by simp
    rw [eq_mul_inv_iff_mul_eq] at hδ
    have h := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hδ
    simp only [GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hm, hδ'] at h
    simp [betaTwo] at h
    exact ⟨δ 0 1, by exact_mod_cast (by linarith : (m 0 1 : ℚ) = δ 0 1 + δ 0 1)⟩
  · rintro ⟨q, hq⟩
    have hdet : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by
      have := m.det_coe; rwa [det_fin_two] at this
    have hodd : Odd (m 0 0 * m 1 1) := ⟨q * m 1 0, by rw [hq] at hdet; linarith⟩
    obtain ⟨ha, hd⟩ := Int.odd_mul.1 hodd
    let δ : SL(2, ℤ) := ⟨!![m 0 0, q; 2 * m 1 0, m 1 1], by
      simp only [det_fin_two_of]; rw [hq] at hdet; linear_combination hdet⟩
    refine ⟨δ, (Gamma1_mem _ δ).2 ⟨?_, ?_, ?_⟩, ?_⟩
    · exact ZMod.intCast_eq_one_iff_odd.2 ha
    · exact ZMod.intCast_eq_one_iff_odd.2 hd
    · exact ZMod.intCast_eq_zero_iff_even.2 ⟨m 1 0, by simp [δ]; ring⟩
    have hδ (i j : Fin 2) : SpecialLinearGroup.mapGL ℚ δ i j = (δ i j : ℚ) := by simp
    rw [eq_mul_inv_iff_mul_eq]
    ext i j
    simp only [GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hδ, hm]
    fin_cases i <;> fin_cases j <;> simp [δ, betaTwo, hq] <;> ring

/-- Every element of `SL(2, ℤ)` lies in `Γ₁(1)`. -/
theorem mem_gamma1_one (γ : SL(2, ℤ)) : γ ∈ Gamma1 ((1 : ℕ+) : ℕ) := by
  have : Subsingleton (ZMod ((1 : ℕ+) : ℕ)) := inferInstanceAs (Subsingleton (ZMod 1))
  exact (Gamma1_mem _ γ).2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- `S = (0 -1; 1 0)`. -/
def sS : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩

/-- `U = (1 1; 0 1)`. -/
def sU : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩

/-- `T S = (0 -1; 2 0)`. -/
theorem betaTwo_mul_S : betaTwo * SpecialLinearGroup.mapGL ℚ sS = betaTwoS := by
  have h (i j : Fin 2) : SpecialLinearGroup.mapGL ℚ sS i j = (sS i j : ℚ) := by simp
  ext i j
  simp only [GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h]
  fin_cases i <;> fin_cases j <;> simp [betaTwo, betaTwoS, sS]

/-- `T U = (1 1; 0 2)`. -/
theorem betaTwo_mul_U : betaTwo * SpecialLinearGroup.mapGL ℚ sU = betaTwoU := by
  have h (i j : Fin 2) : SpecialLinearGroup.mapGL ℚ sU i j = (sU i j : ℚ) := by simp
  ext i j
  simp only [GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h]
  fin_cases i <;> fin_cases j <;> simp [betaTwo, betaTwoU, sU]

/-- The three right cosets `Γ₁(2) h` in `Γ₁(2) T SL(2, ℤ)`. -/
theorem doubleCosets_betaTwo :
    doubleCosets (Gamma1 ((2 : ℕ+) : ℕ)) (Gamma1 ((1 : ℕ+) : ℕ)) betaTwo =
      {Quotient.mk'' betaTwo, Quotient.mk'' betaTwoS, Quotient.mk'' betaTwoU} := by
  have key (a b : GL (Fin 2) ℚ) (ha : a ∈ (Gamma1 ((2 : ℕ+) : ℕ)).map (SpecialLinearGroup.mapGL ℚ))
      (β γ : SL(2, ℤ)) (hγ : Even ((γ * β⁻¹) 0 1)) (hb : b = SpecialLinearGroup.mapGL ℚ β) :
      (Quotient.mk'' (a * betaTwo * b) :
        Quotient (QuotientGroup.rightRel ((Gamma1 ((2 : ℕ+) : ℕ)).map
          (SpecialLinearGroup.mapGL ℚ)))) =
        Quotient.mk'' (betaTwo * SpecialLinearGroup.mapGL ℚ γ) := by
    refine Quotient.sound' (QuotientGroup.rightRel_apply.2 ?_)
    have := Subgroup.mul_mem _ ((betaTwo_conj_mem_iff (γ * β⁻¹)).2 hγ) (Subgroup.inv_mem _ ha)
    convert this using 1
    rw [hb, map_mul, map_inv]
    group
  ext c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨a, ha, b, ⟨β, -, hb⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hh
    have hdet : β 0 0 * β 1 1 - β 0 1 * β 1 0 = 1 := by
      have := β.det_coe; rwa [det_fin_two] at this
    have hinv (i j : Fin 2) : (β⁻¹ : SL(2, ℤ)) i j = adjugate (β : Matrix (Fin 2) (Fin 2) ℤ) i j :=
      rfl
    rcases Int.even_or_odd (β 0 1) with h1 | h1
    · left
      rw [key a b ha β 1 (by simpa [hinv, adjugate_fin_two] using h1) hb.symm, map_one, mul_one]
    rcases Int.even_or_odd (β 0 0) with h0 | h0
    · right; left
      have e : (sS * β⁻¹ : SL(2, ℤ)) 0 1 = -β 0 0 := by
        change ((sS : Matrix (Fin 2) (Fin 2) ℤ) * (β⁻¹ : SL(2, ℤ))) 0 1 = _
        rw [Matrix.mul_apply, Fin.sum_univ_two, hinv, hinv]
        simp [adjugate_fin_two, sS]
      rw [key a b ha β sS (e ▸ h0.neg) hb.symm,
        betaTwo_mul_S]
    · right; right
      have e : (sU * β⁻¹ : SL(2, ℤ)) 0 1 = β 0 0 - β 0 1 := by
        change ((sU : Matrix (Fin 2) (Fin 2) ℤ) * (β⁻¹ : SL(2, ℤ))) 0 1 = _
        rw [Matrix.mul_apply, Fin.sum_univ_two, hinv, hinv]
        simp [adjugate_fin_two, sU]; ring
      rw [key a b ha β sU (e ▸ h0.sub_odd h1) hb.symm, betaTwo_mul_U]
  · have hmem (γ : SL(2, ℤ)) : betaTwo * SpecialLinearGroup.mapGL ℚ γ ∈ DoubleCoset.doubleCoset
        betaTwo ((Gamma1 ((2 : ℕ+) : ℕ)).map (SpecialLinearGroup.mapGL ℚ))
          ((Gamma1 ((1 : ℕ+) : ℕ)).map (SpecialLinearGroup.mapGL ℚ)) :=
      DoubleCoset.mem_doubleCoset.2 ⟨1, Subgroup.one_mem _, _,
        Subgroup.mem_map_of_mem _ (mem_gamma1_one γ), by rw [one_mul]⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨_, by simpa using hmem 1, rfl⟩
    · exact ⟨_, betaTwo_mul_S ▸ hmem sS, rfl⟩
    · exact ⟨_, betaTwo_mul_U ▸ hmem sU, rfl⟩

/-- Distinct representatives give distinct right cosets `Γ₁(2) T γ`. -/
theorem mk_betaTwo_ne (γ γ' : SL(2, ℤ)) (h : Odd ((γ' * γ⁻¹) 0 1)) :
    (Quotient.mk'' (betaTwo * SpecialLinearGroup.mapGL ℚ γ) :
      Quotient (QuotientGroup.rightRel ((Gamma1 ((2 : ℕ+) : ℕ)).map
        (SpecialLinearGroup.mapGL ℚ)))) ≠
      Quotient.mk'' (betaTwo * SpecialLinearGroup.mapGL ℚ γ') := by
  intro he
  have := QuotientGroup.rightRel_apply.1 (Quotient.exact' he)
  rw [show betaTwo * SpecialLinearGroup.mapGL ℚ γ' * (betaTwo * SpecialLinearGroup.mapGL ℚ γ)⁻¹ =
    betaTwo * SpecialLinearGroup.mapGL ℚ (γ' * γ⁻¹) * betaTwo⁻¹ by
      rw [map_mul, map_inv]; group, betaTwo_conj_mem_iff] at this
  exact (Int.not_even_iff_odd.2 h) this

/-- `β₂ : M_k(Γ₁(1); ℚ) → M_k(Γ₁(2); ℚ)` (`T = (1 0; 0 2)`) is the sum over the three right cosets
`Γ₁(2) h ⊆ Γ₁(2) T SL(2, ℤ)`, with representatives `h = (1 0; 0 2), (0 -1; 2 0), (1 1; 0 2)`.
Catalogue: nt-def-new-and-old-subspaces. -/
theorem degeneracyBeta_one_two_two (k : ℕ) (y : WeightModularSymbols.OverRat k) :
    degeneracyBeta k 1 2 2 (Representation.Coinvariants.mk _ y) =
      Representation.Coinvariants.mk _ (WeightModularSymbols.ratRep k betaTwo y) +
        Representation.Coinvariants.mk _ (WeightModularSymbols.ratRep k betaTwoS y) +
          Representation.Coinvariants.mk _ (WeightModularSymbols.ratRep k betaTwoU y) := by
  classical
  have hβ : degeneracyBeta k 1 2 2 =
      doubleCosetMap k (Gamma1 ((2 : ℕ+) : ℕ)) (Gamma1 ((1 : ℕ+) : ℕ)) betaTwo := rfl
  have hS := doubleCosets_betaTwo
  have hfin : (doubleCosets (Gamma1 ((2 : ℕ+) : ℕ)) (Gamma1 ((1 : ℕ+) : ℕ)) betaTwo).Finite :=
    hS ▸ Set.toFinite _
  have hne1 := mk_betaTwo_ne 1 sS (by
    rw [inv_one, mul_one]
    simp [sS])
  have hne2 := mk_betaTwo_ne 1 sU (by
    rw [inv_one, mul_one]
    simp [sU])
  have hne3 := mk_betaTwo_ne sS sU (by
    have hinv (i j : Fin 2) :
        (sS⁻¹ : SL(2, ℤ)) i j = adjugate (sS : Matrix (Fin 2) (Fin 2) ℤ) i j := rfl
    change Odd (((sU : Matrix (Fin 2) (Fin 2) ℤ) * (sS⁻¹ : SL(2, ℤ))) 0 1)
    rw [Matrix.mul_apply, Fin.sum_univ_two, hinv, hinv]
    simp [sU, sS, adjugate_fin_two])
  rw [map_one, mul_one] at hne1 hne2
  rw [betaTwo_mul_S] at hne1 hne3
  rw [betaTwo_mul_U] at hne2 hne3
  have hF : hfin.toFinset =
      {Quotient.mk'' betaTwo, Quotient.mk'' betaTwoS, Quotient.mk'' betaTwoU} := by
    ext c
    rw [Set.Finite.mem_toFinset, hS]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  rw [hβ]
  simp only [doubleCosetMap, Representation.Coinvariants.lift_mk, dif_pos hfin,
    LinearMap.sum_apply]
  rw [hF, Finset.sum_insert (by rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
    ⟨hne1, hne2⟩), Finset.sum_insert (by rw [Finset.mem_singleton]; exact hne3),
    Finset.sum_singleton, add_assoc]
  rfl
/-- Degenerate case: at level `N = 1` every symbol is new (no proper divisors).
Catalogue: nt-def-new-and-old-subspaces. -/
theorem newSubspace_one (k : ℕ) : newSubspace k 1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  simp only [newSubspace, Submodule.mem_iInf]
  intro M t ht hM
  exact (hM (PNat.eq (Nat.dvd_one.1 (dvd_trans (dvd_mul_right _ _) ht)))).elim

/-- Degenerate case: at level `N = 1` the old subspace is `0`.
Catalogue: nt-def-new-and-old-subspaces. -/
theorem oldSubspace_one (k : ℕ) : oldSubspace k 1 = ⊥ := by
  simp only [oldSubspace, iSup_eq_bot]
  intro M t ht hM
  exact (hM (PNat.eq (Nat.dvd_one.1 (dvd_trans (dvd_mul_right _ _) ht)))).elim

/-- Degenerate case: at level `1` every cuspidal symbol is new, so the cuspidal new subspace is the
`ℚ`-span of the cuspidal symbols.
Catalogue: nt-def-new-and-old-subspaces. -/
theorem cuspidalNewSubspace_one (k : ℕ) : cuspidalNewSubspace k 1 =
    Submodule.span ℚ (toRatCoinvariants k (Gamma1 ((1 : ℕ+) : ℕ)) ''
      (cuspidal k (Gamma1 ((1 : ℕ+) : ℕ)) : Set _)) := by
  rw [cuspidalNewSubspace, newSubspace_one, top_inf_eq]

/-- Degenerate case: at level `1` the cuspidal old subspace is `0`.
Catalogue: nt-def-new-and-old-subspaces. -/
theorem cuspidalOldSubspace_one (k : ℕ) : cuspidalOldSubspace k 1 = ⊥ := by
  rw [cuspidalOldSubspace, oldSubspace_one, bot_inf_eq]

/-- Cuspidal old symbols are old and lie in the `ℚ`-span of the cuspidal symbols.
Catalogue: nt-def-new-and-old-subspaces. -/
theorem cuspidalOldSubspace_le (k : ℕ) (N : ℕ+) : cuspidalOldSubspace k N ≤ oldSubspace k N ∧
    cuspidalOldSubspace k N ≤ Submodule.span ℚ (toRatCoinvariants k (Gamma1 N) ''
      (cuspidal k (Gamma1 N) : Set _)) :=
  ⟨inf_le_left, inf_le_right⟩

/-- At level `1`, if `w₁ = (0 -1; 1 0)` is the image of `s ∈ SL(2, ℤ)` (it is: `s = S`), then `w₁`
acts trivially: `W₁ = 1^{(2-k)/2} · id`.
Catalogue: nt-con-atkin-lehner-involution. -/
theorem atkinLehner_one (k : ℕ) (s : SL(2, ℤ))
    (hw : SpecialLinearGroup.mapGL ℚ s = ModularForm.atkinLehnerMatrix 1) :
    atkinLehner k 1 = (((((1 : ℕ+) : ℕ) : ℝ) ^ ((2 - (k : ℝ)) / 2) : ℝ) : ℂ) • LinearMap.id := by
  have : Subsingleton (ZMod ((1 : ℕ+) : ℕ)) := inferInstanceAs (Subsingleton (ZMod 1))
  have mem : ∀ γ : SL(2, ℤ), γ ∈ Gamma1 ((1 : ℕ+) : ℕ) := fun γ =>
    (Gamma1_mem _ γ).2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hconj : ∀ b ∈ (Gamma1 ((1 : ℕ+) : ℕ)).map (SpecialLinearGroup.mapGL ℚ),
      SpecialLinearGroup.mapGL ℚ s * b * (SpecialLinearGroup.mapGL ℚ s)⁻¹ ∈
        (Gamma1 ((1 : ℕ+) : ℕ)).map (SpecialLinearGroup.mapGL ℚ) := by
    rintro _ ⟨γ, -, rfl⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    exact Subgroup.mem_map_of_mem _ (mem _)
  have hid : doubleCosetMap k (Gamma1 ((1 : ℕ+) : ℕ)) (Gamma1 ((1 : ℕ+) : ℕ))
      (ModularForm.atkinLehnerMatrix 1) = LinearMap.id := by
    rw [← hw]
    refine Representation.Coinvariants.hom_ext (LinearMap.ext fun y => ?_)
    have e := doubleCosetMap_mk_of_conj k _ _ _ hconj y
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [e]
    exact Representation.Coinvariants.mk_self_apply ((WeightModularSymbols.ratRep k).comp
      ((Gamma1 ((1 : ℕ+) : ℕ)).map (SpecialLinearGroup.mapGL ℚ)).subtype)
      ⟨SpecialLinearGroup.mapGL ℚ s, Subgroup.mem_map_of_mem _ (mem s)⟩ y
  rw [atkinLehner, hid, LinearMap.baseChange_id]

/-- Normalisation: for `N = 4`, `k = 4` the factor `N^{(2-k)/2}` is `1/4`.
Catalogue: nt-con-atkin-lehner-involution. -/
theorem atkinLehner_four_four : atkinLehner 4 4 = (4⁻¹ : ℂ) •
    (doubleCosetMap 4 (Gamma1 ((4 : ℕ+) : ℕ)) (Gamma1 ((4 : ℕ+) : ℕ))
      (ModularForm.atkinLehnerMatrix 4)).baseChange ℂ := by
  have h : ((((4 : ℕ+) : ℕ) : ℝ) ^ ((2 - ((4 : ℕ) : ℝ)) / 2) : ℝ) = 4⁻¹ := by
    rw [show (2 - ((4 : ℕ) : ℝ)) / 2 = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  rw [atkinLehner, h, Complex.ofReal_inv, Complex.ofReal_ofNat]

open MvPolynomial in
/-- A homogeneous `P` of degree `n` has `P(c X, c Y) = cⁿ P`. -/
theorem aeval_C_mul_X_of_isHomogeneous {n : ℕ} (c : ℚ) (P : MvPolynomial (Fin 2) ℚ)
    (hP : P.IsHomogeneous n) : aeval (fun i => C c * X i) P = C (c ^ n) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = n := by
    have := hP (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum_fintype] using this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), monomial_eq,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow, Finset.prod_mul_distrib, algebraMap_eq, ← C_pow]
  rw [← map_prod, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- `w_N` normalises `Γ₁(N)`. -/
theorem atkinLehnerMatrix_conj (N : ℕ+) : ∀ b ∈ (Gamma1 N).map (SpecialLinearGroup.mapGL ℚ),
    ModularForm.atkinLehnerMatrix N * b * (ModularForm.atkinLehnerMatrix N)⁻¹ ∈
      (Gamma1 N).map (SpecialLinearGroup.mapGL ℚ) := by
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨ha, hd, hc⟩ := (Gamma1_mem N γ).1 hγ
  obtain ⟨c, hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe; rwa [det_fin_two] at this
  let δ : SL(2, ℤ) := ⟨!![γ 1 1, -c; -((N : ℤ) * γ 0 1), γ 0 0], by
    simp only [det_fin_two_of]; rw [hc'] at hdet; linear_combination hdet⟩
  refine ⟨δ, (Gamma1_mem N δ).2 ⟨by simpa [δ] using hd, by simpa [δ] using ha, by simp [δ]⟩, ?_⟩
  have hδ (i j : Fin 2) : SpecialLinearGroup.mapGL ℚ δ i j = (δ i j : ℚ) := by simp
  rw [eq_mul_inv_iff_mul_eq]
  ext i j
  simp only [GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hδ]
  fin_cases i <;> fin_cases j <;>
    simp [δ, ModularForm.atkinLehnerMatrix, SpecialLinearGroup.mapGL_coe_matrix, hc'] <;> ring

/-- `w_N² = -N` (a scalar) fixes every cusp. -/
theorem atkinLehnerMatrix_mul_self_smul (N : ℕ+) (α : OnePoint ℚ) :
    (ModularForm.atkinLehnerMatrix N * ModularForm.atkinLehnerMatrix N) • α = α := by
  have hN : (N : ℚ) ≠ 0 := by exact_mod_cast N.ne_zero
  induction α using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite, if_pos]
    simp [ModularForm.atkinLehnerMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  | coe r =>
    rw [OnePoint.smul_some_eq_ite]
    simp [ModularForm.atkinLehnerMatrix, Matrix.mul_apply, Fin.sum_univ_two, hN]

/-- A matrix fixing every cusp acts trivially on `M₂`. -/
theorem glRep_eq_self (g : GL (Fin 2) ℚ) (hg : ∀ α : OnePoint ℚ, g • α = α)
    (m : ModularSymbols) : glRep g m = m := by
  induction m using Submodule.Quotient.induction_on with
  | H m =>
  induction m using Submodule.Quotient.induction_on with
  | H f =>
  change (Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.mapDomain (g • ·) f)) :
    ModularSymbols) = _
  have : (g • · : OnePoint ℚ × OnePoint ℚ → OnePoint ℚ × OnePoint ℚ) = id :=
    funext fun x => Prod.ext (hg x.1) (hg x.2)
  rw [this, Finsupp.mapDomain_id]

open MvPolynomial in
/-- `w_N² = -N` acts on `ℚ[X, Y]_n` by `(-N)^n`. -/
theorem glPolyRep_atkinLehnerMatrix_mul_self (N : ℕ+) (n : ℕ)
    (P : homogeneousSubmodule (Fin 2) ℚ n) :
    glPolyRep ℚ n (ModularForm.atkinLehnerMatrix N * ModularForm.atkinLehnerMatrix N) P =
      (-(N : ℚ)) ^ n • P := by
  refine Subtype.ext ?_
  have hsub : (fun i => ∑ j, C (adjugate ((ModularForm.atkinLehnerMatrix N *
      ModularForm.atkinLehnerMatrix N : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) i j) * X j) =
      fun i => C (-(N : ℚ)) * X i := by
    funext i
    fin_cases i <;>
      simp [ModularForm.atkinLehnerMatrix, adjugate_fin_two, Fin.sum_univ_two]
  change aeval _ (P : MvPolynomial (Fin 2) ℚ) = _
  beta_reduce
  rw [hsub, aeval_C_mul_X_of_isHomogeneous _ _ ((mem_homogeneousSubmodule _ _).1 P.2),
    Submodule.coe_smul, smul_eq_C_mul]

/-- `w_N²` acts on `M_k ⊗ ℚ` by `(-N)^{k-2}`. -/
theorem ratRep_atkinLehnerMatrix_mul_self (k : ℕ) (N : ℕ+) (y : WeightModularSymbols.OverRat k) :
    WeightModularSymbols.ratRep k
      (ModularForm.atkinLehnerMatrix N * ModularForm.atkinLehnerMatrix N) y =
      (-(N : ℚ)) ^ (k - 2) • y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
  | tmul P m =>
    change TensorProduct.AlgebraTensorModule.map _ _ (P ⊗ₜ m) = _
    rw [TensorProduct.AlgebraTensorModule.map_tmul, glPolyRep_atkinLehnerMatrix_mul_self,
      glRep_eq_self _ (atkinLehnerMatrix_mul_self_smul N), TensorProduct.smul_tmul']

/-- `[Γ₁(N) w_N Γ₁(N)]² = (-N)^{k-2}` on `M_k(Γ₁(N); ℚ)`. -/
theorem doubleCosetMap_atkinLehnerMatrix_comp_self (k : ℕ) (N : ℕ+) :
    doubleCosetMap k (Gamma1 N) (Gamma1 N) (ModularForm.atkinLehnerMatrix N) ∘ₗ
      doubleCosetMap k (Gamma1 N) (Gamma1 N) (ModularForm.atkinLehnerMatrix N) =
      (-(N : ℚ)) ^ (k - 2) • LinearMap.id := by
  refine Representation.Coinvariants.hom_ext (LinearMap.ext fun y => ?_)
  change doubleCosetMap k (Gamma1 N) (Gamma1 N) (ModularForm.atkinLehnerMatrix N)
    (doubleCosetMap k (Gamma1 N) (Gamma1 N) (ModularForm.atkinLehnerMatrix N)
      (Representation.Coinvariants.mk _ y)) =
    (-(N : ℚ)) ^ (k - 2) • Representation.Coinvariants.mk _ y
  rw [doubleCosetMap_mk_of_conj k _ _ _ (atkinLehnerMatrix_conj N),
    doubleCosetMap_mk_of_conj k _ _ _ (atkinLehnerMatrix_conj N), ← Module.End.mul_apply,
    ← map_mul, ratRep_atkinLehnerMatrix_mul_self, map_smul]

/-- The base change of `[Γ₁(N) w_N Γ₁(N)]` squares to `(-N)^{k-2}`. -/
theorem baseChange_atkinLehnerMatrix_apply_apply (k : ℕ) (N : ℕ+)
    (x : ℂ ⊗[ℚ] RatCoinvariants k (Gamma1 N)) :
    (doubleCosetMap k (Gamma1 N) (Gamma1 N) (ModularForm.atkinLehnerMatrix N)).baseChange ℂ
      ((doubleCosetMap k (Gamma1 N) (Gamma1 N) (ModularForm.atkinLehnerMatrix N)).baseChange ℂ
        x) = (((-(N : ℚ)) ^ (k - 2) : ℚ) : ℂ) • x := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    doubleCosetMap_atkinLehnerMatrix_comp_self, LinearMap.baseChange_smul,
    LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply]
  exact (algebraMap_smul ℂ _ x).symm

/-- Characterisation: `W_N² = (-1)^k` for `k ≥ 2`.
Catalogue: nt-con-atkin-lehner-involution. -/
theorem atkinLehner_mul_self (k : ℕ) (hk : 2 ≤ k) (N : ℕ+) :
    atkinLehner k N * atkinLehner k N = ((-1 : ℂ) ^ k) • 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast N.pos
  have hc : ((N : ℝ) ^ ((2 - k : ℝ) / 2)) * ((N : ℝ) ^ ((2 - k : ℝ) / 2)) *
      (N : ℝ) ^ (k - 2) = 1 := by
    rw [← Real.rpow_add hN, ← Real.rpow_natCast, ← Real.rpow_add hN, Nat.cast_sub hk]
    norm_num
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]
  simp only [atkinLehner, LinearMap.smul_apply, map_smul,
    baseChange_atkinLehnerMatrix_apply_apply, smul_smul]
  congr 1
  have h1 : (((-(N : ℚ)) ^ (k - 2) : ℚ) : ℂ) = (-1) ^ k * (((N : ℝ) ^ (k - 2) : ℝ) : ℂ) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, neg_pow, pow_add]
    push_cast
    ring
  have h2 : ((((N : ℝ) ^ ((2 - k : ℝ) / 2) : ℝ) : ℂ)) * ((((N : ℝ) ^ ((2 - k : ℝ) / 2) : ℝ) : ℂ)) *
      (((N : ℝ) ^ (k - 2) : ℝ) : ℂ) = 1 := by exact_mod_cast hc
  rw [h1]
  linear_combination (-1 : ℂ) ^ k * h2

/-- If `a₁(f) = 1` (a newform), then `T₁ - 1 ∈ I_f`.
Catalogue: nt-def-the-hecke-ideal-i-f-and-the-i-eigenspace-of-the-dual-of-modu. -/
theorem T_one_sub_one_mem_heckeIdeal {N : ℕ+} {k : ℤ} (f : ModularForm (Gamma1 N) k)
    (hf : (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1) :
    ModularForm.HeckeAlgebra.T 1 - 1 ∈ ModularForm.heckeIdeal f := by
  simp [ModularForm.heckeIdeal, ModularForm.HeckeAlgebra.T, RingHom.mem_ker, hf]

/-- `I_f` is a proper ideal: `1 ∉ I_f`.
Catalogue: nt-def-the-hecke-ideal-i-f-and-the-i-eigenspace-of-the-dual-of-modu. -/
theorem one_notMem_heckeIdeal {N : ℕ+} {k : ℤ} (f : ModularForm (Gamma1 N) k) :
    (1 : ModularForm.HeckeAlgebra) ∉ ModularForm.heckeIdeal f := by
  simp [ModularForm.heckeIdeal, RingHom.mem_ker]

/-- Degenerate case: the eigenspace of the unit ideal is `0`.
Catalogue: nt-def-the-hecke-ideal-i-f-and-the-i-eigenspace-of-the-dual-of-modu. -/
theorem dualEigenspace_top {k : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ} (ρ : HeckeAction k Γ N) :
    dualEigenspace ρ ⊤ = ⊥ := by
  refine eq_bot_iff.2 fun φ hφ => ?_
  simp only [dualEigenspace, Submodule.mem_iInf] at hφ
  have h := hφ 1 Submodule.mem_top
  rw [LinearMap.mem_ker, map_one, Module.Dual.transpose_apply, Module.End.one_eq_id,
    LinearMap.comp_id] at h
  exact (Submodule.mem_bot ℚ).2 h

/-- A dual eigenvector for `I_f` (`a₁(f) = 1`) is fixed by `T₁`: `φ ∘ T₁ = φ`.
Catalogue: nt-def-the-hecke-ideal-i-f-and-the-i-eigenspace-of-the-dual-of-modu. -/
theorem dualEigenspace_heckeIdeal_T_one {N : ℕ+} {k : ℤ} {k' : ℕ} {Γ : Subgroup SL(2, ℤ)} {N' : ℕ}
    (ρ : HeckeAction k' Γ N') (f : ModularForm (Gamma1 N) k)
    (hf : (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1)
    (h : ModularSymbols.IsHeckePair Γ {g | ∃ γ ∈ Γ, ∃ δ ∈ gamma1HeckeSetGL N' ((1 : ℕ+) : ℕ),
      g = SpecialLinearGroup.mapGL ℚ γ * δ})
    (φ : Module.Dual ℚ (RatCoinvariants k' Γ))
    (hφ : φ ∈ dualEigenspace ρ (ModularForm.heckeIdeal f)) :
    φ ∘ₗ heckeOperator k' Γ _ h = φ := by
  simp only [dualEigenspace, Submodule.mem_iInf] at hφ
  have h1 := hφ _ (T_one_sub_one_mem_heckeIdeal f hf)
  rw [LinearMap.mem_ker, Module.Dual.transpose_apply, map_sub, map_one, ρ.map_T 1 h,
    LinearMap.comp_sub, sub_eq_zero, Module.End.one_eq_id, LinearMap.comp_id] at h1
  exact h1

/-- `V = ℚ`, `T_n = n + 1`, `x = 1`, `ψ = id`, `m = 2` gives `2 q + 3 q²`.
Catalogue: nt-con-merel-s-algorithm-for-a-basis-of-cusp-forms. -/
theorem merelQExpansion_test :
    merelQExpansion (fun n : ℕ => ((n : ℚ) + 1) • (1 : Module.End ℚ ℚ)) 1 2 LinearMap.id =
      Polynomial.monomial 1 2 + Polynomial.monomial 2 3 := by
  rw [merelQExpansion, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Module.Dual.eval_apply, LinearMap.id_apply,
    LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one]
  norm_num

/-- No constant term: the outputs are `q`-expansions of cusp forms.
Catalogue: nt-con-merel-s-algorithm-for-a-basis-of-cusp-forms. -/
theorem merelQExpansion_coeff_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ℕ → Module.End K V) (x : V) (m : ℕ) (ψ : Module.Dual K V) :
    (merelQExpansion T x m ψ).coeff 0 = 0 := by
  simp only [merelQExpansion, LinearMap.sum_apply, LinearMap.comp_apply,
    Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  exact Finset.sum_eq_zero fun n hn => if_neg (by have := (Finset.mem_Icc.1 hn).1; omega)

/-- The eigenvalue of `t` is the class of `t` in `𝕋 / Ann(w₀)`.
Catalogue: nt-con-algorithm-for-a-system-of-hecke-eigenvalues-via-modular-symb. -/
theorem heckeEigenvalue_apply {𝕋 W : Type*} [CommRing 𝕋] [AddCommGroup W] [Module 𝕋 W] (w₀ : W)
    (hw : Function.Surjective (LinearMap.toSpanSingleton 𝕋 W w₀)) (t : 𝕋) :
    heckeEigenvalue w₀ hw t = Submodule.Quotient.mk t := by
  simp only [heckeEigenvalue, eigenvalueEquiv, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]

/-- `ℚ` as a `ℚ[X]`-module with `X` acting by `2`. -/
abbrev W2 : Type := Module.AEval' (2 • LinearMap.id : Module.End ℚ ℚ)

/-- The generator `1` of `W2`. -/
def w2 : W2 := Module.AEval'.of _ 1

/-- `1` generates `W2`. -/
theorem w2_surjective :
    Function.Surjective (LinearMap.toSpanSingleton (Polynomial ℚ) W2 w2) := by
  intro w
  refine ⟨Polynomial.C ((Module.AEval'.of _).symm w), ?_⟩
  rw [LinearMap.toSpanSingleton_apply, Module.AEval.C_smul, w2, ← map_smul, smul_eq_mul, mul_one,
    LinearEquiv.apply_symm_apply]

/-- On `ℚ` with `T = X` acting by `2`, the eigenvalue of `X` is `2`.
Catalogue: nt-con-algorithm-for-a-system-of-hecke-eigenvalues-via-modular-symb. -/
theorem heckeEigenvalue_X :
    heckeEigenvalue w2 w2_surjective Polynomial.X = Submodule.Quotient.mk (Polynomial.C 2) := by
  rw [heckeEigenvalue_apply]
  refine (Submodule.Quotient.eq _).2 (LinearMap.mem_ker.2 ?_)
  rw [LinearMap.toSpanSingleton_apply, sub_smul, w2, Module.AEval'.X_smul_of,
    Module.AEval.C_smul, ← map_smul, sub_eq_zero]
  simp

/-- The curve's `c₄` (Mathlib's normalisation) is `c₄(Λ)`.
Catalogue: nt-con-algorithm-to-compute-all-elliptic-curves-of-a-given-conducto. -/
theorem toWeierstrassCurve_c₄ (L : PeriodPair) : L.toWeierstrassCurve.c₄ = L.c₄ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    PeriodPair.toWeierstrassCurve]
  ring

/-- The curve's `c₆` (Mathlib's normalisation) is `c₆(Λ)`.
Catalogue: nt-con-algorithm-to-compute-all-elliptic-curves-of-a-given-conducto. -/
theorem toWeierstrassCurve_c₆ (L : PeriodPair) : L.toWeierstrassCurve.c₆ = L.c₆ := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    PeriodPair.toWeierstrassCurve]
  ring

/-- The discriminant is the classical `Δ(Λ) = g₂³ - 27 g₃²`.
Catalogue: nt-con-algorithm-to-compute-all-elliptic-curves-of-a-given-conducto. -/
theorem toWeierstrassCurve_Δ (L : PeriodPair) :
    L.toWeierstrassCurve.Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, PeriodPair.toWeierstrassCurve, PeriodPair.c₄, PeriodPair.c₆]
  ring

/-- `z ↦ (℘(z), ℘'(z)/2)` lands on `E_Λ` (uniformisation by the lattice's `℘`).
Catalogue: nt-con-algorithm-to-compute-all-elliptic-curves-of-a-given-conducto. -/
theorem toWeierstrassCurve_equation (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    L.toWeierstrassCurve.toAffine.Equation (L.weierstrassP z) (L.derivWeierstrassP z / 2) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have h := L.derivWeierstrassP_sq z hz
  simp only [PeriodPair.toWeierstrassCurve, PeriodPair.c₄, PeriodPair.c₆]
  linear_combination h / 4

end ModularSymbols.AlgorithmSanity
