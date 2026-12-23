/-
The bigraded homotopy type of a complex over F[v] is the filtered homotopy type of its value at one.
-/
import Canon.FloerAnalysis.FilteredHomotopy
import Canon.Lemmas.GradedModule.Internal
import Canon.Lemmas.FurtherNotions.BigradedHomotopy
import Canon.Models.FurtherNotions.BigradedBaseChange
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Bigraded complexes over a polynomial ring and filtered complexes

A bigraded complex over `F[v]`, where `v` has positive Alexander degree, becomes a complex over `F`
when `v` is set to one, filtered by the Alexander gradings of the basis.  A power of `v` in a
coefficient is determined by the gradings, so nothing is lost: the complexes over `F[v]` are
homotopy equivalent as bigraded complexes exactly when the complexes over `F` are homotopy
equivalent as filtered ones.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `FurtherNotions.FilteredHomotopyType.homotopyEquivalent_iff`.
-/

namespace FurtherNotions

namespace FilteredHomotopyType

open BigradedBaseChange BorderedKnot BigradedVComplex Polynomial

set_option maxSynthPendingDepth 3

attribute [local instance] Classical.propDecidable

variable {w : ℚ} {C C' C'' : BigradedVComplex w}

/-- The value of a polynomial at one, in the polynomial ring without variables. -/
noncomputable def atOne : (ZMod 2)[X] →+* MvPolynomial (Fin 0) (ZMod 2) :=
  MvPolynomial.C.comp (evalRingHom 1)

/-- The elements of Maslov grading `e` over the field with two elements. -/
noncomputable def maslovPart (C : BigradedVComplex w) (e : ℤ) :
    AddSubgroup (C.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)) :=
  (Finsupp.supported _ (MvPolynomial (Fin 0) (ZMod 2)) {g | C.maslov g = e}).toAddSubgroup

/-- The elements of Alexander filtration level at most `s`. -/
noncomputable def alexanderLevel (C : BigradedVComplex w) (s : Unit → ℚ) :
    Submodule (MvPolynomial (Fin 0) (ZMod 2)) (C.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)) :=
  Finsupp.supported _ _ {g | C.alexander g ≤ s ()}

/-- The generators of an element of a Maslov part. -/
theorem mem_maslovPart_iff {e : ℤ} {z : C.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)} :
    z ∈ maslovPart C e ↔ ∀ g, z g ≠ 0 → C.maslov g = e := by
  refine (Finsupp.mem_supported' (R := MvPolynomial (Fin 0) (ZMod 2)) z).trans ?_
  exact forall_congr' fun g => not_imp_comm

/-- The generators of an element of an Alexander level. -/
theorem mem_alexanderLevel_iff {s : Unit → ℚ} {z : C.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)} :
    z ∈ alexanderLevel C s ↔ ∀ g, z g ≠ 0 → C.alexander g ≤ s () := by
  refine (Finsupp.mem_supported' (R := MvPolynomial (Fin 0) (ZMod 2)) z).trans ?_
  exact forall_congr' fun g => not_imp_comm

/-- An entry that does not vanish at one has a term. -/
theorem exists_coeff_ne_zero {p : (ZMod 2)[X]} (h : atOne p ≠ 0) : ∃ n, p.coeff n ≠ 0 := by
  by_contra h0
  push Not at h0
  exact h (by rw [show p = 0 from Polynomial.ext h0, map_zero])

/-- The map of a graded matrix moves the Maslov gradings by its degree. -/
theorem baseMap_mem_maslovPart {e : ℤ} {P : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    (hP : IsGradedMatrix C C' e P) (d : ℤ) (z : C.Gen →₀ MvPolynomial (Fin 0) (ZMod 2))
    (hz : z ∈ maslovPart C d) : baseMap atOne P z ∈ maslovPart C' (d + e) := by
  refine mem_maslovPart_iff.2 fun h h1 => ?_
  rw [baseMap_apply] at h1
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨n, hn⟩ := exists_coeff_ne_zero (right_ne_zero_of_mul hg)
  rw [← mem_maslovPart_iff.1 hz g (left_ne_zero_of_mul hg)]
  exact (hP g h n hn).1

/-- The map of a graded matrix keeps the Alexander filtration. -/
theorem baseMap_mem_alexanderLevel (hw : 0 ≤ w) {e : ℤ} {P : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    (hP : IsGradedMatrix C C' e P) (s : Unit → ℚ)
    (z : C.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)) (hz : z ∈ alexanderLevel C s) :
    baseMap atOne P z ∈ alexanderLevel C' s := by
  refine mem_alexanderLevel_iff.2 fun h h1 => ?_
  rw [baseMap_apply] at h1
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨n, hn⟩ := exists_coeff_ne_zero (right_ne_zero_of_mul hg)
  have h2 := mem_alexanderLevel_iff.1 hz g (left_ne_zero_of_mul hg)
  have h3 := (hP g h n hn).2
  have h4 : 0 ≤ n * w := mul_nonneg n.cast_nonneg hw
  linarith

/-- The differential of a complex lowers the Maslov grading by one. -/
theorem isGradedMatrix_matrix (hC : C.IsComplex) : IsGradedMatrix C C (-1) C.matrix :=
  fun g h n hn => hC.2 g h n hn

/-- The differential of a complex has square zero. -/
theorem matrix_mul_matrix (hC : C.IsComplex) : C.matrix * C.matrix = 0 :=
  Matrix.ext fun g k => (Matrix.mul_apply ..).trans (hC.1 g k)

/-- **The value at one of a bigraded complex is a filtered complex** over the field with two
elements. -/
theorem isFilteredComplex_baseMap (hw : 0 ≤ w) (hC : C.IsComplex) :
    Grid.IsFilteredComplex (fun i : Fin 0 => i.elim0) (maslovPart C) (alexanderLevel C)
      (baseMap atOne C.matrix) where
  weight_nonneg i := i.elim0
  grade_isInternal := by
    refine GradedModule.isInternal_of_coe_eq
      (ℳ := fun e => Finsupp.supported (MvPolynomial (Fin 0) (ZMod 2))
        (MvPolynomial (Fin 0) (ZMod 2)) {g | C.maslov g = e}) (fun _ => rfl) ?_
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun k => (Finsupp.disjoint_supported_supported disjoint_compl_right).mono_right
      (iSup₂_le fun j hj => Finsupp.supported_mono fun x hx h => hj (hx.symm.trans h)), ?_⟩
    rw [← Finsupp.supported_iUnion, Set.eq_univ_of_forall fun x => Set.mem_iUnion.2
      ⟨C.maslov x, rfl⟩, Finsupp.supported_univ]
  C_smul_mem_grade a e m hm := Submodule.smul_mem _ _ hm
  X_smul_mem_grade i := i.elim0
  level_mono s t hst := Finsupp.supported_mono fun g hg => le_trans hg (hst ())
  X_smul_mem_level i := i.elim0
  exists_level_eq_top := by
    refine ⟨fun _ => ∑ g, |C.alexander g|, fun s hs => eq_top_iff.2 fun z _ =>
      mem_alexanderLevel_iff.2 fun g _ => ?_⟩
    exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun g => |C.alexander g|)
      (fun g _ => abs_nonneg _) (Finset.mem_univ g))).trans (hs ())
  level_le_iSup_inf_grade s z hz := by
    rw [← Finsupp.sum_single z]
    refine sum_mem fun g hg => AddSubgroup.mem_iSup_of_mem (C.maslov g) ⟨?_, ?_⟩
    · exact mem_alexanderLevel_iff.2 fun k hk => by
        obtain ⟨rfl, h0⟩ := Finsupp.single_apply_ne_zero.1 hk
        exact mem_alexanderLevel_iff.1 hz k h0
    · exact mem_maslovPart_iff.2 fun k hk => by rw [(Finsupp.single_apply_ne_zero.1 hk).1]
  d_mem_level s m hm := baseMap_mem_alexanderLevel hw (isGradedMatrix_matrix hC) s m hm
  d_mem_grade e m hm := baseMap_mem_maslovPart (isGradedMatrix_matrix hC) e m hm
  d_comp_d := by
    rw [← baseMap_mul, matrix_mul_matrix hC]
    refine LinearMap.ext fun z => Finsupp.ext fun k => ?_
    simp [baseMap_apply]

/-- **A graded matrix is determined by its value at one**, as the powers of the variable are
determined by the gradings. -/
theorem eq_of_baseMap_eq (hw : w ≠ 0) {e : ℤ} {P Q : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    (hP : IsGradedMatrix C C' e P) (hQ : IsGradedMatrix C C' e Q)
    (h : baseMap atOne P = baseMap atOne Q) : P = Q := by
  refine eq_of_add_eq_zero (Matrix.ext fun g k => by_contra fun h0 => ?_)
  obtain ⟨n, hn⟩ := not_forall.1 fun h1 => h0 (Polynomial.ext h1)
  have hR := hP.add hQ
  have h1 : (P + Q) g k = monomial n (((P + Q) g k).coeff n) := by
    refine Polynomial.ext fun m => ?_
    rw [coeff_monomial]
    split_ifs with hnm
    · rw [hnm]
    · by_contra hm
      refine hnm (Nat.cast_injective (R := ℚ) (mul_right_cancel₀ hw ?_))
      linarith [(hR g k n hn).2, (hR g k m hm).2]
  have h2 : atOne ((P + Q) g k) = 0 := by
    rw [Matrix.add_apply, map_add, ← baseMap_single, ← baseMap_single, h, ← two_smul ℕ]
    have : (2 : MvPolynomial (Fin 0) (ZMod 2)) = 0 := by
      have h3 : ((2 : ZMod 2)) = 0 := by decide
      exact (map_ofNat (MvPolynomial.C (σ := Fin 0) (R := ZMod 2)) 2).symm.trans
        ((congrArg _ h3).trans (map_zero _))
    rw [two_nsmul, ← two_mul, this, zero_mul]
  rw [h1] at h2
  refine hn (MvPolynomial.C_injective (Fin 0) (ZMod 2) ?_)
  refine Eq.trans ?_ (h2.trans (map_zero (MvPolynomial.C (σ := Fin 0) (R := ZMod 2))).symm)
  simp [atOne]

/-- **Every filtered map is the value at one** of a graded matrix, if the Alexander gradings are
multiples of the degree of the variable. -/
theorem exists_baseMap_eq (hw : 0 < w) (hC : ∀ g, ∃ z : ℤ, C.alexander g = z * w)
    (hC' : ∀ g, ∃ z : ℤ, C'.alexander g = z * w) {e : ℤ}
    {f : (C.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)) →ₗ[MvPolynomial (Fin 0) (ZMod 2)]
      C'.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)}
    (h1 : ∀ d, ∀ z ∈ maslovPart C d, f z ∈ maslovPart C' (d + e))
    (h2 : ∀ s, ∀ z ∈ alexanderLevel C s, f z ∈ alexanderLevel C' s) :
    ∃ P : Matrix C.Gen C'.Gen (ZMod 2)[X], IsGradedMatrix C C' e P ∧ baseMap atOne P = f := by
  choose a ha using hC
  choose a' ha' using hC'
  let c : C.Gen → C'.Gen → ZMod 2 := fun g h =>
    MvPolynomial.constantCoeff (f (Finsupp.single g 1) h)
  have hc : ∀ g h, MvPolynomial.C (c g h) = f (Finsupp.single g 1) h := fun g h =>
    (MvPolynomial.eq_C_of_isEmpty _).symm
  refine ⟨Matrix.of fun g h => monomial (a g - a' h).toNat (c g h), fun g h n hn => ?_, ?_⟩
  · rw [Matrix.of_apply, coeff_monomial] at hn
    split_ifs at hn with hgh
    · have h3 : f (Finsupp.single g 1) h ≠ 0 := fun h0 => hn (by
        simp only [c, h0, map_zero])
      have h4 := mem_maslovPart_iff.1 (h1 (C.maslov g) (Finsupp.single g 1)
        (mem_maslovPart_iff.2 fun k hk => by rw [(Finsupp.single_apply_ne_zero.1 hk).1])) h h3
      have h5 := mem_alexanderLevel_iff.1 (h2 (fun _ => C.alexander g) (Finsupp.single g 1)
        (mem_alexanderLevel_iff.2 fun k hk => by rw [(Finsupp.single_apply_ne_zero.1 hk).1])) h h3
      refine ⟨h4, ?_⟩
      rw [ha, ha'] at h5 ⊢
      have h6 : a' h ≤ a g := by exact_mod_cast le_of_mul_le_mul_right h5 hw
      have h7 : ((a g - a' h).toNat : ℚ) = a g - a' h := by
        exact_mod_cast congrArg (Int.cast (R := ℚ)) (Int.toNat_of_nonneg (sub_nonneg.2 h6))
      rw [← hgh, h7]
      ring
    · exact absurd rfl hn
  · refine Finsupp.lhom_ext fun g r => Finsupp.ext fun h => ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      baseMap_single, ← hc]
    simp [atOne]

/-- **The bigraded homotopy type over `F[v]` is the filtered homotopy type at `v = 1`.**  Two
bigraded complexes, with Alexander gradings in the multiples of the degree of the variable, are
homotopy equivalent exactly when their values at one are so as filtered complexes over the field
with two elements. -/
theorem homotopyEquivalent_iff (hw : 0 < w) (hC : C.IsComplex)
    (hC' : C'.IsComplex) (hA : ∀ g, ∃ z : ℤ, C.alexander g = z * w)
    (hA' : ∀ g, ∃ z : ℤ, C'.alexander g = z * w) :
    BigradedHomotopyEquivalent C C' ↔
      FloerAnalysis.FilteredHomotopyEquivalent (fun i : Fin 0 => i.elim0)
        (maslovPart C) (alexanderLevel C) (baseMap atOne C.matrix)
        (maslovPart C') (alexanderLevel C') (baseMap atOne C'.matrix) := by
  rw [bigradedHomotopyEquivalent_iff]
  have hneg : ∀ {D : BigradedVComplex w}
      (f : (D.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)) →ₗ[MvPolynomial (Fin 0) (ZMod 2)]
        D.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)), f - LinearMap.id = f + LinearMap.id := by
    intro D f
    have h2 : (-1 : MvPolynomial (Fin 0) (ZMod 2)) = 1 := by
      rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg]
      exact congrArg MvPolynomial.C (show (-1 : ZMod 2) = 1 by decide)
    rw [sub_eq_add_neg, ← neg_one_smul (MvPolynomial (Fin 0) (ZMod 2)) LinearMap.id, h2, one_smul]
  constructor
  · rintro ⟨-, -, P, Q, A, B, ⟨hP, hQ⟩, ⟨hA, hB⟩, ⟨gP, gQ⟩, gA, gB⟩
    refine ⟨isFilteredComplex_baseMap hw.le hC, isFilteredComplex_baseMap hw.le hC',
      baseMap atOne P, baseMap atOne Q, baseMap atOne A, baseMap atOne B, ?_, ?_,
      baseMap_mem_maslovPart gA, baseMap_mem_maslovPart gB, baseMap_mem_alexanderLevel hw.le gP,
      baseMap_mem_alexanderLevel hw.le gQ, baseMap_mem_alexanderLevel hw.le gA,
      baseMap_mem_alexanderLevel hw.le gB, ?_, ?_, ?_, ?_⟩
    · simpa only [add_zero] using baseMap_mem_maslovPart gP
    · simpa only [add_zero] using baseMap_mem_maslovPart gQ
    · rw [← baseMap_mul, ← baseMap_mul, hP]
    · rw [← baseMap_mul, ← baseMap_mul, hQ]
    · rw [hneg, ← baseMap_mul, ← baseMap_mul, ← baseMap_mul, ← baseMap_add, ← baseMap_one,
        ← baseMap_add, hA, add_comm]
    · rw [hneg, ← baseMap_mul, ← baseMap_mul, ← baseMap_mul, ← baseMap_add, ← baseMap_one,
        ← baseMap_add, hB, add_comm]
  · rintro ⟨-, -, f, g, h, h', f1, g1, h1, h1', f2, g2, h2, h2', hf, hg, hh, hh'⟩
    obtain ⟨P, gP, rfl⟩ := exists_baseMap_eq hw hA hA' (e := 0)
      (by simpa only [add_zero] using f1) f2
    obtain ⟨Q, gQ, rfl⟩ := exists_baseMap_eq hw hA' hA (e := 0)
      (by simpa only [add_zero] using g1) g2
    obtain ⟨A, gA, rfl⟩ := exists_baseMap_eq hw hA hA h1 h2
    obtain ⟨B, gB, rfl⟩ := exists_baseMap_eq hw hA' hA' h1' h2'
    have gC := isGradedMatrix_matrix hC
    have gC' := isGradedMatrix_matrix hC'
    refine ⟨hC, hC', P, Q, A, B, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨gP, gQ⟩, gA, gB⟩
    · refine eq_of_baseMap_eq hw.ne' (by simpa using gC.mul gP) (by simpa using gP.mul gC') ?_
      rw [baseMap_mul, baseMap_mul, hf]
    · refine eq_of_baseMap_eq hw.ne' (by simpa using gC'.mul gQ) (by simpa using gQ.mul gC) ?_
      rw [baseMap_mul, baseMap_mul, hg]
    · refine eq_of_baseMap_eq hw.ne' ((show IsGradedMatrix C C 0 (P * Q) by
        simpa using gP.mul gQ).add isGradedMatrix_one)
        ((show IsGradedMatrix C C 0 _ by simpa using gC.mul gA).add
          (show IsGradedMatrix C C 0 _ by simpa using gA.mul gC)) ?_
      rw [hneg, ← baseMap_mul, ← baseMap_mul, ← baseMap_mul, ← baseMap_add, ← baseMap_one,
        ← baseMap_add] at hh
      rw [← hh, add_comm]
    · refine eq_of_baseMap_eq hw.ne' ((show IsGradedMatrix C' C' 0 (Q * P) by
        simpa using gQ.mul gP).add isGradedMatrix_one)
        ((show IsGradedMatrix C' C' 0 _ by simpa using gC'.mul gB).add
          (show IsGradedMatrix C' C' 0 _ by simpa using gB.mul gC')) ?_
      rw [hneg, ← baseMap_mul, ← baseMap_mul, ← baseMap_mul, ← baseMap_add, ← baseMap_one,
        ← baseMap_add] at hh'
      rw [← hh', add_comm]

end FilteredHomotopyType

end FurtherNotions
