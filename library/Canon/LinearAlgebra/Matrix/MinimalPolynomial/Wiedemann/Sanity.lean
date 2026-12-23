import Canon.LinearAlgebra.Matrix.MinimalPolynomial.Wiedemann
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.LinearRecurrence
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.ComputeDegree

open Polynomial

namespace Polynomial

/-- Catalogue: nt-def-rational-canonical-form. -/
theorem companion_X_sub_C_apply {R : Type*} [CommRing R] [Nontrivial R] (a : R)
    (i j : Fin (X - C a).natDegree) : (X - C a).companion i j = a := by
  have hi : (i : ℕ) < 1 := lt_of_lt_of_eq i.isLt (natDegree_X_sub_C a)
  have hj : (j : ℕ) < 1 := lt_of_lt_of_eq j.isLt (natDegree_X_sub_C a)
  have h1 : (i : ℕ) = 0 := by omega
  have h2 : (j : ℕ) = 0 := by omega
  simp [companion, h1, h2]

/-- `X² - 2X - 3` has degree `2`. -/
theorem natDegree_quad : (X ^ 2 - C 2 * X - C 3 : ℚ[X]).natDegree = 2 := by
  compute_degree!

/-- Catalogue: nt-def-rational-canonical-form. -/
theorem companion_quad :
    (X ^ 2 - C 2 * X - C 3 : ℚ[X]).companion ⟨0, by rw [natDegree_quad]; omega⟩
        ⟨1, by rw [natDegree_quad]; omega⟩ = 3 ∧
      (X ^ 2 - C 2 * X - C 3 : ℚ[X]).companion ⟨1, by rw [natDegree_quad]; omega⟩
        ⟨0, by rw [natDegree_quad]; omega⟩ = 1 ∧
      (X ^ 2 - C 2 * X - C 3 : ℚ[X]).companion ⟨1, by rw [natDegree_quad]; omega⟩
        ⟨1, by rw [natDegree_quad]; omega⟩ = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [companion, natDegree_quad] <;> norm_num [coeff_X, coeff_C]

/-- The generalised Jordan block of `(X - a, e)` is the lower Jordan block with `a` on the
diagonal and `1` just below it.
Catalogue: nt-def-rational-canonical-form. -/
theorem rationalJordanBlock_X_sub_C_apply {R : Type*} [CommRing R] [Nontrivial R] (a : R) (e : ℕ)
    (x y : Fin e × Fin (X - C a).natDegree) :
    (X - C a).rationalJordanBlock e x y =
      if x.1 = y.1 then a else if x.1.val = y.1.val + 1 then 1 else 0 := by
  have hx : (x.2 : ℕ) < 1 := lt_of_lt_of_eq x.2.isLt (natDegree_X_sub_C a)
  have hy : (y.2 : ℕ) < 1 := lt_of_lt_of_eq y.2.isLt (natDegree_X_sub_C a)
  have h1 : (x.2 : ℕ) = 0 := by omega
  have h2 : (y.2 : ℕ) = 0 := by omega
  simp [rationalJordanBlock, companion_X_sub_C_apply, h1, h2]

/-- Catalogue: nt-def-rational-canonical-form. -/
theorem rationalJordanBlock_one_apply {R : Type*} [CommRing R] (p : R[X])
    (x y : Fin 1 × Fin p.natDegree) : p.rationalJordanBlock 1 x y = p.companion x.2 y.2 := by
  simp only [rationalJordanBlock]
  rw [if_pos (Subsingleton.elim _ _)]

end Polynomial

namespace Matrix

/-- The reindexing of `Fin 2` by two `1 × 1` blocks for `X - 1`. -/
def frobeniusReindex : Fin 2 ≃ Σ _ : Fin 2, Fin (X - C (1 : ℚ)).natDegree where
  toFun i := ⟨i, ⟨0, lt_of_lt_of_eq Nat.one_pos (natDegree_X_sub_C _).symm⟩⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, b⟩
    have hb : (b : ℕ) < 1 := lt_of_lt_of_eq b.isLt (natDegree_X_sub_C _)
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    show 0 = (b : ℕ)
    omega

/-- The `2 × 2` identity over `ℚ` has Frobenius form with invariant factors
`X - 1 ∣ X - 1`.
Catalogue: nt-def-rational-canonical-form. -/
theorem hasFrobeniusForm_one :
    (1 : Matrix (Fin 2) (Fin 2) ℚ).HasFrobeniusForm fun _ : Fin 2 => X - C 1 := by
  refine ⟨fun _ => ⟨monic_X_sub_C 1, lt_of_lt_of_eq Nat.one_pos (natDegree_X_sub_C 1).symm⟩,
    fun _ _ _ => dvd_refl _, frobeniusReindex, ?_⟩
  rw [isConj_one_right]
  ext a b
  simp only [submatrix_apply, blockDiagonal'_apply, one_apply]
  by_cases hab : a = b
  · subst hab
    simp [frobeniusReindex, companion_X_sub_C_apply]
  · simp [frobeniusReindex, hab]

/-- Catalogue: nt-def-rational-canonical-form. -/
theorem not_hasFrobeniusForm_diagonal :
    ¬ (diagonal ![(1 : ℚ), 2]).HasFrobeniusForm ![X - C 1, X - C 2] := by
  rintro ⟨-, hdiv, -⟩
  have h := hdiv 0 1 (by decide)
  change X - C (1 : ℚ) ∣ X - C 2 at h
  rw [dvd_iff_isRoot] at h
  norm_num [IsRoot] at h

/-- The reindexing of `Fin 2` by two `1 × 1` blocks for `X - 1`, `X - 2`. -/
def jordanReindex : Fin 2 ≃ Σ i : Fin 2, Fin 1 × Fin (X - C (![(1 : ℚ), 2] i)).natDegree where
  toFun i := ⟨i, 0, ⟨0, lt_of_lt_of_eq Nat.one_pos (natDegree_X_sub_C _).symm⟩⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, a, b⟩
    have hb : (b : ℕ) < 1 := lt_of_lt_of_eq b.isLt (natDegree_X_sub_C _)
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subsingleton.elim _ _) (Fin.ext ?_)))
    show 0 = (b : ℕ)
    omega

/-- `diag(1, 2)` over `ℚ` is its own rational Jordan form, with elementary divisors
`X - 1` and `X - 2`.
Catalogue: nt-def-rational-canonical-form. -/
theorem hasRationalJordanForm_diagonal :
    (diagonal ![(1 : ℚ), 2]).HasRationalJordanForm (fun i => X - C (![(1 : ℚ), 2] i))
      fun _ => 1 := by
  refine ⟨fun i => ⟨monic_X_sub_C _, irreducible_X_sub_C _, Nat.one_pos⟩, jordanReindex, ?_⟩
  have h : (blockDiagonal' fun i => (X - C (![(1 : ℚ), 2] i)).rationalJordanBlock 1).submatrix
      jordanReindex jordanReindex = diagonal ![(1 : ℚ), 2] := by
    ext a b
    simp only [submatrix_apply, blockDiagonal'_apply, diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp [jordanReindex, rationalJordanBlock_X_sub_C_apply]
      exact fun h => absurd (Subsingleton.elim _ _) h
    · simp [jordanReindex, hab]
  rw [h]

/-- Catalogue: nt-def-rational-canonical-form. -/
theorem not_hasRationalJordanForm_X_sq :
    ¬ (blockDiagonal' fun _ : Fin 1 => (X ^ 2 : ℚ[X]).rationalJordanBlock 1).HasRationalJordanForm
      (fun _ : Fin 1 => (X ^ 2 : ℚ[X])) fun _ => 1 := by
  rintro ⟨h, -⟩
  exact not_irreducible_pow (by decide) (h 0).2.1

/-- Catalogue: nt-def-rational-canonical-form. -/
theorem not_hasFrobeniusForm_const :
    ¬ (1 : Matrix (Fin 1) (Fin 1) ℚ).HasFrobeniusForm ![1, X - C 1] := by
  rintro ⟨h, -⟩
  exact absurd (h 0).2 (by simp)

/-- Degenerate case: exponents satisfy `eᵢ ≥ 1`: the `1 × 1` identity over `ℚ` has no rational
Jordan form with elementary divisors `(X - 1)¹` and `(X - 2)⁰`, although the exponent-`0` block is
empty.
Catalogue: nt-def-rational-canonical-form. -/
theorem not_hasRationalJordanForm_exponent_zero :
    ¬ (1 : Matrix (Fin 1) (Fin 1) ℚ).HasRationalJordanForm ![X - C 1, X - C 2] ![1, 0] := by
  rintro ⟨h, -⟩
  exact absurd (h 1).2.2 (by simp)

/-- Degenerate case: a `0 × 0` matrix has Frobenius form with the empty family of invariant
factors (`r = 0`).
Catalogue: nt-def-rational-canonical-form. -/
theorem hasFrobeniusForm_empty {K : Type*} [Field K] (T : Matrix (Fin 0) (Fin 0) K) :
    T.HasFrobeniusForm (![] : Fin 0 → K[X]) := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, Equiv.equivOfIsEmpty _ _, ?_⟩
  convert IsConj.refl T using 1
  ext i
  exact i.elim0

end Matrix

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Characterisation: the Krylov subspace contains the starting vector `v = f⁰ v`.
Catalogue: nt-def-krylov-subspace. -/
theorem mem_krylovSubspace_self (f : Module.End R M) (v : M) : v ∈ f.krylovSubspace v :=
  Submodule.subset_span ⟨0, by simp⟩

/-- Characterisation: the Krylov subspace is `f`-invariant.
Catalogue: nt-def-krylov-subspace. -/
theorem map_mem_krylovSubspace (f : Module.End R M) (v : M) {w : M}
    (hw : w ∈ f.krylovSubspace v) : f w ∈ f.krylovSubspace v := by
  have : f.krylovSubspace v ≤ (f.krylovSubspace v).comap f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show f ((f ^ k) v) ∈ f.krylovSubspace v
    exact Submodule.subset_span ⟨k + 1, by simp only [pow_succ' f k, Module.End.mul_apply]⟩
  exact this hw

/-- The Krylov subspace of an eigenvector `v` (`f v = c • v`) is the line `R ∙ v`.
Catalogue: nt-def-krylov-subspace. -/
theorem krylovSubspace_of_eigen (f : Module.End R M) (v : M) (c : R) (h : f v = c • v) :
    f.krylovSubspace v = Submodule.span R {v} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have hk : (f ^ k) v = c ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ' f k, Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ c k]
    show (f ^ k) v ∈ Submodule.span R {v}
    rw [hk]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_krylovSubspace_self f v))

end Module.End

namespace LinearRecurrence

section CommRing

variable {R : Type*} [CommRing R]

/-- The `i`-th power of the shift sends `u` to `k ↦ u (i + k)`. -/
theorem shift_pow_apply (u : ℕ → R) (i k : ℕ) :
    ((LinearMap.funLeft R R Nat.succ) ^ i) u k = u (i + k) := by
  induction i generalizing u k with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Module.End.mul_apply, ih, LinearMap.funLeft_apply]
    exact congrArg u (by omega)

/-- `p` annihilates `u` iff `p` evaluated at the shift kills `u`. -/
theorem mem_seqAnnIdeal_iff {u : ℕ → R} {p : R[X]} :
    p ∈ seqAnnIdeal R u ↔ ∀ k, aeval (LinearMap.funLeft R R Nat.succ) p u k = 0 := by
  show Module.AEval'.of (LinearMap.funLeft R R Nat.succ)
      (aeval (LinearMap.funLeft R R Nat.succ) p u) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff, funext_iff]
  rfl

/-- Characterisation: `p` annihilates `u` iff `∑ᵢ p.coeff i * u (i + k) = 0` for every `k`.
Catalogue: nt-def-minimal-polynomial-of-a-linear-recurrence-sequence. -/
theorem mem_seqAnnIdeal_iff_sum {u : ℕ → R} {p : R[X]} :
    p ∈ seqAnnIdeal R u ↔ ∀ k, ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u (i + k) = 0 := by
  rw [mem_seqAnnIdeal_iff]
  refine forall_congr' fun k => ?_
  rw [aeval_eq_sum_range]
  simp [LinearMap.sum_apply, Finset.sum_apply, shift_pow_apply]

/-- Agreement: `u` solves Mathlib's recurrence `E` iff `E.charPoly` annihilates `u`.
Catalogue: nt-def-minimal-polynomial-of-a-linear-recurrence-sequence. -/
theorem isSolution_iff_charPoly_mem (E : LinearRecurrence R) (u : ℕ → R) :
    E.IsSolution u ↔ E.charPoly ∈ seqAnnIdeal R u := by
  rw [mem_seqAnnIdeal_iff, LinearRecurrence.IsSolution]
  refine forall_congr' fun k => ?_
  simp only [LinearRecurrence.charPoly, map_sub, map_sum, aeval_monomial, LinearMap.sub_apply,
    LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_smul, shift_pow_apply, sub_eq_zero, add_comm,
    iff_self]

end CommRing

variable {K : Type*} [Field K]

/-- A monic annihilating polynomial of least degree is the minimal polynomial. -/
theorem seqMinpoly_eq_of_monic {u : ℕ → K} {p : K[X]} (hm : p.Monic) (hp : p ∈ seqAnnIdeal K u)
    (hmin : ∀ q ∈ seqAnnIdeal K u, q ≠ 0 → p.natDegree ≤ q.natDegree) : seqMinpoly K u = p := by
  set g := Submodule.IsPrincipal.generator (seqAnnIdeal K u)
  have hgI : g ∈ seqAnnIdeal K u := Submodule.IsPrincipal.generator_mem _
  obtain ⟨c, hc⟩ : g ∣ p := (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp hp
  have hp0 : p ≠ 0 := hm.ne_zero
  have hg0 : g ≠ 0 := by rintro h; rw [h, zero_mul] at hc; exact hp0 hc
  have hc0 : c ≠ 0 := by rintro h; rw [h, mul_zero] at hc; exact hp0 hc
  have hdeg := hmin g hgI hg0
  have hsum : p.natDegree = g.natDegree + c.natDegree := by rw [hc, natDegree_mul hg0 hc0]
  rw [eq_C_of_natDegree_eq_zero (by omega : c.natDegree = 0)] at hc
  have hlc : g.leadingCoeff * c.coeff 0 = 1 := by
    have := congrArg leadingCoeff hc
    rwa [leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, eq_comm] at this
  show g * C g.leadingCoeff⁻¹ = p
  rw [hc, inv_eq_of_mul_eq_one_right hlc]

/-- The minimal polynomial divides every polynomial annihilating the sequence. -/
theorem seqMinpoly_dvd {u : ℕ → K} {p : K[X]} (hp : p ∈ seqAnnIdeal K u) : seqMinpoly K u ∣ p := by
  set g := Submodule.IsPrincipal.generator (seqAnnIdeal K u)
  have hg : g ∣ p := (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp hp
  show g * C g.leadingCoeff⁻¹ ∣ p
  by_cases h : g.leadingCoeff = 0
  · rw [leadingCoeff_eq_zero] at h
    rw [h, zero_mul]
    rwa [h] at hg
  · exact dvd_trans ⟨C g.leadingCoeff, by rw [mul_assoc, ← C_mul, inv_mul_cancel₀ h, C_1,
      mul_one]⟩ hg

/-- Degenerate case: the zero sequence has minimal polynomial `1` (the empty recurrence).
Catalogue: nt-def-minimal-polynomial-of-a-linear-recurrence-sequence. -/
theorem seqMinpoly_zero : seqMinpoly K (0 : ℕ → K) = 1 :=
  seqMinpoly_eq_of_monic monic_one (mem_seqAnnIdeal_iff.mpr fun k => by simp)
    fun q _ _ => by simp

/-- The geometric sequence `k ↦ q^k` has minimal polynomial `X - q` (not the reversed
`1 - qX`, nor its normalisation `X - q⁻¹`).
Catalogue: nt-def-minimal-polynomial-of-a-linear-recurrence-sequence. -/
theorem seqMinpoly_geometric (q : K) : seqMinpoly K (fun k => q ^ k) = X - C q := by
  refine seqMinpoly_eq_of_monic (monic_X_sub_C q) (mem_seqAnnIdeal_iff.mpr fun k => ?_) ?_
  · simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
      Pi.sub_apply, Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul, Nat.succ_eq_add_one,
      pow_succ]
    ring
  · intro r hr hr0
    rw [natDegree_X_sub_C]
    by_contra hlt
    rw [eq_C_of_natDegree_eq_zero (by omega : r.natDegree = 0)] at hr hr0
    have h0 := (mem_seqAnnIdeal_iff.mp hr) 0
    simp only [aeval_C, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, pow_zero,
      mul_one] at h0
    exact hr0 (by rw [h0, C_0])

/-- Agreement: for a solution of Mathlib's recurrence `E`, the minimal polynomial divides
`E.charPoly`.
Catalogue: nt-def-minimal-polynomial-of-a-linear-recurrence-sequence. -/
theorem seqMinpoly_dvd_charPoly (E : LinearRecurrence K) {u : ℕ → K} (hu : E.IsSolution u) :
    seqMinpoly K u ∣ E.charPoly :=
  seqMinpoly_dvd ((isSolution_iff_charPoly_mem E u).mp hu)

end LinearRecurrence

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- `p` at the shift, on the `i`-th Krylov coordinate sequence, is `(A^k p(A) v)ᵢ`. -/
theorem aeval_shift_krylov (A : Matrix n n K) (v : n → K) (i : n) (p : K[X]) (k : ℕ) :
    aeval (LinearMap.funLeft K K Nat.succ) p (fun j => (A ^ j *ᵥ v) i) k =
      ((A ^ k * aeval A p) *ᵥ v) i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, Matrix.mul_add,
      Matrix.add_mulVec]
  | monomial j c =>
    simp only [aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, Pi.smul_apply,
      LinearRecurrence.shift_pow_apply, Matrix.mul_smul, Matrix.smul_mulVec, ← pow_add,
      add_comm k j]

/-- Characterisation: the output of Wiedemann's algorithm divides the minimal polynomial of `A`.
Catalogue: nt-con-wiedemann-s-algorithm-2. -/
theorem wiedemannPoly_dvd_minpoly [DecidableEq K] (A : Matrix n n K) (v : n → K) (S : Finset n) :
    A.wiedemannPoly v S ∣ minpoly K A := by
  refine Finset.lcm_dvd fun i _ => LinearRecurrence.seqMinpoly_dvd ?_
  rw [LinearRecurrence.mem_seqAnnIdeal_iff]
  intro k
  rw [aeval_shift_krylov]
  simp [minpoly.aeval]

/-- On `diag(1, 2)` over `ℚ` with `v = (1, 1)` and both coordinates, the algorithm returns
`(X - 1)(X - 2)`, the minimal polynomial; the top coordinate alone would give `X - 1`.
Catalogue: nt-con-wiedemann-s-algorithm-2. -/
theorem wiedemannPoly_diagonal :
    (diagonal ![(1 : ℚ), 2]).wiedemannPoly (fun _ => 1) Finset.univ = (X - C 1) * (X - C 2) := by
  have hi : ∀ i, LinearRecurrence.seqMinpoly ℚ
      (fun k => ((diagonal ![(1 : ℚ), 2]) ^ k *ᵥ fun _ => (1 : ℚ)) i) =
        X - C (![(1 : ℚ), 2] i) := by
    intro i
    rw [← LinearRecurrence.seqMinpoly_geometric]
    congr 1
    funext k
    simp [diagonal_pow, mulVec_diagonal]
  simp only [wiedemannPoly, hi]
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.lcm_insert,
    Finset.lcm_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(monic_X_sub_C (2 : ℚ)).normalize_eq_self,
    lcm_eq_normalize (lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      ((isCoprime_X_sub_C_of_isUnit_sub (by rw [isUnit_iff_ne_zero]; norm_num)).mul_dvd
        (dvd_lcm_left _ _) (dvd_lcm_right _ _)),
    ((monic_X_sub_C 1).mul (monic_X_sub_C 2)).normalize_eq_self]

/-- Degenerate case: on the zero vector every coordinate sequence is `0`, with minimal polynomial
`1`, so the algorithm returns `1` whatever the coordinates used.
Catalogue: nt-con-wiedemann-s-algorithm-2. -/
theorem wiedemannPoly_zero_vec [DecidableEq K] (A : Matrix n n K) (S : Finset n) :
    A.wiedemannPoly 0 S = 1 := by
  have h : ∀ i : n, (fun k => (A ^ k *ᵥ (0 : n → K)) i) = (0 : ℕ → K) := fun i => by
    funext k
    simp
  simp only [wiedemannPoly, h, LinearRecurrence.seqMinpoly_zero]
  induction S using Finset.induction_on with
  | empty => exact Finset.lcm_empty
  | insert a s _ ih => rw [Finset.lcm_insert, ih, lcm_one_left, normalize_one]

/-- Degenerate case: with no coordinates used the algorithm returns the empty lcm `1`.
Catalogue: nt-con-wiedemann-s-algorithm-2. -/
theorem wiedemannPoly_empty [DecidableEq K] (A : Matrix n n K) (v : n → K) :
    A.wiedemannPoly v ∅ = 1 := by
  simp only [wiedemannPoly, Finset.lcm_empty]

variable {m α : Type*} [Fintype m] [DecidableEq m] [CommRing α]

/-- Agreement: when `A` and the Schur complement `D - CA⁻¹B` are invertible, one step with exact
inversion of the blocks returns the inverse of `(A B; C D)` (Mathlib's
`invOf_fromBlocks₁₁_eq`).
Catalogue: nt-con-block-matrix-inversion-via-schur-complement. -/
theorem blockInverseStep_eq_inv (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α)
    (D : Matrix n n α) (hA : IsUnit A.det) (hF : IsUnit (D - C * A⁻¹ * B).det) :
    blockInverseStep (·⁻¹) (·⁻¹) (fromBlocks A B C D) = (fromBlocks A B C D)⁻¹ := by
  let := invertibleOfIsUnitDet A hA
  let : Invertible (D - C * ⅟A * B) := by
    rw [invOf_eq_nonsing_inv]; exact invertibleOfIsUnitDet _ hF
  let := fromBlocks₁₁Invertible A B C D
  rw [← invOf_eq_nonsing_inv, invOf_fromBlocks₁₁_eq]
  simp only [blockInverseStep, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, invOf_eq_nonsing_inv, Matrix.mul_assoc, Matrix.mul_neg, sub_neg_eq_add]

/-- Degenerate case: on the invertible swap matrix `(0 1; 1 0)`, whose block `A = 0` is singular,
one step returns `0`, not the inverse: the hypothesis that `A` is invertible cannot be dropped.
Catalogue: nt-con-block-matrix-inversion-via-schur-complement. -/
theorem blockInverseStep_swap :
    blockInverseStep (·⁻¹) (·⁻¹) (fromBlocks 0 1 1 0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℚ) =
      0 := by
  simp [blockInverseStep]

/-- Degenerate case: at size `1 × 1` the recursion inverts directly: a left inverse of a unit.
Catalogue: nt-con-block-matrix-inversion-via-schur-complement. -/
theorem strassenInverse_zero_mul (M : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) α) (h : IsUnit M.det) :
    strassenInverse 0 M * M = 1 := by
  simp only [strassenInverse]
  exact nonsing_inv_mul M h

/-- Characterisation: if the top-left block `A` and the Schur complement `F = D - CA⁻¹B` are
invertible and inverted correctly at size `2^k`, the recursion inverts at size `2^{k+1}`.
Catalogue: nt-con-block-matrix-inversion-via-schur-complement. -/
theorem strassenInverse_succ_eq_inv (k : ℕ)
    (M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) α)
    (e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)))
    (he : e = finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two])))
    (A B C D : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) α)
    (hM : reindex e.symm e.symm M = fromBlocks A B C D)
    (hA : IsUnit A.det) (hF : IsUnit (D - C * A⁻¹ * B).det)
    (hkA : strassenInverse k A = A⁻¹)
    (hkF : strassenInverse k (D - C * (A⁻¹ * B)) = (D - C * (A⁻¹ * B))⁻¹) :
    strassenInverse (k + 1) M = M⁻¹ := by
  have hM' : M = reindex e e (fromBlocks A B C D) := by
    rw [← hM, ← reindex_symm, Equiv.apply_symm_apply]
  have hstep : blockInverseStep (strassenInverse k) (strassenInverse k) (fromBlocks A B C D) =
      blockInverseStep (·⁻¹) (·⁻¹) (fromBlocks A B C D) := by
    simp only [blockInverseStep, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, hkA, hkF]
  simp only [strassenInverse]
  rw [← he, hM, hstep, blockInverseStep_eq_inv A B C D hA hF, hM', inv_reindex]

end Matrix

