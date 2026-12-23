import Canon.Other.Proofs.CharacterVariety.LiouvilleMeasure
import Canon.Other.Proofs.Lemmas.CharacterVariety.GoldmanForm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

/-!
# Coordinates on `SU(2)` and its Lie algebra

A special unitary `2 × 2` matrix is fixed by the imaginary part of its first entry and by its
second entry as soon as the real part of the first is positive; the traceless skew-Hermitian
matrices are exactly those of three such coordinates. A matrix that commutes with an irreducible
representation is scalar.
-/

noncomputable section

open Matrix
open scoped ContDiff

namespace Canon.CharacterVariety

/-- A traceless skew-Hermitian matrix. -/
def IsSUTwoMatrix (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  star X = -X ∧ X.trace = 0

/-- The matrix of three coordinates in `su(2)`. -/
def ofCoords (s : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(s 0 : ℂ) * Complex.I, (s 1 : ℂ) + (s 2 : ℂ) * Complex.I;
    -(s 1 : ℂ) + (s 2 : ℂ) * Complex.I, -((s 0 : ℂ) * Complex.I)]

/-- Three real coordinates of a matrix: the imaginary part of the first entry, and the second
entry. -/
def toCoords : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Fin 3 → ℝ where
  toFun X := ![(X 0 0).im, (X 0 1).re, (X 0 1).im]
  map_add' X Y := by ext i; fin_cases i <;> simp
  map_smul' c X := by ext i; fin_cases i <;> simp

@[simp]
theorem toCoords_ofCoords (s : Fin 3 → ℝ) : toCoords (ofCoords s) = s := by
  ext i; fin_cases i <;> simp [toCoords, ofCoords]

theorem ofCoords_add (s t : Fin 3 → ℝ) : ofCoords (s + t) = ofCoords s + ofCoords t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofCoords] <;> ring

theorem ofCoords_smul (c : ℝ) (s : Fin 3 → ℝ) : ofCoords (c • s) = c • ofCoords s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofCoords, Complex.real_smul] <;> ring

@[simp]
theorem ofCoords_zero : ofCoords 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofCoords]

theorem isSUTwoMatrix_ofCoords (s : Fin 3 → ℝ) : IsSUTwoMatrix (ofCoords s) := by
  refine ⟨?_, by simp [ofCoords, trace_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofCoords, star_apply] <;> ring

theorem IsSUTwoMatrix.ofCoords_toCoords {X : Matrix (Fin 2) (Fin 2) ℂ} (h : IsSUTwoMatrix X) :
    ofCoords (toCoords X) = X := by
  obtain ⟨hs, ht⟩ := h
  have e00 := congrFun (congrFun hs 0) 0
  have e10 := congrFun (congrFun hs 1) 0
  simp [star_apply, Complex.ext_iff] at e00 e10
  rw [trace_fin_two] at ht
  simp [Complex.ext_iff] at ht
  ext i j
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [ofCoords, toCoords] <;> linarith [ht.1, ht.2, e10.1, e10.2]

theorem IsSUTwoMatrix.eq_zero {X : Matrix (Fin 2) (Fin 2) ℂ} (h : IsSUTwoMatrix X)
    (h0 : toCoords X = 0) : X = 0 := by
  rw [← h.ofCoords_toCoords, h0, ofCoords_zero]

theorem IsSUTwoMatrix.add {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSUTwoMatrix X)
    (hY : IsSUTwoMatrix Y) : IsSUTwoMatrix (X + Y) :=
  ⟨by rw [star_add, hX.1, hY.1, neg_add], by rw [trace_add, hX.2, hY.2, add_zero]⟩

theorem IsSUTwoMatrix.neg {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSUTwoMatrix X) :
    IsSUTwoMatrix (-X) :=
  ⟨by rw [star_neg, hX.1], by rw [trace_neg, hX.2, neg_zero]⟩

theorem IsSUTwoMatrix.sub {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSUTwoMatrix X)
    (hY : IsSUTwoMatrix Y) : IsSUTwoMatrix (X - Y) := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

theorem IsSUTwoMatrix.smul {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSUTwoMatrix X) (c : ℝ) :
    IsSUTwoMatrix (c • X) :=
  ⟨by rw [star_smul, hX.1, smul_neg, star_trivial], by rw [trace_smul, hX.2, smul_zero]⟩

theorem isSUTwoMatrix_zero : IsSUTwoMatrix 0 := ⟨by simp, trace_zero _ _⟩

/-- The adjoint action preserves `su(2)`. -/
theorem IsSUTwoMatrix.conj {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSUTwoMatrix X)
    (k : specialUnitaryGroup (Fin 2) ℂ) :
    IsSUTwoMatrix ((k : Matrix (Fin 2) (Fin 2) ℂ) * X * star (k : Matrix (Fin 2) (Fin 2) ℂ)) :=
  ⟨by simp [star_mul, hX.1, mul_assoc],
    by rw [trace_mul_cycle, star_mul_self_suTwo, one_mul, hX.2]⟩

/-- On `su(2)` the invariant form is twice the inner product of the coordinates. -/
theorem traceForm_ofCoords (s t : Fin 3 → ℝ) :
    traceForm (ofCoords s) (ofCoords t) = 2 * ∑ i, s i * t i := by
  simp [traceForm, ofCoords, trace_fin_two, Fin.sum_univ_three]
  ring

/-- The invariant form is definite on `su(2)`. -/
theorem IsSUTwoMatrix.eq_zero_of_traceForm_self {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsSUTwoMatrix X) (h : traceForm X X = 0) : X = 0 := by
  rw [← hX.ofCoords_toCoords, traceForm_ofCoords] at h
  have h' : ∑ i, toCoords X i * toCoords X i = 0 := by linarith
  refine hX.eq_zero (funext fun i => ?_)
  exact mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h' i (Finset.mem_univ i))

/-- The entries of a special unitary matrix of size two. -/
theorem suTwo_apply (A : specialUnitaryGroup (Fin 2) ℂ) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
      (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 A.2
  set M := (A : Matrix (Fin 2) (Fin 2) ℂ)
  have h1 : star M * M = 1 := mem_unitaryGroup_iff'.1 hu
  have h2 : M * adjugate M = 1 := by rw [mul_adjugate, hd, one_smul]
  have e : star M = adjugate M := left_inv_eq_right_inv h1 h2
  rw [adjugate_fin_two] at e
  have e00 := congrFun (congrFun e 0) 0
  have e10 := congrFun (congrFun e 1) 0
  simp [star_apply] at e00 e10
  refine ⟨e00.symm, ?_⟩
  rw [Complex.star_def, e10, neg_neg]

/-- The real part of the first entry and the coordinates determine the matrix. -/
theorem suTwo_eq_re_add (A : specialUnitaryGroup (Fin 2) ℂ) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) =
      ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ofCoords (toCoords (A : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨h11, h10⟩ := suTwo_apply A
  ext i j
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [ofCoords, toCoords, h11, h10]

theorem suTwo_sq_add (A : specialUnitaryGroup (Fin 2) ℂ) :
    ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ^ 2 +
      ∑ i, toCoords (A : Matrix (Fin 2) (Fin 2) ℂ) i ^ 2 = 1 := by
  have h := (mem_specialUnitaryGroup_iff.1 A.2).2
  obtain ⟨h11, h10⟩ := suTwo_apply A
  rw [det_fin_two, h11, h10] at h
  have := congrArg Complex.re h
  simp at this
  simp [toCoords, Fin.sum_univ_three]
  linarith

/-- The real coefficient of the point of `SU(2)` above three coordinates. -/
def nearOneRe (s : Fin 3 → ℝ) : ℝ := Real.sqrt (1 - ∑ i, s i ^ 2)

/-- The matrix with positive trace with three given coordinates. -/
def nearOneMatrix (s : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  nearOneRe s • 1 + ofCoords s

theorem nearOneMatrix_mem {s : Fin 3 → ℝ} (h : ∑ i, s i ^ 2 ≤ 1) :
    nearOneMatrix s ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hw : nearOneRe s ^ 2 + ∑ i, s i ^ 2 = 1 := by
    rw [nearOneRe, Real.sq_sqrt (by linarith)]; ring
  have hw' : (nearOneRe s : ℂ) ^ 2 + ((s 0 : ℂ) ^ 2 + (s 1 : ℂ) ^ 2 + (s 2 : ℂ) ^ 2) = 1 := by
    rw [Fin.sum_univ_three] at hw; exact_mod_cast hw
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nearOneMatrix, ofCoords, Matrix.mul_apply, Fin.sum_univ_two, star_apply,
        Complex.real_smul, one_apply] <;> ring_nf <;> simp [Complex.I_sq] <;>
      linear_combination hw'
  · rw [det_fin_two]
    simp [nearOneMatrix, ofCoords, Complex.real_smul]
    linear_combination (norm := (ring_nf; simp [Complex.I_sq])) hw'

open Classical in
/-- The point of `SU(2)` with positive trace above three coordinates, one outside the ball. -/
def nearOne (s : Fin 3 → ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  if h : ∑ i, s i ^ 2 ≤ 1 then ⟨nearOneMatrix s, nearOneMatrix_mem h⟩ else 1

theorem coe_nearOne {s : Fin 3 → ℝ} (h : ∑ i, s i ^ 2 ≤ 1) :
    (nearOne s : Matrix (Fin 2) (Fin 2) ℂ) = nearOneMatrix s := by
  rw [nearOne, dif_pos h]

theorem nearOne_zero : nearOne 0 = 1 := by
  refine Subtype.ext ?_
  rw [coe_nearOne (by simp)]
  simp [nearOneMatrix, nearOneRe]

theorem toCoords_nearOneMatrix (s : Fin 3 → ℝ) : toCoords (nearOneMatrix s) = s := by
  ext i; fin_cases i <;> simp [toCoords, nearOneMatrix, ofCoords]

/-- A matrix with positive real first entry is the point above its coordinates. -/
theorem nearOne_toCoords {A : specialUnitaryGroup (Fin 2) ℂ}
    (hA : 0 < ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) :
    nearOne (toCoords (A : Matrix (Fin 2) (Fin 2) ℂ)) = A := by
  have h := suTwo_sq_add A
  have hle : ∑ i, toCoords (A : Matrix (Fin 2) (Fin 2) ℂ) i ^ 2 ≤ 1 := by nlinarith
  refine Subtype.ext ?_
  rw [coe_nearOne hle, nearOneMatrix, nearOneRe]
  conv_rhs => rw [suTwo_eq_re_add A]
  congr 1
  rw [show 1 - ∑ i, toCoords (A : Matrix (Fin 2) (Fin 2) ℂ) i ^ 2 =
    ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ^ 2 by linarith, Real.sqrt_sq hA.le]

/-- A matrix that commutes with an irreducible representation is scalar. -/
theorem exists_eq_scalar_of_commute {π : Type*} [Group π] (ρ : IrreducibleSUTwoRep π)
    {X : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ x, X * (ρ.1 x : Matrix (Fin 2) (Fin 2) ℂ) = (ρ.1 x : Matrix (Fin 2) (Fin 2) ℂ) * X) :
    ∃ c : ℂ, X = c • 1 := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  by_contra hne
  refine ρ.2 ⟨v, hv.2, fun x => ?_⟩
  have hXv : X *ᵥ v = c • v := by
    simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
  set R := (ρ.1 x : Matrix (Fin 2) (Fin 2) ℂ)
  show ∃ d : ℂ, R *ᵥ v = d • v
  have hXR : X *ᵥ (R *ᵥ v) = c • (R *ᵥ v) := by
    rw [mulVec_mulVec, h x, ← mulVec_mulVec, hXv, mulVec_smul]
  -- the eigenspace of a matrix that is no scalar is a line
  by_contra hd
  push Not at hd
  have hli : LinearIndependent ℂ ![v, R *ᵥ v] :=
    (LinearIndependent.pair_iff' hv.2).2 fun d e => hd d e.symm
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  refine hne (Matrix.toLin'.injective (B.ext fun i => ?_))
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  fin_cases i <;> simp [hXv, hXR]

/-- An element of `su(2)` fixed by an irreducible representation is zero. -/
theorem IsSUTwoMatrix.eq_zero_of_fixed {π : Type*} [Group π] (ρ : IrreducibleSUTwoRep π)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSUTwoMatrix X)
    (h : ∀ x, adjointMap ρ.1 x X = X) : X = 0 := by
  obtain ⟨c, rfl⟩ := exists_eq_scalar_of_commute ρ (X := X) fun x => by
    conv_lhs => rw [← h x]
    rw [adjointMap, mul_assoc, star_mul_self_suTwo, mul_one]
  have hc := hX.2
  rw [trace_smul, trace_one] at hc
  simp at hc
  simp [hc]

/-- A unitary matrix of determinant one which commutes with an irreducible representation is
central. -/
theorem eq_one_or_neg_one_of_commute {π : Type*} [Group π] (ρ : IrreducibleSUTwoRep π)
    {k : specialUnitaryGroup (Fin 2) ℂ} (h : ∀ x, k * ρ.1 x = ρ.1 x * k) :
    (k : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (k : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_commute ρ (X := (k : Matrix (Fin 2) (Fin 2) ℂ))
    fun x => congrArg Subtype.val (h x)
  have hd := (mem_specialUnitaryGroup_iff.1 k.2).2
  rw [hc, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at hd
  rcases hd with rfl | rfl
  · exact .inl (by simpa using hc)
  · exact .inr (by simpa using hc)

/-- A representation is irreducible exactly when two of its values do not commute. -/
theorem isIrreducible_iff_exists_not_commute {π : Type*} [Group π]
    (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible (suTwoToSLTwo.comp ρ) ↔ ∃ x y, ρ x * ρ y ≠ ρ y * ρ x := by
  constructor
  · intro hirr
    by_contra h
    push Not at h
    have hs : ∀ y, ∃ c : ℂ, (ρ y : Matrix (Fin 2) (Fin 2) ℂ) = c • 1 := fun y =>
      exists_eq_scalar_of_commute ⟨ρ, hirr⟩ fun x => congrArg Subtype.val (h y x)
    refine hirr ⟨Pi.single 0 1, by simp, fun x => ?_⟩
    obtain ⟨c, hc⟩ := hs x
    refine ⟨c, ?_⟩
    show (ρ x : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ _ = _
    rw [hc, smul_mulVec, one_mulVec]
  · rintro ⟨x, y, hxy⟩ ⟨v, hv, hinv⟩
    refine hxy (Subtype.ext ?_)
    -- the line orthogonal to a common eigenvector is invariant as well
    let w : Fin 2 → ℂ := ![-star (v 1), star (v 0)]
    have hw : ∀ z, ∃ c d : ℂ, (ρ z : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = c • v ∧
        (ρ z : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = d • w := fun z => by
      obtain ⟨c, hc⟩ := hinv z
      have hc' : (ρ z : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = c • v := hc
      refine ⟨c, star c, hc', ?_⟩
      obtain ⟨h11, h10⟩ := suTwo_apply (ρ z)
      have c0 := congrArg star (congrFun hc' 0)
      have c1 := congrArg star (congrFun hc' 1)
      simp [mulVec, dotProduct, Fin.sum_univ_two, h11, h10] at c0 c1
      ext i
      fin_cases i <;> simp [w, mulVec, dotProduct, Fin.sum_univ_two, h11, h10]
      · linear_combination -c1
      · linear_combination c0
    have hli : LinearIndependent ℂ ![v, w] := by
      rw [LinearIndependent.pair_iff' hv]
      intro c hcw
      have e0 := congrFun hcw 0
      have e1 := congrFun hcw 1
      simp [w] at e0 e1
      have : (Complex.normSq (v 0) : ℂ) + Complex.normSq (v 1) = 0 := by
        rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
        linear_combination (-v 0) * e1 + v 1 * e0
      have hr : Complex.normSq (v 0) + Complex.normSq (v 1) = 0 := by exact_mod_cast this
      have h0 := Complex.normSq_nonneg (v 0)
      have h1 := Complex.normSq_nonneg (v 1)
      exact hv (funext (Fin.forall_fin_two.2
        ⟨Complex.normSq_eq_zero.1 (by linarith), Complex.normSq_eq_zero.1 (by linarith)⟩))
    let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    refine Matrix.toLin'.injective (B.ext fun i => ?_)
    obtain ⟨c, d, hc, hd⟩ := hw x
    obtain ⟨c', d', hc', hd'⟩ := hw y
    rw [coe_basisOfLinearIndependentOfCardEqFinrank, Submonoid.coe_mul, Submonoid.coe_mul]
    fin_cases i <;>
      simp [Matrix.toLin'_apply, -mulVec_mulVec, hc, hc', hd, hd', smul_smul, mul_comm]

end Canon.CharacterVariety

end
