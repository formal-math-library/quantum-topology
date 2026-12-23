/-
The Wirtinger group of a long Gauss diagram and its Alexander polynomials.
-/
import Canon.Lemmas.Alexander.FoxCrowell
import Canon.Lemmas.RingTheory.ModuleOrderEndomorphism
import Canon.Lemmas.WKnot.CableWord
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Alexander polynomial of a long w-knot and its group

The group of a long w-knot diagram has a generator for each arc between under passages and a
relator for each crossing, as for a knot.  The determinant of the spans of the crossings,
`WKnot.LongGaussDiagram.alexander`, is an order of its Alexander module: the differences of
consecutive arcs turn the matrix of the free differentials of the relators into that matrix.

## Main definitions

* `WKnot.LongGaussDiagram.arcAt K p`, `WKnot.LongGaussDiagram.arcTo K x`: the arc of the diagram `K`
  before the place `p`, and the arc that runs to the passage `x`.
* `WKnot.LongGaussDiagram.wirtingerRelator K i`: the relator of the crossing `i`.

## Main result

* `WKnot.LongGaussDiagram.isAlexanderPolynomialOfGroup_alexander`.
-/

open LaurentPolynomial Alexander

namespace WKnot.LongGaussDiagram

variable (K : LongGaussDiagram)

/-- The arc of a diagram before the passage at the place `p`: `some j` if it begins at the under
passage of the crossing `j`, the last one before this place, and `none` if there is no under passage
before it. -/
def arcAt (p : ℕ) : Option (Fin K.crossings) :=
  ((List.finRange K.crossings).filter fun j : Fin K.crossings =>
    K.position (Sum.inr j) < p).argmax fun j => K.position (Sum.inr j)

/-- The arc of a diagram that runs to the passage `x`. -/
def arcTo (x : ℕ ⊕ ℕ) : Option (Fin K.crossings) :=
  K.arcAt (K.position x)

/-- The **Wirtinger relator** of a crossing: conjugation by the arc that passes over takes the arc
that arrives at the under passage to the arc that leaves it. -/
def wirtingerRelator (i : Fin K.crossings) : FreeGroup (Option (Fin K.crossings)) :=
  FreeGroup.of (K.arcTo (Sum.inl i)) ^ (-K.sign i) * FreeGroup.of (K.arcTo (Sum.inr i)) *
    FreeGroup.of (K.arcTo (Sum.inl i)) ^ K.sign i * (FreeGroup.of (some i))⁻¹

/-- The arc `a` begins after the under passage of the crossing `j`, or there. -/
def IsAfter (j : Fin K.crossings) (a : Option (Fin K.crossings)) : Prop :=
  ∃ k ∈ a, K.position (Sum.inr j) ≤ K.position (Sum.inr k)

/-- The arc before the place `p` begins after the under passage of `j` exactly if this under passage
comes before `p`. -/
theorem isAfter_arcAt (j : Fin K.crossings) (p : ℕ) :
    K.IsAfter j (K.arcAt p) ↔ K.position (Sum.inr j) < p := by
  constructor
  · rintro ⟨k, hk, h⟩
    have := List.argmax_mem hk
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at this
    exact h.trans_lt this
  · intro h
    have hj : j ∈ (List.finRange K.crossings).filter fun j : Fin K.crossings =>
        K.position (Sum.inr j) < p := by simpa using h
    rcases ha : K.arcAt p with _ | k
    · rw [arcAt, List.argmax_eq_none] at ha
      rw [ha] at hj
      exact absurd hj List.not_mem_nil
    · exact ⟨k, rfl, List.le_of_mem_argmax (f := fun j : Fin K.crossings =>
        K.position (Sum.inr j)) hj ha⟩

/-- The arc to the passage `x` begins after the under passage of `j` exactly if `x` comes after this
under passage. -/
theorem isAfter_arcTo (j : Fin K.crossings) (x : ℕ ⊕ ℕ) :
    K.IsAfter j (K.arcTo x) ↔ K.position (Sum.inr j) < K.position x :=
  K.isAfter_arcAt j _

/-- The homomorphism from the group of a diagram to the integers that counts the arcs. -/
def count : PresentedGroup (Set.range K.wirtingerRelator) →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) <| by
    rintro _ ⟨i, rfl⟩
    simp [wirtingerRelator]

theorem count_of (a : Option (Fin K.crossings)) :
    K.count (PresentedGroup.of a) = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of _

theorem count_surjective : Function.Surjective K.count := fun n =>
  ⟨PresentedGroup.of none ^ n.toAdd, by
    rw [map_zpow, count_of, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩

/-- In the abelianised group all arcs agree. -/
theorem abelianization_of (a : Option (Fin K.crossings)) :
    Abelianization.of (PresentedGroup.of a : PresentedGroup (Set.range K.wirtingerRelator)) =
      Abelianization.of (PresentedGroup.of none) := by
  rcases a with _ | j
  · rfl
  induction h : K.position (Sum.inr j) using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    have h1 : PresentedGroup.mk (Set.range K.wirtingerRelator) (K.wirtingerRelator j) = 1 :=
      PresentedGroup.one_of_mem ⟨j, rfl⟩
    have h2 := congrArg Abelianization.of h1
    simp only [wirtingerRelator, map_mul, map_zpow, map_inv, map_one, zpow_neg] at h2
    rw [mul_right_comm _ _ (_ ^ K.sign j), inv_mul_cancel, one_mul, mul_inv_eq_one] at h2
    rw [PresentedGroup.of, ← h2]
    rcases ha : K.arcTo (Sum.inr j) with _ | k
    · rfl
    · exact ih _ (h ▸ (K.isAfter_arcTo k _).1 ⟨k, ha, le_rfl⟩) k rfl

theorem ker_count : K.count.ker = commutator (PresentedGroup (Set.range K.wirtingerRelator)) := by
  refine le_antisymm (fun g hg => ?_) (Abelianization.commutator_subset_ker _)
  have h : Abelianization.of = (zpowersHom _ (Abelianization.of (PresentedGroup.of none))).comp
      K.count := by
    refine PresentedGroup.ext fun a => ?_
    rw [MonoidHom.comp_apply, count_of, abelianization_of]
    simp
  have h1 := DFunLike.congr_fun h g
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hg, map_one] at h1
  exact (QuotientGroup.eq_one_iff g).1 h1

/-- The free differential of a relator, read in the Laurent polynomials. -/
theorem laurentRow_wirtingerRelator {ψ : FreeGroup (Option (Fin K.crossings)) →* Multiplicative ℤ}
    (hψ : ∀ a, ψ (FreeGroup.of a) = Multiplicative.ofAdd 1) (i : Fin K.crossings) :
    laurentRow ψ (K.wirtingerRelator i) =
      (T (-K.sign i) : ℤ[T;T⁻¹]) • Pi.single (K.arcTo (Sum.inr i)) 1 +
        (1 - T (-K.sign i) : ℤ[T;T⁻¹]) • Pi.single (K.arcTo (Sum.inl i)) 1 -
          Pi.single (some i) 1 := by
  rcases K.sign_eq i with hs | hs <;>
    simp only [wirtingerRelator, hs, zpow_neg, neg_neg, zpow_one, laurentRow_mul, laurentRow_inv,
      laurentRow_of, map_mul, map_inv, hψ, toAdd_mul, toAdd_inv, toAdd_ofAdd, smul_smul, smul_neg,
      ← T_add, Int.reduceAdd, Int.reduceNeg, T_zero]
  all_goals
    module

open scoped Classical in
/-- The matrix with a column of ones and, for each crossing, the column that marks the arcs after
its under passage. -/
noncomputable def afterMatrix :
    Matrix (Option (Fin K.crossings)) (Option (Fin K.crossings)) ℤ[T;T⁻¹] :=
  Matrix.of fun a j => j.elim 1 fun j => if K.IsAfter j a then 1 else 0

theorem afterMatrix_none_some (j : Fin K.crossings) : K.afterMatrix none (some j) = 0 :=
  if_neg fun ⟨_, h, _⟩ => by cases h

theorem afterMatrix_some_some (i j : Fin K.crossings) : K.afterMatrix (some i) (some j) =
    if K.position (Sum.inr j) ≤ K.position (Sum.inr i) then 1 else 0 := by
  simp [afterMatrix, IsAfter]

theorem afterMatrix_arcTo_some (x : ℕ ⊕ ℕ) (j : Fin K.crossings) :
    K.afterMatrix (K.arcTo x) (some j) =
      if K.position (Sum.inr j) < K.position x then 1 else 0 := by
  simp [afterMatrix, isAfter_arcTo]

/-- The differences of consecutive arcs are an inverse of this matrix. -/
theorem isUnit_det_afterMatrix : IsUnit K.afterMatrix.det := by
  let V : Option (Fin K.crossings) → Option (Fin K.crossings) → ℤ[T;T⁻¹] := fun j =>
    j.elim (Pi.single none 1) fun j => Pi.single (some j) 1 - Pi.single (K.arcTo (Sum.inr j)) 1
  refine Matrix.isUnit_det_of_left_inverse (B := Matrix.of V) ?_
  ext j k : 1
  rw [Matrix.mul_apply_eq_vecMul]
  change Matrix.vecMul (V j) K.afterMatrix k = _
  rcases j with _ | j
  · rw [show V none = Pi.single none 1 from rfl, Matrix.single_one_vecMul]
    rcases k with _ | k
    · rfl
    · exact K.afterMatrix_none_some k
  · rw [show V (some j) = Pi.single (some j) 1 - Pi.single (K.arcTo (Sum.inr j)) 1 from rfl,
      Matrix.sub_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul]
    rcases k with _ | k
    · exact sub_self _
    · change K.afterMatrix (some j) (some k) - K.afterMatrix (K.arcTo (Sum.inr j)) (some k) = _
      rw [afterMatrix_some_some, afterMatrix_arcTo_some]
      by_cases h : j = k
      · rw [h, Matrix.one_apply_eq]
        simp
      · have := K.position_inr_ne_inr (i := j) k.2 (by simpa [Fin.ext_iff] using h)
        rw [Matrix.one_apply_ne (by simpa using h)]
        simp [le_iff_lt_or_eq, this]

/-- The unit by which the row of a crossing differs from that of the determinant of the spans. -/
noncomputable def rowUnit (i : Fin K.crossings) : ℤ[T;T⁻¹] :=
  if K.direction i = 1 then -1 else -T (-K.sign i)

theorem isUnit_rowUnit (i : Fin K.crossings) : IsUnit (K.rowUnit i) := by
  unfold rowUnit
  split_ifs
  · exact isUnit_one.neg
  · exact (isUnit_T _).neg

/-- The free differential of a relator on these columns. -/
theorem vecMul_afterMatrix {ψ : FreeGroup (Option (Fin K.crossings)) →* Multiplicative ℤ}
    (hψ : ∀ a, ψ (FreeGroup.of a) = Multiplicative.ofAdd 1) (i : Fin K.crossings) :
    Matrix.vecMul (laurentRow ψ (K.wirtingerRelator i)) K.afterMatrix =
      fun j => j.elim 0 fun j => K.rowUnit i *
        (1 + (1 - Matrix.diagonal fun i : Fin K.crossings => T (-(K.sign i * K.direction i))) *
          K.spanMatrix.map C : Matrix _ _ ℤ[T;T⁻¹]) i j := by
  rw [laurentRow_wirtingerRelator K hψ, Matrix.sub_vecMul, Matrix.add_vecMul, Matrix.smul_vecMul,
    Matrix.smul_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul,
    Matrix.single_one_vecMul]
  have h0 (j : Fin K.crossings) : (1 + (1 - Matrix.diagonal fun i : Fin K.crossings =>
      T (-(K.sign i * K.direction i))) * K.spanMatrix.map C : Matrix _ _ ℤ[T;T⁻¹]) i j =
      (1 : Matrix _ _ ℤ[T;T⁻¹]) i j +
        (1 - T (-(K.sign i * K.direction i))) * if K.InSpan i j then 1 else 0 := by
    rw [sub_mul, one_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, sub_mul, one_mul]
    by_cases h : K.InSpan i j <;> simp [spanMatrix, h]
  funext j
  rcases j with _ | j
  · exact (by ring : (T (-K.sign i) * 1 + (1 - T (-K.sign i)) * 1 - 1 : ℤ[T;T⁻¹]) = 0)
  refine Eq.trans ?_ (congrArg (K.rowUnit i * ·) (h0 j)).symm
  change T (-K.sign i) * K.afterMatrix (K.arcTo (Sum.inr i)) (some j) +
    (1 - T (-K.sign i)) * K.afterMatrix (K.arcTo (Sum.inl i)) (some j) -
      K.afterMatrix (some i) (some j) = K.rowUnit i * _
  rw [afterMatrix_some_some, afterMatrix_arcTo_some, afterMatrix_arcTo_some]
  have h1 := K.position_inl_ne_inr i.2
  have h2 := K.position_inr_ne_inl (i := i) j.2
  have hT : (T (K.sign i) : ℤ[T;T⁻¹]) * T (-K.sign i) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq]
    by_cases h3 : K.position (Sum.inl i) < K.position (Sum.inr i)
    · simp [rowUnit, direction, InSpan, h3, h3.not_gt]
    · have h4 := lt_of_le_of_ne (not_lt.1 h3) h1.symm
      simp [rowUnit, direction, InSpan, h3, h4]
  · have h5 := K.position_inr_ne_inr (i := i) j.2 (by simpa [Fin.ext_iff] using h)
    rw [Matrix.one_apply_ne h]
    have h6 : K.InSpan i j ↔ ¬ (K.position (Sum.inr j) < K.position (Sum.inl i) ↔
        K.position (Sum.inr j) < K.position (Sum.inr i)) := by
      unfold InSpan
      omega
    simp only [rowUnit, direction, h6, le_iff_lt_or_eq, h5, or_false]
    by_cases h3 : K.position (Sum.inl i) < K.position (Sum.inr i) <;>
      by_cases h7 : K.position (Sum.inr j) < K.position (Sum.inl i) <;>
        by_cases h8 : K.position (Sum.inr j) < K.position (Sum.inr i) <;>
          first
          | omega
          | simp [h3, h7, h8]
    linear_combination -hT

/-- With the first arc set to zero, the matrix of the free differentials of the relators has the
determinant `K.alexander`, up to a unit. -/
theorem associated_det_alexander {ψ : FreeGroup (Option (Fin K.crossings)) →* Multiplicative ℤ}
    (hψ : ∀ a, ψ (FreeGroup.of a) = Multiplicative.ofAdd 1) :
    Associated (Matrix.withRow (laurentRow ψ (FreeGroup.of none))
      (laurentMatrix K.wirtingerRelator ψ)).det K.alexander := by
  let M : Matrix (Fin K.crossings) (Fin K.crossings) ℤ[T;T⁻¹] :=
    1 + (1 - Matrix.diagonal fun i : Fin K.crossings => T (-(K.sign i * K.direction i))) *
      K.spanMatrix.map C
  have h1 : Matrix.withRow (laurentRow ψ (FreeGroup.of none))
      (laurentMatrix K.wirtingerRelator ψ) * K.afterMatrix =
      (Matrix.fromBlocks (Matrix.diagonal K.rowUnit * M) 0 0 1).submatrix
        (Equiv.optionEquivSumPUnit.{0} _) (Equiv.optionEquivSumPUnit _) := by
    ext i j : 1
    rw [Matrix.mul_apply_eq_vecMul]
    rcases i with _ | i
    · rw [Matrix.withRow_none, laurentRow_of, Matrix.single_one_vecMul]
      rcases j with _ | j
      · simp [afterMatrix]
      · simpa using K.afterMatrix_none_some j
    · rw [Matrix.withRow_some, laurentMatrix_row, vecMul_afterMatrix K hψ]
      rcases j with _ | j <;> simp [M]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one, Matrix.det_mul, Matrix.det_diagonal] at h2
  have h3 : K.alexander = M.det := Matrix.det_one_add_mul_comm _ _
  have h4 : IsUnit (∏ i, K.rowUnit i) := IsUnit.prod_univ_iff.2 K.isUnit_rowUnit
  have h5 := associated_mul_unit_right (Matrix.withRow (laurentRow ψ (FreeGroup.of none))
    (laurentMatrix K.wirtingerRelator ψ)).det _ K.isUnit_det_afterMatrix
  rw [h2] at h5
  exact h3 ▸ h5.trans (associated_unit_mul_left _ _ h4)

/-- **The Alexander polynomial of a long w-knot diagram** is an Alexander polynomial of its
group. -/
theorem isAlexanderPolynomialOfGroup_alexander :
    IsAlexanderPolynomialOfGroup (PresentedGroup (Set.range K.wirtingerRelator)) K.alexander := by
  refine ⟨K.count, K.count_surjective, K.ker_count, ?_⟩
  let ψ := K.count.comp (PresentedGroup.mk (Set.range K.wirtingerRelator))
  let A := Matrix.withRow (laurentRow ψ (FreeGroup.of none)) (laurentMatrix K.wirtingerRelator ψ)
  let E := Alexander.Module.presentationEquiv K.wirtingerRelator (PresentedGroup.mk _) K.count
    (FreeGroup.of none) (PresentedGroup.mk_surjective _) (QuotientGroup.ker_mk' _)
    K.count_surjective (K.count_of none)
  have h1 : relSubmodule K.wirtingerRelator (PresentedGroup.mk _) K.count (FreeGroup.of none) =
      LinearMap.range A.transpose.mulVecLin := (Matrix.range_mulVecLin _).symm
  have h2 := Module.isOrder_det_quotient_range A.transpose.mulVecLin
    (LinearEquiv.funCongrLeft ℤ[T;T⁻¹] ℤ[T;T⁻¹] (finSuccEquiv K.crossings))
    (A.transpose.submatrix (finSuccEquiv _) (finSuccEquiv _)) fun a => by
      rw [Matrix.submatrix_mulVec_equiv]
      exact congrArg (fun v => (A.transpose.mulVec v) ∘ _) (funext fun i => by simp)
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_transpose] at h2
  exact ((h2.map_linearEquiv (Submodule.quotEquivOfEq _ _ h1.symm)).map_linearEquiv
    E.symm).of_associated (K.associated_det_alexander K.count_of)

end WKnot.LongGaussDiagram
