/-
Equivalent type D structures close up to homotopy equivalent complexes over F[U].
-/
import Canon.Lemmas.BorderedKnot.Invariance.CloseUp
import Canon.Lemmas.StatementNotions.BorderedKnot.HomotopyEquivalence
import Canon.Lemmas.StatementNotions.BorderedKnot.OneVariableHomology

/-!
# Closing up an equivalence in one variable

A matrix over the algebra of the last line gives, through the terminal module with its second
generator multiplied by `v`, a matrix over `F[v ^ 2]`; products go to products and derivatives to
zero.  So a null homotopic cone gives a homotopy equivalence of the closed up complexes.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.closeUpV`: the complex over `F[v ^ 2]` of a type D structure with any states.

## Main results

* `BorderedKnot.homotopyEquivalent_restrictToSquare`: over the middle interval it is the closed up
  complex restricted to `F[v ^ 2]`.
* `BorderedKnot.homotopyEquivalent_closeUpV`: equivalent type D structures.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations BigradedVComplex

attribute [local instance] Classical.propDecidable

set_option maxSynthPendingDepth 3

variable {S : Finset ℕ} {X Y Z : DAOperations 2 1 S 0 0 ∅}

/-- The entries of a matrix over the algebra end at the states of the column and raise the Maslov
grading by `e`. -/
def IsMatrixOfDegree (X Y : DAOperations 2 1 S 0 0 ∅) (e : ℤ)
    (R : X.Gen → Y.Gen → SliceAlgebra 2 1 S) : Prop :=
  ∀ g h b, coeff (R g h) b ≠ 0 → b.right = Y.left h ∧
    b.maslov + Y.maslov h = X.maslov g + e ∧ b.alexander + Y.alexander h = X.alexander g

/-- The matrix of the operations without inputs. -/
def opMatrix (X : DAOperations 2 1 S 0 0 ∅) : X.Gen → X.Gen → SliceAlgebra 2 1 S :=
  fun g h => X.op g [] h

/-- The matrix of idempotents. -/
noncomputable def idemMatrix (X : DAOperations 2 1 S 0 0 ∅) : X.Gen → X.Gen → SliceAlgebra 2 1 S :=
  fun g h => if g = h then basisElem (PureElement.idem (X.left g)) else 0

/-- The matrix of the derivatives. -/
noncomputable def diffMatrix (R : X.Gen → Y.Gen → SliceAlgebra 2 1 S) :
    X.Gen → Y.Gen → SliceAlgebra 2 1 S :=
  fun g h => differential (R g h)

/-- The product of matrices over the algebra. -/
noncomputable def mulMatrix (R : X.Gen → Y.Gen → SliceAlgebra 2 1 S)
    (R' : Y.Gen → Z.Gen → SliceAlgebra 2 1 S) : X.Gen → Z.Gen → SliceAlgebra 2 1 S :=
  fun g h => ∑ w, R g w * R' w h

/-- The pairs of a generator of the terminal module and one of a type D structure at one state. -/
abbrev ClosedGen (X : DAOperations 2 1 S 0 0 ∅) : Type :=
  {p : {x : IdemState 2 1 // IsTerminalState S x} × X.Gen // p.1.1 = X.left p.2}

/-- The matrix over `F[v ^ 2]` of a matrix over the algebra of the last line. -/
noncomputable def closeMatrix (X Y : DAOperations 2 1 S 0 0 ∅)
    (R : X.Gen → Y.Gen → SliceAlgebra 2 1 S) :
    Matrix (ClosedGen X) (ClosedGen Y) (Polynomial (ZMod 2)) :=
  fun p q => UVRing.onV (uvActOn S p.1.1 (R p.1.2 q.1.2) q.1.1)

/-- The complex over `F[v ^ 2]` closed up by the terminal module with its second generator
multiplied by `v`. -/
noncomputable abbrev closeUpV (X : DAOperations 2 1 S 0 0 ∅) : BigradedVComplex 1 where
  Gen := ClosedGen X
  fintype := Subtype.fintype _
  maslov p := X.maslov p.1.2
  alexander p := uvAlexander S p.1.1 + X.alexander p.1.2
  coefficient := closeMatrix X X (opMatrix X)

/-- Matrices add. -/
theorem closeMatrix_add (R R' : X.Gen → Y.Gen → SliceAlgebra 2 1 S) :
    closeMatrix X Y (R + R') = closeMatrix X Y R + closeMatrix X Y R' :=
  Matrix.ext fun _ _ => by simp [closeMatrix, uvActOn]

/-- The matrix of zero. -/
theorem closeMatrix_zero : closeMatrix X Y 0 = 0 :=
  Matrix.ext fun _ _ => by simp [closeMatrix, uvActOn]

/-- A matrix of derivatives gives zero. -/
theorem closeMatrix_differential (hT : S = {1} ∨ S = {2})
    (R : X.Gen → Y.Gen → SliceAlgebra 2 1 S) : closeMatrix X Y (diffMatrix R) = 0 :=
  Matrix.ext fun _ _ => by simp [closeMatrix, diffMatrix, uvActOn_differential hT]

/-- The matrix of idempotents gives the identity. -/
theorem closeMatrix_idem : closeMatrix X X (idemMatrix X) = 1 := by
  refine Matrix.ext fun p q => ?_
  rw [closeMatrix, Matrix.one_apply, idemMatrix]
  by_cases h2 : p.1.2 = q.1.2
  · rw [if_pos h2, uvActOn, extend_basisElem, ← p.2]
    by_cases h1 : p.1.1 = q.1.1
    · rw [if_pos (Subtype.ext (Prod.ext h1 h2)), ← h1, uvAct_idem_self, map_one]
    · rw [if_neg fun e => h1 (congrArg (fun r => r.1.1) e), uvAct_idem_other h1, map_zero]
  · rw [if_neg h2, if_neg fun e => h2 (congrArg (fun r => r.1.2) e), uvActOn, map_zero, map_zero]

/-- A product of matrices gives the product. -/
theorem closeMatrix_mul (hT : S = {1} ∨ S = {2}) {R : X.Gen → Y.Gen → SliceAlgebra 2 1 S}
    {e : ℤ} (hR : IsMatrixOfDegree X Y e R) (R' : Y.Gen → Z.Gen → SliceAlgebra 2 1 S) :
    closeMatrix X Z (mulMatrix R R') = closeMatrix X Y R * closeMatrix Y Z R' := by
  refine Matrix.ext fun p r => ?_
  have hout : ∀ (g : X.Gen) (h : Y.Gen) (x y : {x : IdemState 2 1 // IsTerminalState S x}),
      y.1 ≠ Y.left h → uvActOn S x (R g h) y = 0 := by
    intro g h x y hne
    refine (Finsupp.linearCombination_apply _ _).trans (Finset.sum_eq_zero fun b hb => ?_)
    have h0 : uvAct S x b y = 0 := by
      by_contra hne'
      exact hne ((uvAct_idempotents hne').2.symm.trans
        (hR g h b (Finsupp.mem_support_iff.1 hb)).1)
    simp [h0]
  symm
  rw [Matrix.mul_apply]
  simp only [closeMatrix, ← map_mul, ← map_sum]
  congr 1
  refine (Finset.sum_subtype
    (p := fun q : {x : IdemState 2 1 // IsTerminalState S x} × Y.Gen => q.1.1 = Y.left q.2)
    (Finset.univ.filter fun q => q.1.1 = Y.left q.2)
    (fun q => by simp) (fun q : {x : IdemState 2 1 // IsTerminalState S x} × Y.Gen =>
      uvActOn S p.1.1 (R p.1.2 q.2) q.1 *
        uvActOn S q.1 (R' q.2 r.1.2) r.1.1)).symm.trans ?_
  rw [Finset.sum_filter_of_ne fun q _ hne => by
      by_contra hq
      exact hne (by rw [hout _ _ _ _ hq, zero_mul]),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [uvActOn_mul hT]
  simp only [uvActOn, mulMatrix, ← map_sum]

/-- The gradings of the terms of the action. -/
theorem coeff_onV_uvAct (hT : S = {1} ∨ S = {2})
    {x y : {x : IdemState 2 1 // IsTerminalState S x}} {a : PureElement 2 1 S} {n : ℕ}
    (h : (UVRing.onV (uvAct S x a y)).coeff n ≠ 0) :
    a.maslov = 0 ∧ uvAlexander S y + n = uvAlexander S x + a.alexander := by
  have := coeff_onV_of_mem_piece
    (⟨{x : IdemState 2 1 // IsTerminalState S x}, inferInstance, fun _ => 0, uvAlexander S,
      fun _ _ => 0⟩ : BigradedVComplex 1) (uvAct_graded hT x y a) y n
    (by rwa [Finsupp.single_eq_same])
  exact ⟨this.1.symm, this.2⟩

/-- A matrix of elements of one degree gives a matrix of that degree. -/
theorem isGradedMatrix_closeMatrix (hT : S = {1} ∨ S = {2})
    {R : X.Gen → Y.Gen → SliceAlgebra 2 1 S} {e : ℤ} (hR : IsMatrixOfDegree X Y e R) :
    IsGradedMatrix (closeUpV X) (closeUpV Y) e (closeMatrix X Y R) := by
  intro p q n hn
  change (UVRing.onV (uvActOn S p.1.1 (R p.1.2 q.1.2) q.1.1)).coeff n ≠ 0 at hn
  rw [show uvActOn S p.1.1 (R p.1.2 q.1.2) q.1.1 =
      (show PureElement 2 1 S →₀ SliceField from R p.1.2 q.1.2).sum fun u r =>
        r • uvAct S p.1.1 u q.1.1 from Finsupp.linearCombination_apply _ _, Finsupp.sum,
    map_sum, Polynomial.finsetSum_coeff] at hn
  obtain ⟨b, hb, hbn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨-, h1, h2⟩ := hR _ _ b (Finsupp.mem_support_iff.1 hb)
  have hb1 : (UVRing.onV (uvAct S p.1.1 b q.1.1)).coeff n ≠ 0 := fun h0 => hbn (by
    rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide)
      ((show PureElement 2 1 S →₀ SliceField from R p.1.2 q.1.2) b) with h | h <;> simp [h, h0])
  obtain ⟨h3, h4⟩ := coeff_onV_uvAct hT hb1
  constructor
  · change Y.maslov q.1.2 = X.maslov p.1.2 + e
    omega
  · change uvAlexander S q.1.1 + Y.alexander q.1.2 + (n : ℚ) * 1 =
      uvAlexander S p.1.1 + X.alexander p.1.2
    linarith

/-- The matrices of an equivalence: maps both ways and homotopies, with their equations. -/
theorem exists_matrices_of_isEquivalentAlong {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (h : X.IsEquivalentAlong W Y) :
    ∃ (p : X.Gen → Y.Gen → SliceAlgebra 2 1 S) (q : Y.Gen → X.Gen → SliceAlgebra 2 1 S)
      (α : X.Gen → X.Gen → SliceAlgebra 2 1 S) (β : Y.Gen → Y.Gen → SliceAlgebra 2 1 S),
      (diffMatrix p + (mulMatrix (opMatrix X) p + mulMatrix p (opMatrix Y)) = 0 ∧
        diffMatrix q + (mulMatrix (opMatrix Y) q + mulMatrix q (opMatrix X)) = 0) ∧
      (diffMatrix α + (mulMatrix (opMatrix X) α + mulMatrix α (opMatrix X) +
          (mulMatrix p q + idemMatrix X)) = 0 ∧
        diffMatrix β + (mulMatrix (opMatrix Y) β + mulMatrix β (opMatrix Y) +
          (mulMatrix q p + idemMatrix Y)) = 0) ∧
      (IsMatrixOfDegree X X (-1) (opMatrix X) ∧ IsMatrixOfDegree Y Y (-1) (opMatrix Y)) ∧
      (IsMatrixOfDegree X Y 0 p ∧ IsMatrixOfDegree Y X 0 q) ∧
      IsMatrixOfDegree X X 1 α ∧ IsMatrixOfDegree Y Y 1 β := by
  obtain ⟨F, H, hD, -⟩ := h
  let T := threeCopies (coneOf X Y F) H
  have hidem : ∀ x : IdemState 2 1, basisElem (PureElement.idem (S := S) x) *
      basisElem (PureElement.idem x) = basisElem (PureElement.idem x) := fun x => by
    rw [mul_def, mulHom_basisElem, mul_idem,
      if_pos (show (PureElement.idem (S := S) x).right = x from rfl)]
    rfl
  have hrel : ∀ g h : T.Gen, differential (T.op g [] h) + ∑ z, T.op g [] z * T.op z [] h = 0 :=
    fun g h => (relation_nil T g h).symm.trans (hD.structure_eq _ _ _)
  have hdeg : ∀ (g h : T.Gen) b, coeff (T.op g [] h) b ≠ 0 → b.right = T.left h ∧
      b.maslov + T.maslov h = T.maslov g - 1 ∧ b.alexander + T.alexander h = T.alexander g := by
    intro g h b hb
    have h1 := hD.maslov_op _ _ _ b hb
    have h2 := hD.alexander_op _ _ _ b hb
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, add_zero] at h1 h2
    exact ⟨(hD.outgoing _ _ _ b hb).2, by omega, by linarith⟩
  refine ⟨fun g h => F g [] h, fun g h => H (.inr g) [] (.inl h), fun g h => H (.inl g) [] (.inl h),
    fun g h => H (.inr g) [] (.inr h), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · funext g h
    have := hrel (.inl g, 0) (.inr h, 0)
    rw [sum_threeCopies] at this
    simpa [T, threeCopies, coneOf, mulMatrix, opMatrix, diffMatrix] using this
  · funext g h
    have := hrel (.inr g, 0) (.inl h, 2)
    rw [sum_threeCopies] at this
    simp [T, threeCopies, coneOf] at this
    simp only [Pi.add_apply, Pi.zero_apply, mulMatrix, opMatrix, diffMatrix]
    refine Eq.trans ?_ this
    abel
  · funext g h
    have := hrel (.inl g, 0) (.inl h, 2)
    rw [sum_threeCopies] at this
    simp [T, threeCopies, coneOf, Finset.sum_add_distrib] at this
    simp only [Pi.add_apply, Pi.zero_apply, mulMatrix, opMatrix, idemMatrix, diffMatrix]
    by_cases e : g = h
    · subst e
      simp [hidem] at this ⊢
      refine Eq.trans ?_ this
      abel
    · simp [e] at this ⊢
      refine Eq.trans ?_ this
      abel
  · funext g h
    have := hrel (.inr g, 0) (.inr h, 2)
    rw [sum_threeCopies] at this
    simp [T, threeCopies, coneOf, Finset.sum_add_distrib] at this
    simp only [Pi.add_apply, Pi.zero_apply, mulMatrix, opMatrix, idemMatrix, diffMatrix]
    by_cases e : g = h
    · subst e
      simp [hidem] at this ⊢
      refine Eq.trans ?_ this
      abel
    · simp [e] at this ⊢
      refine Eq.trans ?_ this
      abel
  · intro g h b hb
    have := hdeg (.inl g, 0) (.inl h, 0) b (by simpa [T, threeCopies, coneOf, opMatrix] using hb)
    simp [T, threeCopies, coneOf] at this
    exact ⟨this.1, by omega, this.2.2⟩
  · intro g h b hb
    have := hdeg (.inr g, 0) (.inr h, 0) b (by simpa [T, threeCopies, coneOf, opMatrix] using hb)
    simp [T, threeCopies, coneOf] at this
    exact ⟨this.1, by omega, this.2.2⟩
  · intro g h b hb
    have := hdeg (.inl g, 0) (.inr h, 0) b (by simpa [T, threeCopies, coneOf] using hb)
    simp [T, threeCopies, coneOf] at this
    exact ⟨this.1, by omega, this.2.2⟩
  · intro g h b hb
    have := hdeg (.inr g, 0) (.inl h, 2) b (by simpa [T, threeCopies, coneOf] using hb)
    simp [T, threeCopies, coneOf] at this
    exact ⟨this.1, by omega, this.2.2⟩
  · intro g h b hb
    have := hdeg (.inl g, 0) (.inl h, 2) b (by simpa [T, threeCopies, coneOf] using hb)
    simp [T, threeCopies, coneOf] at this
    exact ⟨this.1, by omega, this.2.2⟩
  · intro g h b hb
    have := hdeg (.inr g, 0) (.inr h, 2) b (by simpa [T, threeCopies, coneOf] using hb)
    simp [T, threeCopies, coneOf] at this
    exact ⟨this.1, by omega, this.2.2⟩

/-- The closed up complexes of an equivalence are homotopy equivalent. -/
theorem homotopyEquivalent_closeUpV_of_isEquivalentAlong (hT : S = {1} ∨ S = {2})
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (h : X.IsEquivalentAlong W Y) :
    HomotopyEquivalent (closeUpV X) (closeUpV Y) := by
  obtain ⟨p, q, α, β, ⟨hp, hq⟩, ⟨hα, hβ⟩, ⟨dX, dY⟩, ⟨dp, dq⟩, dα, dβ⟩ :=
    exists_matrices_of_isEquivalentAlong h
  have hp := congrArg (closeMatrix X Y) hp
  have hq := congrArg (closeMatrix Y X) hq
  have hα := congrArg (closeMatrix X X) hα
  have hβ := congrArg (closeMatrix Y Y) hβ
  rw [closeMatrix_add, closeMatrix_add, closeMatrix_zero, closeMatrix_differential hT, zero_add,
    closeMatrix_mul hT dX, closeMatrix_mul hT dp] at hp
  rw [closeMatrix_add, closeMatrix_add, closeMatrix_zero, closeMatrix_differential hT, zero_add,
    closeMatrix_mul hT dY, closeMatrix_mul hT dq] at hq
  rw [closeMatrix_add, closeMatrix_add, closeMatrix_add, closeMatrix_add, closeMatrix_zero,
    closeMatrix_differential hT, zero_add, closeMatrix_mul hT dX, closeMatrix_mul hT dα,
    closeMatrix_mul hT dp, closeMatrix_idem] at hα
  rw [closeMatrix_add, closeMatrix_add, closeMatrix_add, closeMatrix_add, closeMatrix_zero,
    closeMatrix_differential hT, zero_add, closeMatrix_mul hT dY, closeMatrix_mul hT dβ,
    closeMatrix_mul hT dq, closeMatrix_idem] at hβ
  exact .of_matrices (C := closeUpV X) (C' := closeUpV Y)
    (eq_of_add_eq_zero hp) (eq_of_add_eq_zero hq)
    (eq_of_add_eq_zero hα).symm (eq_of_add_eq_zero hβ).symm
    (isGradedMatrix_closeMatrix hT dp) (isGradedMatrix_closeMatrix hT dq)
    (isGradedMatrix_closeMatrix hT dα) (isGradedMatrix_closeMatrix hT dβ)

/-- A renaming gives homotopy equivalent closed up complexes. -/
theorem homotopyEquivalent_closeUpV_of_isRelabelledTo (h : X.IsRelabelledTo Y) :
    HomotopyEquivalent (closeUpV X) (closeUpV Y) := by
  obtain ⟨e, he⟩ := h
  refine homotopyEquivalent_of_equiv (C := closeUpV X) (C' := closeUpV Y)
    { toFun := fun p => ⟨(p.1.1, e p.1.2), p.2.trans (he.left _).symm⟩
      invFun := fun p => ⟨(p.1.1, e.symm p.1.2), by
        have := he.left (e.symm p.1.2)
        rw [e.apply_symm_apply] at this
        exact p.2.trans this⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (e.symm_apply_apply _))
      right_inv := fun p => Subtype.ext (Prod.ext rfl (e.apply_symm_apply _)) }
    (fun p => he.maslov _) (fun p => congrArg _ (he.alexander _)) fun p q => ?_
  exact congrArg (fun u => UVRing.onV (uvActOn S p.1.1 u q.1.1)) (he.op _ _ _)

/-- **Equivalent type D structures over the last line close up to homotopy equivalent
complexes.** -/
theorem homotopyEquivalent_closeUpV {f : ℕ → ℕ} (hS : S = {1} ∨ S = {2})
    (h : IsEquivalentD f X Y) : HomotopyEquivalent (closeUpV X) (closeUpV Y) := by
  induction h with
  | rel X Y h =>
    exact h.elim (homotopyEquivalent_closeUpV_of_isEquivalentAlong hS)
      homotopyEquivalent_closeUpV_of_isRelabelledTo
  | refl X => exact .refl _
  | symm X Y _ ih => exact ih.symm
  | trans X Y Z _ _ ih ih' => exact ih.trans ih'

/-- **Over the middle interval this is the closed up complex restricted to `F[v ^ 2]`.** -/
theorem homotopyEquivalent_restrictToSquare (hS : S = {1} ∨ S = {2})
    (X : DAOperations 2 1 S 0 0 ∅) (hmid : ∀ g, (X.left g).1 = {1}) :
    HomotopyEquivalent (closeUp hS X).restrictToSquare (closeUpV X) := by
  have hX : ∀ p : ClosedGen X, p.1.1.1.1 = {1} := fun p =>
    (congrArg Subtype.val p.2).trans (hmid _)
  refine homotopyEquivalent_of_equiv (C := (closeUp hS X).restrictToSquare) (C' := closeUpV X)
    (Equiv.refl _) (fun p => (zero_add _).symm) (fun p => ?_) fun p q => ?_
  · change uvAlexander S p.1.1 + X.alexander p.1.2 = 0 + X.alexander p.1.2
    rw [uvAlexander, if_pos (hX p)]
  · change UVRing.onV (uvActOn S p.1.1 (X.op p.1.2 [] q.1.2) q.1.1) = _
    rw [← ofV_contract_actOn hS _ _ (hX p) (hX q), UVRing.onV_ofV]

end BorderedKnot
