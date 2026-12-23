/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.RowFrame
import Canon.Lemmas.StateSum.RowLetter
import Canon.Lemmas.StateSum.StepSums

/-!
# A word on the vectors of rows

If every letter of a word carries the vectors of rows to combinations of vectors of rows, the word
carries them to the combinations with the sums over runs as coefficients.  For a word that gives
back the slits, the trace of its morphism on the morphisms into the product of the sides is the
sum over closed runs.

## Main results

* `StateSum.rowVector_wordMap`: a word.
* `StateSum.trace_rightComp_wordMap`: the trace.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre

universe u u₁ v₁ w

noncomputable section

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w}
  [Group G] [DecidableEq G] {γ : Grading G C} {J : Type*} [DecidableEq J] {S S' : J → C}
  {deg : J → G} (D : ∀ j, TraceDual tr (S j) (S' j)) (hS : ∀ j, γ.component (deg j) (S j))
  {n : G → ℕ} {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (r : RimLabels J) {X : Type*} (A : ℕ → Finset X) (K : ℕ → X → X → k)
  (read : X → RowLabels J I₀)

omit [MonoidalLinear k C] in
/-- **A word on the vectors of rows**, given its letters. -/
theorem rowVector_wordMap {m : ℕ} : ∀ (l : List (Fin (m - 1) × Bool)) (p : ℕ)
    (ts : List (G × J × J)),
    (∀ j (hj : j < l.length), ∀ x ∈ A (p + j),
      rowVector S S' D B B' hR hS r (wordLetters deg (l.take j) ts) (read x) ≫
          letterMap deg hR D hS (l[j].1 : ℕ) l[j].2 (wordLetters deg (l.take j) ts) _ ▷
            (S' r.bottomLeft ⊗ S' r.leftSide) =
        ∑ y ∈ A (p + j + 1), K (p + j) x y •
          rowVector S S' D B B' hR hS r
            (letterRow deg (l[j].1 : ℕ) l[j].2 (wordLetters deg (l.take j) ts)) (read y)) →
    ∀ x ∈ A p,
      rowVector S S' D B B' hR hS r ts (read x) ≫
          wordMap deg hR D hS l ts _ ▷ (S' r.bottomLeft ⊗ S' r.leftSide) =
        ∑ y ∈ A (p + l.length), stepSum A K p l.length x y •
          rowVector S S' D B B' hR hS r (wordLetters deg l ts) (read y)
  | [], p, ts, _, x, hx => by
    classical
    refine ((Finset.sum_eq_single x (fun y _ hne => ?_) fun h => absurd hx h).trans ?_).symm
    · rw [List.length_nil, stepSum, if_neg (Ne.symm hne)]
      exact zero_smul k _
    · simp [wordMap, wordLetters, stepSum]
      exact one_smul k _
  | a :: l, p, ts, h, x, hx => by
    have h₀ := h 0 (by simp) x hx
    have ih := rowVector_wordMap l (p + 1) (letterRow deg a.1.val a.2 ts) fun j hj y hy => by
      have h' := h (j + 1) (by simpa using hj) y (by rwa [Nat.add_right_comm] at hy)
      simp only [List.take_succ_cons, List.getElem_cons_succ, wordLetters] at h'
      simp only [← Nat.add_assoc, Nat.add_right_comm p 1] at h' ⊢
      exact h'
    refine (?_ : rowVector S S' D B B' hR hS r ts (read x) ≫
        (letterMap deg hR D hS a.1.val a.2 ts _ ≫ wordMap deg hR D hS l _ _) ▷
          (S' r.bottomLeft ⊗ S' r.leftSide) = _)
    rw [comp_whiskerRight, ← Category.assoc]
    refine (congrArg (· ≫ _) h₀).trans ?_
    refine (Preadditive.sum_comp _ _ _).trans ?_
    refine (Finset.sum_congr rfl fun y hy => (Linear.smul_comp _ _ _ _ _ _).trans
      ((congrArg _ (ih y hy)).trans Finset.smul_sum)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr (by simp [Nat.add_assoc, Nat.add_comm 1]) fun z hz => ?_
    refine (Finset.sum_congr rfl fun y _ => smul_smul _ _ _).trans
      (Finset.sum_smul.symm.trans (congrArg (· • _) ?_))
    rw [List.length_cons, Nat.add_comm l.length 1,
      stepSum_add A K p 1 l.length (by simpa [Nat.add_assoc, Nat.add_comm 1] using hz)]
    exact Finset.sum_congr rfl fun y _ => by rw [stepSum_one A K p hx, Nat.add_zero]

variable [Fintype J] [Fintype I₀] [DecidableEq I₀]

/-- **The trace of a word that gives back the slits** is the sum over closed runs. -/
theorem trace_rightComp_wordMap (hS : Graded.IsLabelFamily k γ deg S) {st : J → J → J → Finset I₀}
    (hst : IsStateBases S B B' tr st)
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹) {m : ℕ} (l : List (Fin (m - 1) × Bool))
    (ts : List (G × J × J)) (hw : wordLetters deg l ts = ts)
    (hcov : IsRowCovered deg r γ S ts) (x₀ : RowSlot J I₀)
    (e : RowIndex J I₀ ts.length → X)
    (he : ∀ x ∈ rowSet deg st r ts x₀, e x ∈ A 0 ∧
      rowVector S S' D B B' hR hS.mem r ts (read (e x)) =
        rowVector S S' D B B' hR hS.mem r ts (x.labels x₀))
    (hinj : Set.InjOn e (rowSet deg st r ts x₀ : Set (RowIndex J I₀ ts.length)))
    (hsurj : ∀ y ∈ A 0, ∃ x ∈ rowSet deg st r ts x₀, e x = y) (hend : A l.length = A 0)
    (h : ∀ j (hj : j < l.length), ∀ x ∈ A j,
      rowVector S S' D B B' hR hS.mem r (wordLetters deg (l.take j) ts) (read x) ≫
          letterMap deg hR D hS.mem (l[j].1 : ℕ) l[j].2 (wordLetters deg (l.take j) ts) _ ▷
            (S' r.bottomLeft ⊗ S' r.leftSide) =
        ∑ y ∈ A (j + 1), K j x y •
          rowVector S S' D B B' hR hS.mem r
            (letterRow deg (l[j].1 : ℕ) l[j].2 (wordLetters deg (l.take j) ts)) (read y)) :
    LinearMap.trace k _ (Linear.rightComp k (S r.topLeft)
      ((wordMap deg hR D hS.mem l ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ≫
        eqToHom (congrArg (fun q => slotsObj S S' R q
          ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight)) hw)) ▷
        (S' r.bottomLeft ⊗ S' r.leftSide))) = ∑ x ∈ A 0, stepSum A K 0 l.length x x := by
  classical
  have key : ∀ (ts' : List (G × J × J)) (h' : ts' = ts) (z : RowLabels J I₀),
      rowVector S S' D B B' hR hS.mem r ts' z ≫
        eqToHom (congrArg (fun q => slotsObj S S' R q
          ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight)) h') ▷
          (S' r.bottomLeft ⊗ S' r.leftSide) = rowVector S S' D B B' hR hS.mem r ts z := by
    rintro _ rfl z
    simp
  rw [trace_rightComp_rowVector D hS hR hst hcyc hinv r ts hcov x₀ _
    (fun x y => stepSum A K 0 l.length (e x) (e y)) fun x hx => ?_]
  · exact Finset.sum_bij (fun x _ => e x) (fun x hx => (he x hx).1)
      (fun x hx y hy => hinj (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy))
      (fun y hy => (hsurj y hy).elim fun x hx => ⟨x, hx.1, hx.2⟩) fun _ _ => rfl
  rw [← (he x hx).2, comp_whiskerRight, ← Category.assoc,
    rowVector_wordMap D hS.mem hR B B' r A K read l 0 ts
      (fun j hj => by simpa only [Nat.zero_add] using h j hj) (e x) (he x hx).1]
  simp only [Preadditive.sum_comp, Linear.smul_comp, key _ hw, Nat.zero_add, hend]
  exact (Finset.sum_bij (fun z _ => e z) (fun z hz => (he z hz).1)
    (fun z hz y hy => hinj (Finset.mem_coe.2 hz) (Finset.mem_coe.2 hy))
    (fun y hy => (hsurj y hy).elim fun z hz => ⟨z, hz.1, hz.2⟩)
    fun z hz => by rw [(he z hz).2]).symm

end StateSum
