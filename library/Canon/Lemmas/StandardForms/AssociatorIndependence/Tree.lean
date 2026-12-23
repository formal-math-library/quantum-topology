/-
The cabled products of a symmetric twist along bracketed words of strands.
-/
import Canon.Lemmas.StandardForms.AssociatorIndependence.Bead
import Canon.Lemmas.StrandChord.TwistAssociator
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.Tangle.Parenthesized

/-!
# The product of a twist along a tree of strands

For a symmetric twist `F` with its bead correction `g`, the product of a tree whose leaves are
strands or bundles of strands has a bead `g` on every strand leaf and, at every node, `F` with
its two strands replaced by the strands of the two branches.  All the factors commute by
sliding.  The rules for a word substituted at a leaf, for renaming the strands and for a pair of
strands exchanged are here.

* `StandardForms.AssociatorIndependence.Bundle.tree`, `wordTree`: the products.
* `StandardForms.AssociatorIndependence.Bundle.wordTree_substAt`: a word substituted at a leaf.
-/

namespace StandardForms.AssociatorIndependence

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion

/-- A symmetric invertible element on two strands that becomes `1` when a strand is deleted,
with an inverse square root of its bead at a cap. -/
structure Bundle (R : Type*) [CommRing R] where
  /-- The element on two strands. -/
  F : (CompletedChordAlgebra R (Fin 2))ˣ
  /-- The element on one strand. -/
  g : (CompletedChordAlgebra R (Fin 1))ˣ
  /-- The element is symmetric. -/
  symm : permute R (Equiv.swap 0 1) F.val = F.val
  /-- Deleting the first strand gives `1`. -/
  delete_zero : delete R 0 F.val = 1
  /-- Deleting the second strand gives `1`. -/
  delete_one : delete R 1 F.val = 1
  /-- The correction is fixed by turning. -/
  turn_g : turnOne g.val = g.val
  /-- Two corrections cancel the bead. -/
  square_g : g.val * g.val * capGlue R F.val = 1

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A leaf of a tree: a strand, or a bundle of strands. -/
abbrev Leaf (ι : Type*) := ι ⊕ Finset ι

/-- The strands of a leaf. -/
def Leaf.supp : Leaf ι → Finset ι := Sum.elim (fun a => {a}) id

/-- The strands of the leaves of a tree. -/
def supp : FreeMagma (Leaf ι) → Finset ι
  | .of b => Leaf.supp b
  | .mul x y => supp x ∪ supp y

/-- The branches at every node have no strand in common. -/
def Good : FreeMagma (Leaf ι) → Prop
  | .of _ => True
  | .mul x y => Good x ∧ Good y ∧ Disjoint (supp x) (supp y)

/-- The strands of a word of strands. -/
def wordSupp (w : NonAssocWord ι) : Finset ι :=
  WithOne.recOneCoe ∅ (fun t => supp (FreeMagma.map Sum.inl t)) w

/-- A tree of strands with the bundle `S` in place of the leaf number `i`. -/
def setLeaf (S : Finset ι) : FreeMagma ι → ℕ → FreeMagma (Leaf ι)
  | .of a, i => if i = 0 then .of (.inr S) else .of (.inl a)
  | .mul x y, i =>
    if i < x.length then setLeaf S x i * FreeMagma.map Sum.inl y
    else FreeMagma.map Sum.inl x * setLeaf S y (i - x.length)

/-- The strands of the sets `A` and `B` lie over the first and the second of two strands. -/
def sides (A B : Finset ι) (a : ι) : Option (Fin 2) :=
  if a ∈ A then some 0 else if a ∈ B then some 1 else none

/-- A strand outside two sets lies over neither of two strands. -/
theorem sides_eq_none {A B : Finset ι} {a : ι} (hA : a ∉ A) (hB : a ∉ B) :
    sides A B a = none := by
  rw [sides, if_neg hA, if_neg hB]

namespace Bundle

variable [Fintype ι] [Fintype κ] (P : Bundle R)

/-- The twist cabled along two sets of strands. -/
noncomputable def cable (A B : Finset ι) : (CompletedChordAlgebra R ι)ˣ :=
  pullU R (sides A B) P.F

/-- The correction on one strand. -/
noncomputable def bead (a : ι) : (CompletedChordAlgebra R ι)ˣ := pullU R (beadOn a) P.g

/-- The product along a tree. -/
noncomputable def tree : FreeMagma (Leaf ι) → (CompletedChordAlgebra R ι)ˣ
  | .of b => Sum.elim P.bead (fun _ => 1) b
  | .mul x y => tree x * tree y * P.cable (supp x) (supp y)

/-- The product along a word of strands. -/
noncomputable def wordTree (w : NonAssocWord ι) : (CompletedChordAlgebra R ι)ˣ :=
  WithOne.recOneCoe 1 (fun t => P.tree (FreeMagma.map Sum.inl t)) w

/-- The twist placed so that one of its strands gets no strand is `1`. -/
theorem pullU_eq_one (f : ι → Option (Fin 2)) (j : Fin 2) (hj : ∀ a, f a ≠ some j) :
    pullU R f P.F = 1 := by
  refine Units.ext ?_
  show pull R f P.F.val = 1
  let f' : ι → Option (Fin 1) := fun a => (f a).map fun _ => 0
  have hf : f = fun a => (f' a).bind fun b => some (j.succAbove b) := by
    funext a
    simp only [f']
    cases hc : f a with
    | none => rfl
    | some b =>
      have hb : b ≠ j := fun hb => hj a (hb ▸ hc)
      revert hb
      fin_cases j <;> fin_cases b <;> simp [Fin.succAbove]
  have hdel : delete R j P.F.val = 1 := by
    fin_cases j
    · exact P.delete_zero
    · exact P.delete_one
  rw [hf, ← pull_pull R (fun b => some (j.succAbove b)) f' P.F.val]
  show pull R f' (delete R j P.F.val) = 1
  rw [hdel, map_one]

/-- The twist along an empty first set is `1`. -/
theorem cable_empty_left (B : Finset ι) : P.cable ∅ B = 1 :=
  P.pullU_eq_one _ 0 fun a => by
    unfold sides
    split_ifs <;> simp_all

/-- The twist along an empty second set is `1`. -/
theorem cable_empty_right (A : Finset ι) : P.cable A ∅ = 1 :=
  P.pullU_eq_one _ 1 fun a => by
    unfold sides
    split_ifs <;> simp_all

/-- The product of the empty word. -/
theorem wordTree_one : P.wordTree (1 : NonAssocWord ι) = 1 := rfl

/-- The product of a nonempty word. -/
theorem wordTree_coe (t : FreeMagma ι) :
    P.wordTree (t : NonAssocWord ι) = P.tree (FreeMagma.map Sum.inl t) := rfl

omit [Fintype ι] in
/-- The strands of a nonempty word. -/
theorem wordSupp_coe (t : FreeMagma ι) :
    wordSupp (t : NonAssocWord ι) = supp (FreeMagma.map Sum.inl t) := rfl

omit [Fintype ι] in
/-- The strands of a product of words. -/
theorem wordSupp_mul (x y : NonAssocWord ι) : wordSupp (x * y) = wordSupp x ∪ wordSupp y := by
  induction x using WithOne.recOneCoe with
  | one => rw [one_mul]; exact (Finset.empty_union _).symm
  | coe s =>
    induction y using WithOne.recOneCoe with
    | one => rw [mul_one]; exact (Finset.union_empty _).symm
    | coe t => rfl

/-- The product of a product of words. -/
theorem wordTree_mul (x y : NonAssocWord ι) :
    P.wordTree (x * y) = P.wordTree x * P.wordTree y * P.cable (wordSupp x) (wordSupp y) := by
  induction x using WithOne.recOneCoe with
  | one =>
    rw [one_mul, wordTree_one, one_mul,
      show wordSupp (1 : NonAssocWord ι) = ∅ from rfl, P.cable_empty_left, mul_one]
  | coe s =>
    induction y using WithOne.recOneCoe with
    | one =>
      rw [mul_one, wordTree_one, mul_one,
        show wordSupp (1 : NonAssocWord ι) = ∅ from rfl, P.cable_empty_right, mul_one]
    | coe t => rfl

omit [Fintype κ] in
/-- An element cabled along a map of strands that is constant on the strands of a tree commutes
with the product of the tree. -/
theorem commute_pullU_tree (f : ι → Option κ) (y : (CompletedChordAlgebra R κ)ˣ)
    (t : FreeMagma (Leaf ι)) (j : Option κ) (h : ∀ a ∈ supp t, f a = j) :
    Commute (pullU R f y) (P.tree t) := by
  have key : ∀ (γ : Type) (_ : DecidableEq γ) (e : ι → Option γ)
      (x : (CompletedChordAlgebra R γ)ˣ) (S : Finset ι), (∀ a ∈ S, f a = j) →
      (∀ a, a ∉ S → e a = none) → Commute (pullU R f y) (pullU R e x) := by
    intro γ _ e x S hS he
    cases j with
    | none =>
      refine commute_pullU_pullU_of_disjoint R f e (fun a => ?_) y x
      by_cases ha : a ∈ S
      · exact Or.inl (hS a ha)
      · exact Or.inr (he a ha)
    | some j =>
      exact commute_pullU_pullU_of_fibre R f e j
        (fun a ha => hS a (by_contra fun hn => ha (he a hn))) y x
  induction t with
  | ih1 b =>
    cases b with
    | inl a =>
      refine key _ _ (beadOn a) P.g {a} h fun c hc => ?_
      rw [Finset.mem_singleton] at hc
      exact if_neg hc
    | inr S => exact Commute.one_right _
  | ih2 x z ihx ihz =>
    refine ((ihx fun a ha => h a (Finset.mem_union_left _ ha)).mul_right
      (ihz fun a ha => h a (Finset.mem_union_right _ ha))).mul_right ?_
    refine key _ _ (sides (supp x) (supp z)) P.F (supp x ∪ supp z) h fun c hc => ?_
    rw [Finset.mem_union, not_or] at hc
    exact sides_eq_none hc.1 hc.2

/-- The products of trees without a common strand commute. -/
theorem commute_tree_tree {s t : FreeMagma (Leaf ι)} (h : Disjoint (supp s) (supp t)) :
    Commute (P.tree s) (P.tree t) := by
  rw [Finset.disjoint_left] at h
  induction s with
  | ih1 b =>
    cases b with
    | inl a =>
      refine P.commute_pullU_tree (beadOn a) P.g t none fun c hc => ?_
      exact if_neg fun e => h (Finset.mem_singleton.2 e) hc
    | inr S => exact Commute.one_left _
  | ih2 x z ihx ihz =>
    refine ((ihx fun a ha => h (Finset.mem_union_left _ ha)).mul_left
      (ihz fun a ha => h (Finset.mem_union_right _ ha))).mul_left ?_
    refine P.commute_pullU_tree (sides (supp x) (supp z)) P.F t none fun c hc => ?_
    exact sides_eq_none (fun hx => h (Finset.mem_union_left _ hx) hc)
      (fun hz => h (Finset.mem_union_right _ hz) hc)

/-- The cable of a node commutes with the product of its first branch. -/
theorem commute_cable_left (A B : Finset ι) (t : FreeMagma (Leaf ι)) (h : supp t ⊆ A) :
    Commute (P.cable A B) (P.tree t) :=
  P.commute_pullU_tree _ P.F t (some 0) fun _ ha => if_pos (h ha)

/-- The cable of a node commutes with the product of its second branch. -/
theorem commute_cable_right (A B : Finset ι) (t : FreeMagma (Leaf ι)) (h : supp t ⊆ B)
    (hAB : Disjoint A B) : Commute (P.cable A B) (P.tree t) :=
  P.commute_pullU_tree _ P.F t (some 1) fun a ha => by
    rw [sides, if_neg (fun hA => Finset.disjoint_left.1 hAB hA (h ha)), if_pos (h ha)]

omit [Fintype ι] in
/-- The strands of a tree with a word substituted at a leaf. -/
theorem wordSupp_substAt (v : NonAssocWord ι) (t : FreeMagma ι) (i : ℕ) :
    wordSupp (NonAssocWord.substAt v t i) = supp (setLeaf (wordSupp v) t i) := by
  induction t generalizing i with
  | ih1 a =>
    show wordSupp (if i = 0 then v else NonAssocWord.of a) =
      supp (if i = 0 then FreeMagma.of (Sum.inr (wordSupp v)) else FreeMagma.of (Sum.inl a))
    split_ifs <;> rfl
  | ih2 x y ihx ihy =>
    show wordSupp (if i < x.length then NonAssocWord.substAt v x i * (y : NonAssocWord ι)
        else (x : NonAssocWord ι) * NonAssocWord.substAt v y (i - x.length)) =
      supp (if i < x.length then setLeaf (wordSupp v) x i * FreeMagma.map Sum.inl y
        else FreeMagma.map Sum.inl x * setLeaf (wordSupp v) y (i - x.length))
    split_ifs
    · rw [wordSupp_mul, ihx, wordSupp_coe]; rfl
    · rw [wordSupp_mul, ihy, wordSupp_coe]; rfl

omit [Fintype ι] in
/-- The bundle of a leaf lies among the strands of its tree. -/
theorem subset_supp_setLeaf (S : Finset ι) (t : FreeMagma ι) {i : ℕ} (hi : i < t.length) :
    S ⊆ supp (setLeaf S t i) := by
  induction t generalizing i with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact subset_rfl
  | ih2 x y ihx ihy =>
    show S ⊆ supp (if i < x.length then setLeaf S x i * FreeMagma.map Sum.inl y
      else FreeMagma.map Sum.inl x * setLeaf S y (i - x.length))
    split_ifs with h
    · exact (ihx h).trans Finset.subset_union_left
    · have : (x * y).length = x.length + y.length := rfl
      exact (ihy (by omega)).trans Finset.subset_union_right

/-- **A word substituted at a leaf**: the product of the outer tree, with the strands of the word
as one bundle, times the product of the word. -/
theorem wordTree_substAt (v : NonAssocWord ι) (t : FreeMagma ι) {i : ℕ} (hi : i < t.length)
    (hg : Good (setLeaf (wordSupp v) t i)) :
    P.wordTree (NonAssocWord.substAt v t i) =
      P.tree (setLeaf (wordSupp v) t i) * P.wordTree v := by
  induction t generalizing i with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact (one_mul (P.wordTree v)).symm
  | ih2 x y ihx ihy =>
    have hlen : (x * y).length = x.length + y.length := rfl
    have hv : ∀ (f : ι → Option (Fin 2)) (j : Option (Fin 2)), (∀ a ∈ wordSupp v, f a = j) →
        Commute (pullU R f P.F) (P.wordTree v) := by
      intro f j hj
      induction v using WithOne.recOneCoe with
      | one => exact Commute.one_right _
      | coe s => exact P.commute_pullU_tree f P.F _ j hj
    have hv' : ∀ (s : FreeMagma (Leaf ι)), Disjoint (supp s) (wordSupp v) →
        Commute (P.tree s) (P.wordTree v) := by
      intro s hs
      induction v using WithOne.recOneCoe with
      | one => exact Commute.one_right _
      | coe u => exact P.commute_tree_tree hs
    by_cases h : i < x.length
    · rw [show setLeaf (wordSupp v) (x * y) i =
          setLeaf (wordSupp v) x i * FreeMagma.map Sum.inl y from if_pos h] at hg ⊢
      obtain ⟨hgx, -, hd⟩ := hg
      rw [show NonAssocWord.substAt v (x * y) i =
          NonAssocWord.substAt v x i * (y : NonAssocWord ι) from if_pos h,
        wordTree_mul, ihx h hgx, wordSupp_substAt, wordTree_coe, wordSupp_coe]
      have hsub := subset_supp_setLeaf (wordSupp v) x h
      have c1 := hv' (FreeMagma.map Sum.inl y) (hd.symm.mono_right hsub)
      have c2 := hv (sides (supp (setLeaf (wordSupp v) x i)) (supp (FreeMagma.map Sum.inl y)))
        (some 0) fun a ha => if_pos (hsub ha)
      show _ = P.tree _ * P.tree _ * P.cable _ _ * P.wordTree v
      simp only [mul_assoc, cable]
      rw [← mul_assoc (P.wordTree v), c1.symm.eq, mul_assoc, c2.symm.eq]
    · rw [show setLeaf (wordSupp v) (x * y) i =
          FreeMagma.map Sum.inl x * setLeaf (wordSupp v) y (i - x.length) from if_neg h] at hg ⊢
      obtain ⟨-, hgy, hd⟩ := hg
      rw [show NonAssocWord.substAt v (x * y) i =
          (x : NonAssocWord ι) * NonAssocWord.substAt v y (i - x.length) from if_neg h,
        wordTree_mul, ihy (by omega) hgy, wordSupp_substAt, wordTree_coe, wordSupp_coe]
      have hsub := subset_supp_setLeaf (wordSupp v) y (i := i - x.length) (by omega)
      have c2 := hv (sides (supp (FreeMagma.map Sum.inl x))
        (supp (setLeaf (wordSupp v) y (i - x.length)))) (some 1) fun a ha => by
          rw [sides, if_neg (fun hA => Finset.disjoint_left.1 hd hA (hsub ha)), if_pos (hsub ha)]
      show _ = P.tree _ * P.tree _ * P.cable _ _ * P.wordTree v
      simp only [mul_assoc, cable]
      rw [c2.symm.eq]

omit [Fintype κ] in
/-- Cabling along a one-to-one renaming of the strands renames the product of a tree. -/
theorem pullU_tree_rename [Fintype κ] {e : ι → κ} {ρ : κ → Option ι}
    (hρ : ∀ k i, ρ k = some i ↔ e i = k) (t : FreeMagma (Leaf ι)) :
    pullU R ρ (P.tree t) =
      P.tree (FreeMagma.map (Sum.map e (Finset.image e)) t) ∧
      supp (FreeMagma.map (Sum.map e (Finset.image e)) t) = (supp t).image e := by
  have he : Function.Injective e := fun i j h =>
    Option.some_injective _ (((hρ (e j) i).mpr h).symm.trans ((hρ (e j) j).mpr rfl))
  induction t with
  | ih1 b =>
    cases b with
    | inl a =>
      refine ⟨pullU_pullU_eq R _ _ _ (fun c => ?_) _, (Finset.image_singleton e a).symm⟩
      unfold beadOn
      by_cases hc : c = e a
      · subst hc
        rw [(hρ _ a).2 rfl, Option.bind_some, if_pos rfl, if_pos rfl]
      · rw [if_neg hc]
        cases hr : ρ c with
        | none => rfl
        | some d =>
          rw [Option.bind_some, if_neg]
          intro hd
          exact hc (hd ▸ ((hρ c d).1 hr).symm)
    | inr S => exact ⟨map_one _, rfl⟩
  | ih2 x y ihx ihy =>
    refine ⟨?_, ?_⟩
    · show pullU R ρ (P.tree x * P.tree y * P.cable (supp x) (supp y)) =
        P.tree (FreeMagma.map (Sum.map e (Finset.image e)) x) *
          P.tree (FreeMagma.map (Sum.map e (Finset.image e)) y) *
          P.cable (supp (FreeMagma.map (Sum.map e (Finset.image e)) x))
            (supp (FreeMagma.map (Sum.map e (Finset.image e)) y))
      rw [map_mul, map_mul, ihx.1, ihy.1, ihx.2, ihy.2]
      congr 1
      refine pullU_pullU_eq R _ _ _ (fun c => ?_) _
      cases hr : ρ c with
      | none =>
        have hno : ∀ S : Finset ι, c ∉ S.image e := fun S hS => by
          obtain ⟨d, -, hd⟩ := Finset.mem_image.1 hS
          rw [(hρ c d).2 hd] at hr
          exact Option.some_ne_none _ hr
        exact (sides_eq_none (hno _) (hno _)).symm
      | some d =>
        obtain rfl := (hρ c d).1 hr
        simp only [Option.bind_some, sides, he.mem_finset_image]
    · show supp (FreeMagma.map _ x) ∪ supp (FreeMagma.map _ y) = _
      rw [ihx.2, ihy.2, ← Finset.image_union]
      rfl

end Bundle

end StandardForms.AssociatorIndependence
