/-
Composites of morphisms of the category of words with planar data.
-/
import Canon.Lemmas.OpenClosedTFT.Relations.Criterion
import Canon.Lemmas.OpenClosedTFT.Marked.WordCalculus
import Mathlib.Data.Fintype.Sum

/-!
# Planar morphisms between words

A morphism between words is planar when it is a connected surface of genus zero without windows;
it is then determined by its successor.  Composites of planar morphisms, of their tensor products
and of braidings are planar, with successor and Euler characteristic given by a finite
computation.

## Main definitions

* `OpenClosedWord.IsPlanar f σ`: the morphism `f` is planar with successor `σ`.

## Main results

* `OpenClosedWord.IsPlanar.eq`: planar morphisms with one successor are equal.
* `OpenClosedWord.IsPlanar.comp`, `OpenClosedWord.IsPlanar.tensor_comp`,
  `OpenClosedWord.IsPlanar.comp_tensor`, `OpenClosedWord.IsPlanar.braiding_comp`.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT OpenClosedTFT.SurfaceDatum Equiv

namespace OpenClosedTFT

/-- The circles of a word can be listed. -/
@[instance_reducible]
def Circles.listFintype : ∀ l, Fintype (Circles l)
  | [] => inferInstanceAs (Fintype Empty)
  | a :: l =>
    haveI := Circles.listFintype l
    inferInstanceAs (Fintype (PLift (a = 0) ⊕ Circles l))

/-- The intervals of a word can be listed. -/
@[instance_reducible]
def Intervals.listFintype : ∀ l, Fintype (Intervals l)
  | [] => inferInstanceAs (Fintype Empty)
  | a :: l =>
    haveI := Intervals.listFintype l
    inferInstanceAs (Fintype (PLift (a = 1) ⊕ Intervals l))

/-- The intervals of a word can be told apart. -/
@[instance_reducible]
def Intervals.decEq : ∀ l, DecidableEq (Intervals l)
  | [] => inferInstanceAs (DecidableEq Empty)
  | a :: l =>
    haveI := Intervals.decEq l
    haveI : DecidableEq (PLift (a = 1)) := fun x y => isTrue (Subsingleton.elim x y)
    inferInstanceAs (DecidableEq (PLift (a = 1) ⊕ Intervals l))

end OpenClosedTFT

attribute [local instance] Circles.listFintype Intervals.listFintype Intervals.decEq

namespace OpenClosedWord

variable {l m n l' m' n' : OpenClosedWord}

/-- The morphism is a connected surface of genus zero without windows, with successor `σ`. -/
def IsPlanar (f : l ⟶ m) (σ : Perm (HomIntervals l m)) : Prop :=
  HasData f (connected (HomCircles l m) σ 0 0)

/-- The Euler characteristic of a connected planar surface with the given pieces. -/
def planarChar (l m : OpenClosedWord) (σ : Perm (HomIntervals l m)) : ℤ :=
  2 - (Fintype.card (HomCircles l m) + numCycles σ : ℕ)

/-- The total Euler characteristic of a connected planar datum. -/
theorem totalChar_planar (σ : Perm (HomIntervals l m)) :
    (connected (HomCircles l m) σ 0 0).totalChar = planarChar l m σ := by
  simp [totalChar_connected, cycleCount_univ, planarChar, Nat.card_eq_fintype_card]

/-- Planar morphisms with the same successor are equal. -/
theorem IsPlanar.eq {f g : l ⟶ m} {σ : Perm (HomIntervals l m)} (hf : IsPlanar f σ)
    (hg : IsPlanar g σ) : f = g :=
  eq_of_hasData hf hg

/-- The step through the middle intervals returns as the successor `τ` says within `N` steps, and
every boundary cycle meets an outer interval. -/
abbrev IsSuccessor (N : ℕ) (d : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m))
    (e : SurfaceDatum.{0, 0, 0} (HomCircles m n) (HomIntervals m n))
    (τ : Perm (HomIntervals l n)) : Prop :=
  (∀ a, ∃ k < N, (middleStep d e)^[k + 1] (Sum.map Sum.inl Sum.inr a) =
      Sum.map Sum.inl Sum.inr (τ a) ∧
    ∀ j < k, ∀ b, (middleStep d e)^[j + 1] (Sum.map Sum.inl Sum.inr a) ≠
      Sum.map Sum.inl Sum.inr b) ∧
  ∀ a, ∃ k < N, middleSwap (Intervals l.seq) (Intervals m.seq) (Intervals n.seq)
    ((middleStep d e)^[k] a) = (middleStep d e)^[k] a

/-- A composite of linked data without windows is planar. -/
theorem isPlanar_comp_of_isLinked {f : l ⟶ m} {g : m ⟶ n}
    {d : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m)}
    {e : SurfaceDatum.{0, 0, 0} (HomCircles m n) (HomIntervals m n)}
    (hf : HasData f d) (hg : HasData g e) (hlink : IsLinked d e) (hne : Nonempty d.Comp)
    (hd : ∀ x, d.windows x = 0) (he : ∀ x, e.windows x = 0) {τ : Perm (HomIntervals l n)} (N : ℕ)
    (hτ : IsSuccessor N d e τ)
    (hχ : planarChar l n τ + (Fintype.card (Intervals m.seq) : ℤ) = d.totalChar + e.totalChar) :
    IsPlanar (f ≫ g) τ :=
  hf.comp hg (isContraction_middle_connected hlink hne hd he τ N 0 hτ.1 hτ.2
    (by rw [Nat.card_eq_fintype_card]; exact totalChar_planar τ ▸ hχ))

/-- A composite of planar morphisms along a nonempty word is planar. -/
theorem IsPlanar.comp {f : l ⟶ m} {g : m ⟶ n} {σ : Perm (HomIntervals l m)}
    {σ' : Perm (HomIntervals m n)} (hf : IsPlanar f σ) (hg : IsPlanar g σ')
    (hm : Nonempty (Circles m.seq ⊕ Intervals m.seq)) {τ : Perm (HomIntervals l n)} (N : ℕ)
    (hτ : IsSuccessor N (connected (HomCircles l m) σ 0 0) (connected (HomCircles m n) σ' 0 0) τ)
    (hχ : planarChar l n τ + (Fintype.card (Intervals m.seq) : ℤ) =
      planarChar l m σ + planarChar m n σ') : IsPlanar (f ≫ g) τ := by
  refine isPlanar_comp_of_isLinked hf hg (isLinked_of_subsingleton_right () fun x => ?_) ⟨()⟩
    (fun _ => rfl) (fun _ => rfl) N hτ (by simpa only [totalChar_planar] using hχ)
  exact hm.elim fun z => z.elim (fun b => Or.inl ⟨b, rfl⟩) fun b => Or.inr ⟨b, rfl⟩

/-- The datum of a tensor product of planar morphisms. -/
abbrev planarPair (σ : Perm (HomIntervals l l')) (σ' : Perm (HomIntervals m m')) :
    SurfaceDatum.{0, 0, 0} (HomCircles (l ⊗ m) (l' ⊗ m')) (HomIntervals (l ⊗ m) (l' ⊗ m')) :=
  ((connected (HomCircles l l') σ 0 0).disjointUnion
    (connected (HomCircles m m') σ' 0 0)).relabel
      ((Equiv.sumSumSumComm _ _ _ _).trans
        ((Circles.append l.seq m.seq).symm.sumCongr (Circles.append l'.seq m'.seq).symm))
      ((Equiv.sumSumSumComm _ _ _ _).trans
        ((Intervals.append l.seq m.seq).symm.sumCongr (Intervals.append l'.seq m'.seq).symm))

/-- The total Euler characteristic of a pair of planar data. -/
theorem totalChar_planarPair (σ : Perm (HomIntervals l l')) (σ' : Perm (HomIntervals m m')) :
    (planarPair σ σ').totalChar = planarChar l l' σ + planarChar m m' σ' := by
  rw [totalChar_relabel, totalChar_disjointUnion, totalChar_planar, totalChar_planar]

/-- The Euler characteristics of two planar pairs, from those of their four components. -/
theorem eq_totalChar_add {a a' b b' : OpenClosedWord} (σ₁ : Perm (HomIntervals l l'))
    (σ₂ : Perm (HomIntervals m m')) (σ₃ : Perm (HomIntervals a a'))
    (σ₄ : Perm (HomIntervals b b')) {x : ℤ}
    (h : x = planarChar l l' σ₁ + planarChar m m' σ₂ +
      (planarChar a a' σ₃ + planarChar b b' σ₄)) :
    x = (planarPair σ₁ σ₂).totalChar + (planarPair σ₃ σ₄).totalChar := by
  rwa [totalChar_planarPair, totalChar_planarPair]

/-- A planar pair has no windows. -/
theorem windows_planarPair (σ : Perm (HomIntervals l l')) (σ' : Perm (HomIntervals m m'))
    (x : (planarPair σ σ').Comp) : (planarPair σ σ').windows x = 0 := by
  rcases x with x | x <;> rfl

/-- Both components of a planar pair have outgoing pieces, if both morphisms have. -/
theorem exists_out_planarPair (σ : Perm (HomIntervals l l')) (σ' : Perm (HomIntervals m m'))
    (hl : Nonempty (Circles l'.seq ⊕ Intervals l'.seq))
    (hm : Nonempty (Circles m'.seq ⊕ Intervals m'.seq)) (x : (planarPair σ σ').Comp) :
    (∃ b, (planarPair σ σ').circ (Sum.inr b) = x) ∨
      ∃ b, (planarPair σ σ').intv (Sum.inr b) = x := by
  rcases x with ⟨⟩ | ⟨⟩
  · obtain ⟨b | b⟩ := hl
    · exact Or.inl ⟨(Circles.append _ _).symm (Sum.inl b),
        by simp [planarPair, relabel, disjointUnion]⟩
    · exact Or.inr ⟨(Intervals.append _ _).symm (Sum.inl b),
        by simp [planarPair, relabel, disjointUnion]⟩
  · obtain ⟨b | b⟩ := hm
    · exact Or.inl ⟨(Circles.append _ _).symm (Sum.inr b),
        by simp [planarPair, relabel, disjointUnion]⟩
    · exact Or.inr ⟨(Intervals.append _ _).symm (Sum.inr b),
        by simp [planarPair, relabel, disjointUnion]⟩

/-- Both components of a planar pair have incoming pieces, if both morphisms have. -/
theorem exists_in_planarPair (σ : Perm (HomIntervals l l')) (σ' : Perm (HomIntervals m m'))
    (hl : Nonempty (Circles l.seq ⊕ Intervals l.seq))
    (hm : Nonempty (Circles m.seq ⊕ Intervals m.seq)) (x : (planarPair σ σ').Comp) :
    (∃ b, (planarPair σ σ').circ (Sum.inl b) = x) ∨
      ∃ b, (planarPair σ σ').intv (Sum.inl b) = x := by
  rcases x with ⟨⟩ | ⟨⟩
  · obtain ⟨b | b⟩ := hl
    · exact Or.inl ⟨(Circles.append _ _).symm (Sum.inl b),
        by simp [planarPair, relabel, disjointUnion]⟩
    · exact Or.inr ⟨(Intervals.append _ _).symm (Sum.inl b),
        by simp [planarPair, relabel, disjointUnion]⟩
  · obtain ⟨b | b⟩ := hm
    · exact Or.inl ⟨(Circles.append _ _).symm (Sum.inr b),
        by simp [planarPair, relabel, disjointUnion]⟩
    · exact Or.inr ⟨(Intervals.append _ _).symm (Sum.inr b),
        by simp [planarPair, relabel, disjointUnion]⟩

/-- A planar morphism after a tensor product of planar morphisms is planar. -/
theorem IsPlanar.tensor_comp {f₁ : l ⟶ l'} {f₂ : m ⟶ m'} {g : l' ⊗ m' ⟶ n}
    {σ₁ : Perm (HomIntervals l l')} {σ₂ : Perm (HomIntervals m m')}
    {σ' : Perm (HomIntervals (l' ⊗ m') n)}
    (h₁ : IsPlanar f₁ σ₁) (h₂ : IsPlanar f₂ σ₂) (hg : IsPlanar g σ')
    (hl : Nonempty (Circles l'.seq ⊕ Intervals l'.seq))
    (hm : Nonempty (Circles m'.seq ⊕ Intervals m'.seq))
    {τ : Perm (HomIntervals (l ⊗ m) n)} (N : ℕ)
    (hτ : IsSuccessor N (planarPair σ₁ σ₂) (connected (HomCircles (l' ⊗ m') n) σ' 0 0) τ)
    (hχ : planarChar (l ⊗ m) n τ + (Fintype.card (Intervals (l' ⊗ m').seq) : ℤ) =
      planarChar l l' σ₁ + planarChar m m' σ₂ + planarChar (l' ⊗ m') n σ') :
    IsPlanar ((f₁ ⊗ₘ f₂) ≫ g) τ :=
  isPlanar_comp_of_isLinked (h₁.tensor h₂) hg
    (isLinked_of_subsingleton_right () (exists_out_planarPair σ₁ σ₂ hl hm)) ⟨Sum.inl ()⟩
    (windows_planarPair σ₁ σ₂) (fun _ => rfl) N hτ
    (by rw [totalChar_planarPair, totalChar_planar]; exact hχ)

/-- A tensor product of planar morphisms after a planar morphism is planar. -/
theorem IsPlanar.comp_tensor {f : n ⟶ l ⊗ m} {g₁ : l ⟶ l'} {g₂ : m ⟶ m'}
    {σ : Perm (HomIntervals n (l ⊗ m))} {σ₁ : Perm (HomIntervals l l')}
    {σ₂ : Perm (HomIntervals m m')}
    (hf : IsPlanar f σ) (h₁ : IsPlanar g₁ σ₁) (h₂ : IsPlanar g₂ σ₂)
    (hl : Nonempty (Circles l.seq ⊕ Intervals l.seq))
    (hm : Nonempty (Circles m.seq ⊕ Intervals m.seq))
    {τ : Perm (HomIntervals n (l' ⊗ m'))} (N : ℕ)
    (hτ : IsSuccessor N (connected (HomCircles n (l ⊗ m)) σ 0 0) (planarPair σ₁ σ₂) τ)
    (hχ : planarChar n (l' ⊗ m') τ + (Fintype.card (Intervals (l ⊗ m).seq) : ℤ) =
      planarChar n (l ⊗ m) σ + (planarChar l l' σ₁ + planarChar m m' σ₂)) :
    IsPlanar (f ≫ (g₁ ⊗ₘ g₂)) τ :=
  isPlanar_comp_of_isLinked hf (h₁.tensor h₂)
    (isLinked_of_subsingleton_left () (exists_in_planarPair σ₁ σ₂ hl hm)) ⟨()⟩
    (fun _ => rfl) (windows_planarPair σ₁ σ₂) N hτ
    (by rw [totalChar_planarPair, totalChar_planar]; exact hχ)

/-- A planar morphism after a braiding is planar. -/
theorem IsPlanar.braiding_comp {g : m ⊗ l ⟶ n} {σ' : Perm (HomIntervals (m ⊗ l) n)}
    (hg : IsPlanar g σ') (hne : Nonempty (Circles (l ⊗ m).seq ⊕ Intervals (l ⊗ m).seq))
    {τ : Perm (HomIntervals (l ⊗ m) n)} (N : ℕ)
    (hτ : IsSuccessor N (cylinderDatum
      ((Circles.append l.seq m.seq).trans
        ((Equiv.sumComm _ _).trans (Circles.append m.seq l.seq).symm))
      ((Intervals.append l.seq m.seq).trans
        ((Equiv.sumComm _ _).trans (Intervals.append m.seq l.seq).symm)))
      (connected (HomCircles (m ⊗ l) n) σ' 0 0) τ)
    (hχ : planarChar (l ⊗ m) n τ + (Fintype.card (Intervals (m ⊗ l).seq) : ℤ) =
      Fintype.card (Intervals (l ⊗ m).seq) + planarChar (m ⊗ l) n σ') :
    IsPlanar ((β_ l m).hom ≫ g) τ := by
  refine isPlanar_comp_of_isLinked (hasData_braiding l m) hg
    (isLinked_of_subsingleton_right () ?_) (hne.map id) (fun _ => rfl) (fun _ => rfl) N hτ ?_
  · rintro (c | a)
    · exact Or.inl ⟨(Circles.append m.seq l.seq).symm ((Circles.append l.seq m.seq c).swap),
        congrArg Sum.inl (Equiv.symm_apply_eq _ |>.2 rfl)⟩
    · exact Or.inr ⟨(Intervals.append m.seq l.seq).symm ((Intervals.append l.seq m.seq a).swap),
        congrArg Sum.inr (Equiv.symm_apply_eq _ |>.2 rfl)⟩
  · rw [totalChar_cylinderDatum, totalChar_planar, Nat.card_eq_fintype_card]
    exact hχ

end OpenClosedWord
