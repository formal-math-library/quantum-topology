/-
2-vector spaces with marked summands, a linear 2-category whose 1-morphisms lack adjoints.
-/
import Canon.CategoryTheory.Bicategory.Linear.TwoVect
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Objects

/-!
# Filtered 2-vector spaces

A filtered 2-vector space is a 2-vector space some of whose simple summands are marked. The
1-morphisms send marked summands to marked ones. They form a linear 2-category in which some
1-morphisms have no adjoint: from the marked to the unmarked objects there are only zero
1-morphisms, and the other way there are others.

## Main definitions

* `Supplements.FilteredTwoVect k`: the 2-category of filtered 2-vector spaces.

## Main results

* `Supplements.FilteredTwoVect.isZero_of_isPure`: the zero 1-morphisms.
* `Supplements.FilteredTwoVect.exists_not_isZero`: a 1-morphism that is not zero.
* `Supplements.FilteredTwoVect.exists_directSum`: every object is the direct sum of a marked and
  of an unmarked one.
-/

universe u

open CategoryTheory CategoryTheory.Limits Bicategory HigherFusion HigherFusion.GradedTwoVect
open scoped Classical

noncomputable section

namespace Supplements

variable (k : Type u) [Field k]

/-- The 2-vector space beneath a filtered one. -/
@[implicit_reducible]
def forgetMarks (X : GradedTwoVect k Bool) : GradedTwoVect k Unit :=
  ⟨X.ι, fun _ => ()⟩

/-- Whether a summand is marked. -/
abbrev mark (X : InducedBicategory (GradedTwoVect k Unit) (forgetMarks k)) :
    (forgetMarks k X).ι → Bool :=
  GradedTwoVect.deg (k := k) (G := Bool) X

/-- The 1-morphisms that send marked summands to marked ones. -/
def keepsMarks : OneCellPredicate (InducedBicategory (GradedTwoVect k Unit) (forgetMarks k)) where
  mem {X Y} f := ∀ b : f.hom.basis, mark k X (f.hom.src b) = true → mark k Y (f.hom.tgt b) = true
  id_mem _ _ h := h
  comp_mem {X Y Z f g} hf hg p h := hg p.snd (by
    have := hf p.fst h
    rwa [p.meet] at this)

/-- The 2-category of filtered 2-vector spaces. -/
abbrev FilteredTwoVect : Type 1 :=
  PredicateSubbicategory (keepsMarks k)

namespace FilteredTwoVect

variable {k}

/-- All summands of an object are marked, for `c = true`, or none is, for `c = false`. -/
def IsPure (c : Bool) (X : FilteredTwoVect k) : Prop :=
  ∀ x, mark k X.as x = c

/-- A 1-morphism from matrix data. -/
@[implicit_reducible]
def mkHom {X Y : FilteredTwoVect k} (f : forgetMarks k X.as ⟶ forgetMarks k Y.as)
    (hf : ∀ b : f.basis, mark k X.as (f.src b) = true → mark k Y.as (f.tgt b) = true) : X ⟶ Y :=
  ⟨InducedBicategory.mkHom f, hf⟩

/-- A 1-morphism is zero when the underlying one is. -/
theorem isZero_iff {X Y : FilteredTwoVect k} (f : X ⟶ Y) : IsZero f ↔ IsZero f.1.hom := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨fun h => congrArg InducedBicategory.Hom₂.hom h, fun h => InducedBicategory.Hom₂.ext h⟩

/-- From a marked to an unmarked object there are only zero 1-morphisms. -/
theorem isZero_of_isPure {X Y : FilteredTwoVect k} (f : X ⟶ Y) (hX : IsPure true X)
    (hY : IsPure false Y) : IsZero f :=
  (isZero_iff f).2 (isZero_of_isEmpty ⟨fun b => by
    have := f.2 b (hX _)
    rw [hY] at this
    exact Bool.false_ne_true this⟩)

/-- From an unmarked to a marked object there is a 1-morphism that is not zero. -/
theorem exists_not_isZero : ∃ (X Y : FilteredTwoVect k) (f : X ⟶ Y),
    IsPure false X ∧ IsPure true Y ∧ ¬IsZero f := by
  refine ⟨⟨⟨Unit, fun _ => false⟩⟩, ⟨⟨Unit, fun _ => true⟩⟩,
    mkHom ⟨Unit, id, id, fun _ => rfl⟩ fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun h => ?_⟩
  rw [isZero_iff, IsZero.iff_id_eq_zero] at h
  have := congrArg (fun t => GradedTwoVect.Hom₂.mat t () ()) h
  simp [id_mat] at this

/-- The summands of one kind. -/
@[implicit_reducible]
def part (c : Bool) (X : FilteredTwoVect k) : FilteredTwoVect k :=
  ⟨(⟨{x // mark k X.as x = c}, fun _ => c⟩ : GradedTwoVect k Bool)⟩

/-- The marked summands next to the unmarked ones. -/
@[implicit_reducible]
def parts (X : FilteredTwoVect k) : FilteredTwoVect k :=
  ⟨(⟨{x // mark k X.as x = true} ⊕ {x // mark k X.as x = false},
    Sum.elim (fun _ => true) fun _ => false⟩ : GradedTwoVect k Bool)⟩

/-- The identity of a disjoint union is the sum of its two idempotents. -/
theorem sumBicone_total (X Y : GradedTwoVect k Unit) :
    (sumBicone X Y).fst ≫ (sumBicone X Y).inl + (sumBicone X Y).snd ≫ (sumBicone X Y).inr =
      𝟙 (𝟙 (sumObj X Y)) := by
  let e₁ : (transpose (sumInl X Y) ≫ sumInl X Y).basis ≃ X.ι :=
    ⟨Meet.fst, fun x => Meet.mk x x rfl, fun p => Meet.ext rfl p.meet, fun _ => rfl⟩
  let e₂ : (transpose (sumInr X Y) ≫ sumInr X Y).basis ≃ Y.ι :=
    ⟨Meet.fst, fun x => Meet.mk x x rfl, fun p => Meet.ext rfl p.meet, fun _ => rfl⟩
  have key (z w : X.ι ⊕ Y.ι) : (∑ p, (if .inl (e₁ p) = z then 1 else 0) *
      if .inl (e₁ p) = w then 1 else 0) + (∑ p, (if .inr (e₂ p) = z then 1 else 0) *
      if .inr (e₂ p) = w then 1 else 0) = if z = w then (1 : k) else 0 := by
    rw [e₁.sum_comp fun x => (if .inl x = z then 1 else 0) * if .inl x = w then 1 else 0,
      e₂.sum_comp fun x => (if .inr x = z then 1 else 0) * if .inr x = w then 1 else 0,
      ← Fintype.sum_sum_type fun c => (if c = z then 1 else 0) * if c = w then 1 else 0,
      Finset.sum_eq_single z (fun c _ hc => by rw [if_neg hc, zero_mul])
        fun h => absurd (Finset.mem_univ _) h, if_pos rfl, one_mul]
  exact hom₂_ext fun z w => by
    rw [add_mat, comp_mat, comp_mat]
    refine (key z w).trans (Eq.trans ?_ (id_mat _ z w).symm)
    congr

/-- Every object is the direct sum of a marked and of an unmarked one. -/
theorem exists_directSum (m : FilteredTwoVect k) :
    ∃ (p q : FilteredTwoVect k) (S : BinaryDirectSum p q),
      IsPure true p ∧ IsPure false q ∧ Nonempty (Bicategory.Equivalence S.pt m) := by
  let X := forgetMarks k (part true m).as
  let Y := forgetMarks k (part false m).as
  obtain ⟨e₁⟩ := nonempty_comp_transpose_iso (f := sumInl X Y) (Equiv.refl _) (fun _ => rfl)
    Sum.inl_injective
  obtain ⟨e₂⟩ := nonempty_comp_transpose_iso (f := sumInr X Y) (Equiv.refl _) (fun _ => rfl)
    Sum.inr_injective
  let S : BinaryDirectSum (part true m) (part false m) :=
    { pt := parts m
      ι₁ := mkHom (sumInl X Y) fun _ _ => rfl
      ι₂ := mkHom (sumInr X Y) fun _ h => h
      π₁ := mkHom (transpose (sumInl X Y)) fun _ _ => rfl
      π₂ := mkHom (transpose (sumInr X Y)) fun _ h => h
      ιπ₁ := PredicateSubbicategory.isoMk (InducedBicategory.isoMk e₁)
      ιπ₂ := PredicateSubbicategory.isoMk (InducedBicategory.isoMk e₂)
      isZero_ι₁_π₂ := (isZero_iff _).2 (isZero_of_isEmpty ⟨fun p => Sum.inl_ne_inr p.meet⟩)
      isZero_ι₂_π₁ := (isZero_iff _).2 (isZero_of_isEmpty ⟨fun p => Sum.inr_ne_inl p.meet⟩)
      bicone :=
        { pt := 𝟙 (parts m)
          fst := InducedBicategory.Hom₂.mk (sumBicone X Y).fst
          snd := InducedBicategory.Hom₂.mk (sumBicone X Y).snd
          inl := InducedBicategory.Hom₂.mk (sumBicone X Y).inl
          inr := InducedBicategory.Hom₂.mk (sumBicone X Y).inr
          inl_fst := InducedBicategory.Hom₂.ext (sumBicone X Y).inl_fst
          inl_snd := InducedBicategory.Hom₂.ext (sumBicone X Y).inl_snd
          inr_fst := InducedBicategory.Hom₂.ext (sumBicone X Y).inr_fst
          inr_snd := InducedBicategory.Hom₂.ext (sumBicone X Y).inr_snd }
      isBilimit := isBinaryBilimitOfTotal _ (InducedBicategory.Hom₂.ext (sumBicone_total X Y))
      biconeIso := Iso.refl _ }
  let e : (forgetMarks k (parts m).as).ι ≃ (forgetMarks k m.as).ι :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if h : mark k m.as x = true then .inl ⟨x, h⟩
        else .inr ⟨x, Bool.eq_false_of_not_eq_true h⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · exact dif_pos hx
        · exact dif_neg (by simp [hx])
      right_inv := fun x => by
        by_cases h : mark k m.as x = true
        · exact (congrArg (Sum.elim Subtype.val Subtype.val) (dif_pos h)).trans rfl
        · exact (congrArg (Sum.elim Subtype.val Subtype.val) (dif_neg h)).trans rfl }
  have he : ∀ x, mark k m.as (e x) = mark k (parts m).as x := by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩) <;> exact hx
  let f : forgetMarks k (parts m).as ⟶ forgetMarks k m.as := reindex e fun _ => rfl
  obtain ⟨u⟩ := nonempty_comp_transpose_iso (f := f) (Equiv.refl _) (fun _ => rfl) e.injective
  obtain ⟨c⟩ := nonempty_comp_transpose_iso (f := transpose f) e (fun _ => rfl)
    Function.injective_id
  let F : parts m ⟶ m := mkHom f fun b h => (he b).trans h
  let F' : m ⟶ parts m := mkHom (transpose f) fun b h => (he b).symm.trans h
  let U : F ≫ F' ≅ 𝟙 _ := PredicateSubbicategory.isoMk (InducedBicategory.isoMk u)
  let V : F' ≫ F ≅ 𝟙 _ := PredicateSubbicategory.isoMk (InducedBicategory.isoMk c)
  exact ⟨_, _, S, fun _ => rfl, fun _ => rfl, ⟨.mkOfAdjointifyCounit U.symm V⟩⟩

end FilteredTwoVect

end Supplements
