import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Families of functors that split a category

Representations of a torus are the sums of their weight spaces.  On the level of categories the
weight lines give fully faithful functors with orthogonal images that generate.

## Main definition

* `SatakeTheory.Tori.IsSplitFamily Φ`: fully faithful left adjoints with orthogonal images that
  detect zero objects.

## Main results

* `SatakeTheory.Tori.IsSplitFamily.comp`: composites of two families;
* `SatakeTheory.Tori.isSplitFamily_of_isEquivalence`: a single equivalence.
-/

open CategoryTheory CategoryTheory.Limits

namespace SatakeTheory.Tori

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {I J : Type*}

/-- The functors `Φ i` **split** the category `B`: they are fully faithful left adjoints, there are
no maps between the images of different ones, and an object that receives at most one map from
every object of their images is zero. -/
structure IsSplitFamily (Φ : I → A ⥤ B) : Prop where
  isLeftAdjoint (i : I) : (Φ i).IsLeftAdjoint
  full (i : I) : (Φ i).Full
  faithful (i : I) : (Φ i).Faithful
  subsingleton_hom {i j : I} (h : i ≠ j) (M N : A) : Subsingleton ((Φ i).obj M ⟶ (Φ j).obj N)
  isZero (N : B) (h : ∀ i M, Subsingleton ((Φ i).obj M ⟶ N)) : IsZero N

namespace IsSplitFamily

variable {Φ : I → A ⥤ B} {Ψ : J → B ⥤ C}

/-- Isomorphic functors split the same category. -/
theorem of_iso (hΦ : IsSplitFamily Φ) {Φ' : I → A ⥤ B} (e : ∀ i, Nonempty (Φ i ≅ Φ' i)) :
    IsSplitFamily Φ' where
  isLeftAdjoint i :=
    have := hΦ.isLeftAdjoint i
    Functor.isLeftAdjoint_of_iso (e i).some
  full i :=
    have := hΦ.full i
    Functor.Full.of_iso (e i).some
  faithful i :=
    have := hΦ.faithful i
    Functor.Faithful.of_iso (e i).some
  subsingleton_hom {i j} h M N :=
    (((e i).some.app M).homCongr ((e j).some.app N)).subsingleton_congr.1
      (hΦ.subsingleton_hom h M N)
  isZero N h := hΦ.isZero N fun i M =>
    (((e i).some.app M).homCongr (Iso.refl N)).subsingleton_congr.2 (h i M)

/-- A family that splits may be indexed by another set. -/
theorem reindex (hΦ : IsSplitFamily Φ) (e : J ≃ I) : IsSplitFamily fun j => Φ (e j) where
  isLeftAdjoint j := hΦ.isLeftAdjoint (e j)
  full j := hΦ.full (e j)
  faithful j := hΦ.faithful (e j)
  subsingleton_hom h := hΦ.subsingleton_hom (e.injective.ne h)
  isZero N h := hΦ.isZero N fun i M => by simpa using h (e.symm i) M

/-- **Composites of two families that split** are such a family. -/
theorem comp (hΦ : IsSplitFamily Φ) (hΨ : IsSplitFamily Ψ) :
    IsSplitFamily fun p : I × J => Φ p.1 ⋙ Ψ p.2 where
  isLeftAdjoint p :=
    have := hΦ.isLeftAdjoint p.1
    have := hΨ.isLeftAdjoint p.2
    inferInstance
  full p :=
    have := hΦ.full p.1
    have := hΨ.full p.2
    inferInstance
  faithful p :=
    have := hΦ.faithful p.1
    have := hΨ.faithful p.2
    inferInstance
  subsingleton_hom {p q} h M N := by
    by_cases hq : p.2 = q.2
    · obtain ⟨i, j⟩ := p
      obtain ⟨i', j'⟩ := q
      obtain rfl : j = j' := hq
      have := hΨ.full j
      have := hΨ.faithful j
      exact (Functor.FullyFaithful.ofFullyFaithful (Ψ j)).homEquiv.subsingleton_congr.1
        (hΦ.subsingleton_hom (fun e => h (Prod.ext e rfl)) M N)
    · exact hΨ.subsingleton_hom hq _ _
  isZero N h := hΨ.isZero N fun j M => by
    have := hΨ.isLeftAdjoint j
    let adj := Adjunction.ofIsLeftAdjoint (Ψ j)
    have hR : IsZero ((Ψ j).rightAdjoint.obj N) := hΦ.isZero _ fun i M =>
      (adj.homEquiv _ _).subsingleton_congr.1 (h (i, j) M)
    exact (adj.homEquiv _ _).subsingleton_congr.2 ⟨fun a b => hR.eq_of_tgt a b⟩

end IsSplitFamily

/-- An equivalence alone splits its target. -/
theorem isSplitFamily_of_isEquivalence [HasZeroObject B] [Unique I] (F : A ⥤ B)
    [F.IsEquivalence] : IsSplitFamily fun _ : I => F where
  isLeftAdjoint _ := inferInstance
  full _ := inferInstance
  faithful _ := inferInstance
  subsingleton_hom h := absurd (Subsingleton.elim _ _) h
  isZero N h := by
    let _ := HasZeroObject.zeroMorphismsOfZeroObject (C := B)
    have := ((F.objObjPreimageIso N).homCongr (Iso.refl N)).subsingleton_congr.1
      (h default (F.objPreimage N))
    exact (IsZero.iff_id_eq_zero N).2 (Subsingleton.elim _ _)

end SatakeTheory.Tori
