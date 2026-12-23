/-
A labelling of the simple objects of the neutral component of a graded fusion category by a
group identifies that group with the group of simple objects of the component.
-/
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.GradingCoarsen
import Canon.TensorCat.Basic
import Canon.TensorCat.Graded
import Canon.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.SimpleGroup

/-!
# The group of simple objects of the neutral component

Let `γ` be a grading of a locally finite semisimple monoidal category `C` over a field.

* `TensorCat.Grading.isGroupOfSimples_of_labelling`: a family `S` of simple objects of `C` of
  degree `1`, indexed by a finite group `A`, that contains every simple object of degree `1` exactly
  once up to isomorphism and has `S (a * b) ≅ S a ⊗ S b`, identifies `A` with the group of
  isomorphism classes of simple objects of the full subcategory of the objects of degree `1`
  (`TensorCat.IsGroupOfSimples`). The point is that an object of this subcategory is simple
  in it exactly when it is simple in `C` (`SemisimpleAbelian.simple_fullSubcategory_iff`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v u uA

namespace TensorCat

/-- A labelling by a group `A` of the simple objects of degree `1` of a graded locally finite
semisimple monoidal category, multiplicative up to isomorphism, identifies the finite group `A`, when the unit object is
simple, with the group of isomorphism classes of simple objects of the full subcategory of the
objects of degree `1`. -/
theorem Grading.isGroupOfSimples_of_labelling (k : Type w) [Field k] {G : Type w'} [Group G]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsLocallyFinite k C] [IsSemisimple C] (γ : Grading G C) {A : Type uA} [Group A] [Finite A]
    (hunit : Simple (𝟙_ C))
    (S : A → C) (h1 : ∀ a, γ.component 1 (S a) ∧ Simple (S a))
    (h2 : ∀ X : C, γ.component 1 X → Simple X → ∃! a, Nonempty (X ≅ S a))
    (h3 : ∀ a b, Nonempty (S (a * b) ≅ S a ⊗ S b)) :
    IsGroupOfSimples (fun a => (⟨S a, (h1 a).1⟩ : (γ.component 1).FullSubcategory)) := by
  refine IsGroupOfSimples.of_simple_unit
    ((SemisimpleAbelian.simple_fullSubcategory_iff k (γ.component 1) (𝟙_ _)).2 hunit)
    (fun a => ?_) (fun X hX => ?_) (fun a b => ?_)
  · exact (SemisimpleAbelian.simple_fullSubcategory_iff k (γ.component 1) ⟨S a, (h1 a).1⟩).2
      (h1 a).2
  · have hs : Simple X.obj :=
      (SemisimpleAbelian.simple_fullSubcategory_iff k (γ.component 1) X).1 hX
    obtain ⟨a, ⟨φ⟩, huniq⟩ := h2 X.obj X.property hs
    exact ⟨a, ⟨(γ.component 1).isoMk φ⟩,
      fun b ⟨ψ⟩ => huniq b ⟨(γ.component 1).ι.mapIso ψ⟩⟩
  · obtain ⟨φ⟩ := h3 a b
    exact ⟨(γ.component 1).isoMk φ.symm⟩

end TensorCat
