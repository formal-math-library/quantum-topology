/-
Labellings of the simple objects of graded fusion categories of Tambara–Yamagami type exist:
when the component of degree `1` is pointed, its simple objects are invertible objects of the
whole category, and they can be listed by a finite type.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TambaraYamagami.Structure
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.Invertible
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Existence of labellings

Let `C` be a fusion category with a grading `γ` by a group with two elements `1` and `g`, such
that the full subcategory of the objects of degree `1` is pointed and `M` is, up to
isomorphism, the only simple object of degree `g`.

* `TensorCat.simple_fullSubcategory`: a simple object of a semisimple locally finite category is
  simple in every full subcategory that contains it.
* `TensorCat.IsInvertible.of_fullSubcategory`: an invertible object of a full monoidal
  subcategory is invertible in the ambient category.
* `TensorCat.IsPointed.isInvertible_of_simple`: if a full monoidal subcategory of a semisimple
  locally finite category is pointed, the simple objects of the ambient category that belong to
  it are invertible.
* `TambaraYamagami.exists_isLabelling`: the simple objects of `C` have a labelling in the sense
  of `TambaraYamagami.IsLabelling`, by a finite type that can be taken in any universe.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w w' v u uA

namespace TensorCat

section Simple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C] (P : ObjectProperty C)

include k in
/-- A simple object of a semisimple locally finite category that belongs to a full subcategory
is a simple object of this subcategory: a non-zero morphism to it from any object has a
section, so a monomorphism of the subcategory that is not zero is an isomorphism. Nothing is
asked of the subcategory; when it is stable under direct summands the converse holds too
(`SemisimpleAbelian.simple_fullSubcategory_iff`). -/
theorem simple_fullSubcategory {Y : C} [Simple Y] (hY : P Y) :
    Simple (⟨Y, hY⟩ : P.FullSubcategory) := by
  have := IsLocallyFinite.hasKernels k C
  refine ⟨fun {W} f hf => ⟨fun hiso hzero => ?_, fun hne => ?_⟩⟩
  · subst hzero
    have h1 : 𝟙 (⟨Y, hY⟩ : P.FullSubcategory) = 0 := by
      rw [← IsIso.inv_hom_id (0 : W ⟶ ⟨Y, hY⟩), comp_zero]
    exact id_nonzero Y (congrArg InducedCategory.Hom.hom h1)
  · obtain ⟨D⟩ := IsSemisimpleObject.nonempty_decomposition (exists_bicone_simple k W.obj)
    have hf0 : f.hom ≠ 0 := fun h0 => hne (ObjectProperty.hom_ext _ h0)
    have hex : ∃ j, D.ι j ≫ f.hom ≠ 0 := by
      by_contra hcon
      apply hf0
      rw [← D.total_comp f.hom]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : D.ι j ≫ f.hom = 0 := by
        by_contra hj
        exact hcon ⟨j, hj⟩
      rw [hj, comp_zero]
    obtain ⟨j, hj⟩ := hex
    have := isIso_of_hom_simple hj
    have hs : (inv (D.ι j ≫ f.hom) ≫ D.ι j) ≫ f.hom = 𝟙 Y := by
      rw [Category.assoc, IsIso.inv_hom_id]
    have : IsSplitEpi f :=
      IsSplitEpi.mk' ⟨ObjectProperty.homMk (inv (D.ι j ≫ f.hom) ≫ D.ι j),
        ObjectProperty.hom_ext _ hs⟩
    exact isIso_of_mono_of_isSplitEpi f

end Simple

section Invertible

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P : ObjectProperty C}
  [P.IsMonoidal]

/-- An invertible object of a full monoidal subcategory is an invertible object of the ambient
category. -/
theorem IsInvertible.of_fullSubcategory {Y : P.FullSubcategory} (h : IsInvertible Y) :
    IsInvertible Y.obj := by
  obtain ⟨Z, p, hε, hη⟩ := h
  exact (exists_exactPairing_isIso_iff Y.obj).2
    ⟨Z.obj, ⟨P.ι.mapIso (asIso (η_ Y Z)).symm⟩, ⟨P.ι.mapIso (asIso (ε_ Y Z))⟩⟩

end Invertible

section Pointed

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C] [MonoidalCategory C] {P : ObjectProperty C}
  [P.IsMonoidal]

include k in
/-- If a full monoidal subcategory of a semisimple locally finite category is pointed, then
every simple object of the ambient category that belongs to it is invertible. -/
theorem IsPointed.isInvertible_of_simple (hp : IsPointed P.FullSubcategory) {Y : C} [Simple Y]
    (hY : P Y) : IsInvertible Y :=
  (hp ⟨Y, hY⟩ (simple_fullSubcategory k P hY)).of_fullSubcategory

end Pointed

end TensorCat

namespace TambaraYamagami

open TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {G : Type w'} [Group G]

include k in
/-- **Labellings exist.** Let `C` be a fusion category graded by a group with the two elements
`1` and `g`, such that the component of degree `1` is pointed and `M` is, up to isomorphism,
the only simple object of degree `g`. Then the simple objects of `C` have a labelling: a
family, indexed by a finite type `A`, of invertible simple objects of degree `1` that contains
every simple object of degree `1` exactly once up to isomorphism. The type `A` can be taken in
any universe. -/
theorem exists_isLabelling (γ : Grading G C) {g : G} (hg : g ≠ 1)
    (hG : ∀ x : G, x = 1 ∨ x = g) (hp : IsPointed (γ.component 1).FullSubcategory) {M : C}
    (hMs : Simple M) (hM : γ.component g M)
    (hMu : ∀ Y : C, Simple Y → γ.component g Y → Nonempty (Y ≅ M)) :
    ∃ (A : Type uA) (_ : Fintype A) (_ : DecidableEq A) (I : A → C),
      IsLabelling γ g I M := by
  have := IsLocallyFinite.hasKernels k C
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let e : ULift.{uA} (Fin (Nat.card {c : SimpleClass C // γ.component 1 c.out})) ≃
      {c : SimpleClass C // γ.component 1 c.out} :=
    Equiv.ulift.trans (Finite.equivFin _).symm
  refine ⟨ULift.{uA} (Fin (Nat.card {c : SimpleClass C // γ.component 1 c.out})),
    inferInstance, inferInstance, fun a => (e a).1.out, ?_⟩
  exact
    { ne_one := hg
      eq_one_or := hG
      simple := fun a => inferInstance
      mem := fun a => (e a).2
      invertible := fun a => hp.isInvertible_of_simple k (e a).2
      injective := fun a b hab =>
        e.injective (Subtype.ext (SimpleClass.eq_of_nonempty_out_iso hab))
      surjective := fun X hX hX1 => by
        obtain ⟨φ⟩ := SimpleClass.nonempty_out_mk_iso X
        refine ⟨e.symm ⟨SimpleClass.mk X, γ.of_iso φ.symm hX1⟩, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact ⟨φ.symm⟩
      simple_M := hMs
      mem_M := hM
      unique_M := hMu }

end TambaraYamagami
