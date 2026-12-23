import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalFactorisation
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplex

/-!
# Contractible nerves in larger universes

A weakly contractible nerve of a small category stays so in every universe, so the index parts of
a family over such a nerve are contractible when the full subcategories of indices are.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace Canon

/-- A small category with a weakly contractible nerve has one in every universe. -/
theorem isWeakEquivalence_terminalFrom_uliftNerve {J : Type} [SmallCategory J]
    (h : IsWeakEquivalence (terminal.from (nerve J))) :
    IsWeakEquivalence (terminal.from (SSet.uliftFunctor.{u, 0}.obj (nerve J))) := by
  let Φ : J ⥤ Discrete PUnit.{1} := Functor.star J
  have hΦ : ∀ l, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))) := fun l ↦ by
    have : (StructuredArrow.proj l Φ).Full := ⟨fun f ↦
      ⟨StructuredArrow.homMk f (Subsingleton.elim _ _), rfl⟩⟩
    have : (StructuredArrow.proj l Φ).EssSurj := ⟨fun j ↦
      ⟨StructuredArrow.mk (Y := j) (Discrete.eqToHom (Subsingleton.elim _ _)), ⟨Iso.refl _⟩⟩⟩
    have : (StructuredArrow.proj l Φ).IsEquivalence := { }
    exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (StructuredArrow.proj l Φ) h
  obtain ⟨Z, i, p, s, hi, hs, hip, hsp⟩ := SSet.exists_finalFactorisation Φ hΦ
  let U := SSet.uliftFunctor.{u, 0}
  have weq : ∀ {A B : SSet.{0}} {j : A ⟶ B}, SSet.rightAnodyne j → IsWeakEquivalence (U.map j) :=
    fun hj ↦ .of_anodyne (SSet.anodyneExtensions_of_rightAnodyne
      (SSet.rightAnodyne_uliftFunctor_map.{u} hj))
  have hp : IsWeakEquivalence (U.map p) :=
    (weq hs).comp_iff_right.1 (by rw [← U.map_comp, hsp, U.map_id]; exact .id _)
  have hpt : IsTerminal (U.obj (nerve (Discrete PUnit.{1}))) := by
    have : ∀ m, Subsingleton ((U.obj (nerve (Discrete PUnit.{1}))).obj m) := fun m ↦ ⟨fun x y ↦
      ULift.ext x y (CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
        fun _ _ _ ↦ Subsingleton.elim _ _)⟩
    exact IsTerminal.ofUniqueHom
      (fun X ↦
        { app := fun _ ↦ ↾fun _ ↦ ULift.up ((Functor.const _).obj ⟨⟨⟩⟩)
          naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _ })
      fun X f ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _
  have := ((weq hi).comp hp).comp (.of_isIso (hpt.uniqueUpToIso terminalIsTerminal).hom)
  rwa [terminalIsTerminal.hom_ext (_ ≫ _) (terminal.from (U.obj (nerve J)))] at this

/-- The index part of a family over the nerve of a small category is weakly contractible when
the full subcategory of the indices at which the family contains the simplex is. -/
theorem isWeakEquivalence_indexPart_nerve {P : Type} [SmallCategory P] {K : SSet.{u}}
    (F : P → K.Subcomplex) {m : SimplexCategoryᵒᵖ} (x : K.obj m)
    (h : IsWeakEquivalence (terminal.from
      (nerve (ObjectProperty.FullSubcategory fun U ↦ x ∈ (F U).obj m)))) :
    IsWeakEquivalence (terminal.from (SSet.indexPart
      (T := SSet.uliftFunctor.{u, 0}.obj (nerve P)) (fun t ↦ F (t.down.obj 0)) x : SSet.{u})) := by
  have e := SSet.fullSubcategoryNerveIso.{u} fun U ↦ x ∈ (F U).obj m
  have := (IsWeakEquivalence.of_isIso e.inv).comp
    (isWeakEquivalence_terminalFrom_uliftNerve.{u} h)
  rwa [terminal.comp_from] at this

end Canon
