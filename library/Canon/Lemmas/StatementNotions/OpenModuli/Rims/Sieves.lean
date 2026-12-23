/-
The parts of the spaces of surfaces that have given rims.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.ModuliParts

/-!
# Sieves of surfaces with rims

Surfaces with given rims form a sieve in the category of surfaces, in that of surfaces with chains
of filling systems and in that of chains of filling systems.

## Main definitions

* `StatementNotions.OpenModuli.GluingSystem.Sieve`: properties of families that define a sieve.
* `StatementNotions.OpenModuli.rimsPart`: surfaces with given rims.
* `StatementNotions.OpenModuli.surfaceRims`, `StatementNotions.OpenModuli.flagRims`: their sieves.
-/

open CategoryTheory Simplicial ChainFactorization

universe u v

noncomputable section

namespace StatementNotions.OpenModuli

variable {L : Type u} {β : OpenBoundary L}

namespace GluingSystem

/-- Parts of the families to an object that are closed under composition with earlier families. -/
structure Sieve {C : Type*} [Category* C] (S : GluingSystem.{u, v} C L) (β : OpenBoundary L) where
  /-- The part of the families from an object. -/
  part : ∀ α : OpenBoundary L, S.Part α β
  mem_comp : ∀ {α α' : OpenBoundary L} {c : C} {x : S.Family α α' c} {y : S.Family α' β c} {z},
    S.IsComposite x y z → (part α').mem y → (part α).mem z

namespace Sieve

/-- The families of a sieve over the values of a functor. -/
def restrict {C C' : Type*} [Category* C] [Category* C'] {S : GluingSystem.{u, v} C L}
    (I : S.Sieve β) (F : C' ⥤ C) : (S.restrict F).Sieve β where
  part α := (I.part α).restrict F
  mem_comp := I.mem_comp

/-- The components of a sieve. -/
def components {D : Type*} [Category* D] {S : GluingSystem.{u, v} (SimplexCategory × D) L}
    (I : S.Sieve β) : S.components.Sieve β where
  part α := (I.part α).components
  mem_comp := I.mem_comp

variable {S : GluingSystem.{u, v} SimplexCategory L} (I : S.Sieve β)

/-- The classes of the families of a sieve. -/
def classes : S.category.Sieve β where
  part α := (I.part α).classes
  mem_comp {α α' n y} σ := by
    rintro ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := S.cls_surjective σ
    obtain ⟨z, hz⟩ := S.exists_isComposite x y
    exact ⟨z, I.mem_comp hz hy, (S.comp_cls hz).symm⟩

theorem mem_classes_iff {α : OpenBoundary L} {n : ℕ} {x : S.Family α β ⦋n⦌} :
    (I.classes.part α).mem (S.cls x) ↔ (I.part α).mem x :=
  (I.part α).mem_classes_iff

/-- Unions of families in two sieves have classes in a third one. -/
theorem mem_classes_union {α α' β' : OpenBoundary L} (I' : S.Sieve β') (I'' : S.Sieve (β.union β'))
    (h : ∀ {α α' : OpenBoundary L} {c} {x : S.Family α β c} {y : S.Family α' β' c} {z},
      S.IsUnion x y z → (I.part α).mem x → (I'.part α').mem y → (I''.part (α.union α')).mem z)
    {n : ℕ} {a : (S.hom α β).simplices _⦋n⦌} {b : (S.hom α' β').simplices _⦋n⦌}
    (ha : (I.classes.part α).mem a) (hb : (I'.classes.part α').mem b) :
    (I''.classes.part (α.union α')).mem ((S.category.union α β α' β').toFun n a b) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  obtain ⟨z, hz⟩ := S.exists_isUnion x y
  exact ⟨z, h hz hx hy, (S.union_cls hz).symm⟩

end Sieve

end GluingSystem

/-- The surfaces that have given rims. -/
def rimsPart (α : OpenClosedBoundary L) {β : OpenClosedBoundary L} (J : Set (Fin β.numOpen)) :
    ModuliPart α β where
  mem X := X.HasRims J
  mem_of_isSmoothIso := SurfaceFamily.IsSmoothIso.hasRims
  mem_comap_iff θ _ := SurfaceFamily.hasRims_comap_iff θ

variable (T : OrientationTheory L) (J : Set (Fin β.1.numOpen))

/-- The surfaces with chains of filling systems that have given rims. -/
def flagRims : (flagSystem T).Sieve β where
  part α := (rimsPart α.1 J).flagged T
  mem_comp := fun ⟨_, _, h, _⟩ hy => h.hasRims hy

/-- The surfaces with orientations that have given rims. -/
def surfaceRims : (orientedSystem T).Sieve β where
  part α := (rimsPart α.1 J).oriented T
  mem_comp := fun ⟨_, _, h, _⟩ hy => h.hasRims hy

/-- The sieve of surfaces with given rims in the category of surfaces with chains of filling
systems. -/
abbrev flaggedRims : (flaggedSurfaces T).Sieve β :=
  ((flagRims T J).restrict _).classes

/-- The sieve of surfaces with given rims in the category of chains of filling systems. -/
abbrev fillingRims : (fillingFlags T).Sieve β :=
  ((flagRims T J).components.restrict _).classes

theorem flaggedSurfacesToSurfaces_mem_iff {α : OpenBoundary L} {n : ℕ}
    (σ : ((flaggedSurfaces T).hom α β).simplices _⦋n⦌) :
    ((surfaceRims T J).classes.part α).mem (((flaggedSurfacesToSurfaces T).map α β).toFun n σ) ↔
      ((flaggedRims T J).part α).mem σ :=
  (rimsPart α.1 J).flaggedSurfacesToSurfaces_mem_iff T σ

theorem flaggedSurfacesToFlags_mem_iff {α : OpenBoundary L} {n : ℕ}
    (σ : ((flaggedSurfaces T).hom α β).simplices _⦋n⦌) :
    ((fillingRims T J).part α).mem (((flaggedSurfacesToFlags T).map α β).toFun n σ) ↔
      ((flaggedRims T J).part α).mem σ :=
  (rimsPart α.1 J).flaggedSurfacesToFlags_mem_iff T σ

section Union

variable {β' : OpenBoundary L} (J' : Set (Fin β'.1.numOpen))

/-- The rims of a union. -/
def unionRims : Set (Fin (β.union β').1.numOpen) := Fin.castAdd _ '' J ∪ Fin.natAdd _ '' J'

theorem hasUnions_surfaceRims : (surfaceRims T J).classes.HasUnions (surfaceRims T J').classes
    (surfaceRims T (unionRims J J')).classes :=
  (surfaceRims T J).mem_classes_union (surfaceRims T J') (surfaceRims T (unionRims J J'))
    fun ⟨_, _, h, _⟩ hx hy => h.hasRims hx hy

theorem hasUnions_flaggedRims :
    (flaggedRims T J).HasUnions (flaggedRims T J') (flaggedRims T (unionRims J J')) :=
  ((flagRims T J).restrict _).mem_classes_union ((flagRims T J').restrict _)
    ((flagRims T (unionRims J J')).restrict _) fun ⟨_, _, h, _⟩ hx hy => h.hasRims hx hy

theorem hasUnions_fillingRims :
    (fillingRims T J).HasUnions (fillingRims T J') (fillingRims T (unionRims J J')) :=
  ((flagRims T J).components.restrict _).mem_classes_union ((flagRims T J').components.restrict _)
    ((flagRims T (unionRims J J')).components.restrict _) fun ⟨_, _, h, _⟩ hx hy => h.hasRims hx hy

end Union

end StatementNotions.OpenModuli
