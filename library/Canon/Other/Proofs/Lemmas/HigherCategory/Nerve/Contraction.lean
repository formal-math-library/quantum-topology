import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.GroupoidSquare
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# Contractible nerves

A category with a functor mapping naturally both to the identity and to a constant functor has a
weakly contractible nerve, as has any category equivalent to one.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

namespace Canon

variable {D : Type} [Category.{0} D]

/-- A category with a functor mapping naturally to the identity and to a constant functor has a
weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_natTrans (G : D ⥤ D) (d : D) (η : G ⟶ 𝟭 D)
    (ε : G ⟶ (Functor.const D).obj d) : IsWeakEquivalence (terminal.from (nerve D)) := by
  let f : nerve D ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let g : Δ[0] ⟶ nerve D := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ d)
  have hfg : f ≫ g = nerveMap ((Functor.const D).obj d) := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have key : IsWeakEquivalence f := by
    intro Z _
    refine Function.bijective_iff_has_inverse.2
      ⟨SSet.mapπ₀ ((MonoidalClosed.pre g).app Z), ?_, ?_⟩
    · refine π₀_ihom_induction fun u ↦ ?_
      rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (g ≫ f) (𝟙 _), Category.id_comp]
    · refine π₀_ihom_induction fun u ↦ ?_
      rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, ← Category.assoc, hfg]
      let H₁ := SSet.NerveFunctor.nerveHomotopy η
      let H₂ := SSet.NerveFunctor.nerveHomotopy ε
      exact (π₀_ihomVertex_eq (H₂.h ≫ u) (by rw [← Category.assoc, H₂.h₀])
        (by rw [← Category.assoc, H₂.h₁])).symm.trans
        (π₀_ihomVertex_eq (H₁.h ≫ u) (by rw [← Category.assoc, H₁.h₀])
          (show SSet.ι₁ ≫ H₁.h ≫ u = u by rw [← Category.assoc, H₁.h₁]; rfl))
  have := key.comp (IsWeakEquivalence.of_isIso
    (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom)
  rwa [Subsingleton.elim (f ≫ _) (terminal.from (nerve D))] at this

/-- A category equivalent to one with a weakly contractible nerve has one too. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_isEquivalence {E : Type} [Category.{0} E]
    (F : E ⥤ D) [F.IsEquivalence] (h : IsWeakEquivalence (terminal.from (nerve D))) :
    IsWeakEquivalence (terminal.from (nerve E)) := by
  have := (isWeakEquivalence_nerveMap F).comp h
  rwa [terminal.comp_from] at this

/-- An equivalence is final: its categories of structured arrows have weakly contractible
nerves. -/
theorem isWeakEquivalence_nerve_structuredArrow_of_isEquivalence {E : Type} [Category.{0} E]
    (F : E ⥤ D) [F.IsEquivalence] (l : D) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l F))) := by
  show IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (F ⋙ 𝟭 D))))
  let X₀ : StructuredArrow l (𝟭 D) := StructuredArrow.mk (Y := l) (𝟙 l)
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (StructuredArrow.pre l F (𝟭 D))
    (isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj X₀) X₀
      { app := fun X ↦ StructuredArrow.homMk X.hom (Category.id_comp _)
        naturality := fun X Y f ↦ StructuredArrow.ext _ _
          ((Category.id_comp _).trans (StructuredArrow.w f).symm) } (𝟙 _))

/-- A category contracts if each object `X` has an object `G X`, monotone in `X`, with a map to
`X` and one to a fixed object, and at most one map to every object. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_subsingleton (G : D → D) (T : D)
    (hG : ∀ X Y, Subsingleton (G X ⟶ Y)) (hid : ∀ X, Nonempty (G X ⟶ X))
    (hT : ∀ X, Nonempty (G X ⟶ T)) (hmap : ∀ {X Y}, (X ⟶ Y) → Nonempty (G X ⟶ G Y)) :
    IsWeakEquivalence (terminal.from (nerve D)) :=
  isWeakEquivalence_terminalFrom_nerve_of_natTrans
    { obj := G
      map := fun f ↦ (hmap f).some
      map_id := fun X ↦ (hG X (G X)).elim _ _
      map_comp := fun {X _ Z} _ _ ↦ (hG X (G Z)).elim _ _ } T
    { app := fun X ↦ (hid X).some, naturality := fun {X Y} _ ↦ (hG X Y).elim _ _ }
    { app := fun X ↦ (hT X).some, naturality := fun {X _} _ ↦ (hG X T).elim _ _ }

/-- Finality of the diagonal passes along an equivalence. -/
theorem isWeakEquivalence_nerve_structuredArrow_diag_of_isEquivalence {E : Type}
    [Category.{0} E] (F : E ⥤ D) [F.IsEquivalence]
    (h : ∀ l : D × D, IsWeakEquivalence
        (terminal.from (nerve (StructuredArrow l (Functor.diag D)))))
    (l : E × E) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (Functor.diag E)))) := by
  have : (F.prod F).IsEquivalence :=
    (F.asEquivalence.prod F.asEquivalence).isEquivalence_functor
  let G := StructuredArrow.map₂ (L := l) (R := Functor.diag E) (L' := (F.prod F).obj l)
    (R' := Functor.diag D) (F := F) (G := F.prod F) (𝟙 _) (𝟙 (Functor.diag E ⋙ F.prod F))
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence G (h _)

end Canon
