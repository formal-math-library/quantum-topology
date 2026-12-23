import Canon.Other.Proofs.Lemmas.Category.LoopedAction.InternalEnd
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer

/-!
# Presentations by objects acted on

When the internal morphisms out of `O` preserve coequalizers and reflect isomorphisms, every object
is the coequalizer of the two evaluations between objects acting on `O`.

## Main definitions

* `Canon.RightActionEnd.evPresentation`: the presentation.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.RightActionEnd

universe v u vE uE

variable {A : Type u} [Category.{v} A] {E : Type uE} [Category.{vE} E]
  {act : A ⥤ E ⥤ E} {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)

theorem evPresentation_condition (P : E) :
    (act.map (G.map (ev adj P))).app O ≫ ev adj P =
      ev adj ((act.obj (G.obj P)).obj O) ≫ ev adj P :=
  map_ev adj (ev adj P)

/-- After `G` the presentation is split. -/
def evSplit (P : E) :
    IsSplitCoequalizer (G.map ((act.map (G.map (ev adj P))).app O))
      (G.map (ev adj ((act.obj (G.obj P)).obj O))) (G.map (ev adj P)) where
  rightSection := adj.unit.app (G.obj P)
  leftSection := adj.unit.app (G.obj ((act.obj (G.obj P)).obj O))
  condition := by rw [← Functor.map_comp, ← Functor.map_comp, evPresentation_condition]
  rightSection_π := adj.right_triangle_components P
  leftSection_bottom := adj.right_triangle_components _
  leftSection_top := adj.unit_naturality (G.map (ev adj P))

/-- Every object is the coequalizer of its two evaluations. -/
def evPresentation [HasCoequalizers E] [G.ReflectsIsomorphisms]
    [PreservesColimitsOfShape WalkingParallelPair G] (P : E) :
    IsColimit (Cofork.ofπ (ev adj P) (evPresentation_condition adj P)) :=
  have := reflectsColimitsOfShape_of_reflectsIsomorphisms (G := G) (J := WalkingParallelPair)
  isColimitOfIsColimitCoforkMap G (evPresentation_condition adj P) (evSplit adj P).isCoequalizer

end Canon.RightActionEnd

end
