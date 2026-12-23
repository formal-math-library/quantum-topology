/-
The graphical calculus of a ribbon category on ribbon graphs in space.
-/
import Canon.Lemmas.RibbonDiagram.StripClasses
import Canon.TensorCat.TangleCalculus

/-!
# The graphical calculus of tangles on ribbon graphs in `ℝ² × [0, 1]`

The graphical calculus of a ribbon category is a functor on classes of expressions in elementary
ribbon graphs.  It is an isotopy invariant of the ribbon graphs in the strip `ℝ² × [0, 1]`, the only
one whose values are given by the expressions that draw them.

## Main results

* `TensorCat.RibbonStructure.existsUnique_stripGraph_value`: the graphical calculus on ribbon graphs
  in the strip.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- **The graphical calculus is defined on ribbon graphs in `ℝ² × [0, 1]`.** There is exactly one
way to assign morphisms to the `C`-coloured ribbon graphs in the strip with the ends `X` and `Y`
such that isotopic graphs have the same morphism and a graph drawn by an expression has the
morphism of this expression in the graphical calculus. -/
theorem RibbonStructure.existsUnique_stripGraph_value (r : RibbonStructure C) (X Y : GraphCat C) :
    ∃! v : StripGraph (boundary X) (boundary Y) →
        (r.tangleCalculus.obj X ⟶ r.tangleCalculus.obj Y),
      (∀ D E, D.IsIsotopic E → v D = v E) ∧
        ∀ (T : RibbonDiagramB C X Y) (E : StripGraph (boundary X) (boundary Y)),
          E.figure = T.figure → v E = r.tangleCalculus.map (GraphCat.homMk T) := by
  obtain ⟨e, he, -⟩ := GraphCat.exists_homEquiv_stripClasses (C := C)
  refine ⟨fun D => r.tangleCalculus.map ((e X Y).symm (Quot.mk _ D)),
    ⟨fun D E h => by simp only [Quot.sound h], fun T E h => by simp [← he X Y T E h]⟩,
    fun v hv => funext fun D => ?_⟩
  obtain ⟨T, hT⟩ := GraphCat.Hom.mk_surjective ((e X Y).symm (Quot.mk _ D))
  obtain ⟨E, hE⟩ := isDrawn T
  have hE' : E.toStripGraph.figure = T.figure := (Diagram.figure_toStripGraph E).trans hE
  have h : Quot.mk _ D = Quot.mk _ E.toStripGraph :=
    ((Equiv.symm_apply_eq _).1 hT.symm).trans (he X Y T _ hE')
  refine (congrArg (Quot.lift v hv.1) h).trans ((hv.2 T _ hE').trans ?_)
  exact congrArg r.tangleCalculus.map hT

end TensorCat
