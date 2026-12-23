import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The classifying diagram of a quasicategory

The simplicial space of a quasicategory with, at `[l]`, the core of the quasicategory of maps from
the `l`-simplex into it.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

universe u

namespace Canon

/-- The classifying diagram of a quasicategory, as a simplicial space: at `[l]` the core of the
quasicategory of maps from `Δ^l`.


-/
noncomputable def classifyingDiagram (S : SSet.{u}) : MultiSimplicialSpace.{u} 1 where
  obj v := SSet.core ((ihom (SSet.stdSimplex.obj (v.unop 0))).obj S)
  map {v w} g := SSet.Subcomplex.lift
    ((SSet.core _).ι ≫ (MonoidalClosed.pre (SSet.stdSimplex.map (g.unop 0))).app S)
    (fun m ↦ by
      rintro _ ⟨⟨s, hs⟩, rfl⟩
      exact SSet.core_le_preimage
        ((MonoidalClosed.pre (SSet.stdSimplex.map (g.unop 0))).app S) m hs)
  map_id v := by
    ext m s : 4
    refine Subtype.ext ?_
    show ((MonoidalClosed.pre (SSet.stdSimplex.map (𝟙 (v.unop 0)))).app S).app m s.1 = s.1
    erw [SSet.stdSimplex.map_id, MonoidalClosed.pre_id]
    rfl
  map_comp {v w x} f g := by
    ext m s : 4
    refine Subtype.ext ?_
    show ((MonoidalClosed.pre (SSet.stdSimplex.map (g.unop 0 ≫ f.unop 0))).app S).app m s.1 =
      ((MonoidalClosed.pre (SSet.stdSimplex.map (g.unop 0))).app S).app m
        (((MonoidalClosed.pre (SSet.stdSimplex.map (f.unop 0))).app S).app m s.1)
    erw [SSet.stdSimplex.map_comp, MonoidalClosed.pre_map]
    rfl

end Canon
