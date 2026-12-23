/-
Homotopic maps and singular homology.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# Homotopic maps and singular homology

## Main results

* `AlgebraicTopology.homologyMap_singularChainMap_eq_of_homotopic`: homotopic maps induce the same
  map on singular homology.
-/

open CategoryTheory AlgebraicTopology Set

noncomputable section

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps induce the same map on singular homology. -/
theorem homologyMap_singularChainMap_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g)
    (n : ℕ) :
    HomologicalComplex.homologyMap (singularChainMap R f) n =
      HomologicalComplex.homologyMap (singularChainMap R g) n :=
  singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of R (ULift.{u} R)) n
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) h

/-- Homotopic maps carry a singular simplex whose chain is a cycle to homologous cycles. -/
theorem cycleClass_ofSimplex_comp_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X))
    (hs : IsCycle R (singularChainComplexB R X) n (singularChainComplexB.ofSimplex R n s)) :
    cycleClass R (singularChainComplexB R Y) n (singularChainComplexB.ofSimplex R n (f.comp s)) =
      cycleClass R (singularChainComplexB R Y) n
        (singularChainComplexB.ofSimplex R n (g.comp s)) := by
  rw [← singularChainComplexB.map_ofSimplex, ← singularChainComplexB.map_ofSimplex,
    ← homologyMap_cycleClass R _ n _ hs, ← homologyMap_cycleClass R _ n _ hs,
    homologyMap_singularChainMap_eq_of_homotopic R h]

end AlgebraicTopology

end
