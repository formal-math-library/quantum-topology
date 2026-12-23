import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Mathlib.Analysis.Convex.Star
import Mathlib.Topology.UnitInterval

/-!
# The straight contraction of a simplex

A topological simplex is contracted to any of its points along segments.

## Main definitions

* `Canon.TopologicalSimplex.contraction`
-/

namespace Canon

namespace TopologicalSimplex

open scoped unitInterval

/-- The straight contraction of a topological simplex to one of its points. -/
noncomputable def contraction {l : ℕ} (p : TopologicalSimplex l) :
    C(TopologicalSimplex l × I, TopologicalSimplex l) where
  toFun y := ⟨AffineMap.lineMap (y.1 : Fin (l + 1) → ℝ) (p : Fin (l + 1) → ℝ) (y.2 : ℝ),
    (convex_stdSimplex ℝ _).lineMap_mem y.1.2 p.2 y.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simp only [AffineMap.lineMap_apply_module]
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst))).add
        ((continuous_subtype_val.comp continuous_snd).smul continuous_const)

@[simp] theorem contraction_zero {l : ℕ} (p s : TopologicalSimplex l) :
    contraction p (s, 0) = s :=
  Subtype.ext (by simp [contraction]; rfl)

@[simp] theorem contraction_one {l : ℕ} (p s : TopologicalSimplex l) :
    contraction p (s, 1) = p :=
  Subtype.ext (by simp [contraction]; rfl)

@[simp] theorem contraction_self {l : ℕ} (p : TopologicalSimplex l) (u : I) :
    contraction p (p, u) = p :=
  Subtype.ext (by simp [contraction]; rfl)

end TopologicalSimplex

end Canon
