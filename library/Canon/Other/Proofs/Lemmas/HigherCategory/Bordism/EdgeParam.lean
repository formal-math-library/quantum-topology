import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Topology.UnitInterval

/-!
# The parameter of a homotopy of singular families

A simplex of `Δ[1]` gives a function to the unit interval on the topological simplex.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.Bordism

/-- The parameter of the interval given by a simplex of `Δ[1]`. -/
noncomputable def edgeParam {L : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj L) :
    C(TopologicalSimplex L.unop.len, unitInterval) where
  toFun s := ⟨(TopologicalSimplex.map (SSet.stdSimplex.objEquiv t) s).1 1,
    (TopologicalSimplex.map (SSet.stdSimplex.objEquiv t) s).2.1 1,
    stdSimplex.le_one (TopologicalSimplex.map (SSet.stdSimplex.objEquiv t) s) 1⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_apply 1).comp
    (continuous_subtype_val.comp (TopologicalSimplex.map _).continuous)) _

theorem edgeParam_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (t : (Δ[1] : SSet.{0}).obj L) :
    edgeParam ((Δ[1] : SSet.{0}).map f t) =
      (edgeParam t).comp (TopologicalSimplex.map f.unop) := by
  ext s
  show (TopologicalSimplex.map (f.unop ≫ SSet.stdSimplex.objEquiv t) s).1 1 = _
  rw [TopologicalSimplex.map_comp]
  rfl

theorem edgeParam_const {L : SimplexCategoryᵒᵖ} (v : Fin 2) (s : TopologicalSimplex L.unop.len) :
    (edgeParam (SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const L.unop ⦋1⦌ v) : (Δ[1] : SSet.{0}).obj L) s : ℝ) = (v : ℕ) := by
  show FunOnFinite.linearMap ℝ ℝ (fun _ ↦ v) s.1 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  fin_cases v
  · simp
  · simpa using s.2.2

theorem edgeParam_ι₀ {X : SSet.{0}} {L : SimplexCategoryᵒᵖ} (x : X.obj L)
    (s : TopologicalSimplex L.unop.len) :
    (edgeParam ((SSet.ι₀ : X ⟶ _).app L x).2 s : ℝ) = 0 :=
  (edgeParam_const 0 s).trans Nat.cast_zero

theorem edgeParam_ι₁ {X : SSet.{0}} {L : SimplexCategoryᵒᵖ} (x : X.obj L)
    (s : TopologicalSimplex L.unop.len) :
    (edgeParam ((SSet.ι₁ : X ⟶ _).app L x).2 s : ℝ) = 1 :=
  (edgeParam_const 1 s).trans (by simp)

end Canon.Bordism
