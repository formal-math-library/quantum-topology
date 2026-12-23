/-
The unit part of the bordisms with coloured boundary.
-/
import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.HigherCat.LoopingComponentwise
import Canon.Lemmas.Supplements.ColouredBoundary.NonemptyFibre

/-!
# The unit part of the bordisms with coloured boundary

The unit of the symmetric monoidal structure of the bordisms with coloured boundary is the empty
bordism.

* `Supplements.mem_range_map_unitHom_iff`: the unit part consists of the empty bordisms.
* `Supplements.isComponentwiseMono_map_unitHom`: it is a union of path components.
-/

open CategoryTheory Opposite Bundle HigherBord HigherCat
open scoped Simplicial

namespace Supplements

variable {n d : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The bordisms with coloured boundary that come from the unit part are the empty ones. -/
theorem mem_range_map_unitHom_iff {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((PBordStrBdryGamma F E n d).obj (1 : ℕ)).obj K).obj L) :
    p ∈ Set.range
        ((((PBordStrBdryGamma F E n d).map (SegalGamma.unitHom (1 : ℕ))).app K).app L) ↔
      p.1.2 (0 : Fin 1) = ∅ := by
  constructor
  · rintro ⟨e, rfl⟩
    exact Set.iUnion_of_empty _
  · intro h
    refine ⟨(((PBordStrBdryGamma F E n d).map (SegalGamma.zeroHom (1 : ℕ))).app K).app L p, ?_⟩
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (Set.iUnion_of_empty _).trans h.symm

/-- The unit part of the bordisms with coloured boundary is a union of path components. -/
theorem isComponentwiseMono_map_unitHom (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsComponentwiseMono
      (((PBordStrBdryGamma F E n d).map (SegalGamma.unitHom (1 : ℕ))).app K) := by
  refine ⟨fun L e e' h => ?_, fun L p v h => ?_⟩
  · refine Subtype.ext (Prod.ext (congrArg (fun t => t.1.1) h) (funext fun j => ?_))
    exact (j : Fin 0).elim0
  · rw [mem_range_map_unitHom_iff] at h ⊢
    by_contra hne
    obtain ⟨z, hz, hzs⟩ := exists_mem_stableBdryTuple_of_nonempty p (0 : Fin 1)
      (Set.nonempty_iff_ne_empty.2 hne) (ExtSimplex.map v.toOrderHom (ExtSimplex.vertex 0))
    have : (((z.1.1.1, z.1.1.2.1, ExtSimplex.vertex 0), z.1.2), z.2) ∈
        GraphInf.map v.toOrderHom ⁻¹' p.1.2 (0 : Fin 1) := by
      have he : GraphInf.map v.toOrderHom
          (((z.1.1.1, z.1.1.2.1, ExtSimplex.vertex 0), z.1.2), z.2) = z :=
        Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hzs.symm)) rfl) rfl
      exact he ▸ hz
    exact (Set.eq_empty_iff_forall_notMem.1 h) _ this

end Supplements
