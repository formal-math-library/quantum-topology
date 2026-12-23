import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.LoopingMap
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.LoopingPath
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.PathClass

/-!
# The path from a family to the strict loop of its looping

Let `v` be the looping of a family `w` in all directions. The prisms of the path from `w` to the
squashed `v` in the gaps, weighted by the parameter of the path, form a path in the fibrant
replacement from the constant family on `w` to the strict loop of `v`, through cells over the
unit, and natural in finite pointed sets and in the remaining directions.

## Main definitions

* `Canon.Bordism.loopingEdge`

## Main results

* `Canon.Bordism.δ_one_loopingEdge`, `Canon.Bordism.δ_zero_loopingEdge`
* `Canon.Bordism.map_loopingEdge`, `Canon.Bordism.isOverUnit_loopingEdge`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace Canon.Bordism

variable {d r : ℕ} (e : ((PBord (d + r)).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
  {A : SegalGamma × (MultiSimplex r)ᵒᵖ} {v : ((PBordOfDim (d + r) r).obj A) _⦋0⦌}
  {w : ((PBord (d + r)).obj ((innerIndex d r).obj A)) _⦋0⦌}

/-- The parameter of a path. -/
def pathWeight : C(TopologicalSimplex 1, unitInterval) :=
  ⟨fun s ↦ ⟨s.1 1, s.2.1 1, by
      have h := s.2.2
      rw [Fin.sum_univ_two] at h
      linarith [s.2.1 0]⟩,
    ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩

/-- The prisms of the path from a family to its squashed looping in the gaps, weighted by the
parameter. -/
def loopingEdge (h : IsLoopingOf v (BordismFamily.toOfDim w)) :
    ((InjectiveReplacement.obj (PBord (d + r))).obj ((innerIndex d r).obj A)) _⦋1⦌ :=
  weightedPrism (j := (innerIndex d r).obj A) (b := ⦋1⦌)
    (BordismFamily.loopingPath (K := gapLen d A.2.unop) h) e
    (BordismFamily.avoidsFirst_loopingPath h) pathWeight

/-- The path starts at the constant family. -/
theorem δ_one_loopingEdge (h : IsLoopingOf v (BordismFamily.toOfDim w)) :
    SimplicialObject.δ ((InjectiveReplacement.obj (PBord (d + r))).obj ((innerIndex d r).obj A)) 1
        (loopingEdge e h) =
      ((InjectiveReplacement.unit (PBord (d + r))).app _).app (op ⦋0⦌) w := by
  have h0 := BordismFamily.loopingPath_zero (K := gapLen d A.2.unop) h
  have hw : BordismFamily.HasEmptyBoundary (n := r) (k := gapLen d A.2.unop) w := h.2.1
  refine (weightedPrism_precomp _ e _ pathWeight (SimplexCategory.δ 1)
    (by exact h0.symm ▸ hw)).trans ?_
  have hρ : pathWeight.comp (TopologicalSimplex.map (SimplexCategory.δ (1 : Fin 2))) =
      ContinuousMap.const _ 0 := ContinuousMap.ext fun s ↦ Subtype.ext (by
    show (stdSimplex.map _ s).1 1 = 0
    simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
    decide)
  exact (weightedPrism_congr _ e (hw' := hw) h0 hρ).trans (weightedPrism_zero _ e _)

/-- The path ends at the strict loop of the looping. -/
theorem δ_zero_loopingEdge (h : IsLoopingOf v (BordismFamily.toOfDim w)) :
    SimplicialObject.δ ((InjectiveReplacement.obj (PBord (d + r))).obj ((innerIndex d r).obj A)) 0
        (loopingEdge e h) =
      (((loopingPrismMap d r e).app A).app (op ⦋0⦌) v).1 := by
  have h1 := BordismFamily.loopingPath_one (K := gapLen d A.2.unop) h
    (isLoopingOf_gapTransformation v) (fun i ↦ BordismFamilyOfDim.intervals_intoGap_castAdd _ i)
  refine (weightedPrism_precomp _ e _ pathWeight (SimplexCategory.δ 0)
    (by exact h1.symm ▸ hasEmptyBoundary_gapTransformation v)).trans ?_
  have hρ : pathWeight.comp (TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2))) =
      ContinuousMap.const _ 1 := ContinuousMap.ext fun s ↦ Subtype.ext (by
    show (stdSimplex.map _ s).1 1 = 1
    simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
    decide)
  exact weightedPrism_congr _ e (hw' := hasEmptyBoundary_gapTransformation v) h1 hρ

/-- The path commutes with maps of finite pointed sets and of the remaining directions. -/
theorem map_loopingEdge {A' : SegalGamma × (MultiSimplex r)ᵒᵖ} (u : A ⟶ A')
    {v' : ((PBordOfDim (d + r) r).obj A') _⦋0⦌}
    {w' : ((PBord (d + r)).obj ((innerIndex d r).obj A')) _⦋0⦌}
    (h : IsLoopingOf v (BordismFamily.toOfDim w)) (h' : IsLoopingOf v' (BordismFamily.toOfDim w'))
    (hv : ((PBordOfDim (d + r) r).map u).app (op ⦋0⦌) v = v')
    (hw : ((PBord (d + r)).map ((innerIndex d r).map u)).app (op ⦋0⦌) w = w') :
    ((InjectiveReplacement.obj (PBord (d + r))).map ((innerIndex d r).map u)).app (op ⦋1⦌)
        (loopingEdge e h) =
      loopingEdge e h' := by
  have hp := BordismFamily.reindex_loopingPath (K := gapLen d A.2.unop) (K' := gapLen d A'.2.unop)
    h u.1.toFun (gapHom u.2.unop) (bijective_gapHom u.2.unop)
    (fun i ↦ (u.2.unop i).toOrderHom) h' hv hw
  refine (weightedPrism_mapIndex _ e _ pathWeight ((innerIndex d r).map u) ?_
    fun _ c ↦ isCollapsed_innerIndex_comp u c).trans ?_
  · exact hp.symm ▸ BordismFamily.avoidsFirst_loopingPath h'
  · exact weightedPrism_congr _ e hp rfl

variable {B : GammaSpace.{0} (d + r)} (η : PBord (d + r) ⟶ B)

/-- In any receiver the path is over the unit. -/
theorem isOverUnit_loopingEdge (h : IsLoopingOf v (BordismFamily.toOfDim w)) :
    GammaSpace.IsOverUnit (B := InjectiveReplacement.obj B) (m := A.1) (j := A.2.unop)
      (((InjectiveReplacement.map η).app ((innerIndex d r).obj A)).app (op ⦋1⦌)
        (loopingEdge e h)) := by
  refine GammaSpace.isOverUnit_of_map_eq fun p f hf ↦ ?_
  let g (φ : A.1 ⟶ A.1) : (innerIndex d r).obj A ⟶
      ((A.1, op p) : SegalGamma × (MultiSimplex (d + r))ᵒᵖ) := (φ, f.op)
  have hn := fun φ ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
    ((InjectiveReplacement.map η).naturality (g φ)) (op ⦋1⦌)) (loopingEdge e h)
  refine (hn ⟨fun _ ↦ none⟩).symm.trans (Eq.trans ?_ (hn (𝟙 _)))
  refine congrArg (((InjectiveReplacement.map η).app _).app (op ⦋1⦌)) ?_
  exact weightedPrism_mapIndex_eq _ e _ pathWeight (c := g _) (c' := g _) hf rfl

end Canon.Bordism
