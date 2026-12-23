import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.CoherentExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.SelfFamilies

/-!
# Stages of the completion along a direction

The pinned powers along a direction, replaced, have as vertices a model of the classification. The
simplices with degenerate vertices map naturally into it, carrying a point to its families of
restrictions. Its injectively fibrant replacement is the stage of the direction.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits

universe u

namespace Canon.MultiSimplicialSpace

open SimplicialSpace

variable {n : ℕ} (i : Fin n) (X : MultiSimplicialSpace.{u} n)

/-- The vertices of the replaced pinned powers along a direction. -/
noncomputable def stageVertices : MultiSimplicialSpace.{u} n :=
  replacedRows (pinnedPower i X) ⋙ verticesFunctor

/-- The simplices with degenerate vertices as vertices of the replaced pinned powers. -/
noncomputable def toStageVertices : pinnedEnds i X ⟶ stageVertices i X :=
  vertexValues (coherentPowers (pinnedSelf i X))

/-- The stage of a direction: the injectively fibrant replacement of the vertices of the replaced
pinned powers. -/
noncomputable def stage : MultiSimplicialSpace.{u} n :=
  InjectiveReplacement.obj (stageVertices i X)

/-- The simplices with degenerate vertices in the stage. -/
noncomputable def toStage : pinnedEnds i X ⟶ stage i X :=
  toStageVertices i X ≫ InjectiveReplacement.unit _

variable {X} {Y : MultiSimplicialSpace.{u} n} (F : X ⟶ Y)

/-- The map of stages given by a map. -/
noncomputable def stageMap : stage i X ⟶ stage i Y :=
  InjectiveReplacement.map
    (Functor.whiskerRight (replacedRowsMap (pinnedPowerMap i F)) verticesFunctor)

/-- The maps into the stages are natural. -/
theorem toStage_naturality : toStage i X ≫ stageMap i F = pinnedEndsMap i F ≫ toStage i Y := by
  have h : toStageVertices i X ≫
      Functor.whiskerRight (replacedRowsMap (pinnedPowerMap i F)) verticesFunctor =
      pinnedEndsMap i F ≫ toStageVertices i Y :=
    vertexValues_naturality (coherentPowers_naturality _ (pinnedSelf_naturality i F))
  refine ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (InjectiveReplacement.unit_map _))).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans (Category.assoc _ _ _)

variable {i}

/-- The levels of the pinned powers are Kan complexes. -/
theorem kanComplex_pinnedPower_obj (hX : IsInjectivelyFibrant X) (k : (MultiSimplex n)ᵒᵖ)
    (p : SimplexCategoryᵒᵖ) : SSet.KanComplex (((pinnedPower i X).obj k).obj p) :=
  have := (isDiscretelyFibrant_pinnedPower (i := i) hX k).kanComplex_mapSpace
    (SSet.stdSimplex.obj p.unop)
  kanComplex_of_iso (evalStd p.unop _)

/-- The replaced pinned powers are discretely fibrant. -/
theorem isDiscretelyFibrant_replacedRows_pinnedPower (hX : IsInjectivelyFibrant X)
    (k : (MultiSimplex n)ᵒᵖ) :
    ((replacedRows (pinnedPower i X)).obj k).IsDiscretelyFibrant := fun _ _ c hc ↦
  haveI := hc
  haveI := mono_discreteSpaceMap c
  mapSpace.fibration_precomp _
    ((isInjectivelyFibrant_replacedRows (kanComplex_pinnedPower_obj hX)).flip_obj k)

/-- The classification is levelwise equivalent to the vertices of the replaced pinned powers. -/
theorem isWeakEquivalence_levelVerticesMap_replacedRowsUnit (hX : IsInjectivelyFibrant X)
    (hS : IsSegalAlong i X) (k : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence (levelVerticesMap ((replacedRowsUnit (pinnedPower i X)).app k)) :=
  have := kanComplex_levelVertices_pinnedPower hS k
  isWeakEquivalence_levelVerticesMap (isDiscretelyFibrant_pinnedPower hX k)
    (isDiscretelyFibrant_replacedRows_pinnedPower hX k)
    (isLevelwiseWeakEquivalence_replacedRowsUnit k)

/-- The vertices of the replaced pinned powers are Kan complexes. -/
theorem kanComplex_stageVertices (hX : IsInjectivelyFibrant X) (hS : IsSegalAlong i X)
    (k : (MultiSimplex n)ᵒᵖ) : SSet.KanComplex ((stageVertices i X).obj k) :=
  have := kanComplex_levelVertices_pinnedPower hS k
  kanComplex_levelVertices_of_levelwise (isDiscretelyFibrant_pinnedPower hX k)
    (isDiscretelyFibrant_replacedRows_pinnedPower hX k)
    (isLevelwiseWeakEquivalence_replacedRowsUnit k)

/-- The stage is injectively fibrant. -/
theorem isInjectivelyFibrant_stage (hX : IsInjectivelyFibrant X) (hS : IsSegalAlong i X) :
    IsInjectivelyFibrant (stage i X) :=
  InjectiveReplacement.isInjectivelyFibrant (kanComplex_stageVertices hX hS)

variable (i X) in
/-- The pinned powers into the vertices of their replacement. -/
noncomputable def pinnedVerticesToStage : pinnedPower i X ⋙ verticesFunctor ⟶ stage i X :=
  Functor.whiskerRight (replacedRowsUnit _) verticesFunctor ≫ InjectiveReplacement.unit _

/-- The vertices of the pinned powers are levelwise equivalent to the stage. -/
theorem isLevelwiseWeakEquivalence_pinnedVerticesToStage (hX : IsInjectivelyFibrant X)
    (hS : IsSegalAlong i X) : IsLevelwiseWeakEquivalence (pinnedVerticesToStage i X) := fun k ↦
  (isWeakEquivalence_levelVerticesMap_replacedRowsUnit hX hS k).comp
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ k)

/-- A point with degenerate vertices goes to the vertex of the pinned powers given by its
families of restrictions. -/
theorem toStage_app_zero (k : (MultiSimplex n)ᵒᵖ) (x : ((pinnedEnds i X).obj k) _⦋0⦌) :
    ((toStage i X).app k).app (op ⦋0⦌) x = ((pinnedVerticesToStage i X).app k).app (op ⦋0⦌)
      ((((pinnedSelf i X).app k).app (op ⦋0⦌)).app (op ⦋0⦌) x) := by
  refine congrArg (((InjectiveReplacement.unit (stageVertices i X)).app k).app (op ⦋0⦌)) ?_
  refine (vertexValues_app_zero (coherentPowers (pinnedSelf i X)) k x).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (constantFamilyMaps_coherentPowers (pinnedSelf i X) k (op ⦋0⦌)) (op ⦋0⦌)) x :)

end Canon.MultiSimplicialSpace
