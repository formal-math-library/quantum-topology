import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassificationHomIso
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassifiedEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.SegalMorphisms

/-!
# Morphisms after classifying in two directions

Let a multi-simplicial space be classified in the second direction, replaced, classified in the
first and replaced again. Morphisms of the first classification map weakly equivalently to those
of the last space, and so do the classified morphisms, the 2-morphisms and the 3-morphisms of the
space started with.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

/-- A map of spaces whose sources and targets are Kan fibrations induces weak equivalences on
morphisms into an injectively fibrant space when it is a levelwise one. -/
theorem isLevelwiseWeakEquivalence_mapHom_of_fibrant {n : ℕ}
    {Z Y : MultiSimplicialSpace.{u} (n + 1)} {F : Z ⟶ Y} (hF : IsLevelwiseWeakEquivalence F)
    (hZK : ∀ k, SSet.KanComplex (Z.obj k)) (hZ : HasFibrantEnds Z) (hY : IsInjectivelyFibrant Y)
    (x y : Z.Object) : IsLevelwiseWeakEquivalence (mapHom F x y) :=
  isLevelwiseWeakEquivalence_mapHom hF hZK (IsInjectivelyFibrant.kanComplex_obj hY) hZ
    (fun k ↦ fibration_source_target hY k.unop) x y

variable {n : ℕ} {X B Y : MultiSimplicialSpace.{u} (n + 2)}
  [∀ k, SSet.Quasicategory ((directionVertices 0 B).obj k)]
  (u : classify 1 X ⟶ B) (v : classify 0 B ⟶ Y)

/-- An object of the first classification in the last space. -/
noncomputable abbrev stagesObject (C : (classify 1 X).Object) : Y.Object :=
  (classifyObject 0 (C.map u)).map v

variable (hB : IsInjectivelyFibrant B)

/-- Morphisms of the first classification mapped to the last space. -/
noncomputable def stagesHom (C D : (classify 1 X).Object) :
    Hom C D ⟶ Hom (stagesObject u v C) (stagesObject u v D) :=
  mapHom u C D ≫ homToClassify (C.map u) (D.map u) hB ≫ mapHom v _ _

section

variable (hu : IsLevelwiseWeakEquivalence u) (hv : IsLevelwiseWeakEquivalence v)
  (hY : IsInjectivelyFibrant Y) (hXS : IsSegalAlong 1 X) (hBS : IsSegalAlong 0 B)
  (hE : HasFibrantEnds (classify 1 X))

include hu hv hY hXS hBS hE

/-- Morphisms of the first classification are weakly equivalent to those of the last space. -/
theorem isLevelwiseWeakEquivalence_stagesHom (C D : (classify 1 X).Object) :
    IsLevelwiseWeakEquivalence (stagesHom u v hB C D) := fun k ↦
  (isLevelwiseWeakEquivalence_mapHom_of_fibrant hu (kanComplex_classify hXS) hE hB C D k).comp
    ((isLevelwiseWeakEquivalence_homToClassify _ _ hB hBS.isSegalSpace_slice k).comp
      (isLevelwiseWeakEquivalence_mapHom_of_fibrant hv (kanComplex_classify hBS)
        (hasFibrantEnds_classify hBS) hY _ _ k))

end

variable [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)] (x y : X.Object)

/-- The classified morphisms mapped to the last space. -/
noncomputable def stagesClassifiedHom : classify 0 (Hom x y) ⟶
    Hom (stagesObject u v (classifyObject 1 x)) (stagesObject u v (classifyObject 1 y)) :=
  classifyHomSecond x y ≫ stagesHom u v hB _ _

variable (hX : IsInjectivelyFibrant X) (M N : (Hom x y).Object)
  [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)]

/-- The 2-morphisms mapped to the last space. -/
noncomputable def stagesHomHom : Hom M N ⟶
    Hom ((classifyObject 0 M).map (stagesClassifiedHom u v hB x y))
      ((classifyObject 0 N).map (stagesClassifiedHom u v hB x y)) :=
  homToClassify M N (isInjectivelyFibrant_hom x y hX) ≫ mapHom (stagesClassifiedHom u v hB x y) _ _

variable (hu : IsLevelwiseWeakEquivalence u) (hv : IsLevelwiseWeakEquivalence v)
  (hY : IsInjectivelyFibrant Y) (hXS : IsSegalAlong 1 X) (hBS : IsSegalAlong 0 B)
  (hE : HasFibrantEnds (classify 1 X))

omit [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)] in
include hu hv hY hXS hBS hE hX in
/-- The classified morphisms are weakly equivalent to the morphisms of the last space. -/
theorem isLevelwiseWeakEquivalence_stagesClassifiedHom :
    IsLevelwiseWeakEquivalence (stagesClassifiedHom u v hB x y) := fun k ↦ by
  have := isIso_classifyHomSecond x y (preimage_core_secondVertices_le hX hXS x y)
  exact (IsWeakEquivalence.of_isIso ((classifyHomSecond x y).app k)).comp
    (isLevelwiseWeakEquivalence_stagesHom u v hB hu hv hY hXS hBS hE _ _ k)

include hu hv hY hXS hBS hE in
/-- The 2-morphisms are weakly equivalent to those of the last space. -/
theorem isLevelwiseWeakEquivalence_stagesHomHom :
    IsLevelwiseWeakEquivalence (stagesHomHom u v hB x y hX M N) := fun k ↦
  have hH := isSegalAlong_hom hX (j := 0) hXS x y
  (isLevelwiseWeakEquivalence_homToClassify M N _ hH.isSegalSpace_slice k).comp
    (isLevelwiseWeakEquivalence_mapHom_of_fibrant
      (isLevelwiseWeakEquivalence_stagesClassifiedHom u v hB x y hX hu hv hY hXS hBS hE)
      (kanComplex_classify hH) (hasFibrantEnds_classify hH) (isInjectivelyFibrant_hom _ _ hY)
      _ _ k)

end Canon.MultiSimplicialSpace
