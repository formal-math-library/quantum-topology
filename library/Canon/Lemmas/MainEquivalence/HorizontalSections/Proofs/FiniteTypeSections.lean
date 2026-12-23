import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Rigidification
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.FiniteTypeFamilies
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.LocalSystemsAffine
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.PointValues
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Local systems with values in a family of finite type

On a smooth proper connected curve over an algebraically closed field an affine family of stacks of
finite type gives a family of stacks of local systems that is of finite type: the local systems are
closed in their values at a point.

## Main results

* `MainEquivalence.isAffineMorphismWith_localSystemsMap`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
open SatakeTheory SatakeTheory.CoarseFunctor InfinityCat Simplicial Limits SSet

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [GeometricallyConnected X.hom] [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left] {Z W : Prestack k} {f : Z ⟶ W}

/-- **Local systems with values in an affine family of finite type** are of finite type over local
systems with values in the base. -/
theorem isAffineMorphismWith_localSystemsMap (hf : leftFibrations (Hom.points f))
    (ha : IsAffineMorphismWith W.proj {e | (animatedAlgebras.piZeroMap e).FiniteType}
      (Hom.points f)) :
    IsAffineMorphismWith (localSystems X W).proj {e | (animatedAlgebras.piZeroMap e).FiniteType}
      (Hom.points (localSystemsMap X f)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_points (localSystems X Z)
  have := quasicategory_points (localSystems X W)
  have hcomp := piZeroMap_δ_one (k := k) (P := fun f => f.FiniteType)
    RingHom.finiteType_respectsIso RingHom.finiteType_stableUnderComposition
  have hinv {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b) (he : IsInvertibleEdge e) :=
    piZeroMap_of_isInvertibleEdge (k := k) (P := fun f => f.FiniteType)
      RingHom.finiteType_respectsIso (fun R _ => RingHom.FiniteType.id R) e he
  have ha' : IsAffineMorphism (Hom.points f) := fun y =>
    (ha.exists_initial y).imp fun _ h => h.1
  have hl : leftFibrations (Hom.points (localSystemsMap X f)) :=
    InfinityCat.mappingFibration.leftFibrations_postcomp hf
  obtain ⟨p⟩ : Nonempty (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) := by
    have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
    obtain ⟨x, -, hx⟩ := (isClosed_univ (X := X.left)).exists_closed_singleton Set.univ_nonempty
    exact ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx)⟩
  let x : point k ⟶ schemeDeRham X := ObjectProperty.homMk (pointSection p)
  refine isAffineMorphismWith_of_forall hcomp hinv (localSystems X W).property
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hl (localSystems X W).property)
    fun y => ?_
  let S := pointSlice (localSystems X W) y
  let s : S ⟶ localSystems X W := pointSlice.toBase (localSystems X W) y
  have := quasicategory_points S
  have hi : IsStronglyInitial (pointSlice.identityPoint (localSystems X W) y) :=
    HomInitial.isStronglyInitial_identity y
  have hs : leftFibrations (Hom.points s) := pointSlice.leftFibrations_points (localSystems X W) y
  obtain ⟨v, hv⟩ :=
    (isAffineMorphism_localSystemsMap hf ha').exists_isStronglyInitial_pullback hs hi
  obtain ⟨e⟩ := hi.nonempty_edge ((Limits.pullback.fst (Hom.points s) _).app _ v)
  refine ⟨S.points, Hom.points s, _, v, e, hs, hi, pointSlice.toBase_identityPoint _ y, hv, ?_⟩
  have hS := isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) S
  obtain ⟨w, κ, hκ⟩ := hS.exists_edge_to_app (pointSlice.identityPoint (localSystems X W) y)
  obtain ⟨J⟩ := hκ.nonempty_invStruct
  have hw := hS.isStronglyInitial_of_app (hi.of_invStruct J)
  let i := pullbackSymmetry (Hom.points s) (Hom.points (localSystemsMap X f))
  exact finiteType_of_pullFunction hl hf ha
    ((IntegralKernel.fibreProductMap_snd _ _ _ _ _).trans (Category.comp_id _))
    (exists_pullFunction_fibreEvaluation hf ha' hw s x) hi
    ((isStronglyInitial_app_iff_of_isIso i.hom v).2 hv)
    (e.ofEq rfl (congrArg (fun m => m.app _ v) (pullbackSymmetry_hom_comp_snd
      (Hom.points s) (Hom.points (localSystemsMap X f)))).symm)

end MainEquivalence
