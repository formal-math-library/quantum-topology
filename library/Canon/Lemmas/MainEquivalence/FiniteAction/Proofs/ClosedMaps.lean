import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.FiniteMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.GraphPerfect

/-!
# Closed maps between smooth stacks

Let `f` be an affine map between smooth stacks that lifts edges over injective maps of algebras, as
a section of a separated map. Its base changes to smooth affines are closed subschemes, so the
structure sheaf of the source, pushed forward, has a dual.

## Main results

* `SatakeTheory.MainEquivalence.exists_discretePoint_of_isSmoothStack`: the base changes.
* `SatakeTheory.MainEquivalence.exists_exactPairing_of_liftsInjections`: the theorem.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open Limits (pullback.fst pullback.snd)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **The base change to a smooth affine of an affine map from a smooth stack** is the affine of an
ordinary algebra. -/
theorem exists_discretePoint_of_isSmoothStack {U V : Prestack k} (hU : IsSmoothStack U) {f : U ⟶ V}
    (hf : IsAffineMorphism (Hom.points f)) (w : DiscretePoint V.proj) (hw : IsSmoothPoint V w.pt) :
    ∃ q : DiscretePoint (chartBaseChange w f).hom, IsStronglyInitial q.pt := by
  have := animatedAlgebras.quasicategory k
  have hq : ∀ W : Prestack k, Quasicategory W.points := fun W => quasicategory_of_leftFibrations W.2
  have := hq U
  have := hq V
  have := hq (pathReplacement f)
  let σ := chartMap V w.pt
  let π := Hom.points (pathReplacement.proj f)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hπ : leftFibrations π := pathReplacement.leftFibrations_points f
  have hπV : π ≫ V.proj = (pathReplacement f).proj := Hom.points_proj _
  have ha : IsAffineMorphism π := isAffineMorphism_points_of_dgPointsMap _
    ((isAffineMorphism_pathReplacement_iff f).2 hf)
  obtain ⟨c, hc⟩ := (exists_isStronglyInitial_pointFibreProduct_iff π w.pt).1 (ha w.pt)
  have hsnd : leftFibrations (pullback.snd σ π) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) σ π hσ
  have : Quasicategory (Limits.pullback σ π : SSet.{u + 1}) := quasicategory_of_leftFibrations hsnd
  have hfst : leftFibrations (pullback.fst π σ) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) π σ hσ
  have : Quasicategory (Limits.pullback π σ : SSet.{u + 1}) := quasicategory_of_leftFibrations hfst
  have : Quasicategory (altSlice (SSet.const w.pt : Δ[0] ⟶ V.points)) :=
    quasicategory_of_leftFibrations hσ
  let d := (Limits.pullbackSymmetry σ π).inv.app _ c
  have hd : IsStronglyInitial d := (isStronglyInitial_app_iff_of_isIso _ c).2 hc
  let v := (pullback.snd σ π).app _ d
  have hv : IsSmoothPoint (pathReplacement f) v :=
    IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge (pathReplacement f).property
      (IsAffineMorphismWith.of_isPullback isSmooth_δ_one
        animatedAlgebras.isSmooth_of_isInvertibleEdge V.property hπV hw
        (IsPullback.of_hasPullback σ π) hπ)
      hsnd (altSlice.leftFibrations_forget _) hd (HomInitial.isStronglyInitial_identity v)
      (SSet.yonedaEquiv_const v)
  let t := fibreProduct.snd (𝟙 V) f
  have ht : InfinityCat.IsEquivalence (Hom.points t) :=
    isEquivalence_of_trivialFibration _ fun _ =>
      InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom V.property _
        (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨e, he⟩ := hU.isSmoothOverBase (IsSmoothPoint.app_of_isEquivalence t.hom ht hv)
  have hp : (chartBaseChange w f).hom = pullback.snd σ π ≫ Hom.points t ≫ U.proj := by
    rw [Hom.points_proj t]
    exact Limits.pullback.condition_assoc _ |>.trans (congrArg (_ ≫ ·) hπV)
  have hpl : leftFibrations (chartBaseChange w f).hom := by
    rw [hp, Hom.points_proj t]
    exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hsnd (pathReplacement f).2
  have htr : animatedAlgebras.IsTruncated 0 ((chartBaseChange w f).hom.app _ d) := by
    rw [hp]
    exact isTruncated_of_isFlat e he.1 (isTruncated_discreteVertex (CommAlgCat.of k k))
  have : Quasicategory (chartBaseChange w f).left := quasicategory_of_leftFibrations hpl
  obtain ⟨q, j, hj⟩ := exists_discretePoint_of_isTruncated hpl d htr
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hj
  exact ⟨q, hd.of_invStruct (I.ofEq rfl)⟩

/-- **The structure sheaf of a closed map between smooth stacks has a dual.** -/
theorem exists_exactPairing_of_liftsInjections [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {U V : Prestack k} (hV : IsArtinStack V)
    (hs : IsSmoothStack V) (hU : IsSmoothStack U) {f : U ⟶ V} (hf : IsAffineMorphism (Hom.points f))
    (hL : LiftsInjections (Hom.points (pathReplacement.proj f)) V.proj)
    {R : ColoursQCoh hm U ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm f ⊣ R) :
    ∃ P, Nonempty (ExactPairing (R.obj (𝟙_ _)) P) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base V
  refine exists_exactPairing_of_finite hV hs hf (fun w hw => ?_) adj
  obtain ⟨q, hq⟩ := exists_discretePoint_of_isSmoothStack hU hf w hw
  obtain ⟨e⟩ : Nonempty (Edge (DiscretePoint.identity w).pt ((pullback.fst (chartMap V w.pt)
      (Hom.points (pathReplacement.proj f))).app _ q.pt)) :=
    (HomInitial.isStronglyInitial_identity w.pt).nonempty_edge _
  exact ⟨q, e, hq, .of_surjective _ (surjective_hom_chartBaseChange f hL w q hq e)⟩

end SatakeTheory.MainEquivalence
