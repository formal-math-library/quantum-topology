import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.LaumonTransform
import Canon.Lemmas.MainEquivalence.TensorLinear.CouniversalTransfer
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SpreadPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.DetectedArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ConstantExteriors
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductPresentable
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SpectralColimits
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SatakeAdjoint

/-!
# Tensor products with a sheaf commute with homology over tuples of points

Homology over the tuples of points of a curve is left adjoint to the pullback of sheaves on local
systems to local systems with a tuple of points.  Exterior products have universal arrows to such
pullbacks, which stay universal after the tensor product with a sheaf on local systems.  So the
couniversal arrows of this tensor product stay couniversal after pullback.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_exteriorTensor`: universal arrows.
* `SatakeTheory.MainEquivalence.isLeftAdjoint_tensorRight`: tensor products have right adjoints.
* `SatakeTheory.MainEquivalence.keepsCouniversal_tensor`: couniversal arrows.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack SSet Simplicial Opposite InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Universal

attribute [local instance] preadditiveColours hasShiftColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {J : Type u} [Finite J] {Q B : Prestack k} {q : Q ⟶ tuplesDeRham X J}
  {b : Q ⟶ B}
  (sq : IsPullback q.hom.left b.hom.left (toPoint (tuplesDeRham X J)).hom.left
    (toPoint B).hom.left) (x K : sheafColours B) [LocallySmall.{u} (sheafColours B)]

include sq

/-- **Universal arrows from exterior products** to pullbacks stay universal after tensor products
with pullbacks. -/
theorem exists_isUniversalArrowTo_exteriorTensor (V : sheafColours (tuplesDeRham X J))
    (α : colourPullback b ⋙ tensorRight ((colourPullback b).obj K) ≅
      tensorRight K ⋙ colourPullback b) :
    ∃ (M : sheafColours B)
      (η : (colourPullback q).obj V ⊗ (colourPullback b).obj x ⟶ (colourPullback b).obj M),
      (colourPullback b).IsUniversalArrowTo η ∧
        (colourPullback b).IsUniversalArrowTo (η ▷ (colourPullback b).obj K ≫ α.hom.app M) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hp := isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine J
  have : (colourPullback (toPoint (tuplesDeRham X J))).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm hp
  let adj := Adjunction.ofIsRightAdjoint (colourPullback (toPoint (tuplesDeRham X J)))
  have hh := adj.isUniversalArrowTo_unit V
  obtain ⟨ν⟩ := nonempty_constant_tensor_iso q b x
  let F := colourPullback q ⋙ tensorRight ((colourPullback b).obj x)
  let L := colourPullback (toPoint B) ⋙ tensorRight x
  refine ⟨L.obj _, F.map (adj.unit.app V) ≫ ν.hom.app _, ?_, ?_⟩
  · have h := isUniversalArrowTo_constant_comp sq x (A := 𝟭 _) (a := 𝟭 _) (p := colourPullback b)
      (Iso.refl _) ν (Iso.refl _) (Iso.refl _) hh
    exact (congrArg (colourPullback b).IsUniversalArrowTo (Category.comp_id _)).mp h
  · have h := isUniversalArrowTo_constant_comp sq (x ⊗ K)
      (A := tensorRight ((colourPullback b).obj K)) (a := tensorRight K) (p := colourPullback b)
      α ν (Functor.isoWhiskerLeft (colourPullback q) ((tensorRightTensor _ _).symm ≪≫
        (tensoringRight _).mapIso (Functor.Monoidal.μIso (colourPullback b) x K)))
      (Functor.isoWhiskerLeft (colourPullback (toPoint B)) (tensorRightTensor x K).symm) hh
    exact h

end Universal

/-- **Tensor products with a sheaf have a right adjoint** if the sheaves are presentable. -/
theorem isLeftAdjoint_tensorRight {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}
    [Quasicategory (QCoh Y : SSet.{u + 1})]
    (hY : InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1})) (K : ColoursQCoh hm Y) :
    (tensorRight K).IsLeftAdjoint := by
  obtain ⟨T, hT⟩ := exists_tensorProduct (qcohMonoidal hm Y)
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm Y) K
  have := quasicategory_underlyingSSet_qcohMonoidal hm Y
  let U := hoToColours hm Y
  have hU : U.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  obtain ⟨G, ⟨adj⟩⟩ := exists_rightAdjoint_of_preservesSmallColimits hY
    (hasSmallFillers_of_locallySmall hY.2.1) (isEquivalence_of_isIso (𝟙 _))
    ((preservesColimitsInEachVariable_qcoh_of_field hm Y hT).1 a)
  let F := hoFunctor.map (lift (𝟙 _) (SSet.const a) ≫ T)
  have : F.toFunctor.IsLeftAdjoint := adj.homotopyCategoryAdjunction.isLeftAdjoint
  obtain ⟨j⟩ := nonempty_tensorRight_iso (C := qcohMonoidal hm Y) hT a
  have hF : (U.inv ⋙ F.toFunctor ⋙ U).IsLeftAdjoint := inferInstance
  let e : U.inv ⋙ F.toFunctor ⋙ U ≅ tensorRight K := Functor.isoWhiskerLeft U.inv j.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight U.asEquivalence.counitIso _ ≪≫
      Functor.leftUnitor _ ≪≫ (tensoringRight _).mapIso i
  exact Functor.isLeftAdjoint_of_iso e

/-- **Tensor products with a sheaf on local systems** keep couniversal arrows after pullback to
local systems with a tuple of points. -/
theorem keepsCouniversal_tensor {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {W : Prestack k}
    [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    (hW : IsPerfectArtinStack (localSystems X W)) {J : Type u} [Finite J]
    {T₀} (hT₀ : (qcohMonoidal hm (localSystems X W)).IsTensorProduct T₀)
    {T₁} (hT₁ : (qcohMonoidal hm (localSystemsWithTuples X W J)).IsTensorProduct T₁)
    (A : (QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌) :
    KeepsCouniversal (mapHo (underlyingPullback (forgetTuple X W J)))
      (mapHo (lift (𝟙 _)
        (SSet.const ((underlyingPullback (forgetTuple X W J)).app _ A)) ≫ T₁))
      (mapHo (lift (𝟙 _) (SSet.const A) ≫ T₀))
      (mapHo (underlyingPullback (forgetTuple X W J))) := by
  let T := tuplesDeRham X J
  let Y := localSystems X W
  let Q := localSystemsWithTuples X W J
  let b : Q ⟶ Y := forgetTuple X W J
  let q : Q ⟶ T := prod.snd Y T
  have sq : IsPullback q.hom.left b.hom.left (toPoint T).hom.left (toPoint Y).hom.left :=
    (IsPullback.of_hasPullback Y.proj T.proj).flip
  let U₀ : Truncated.HomotopyCategory ((truncation 2).obj (QCoh Y : SSet.{u + 1})) ⥤
    sheafColours Y := hoToColours hm Y
  let U₁ : Truncated.HomotopyCategory ((truncation 2).obj (QCoh Q : SSet.{u + 1})) ⥤
    sheafColours Q := hoToColours hm Q
  have := quasicategory_underlyingSSet_qcohMonoidal hm Y
  have := quasicategory_underlyingSSet_qcohMonoidal hm Q
  have hU₀ : U₀.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  have hU₁ : U₁.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Q)
  obtain ⟨_, hY⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hW
  have : LocallySmall.{u} (sheafColours Y) := locallySmallColours_of_isPresentable hm hY
  let K := U₀.obj (hoObj A)
  let e : mapHo (underlyingPullback b) ⋙ U₁ ≅ U₀ ⋙ colourPullback b :=
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback b)).symm
  obtain ⟨i₀⟩ := nonempty_tensorRight_iso (C := qcohMonoidal hm Y) hT₀ A
  obtain ⟨i₁⟩ := nonempty_tensorRight_iso (C := qcohMonoidal hm Q) hT₁
    ((underlyingPullback b).app _ A)
  refine KeepsCouniversal.of_isEquivalence U₀ U₁ U₀ U₁ (p' := colourPullback b)
    (A' := tensorRight ((colourPullback b).obj K)) (b' := tensorRight K) ?_ e ?_ i₀.symm e
  · intro α R Z κ hκ N
    have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    obtain ⟨_, hT⟩ := exists_isPresentable_qcoh_tuplesDeRham X J
    obtain ⟨_, hQ⟩ := RankOne.DerivedGeometry.Prestack.exists_isPresentable_qcoh_prod hW hT
    have := isLeftAdjoint_tensorRight (hm := hm) (Y := Q) hQ ((colourPullback b).obj K)
    have hS {M N : sheafColours Q} (f : M ⟶ N) (hf : ∀ i : (QCoh Y : SSet.{u + 1}) _⦋0⦌ ×
        hoFunctor.obj (QCoh T : SSet.{u + 1}), Function.Bijective
          fun g : (colourPullback q).obj ((hoToColours hm T).obj i.2) ⊗
            (colourPullback b).obj (U₀.obj (hoObj i.1)) ⟶ M => g ≫ f) : IsIso f :=
      isIso_of_bijective_image U₁ (fun f hf => isIso_of_bijective_exteriorWith hW hT
        (S := Set.univ) (fun P _ h y => h trivial) f fun y _ z => hf (y, z))
        (fun i => (nonempty_exteriorWith_iso hm T i.1).map fun j => j.app i.2) f hf
    exact bijective_map_comp_of_detects α hS
      (fun i => exists_isUniversalArrowTo_exteriorTensor sq _ K _ α) hκ N
  · exact i₁.symm ≪≫ Functor.isoWhiskerLeft U₁ ((tensoringRight _).mapIso (e.app (hoObj A)))

end SatakeTheory.MainEquivalence

end
