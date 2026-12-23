import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadPresentable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SpreadGeneration
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.AdjointGeneration

/-!
# Dualisable sheaves and crystals generate the sheaves on the spread prestack

Let `B` be the classifying stack of a reductive group.  The sheaves on `B_{X^ι}` are generated under
small colimits by the sheaves `O(V) ⊗ p^* N`, for `V` a family of dualisable sheaves on `B`, one for
each entry, and `N` a crystal on the tuples of points.

## Main results

* `SatakeTheory.CoarseFunctor.generatesUnderColimits_dualisable`: generation.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral DerivedGeometry.Prestack
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}

/-- **Crystals on tuples of points, tensored with dualisable sheaves on `B`, generate** the sheaves
on the spread prestack of the classifying stack `B` of a reductive group. -/
theorem generatesUnderColimits_dualisable [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {η : classifyingPoints k H ⟶ B.obj}
    (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H) (ι : Type u) [Fintype ι]
    [Nonempty ι] :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      {M : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) _⦋0⦌ | ∃ v : ι → sheafColours B,
        (∀ i, ∃ A, Nonempty (ExactPairing (v i) A)) ∧ ∃ N, sheafClass M =
          pullbackClass (spreadProj X B ι) (sheafClass N) *
            spreadClass X fun i => toSkeleton (v i)} := by
  have : Algebra.Smooth k H := hH.1
  have hB := isPerfectArtinStack_of_isClassifyingStack hη
  obtain ⟨L, x, l₀, h₀, hx, hdet⟩ := exists_dualisable_family hB
  obtain ⟨hC₀, hC⟩ := exists_isPresentable_qcoh_tuplesDeRham X ι
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  let Y := spreadPrestack X B ι
  have hY : Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_qcoh _
  have : Quasicategory ((spreadSheaves X B).obj (ULift.up ⟨ι⟩)) := hY
  obtain ⟨T, hT⟩ := exists_tensorProduct (qcohMonoidal hq Y)
  choose O hO using fun l : ι → L =>
    exists_sheafClass_eq (spreadClass X fun i => toSkeleton (x (l i)))
  let f (l : ι → L) : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⟶ QCoh Y :=
    underlyingPullback (spreadProj X B ι) ≫
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (O l)) ≫ T
  have hf (l) : PreservesSmallColimits.{u} (f l) := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlyingPullback_field _)
    ((preservesColimitsInEachVariable_qcoh_of_field hq Y hT).1 (O l))
  have hc (l) (N : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌) : sheafClass ((f l).app _ N) =
      pullbackClass (spreadProj X B ι) (sheafClass N) *
        spreadClass X fun i => toSkeleton (x (l i)) := by
    let N' := (underlyingPullback (spreadProj X B ι)).app _ N
    rw [pullbackClass_sheafClass, ← hO, ← sheafClass_tensorProduct hq hT]
    exact congrArg (fun b => sheafClass (T.app _ (N', b))) (SSet.const_app_vertex (O l) N')
  have hi (l) : Nonempty ((hoFunctor.map (f l)).toFunctor ≅
      spreadFunctor X fun i => toSkeleton (x (l i))) := by
    obtain ⟨i⟩ := nonempty_twist_iso_tensorClass hq hT (O l)
    rw [hO] at i
    exact ⟨eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)) ≪≫
      Functor.isoWhiskerLeft (sheafPullback (spreadProj X B ι)) i⟩
  refine (generatesUnderColimits_of_preservesSmallColimits (C := QCoh Y) (isStableCategory_qcoh _)
    (isPresentable_spreadSheaves X hη hH (ULift.up ⟨ι⟩)) (isStableCategory_qcoh _) hC hf
    fun Z hZ => isZero_of_spreadFunctor X hB hη.2.1 hx hdet h₀ fun l N =>
      ((hi l).some.app N).homFromEquiv.subsingleton_congr.1 (hZ l N)).mono ?_
  rintro M ⟨l, N, ⟨i⟩⟩
  obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
  exact ⟨fun i => x (l i), fun i => hx (l i), N, (sheafClass_eq_iff.2 ⟨i.symm⟩).trans (hc l N)⟩

end SatakeTheory.CoarseFunctor

end
