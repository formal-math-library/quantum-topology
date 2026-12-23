import Canon.Lemmas.LanglandsSpectral.SL.ConnectedGeometrically
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassifyingFibresAffine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionEssential
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.KernelOfDictionary
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanOrthogonal
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedUniversal

/-!
# Universal counits on local systems with marked points

Let `q` be the projection from the local systems with a finite subset of a curve that contains
marked points to those with the marked points, and `ev` evaluation on the finite subset.  If the
local systems of a smooth group form a perfect Artin stack, every sheaf `M` on the target of `q` has
an arrow `ev^* g ⟶ q^* M` that is universal to `q^*` and through which, over each power of the
curve, the arrows out of evaluations factor uniquely.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.exists_universal_counit_withMarks`: the statement.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat Simplicial Opposite SSet
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory

/-- **Universal counits on local systems with marked points**, if the local systems form a perfect
Artin stack. -/
theorem exists_universal_counit_withMarks {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) (hL : IsPerfectArtinStack (localSystems X BG))
    (ι : Type u) [Finite ι] (M : (QCoh (localSystemsWithTuples X BG ι) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (g : (QCoh (markedSpread X BG ι) : SSet.{u + 1}) _⦋0⦌)
      (θ : Edge ((underlyingPullback (markedEvaluation X BG ι)).app _ g)
        ((underlyingPullback (withMarks X BG ι)).app _ M)),
      IsUniversalArrow (underlyingPullback (withMarks X BG ι)) θ ∧
        ∀ (κ : Type u) [Finite κ] [Nonempty κ] (u : ι → κ)
          (m : Edge ((underlyingPullback (restrictToTuple X BG κ)).app _
              ((underlyingPullback (spreadMarked X BG u)).app _ g))
            ((underlyingPullback (withTuplesMarked X BG u)).app _
              ((underlyingPullback (withMarks X BG ι)).app _ M))),
          m.edge = (underlyingPullback (withTuplesMarked X BG u)).app _ θ.edge →
            ∀ Z, Function.Bijective (pullbackThen (restrictToTuple X BG κ) (edgeHo m) Z) := by
  have := quasicategory_dgAlgebra k
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have haff := fun (I : SurjectionIndex.{u}) (U : Prestack k)
      (u₀ : U ⟶ spreadPrestack X BG (ULift.down I).carrier)
      (_ : ∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) =>
    isAffineMorphism_fibreToProd_classifyingStack X BG η hη (ULift.down I).carrier U u₀
  obtain ⟨g, θ, hθ⟩ := exists_couniversal_markedEvaluation X BG hL haff ι
    ((underlyingPullback (withMarks X BG ι)).app _ M)
  refine ⟨g, θ, isUniversalArrow_withMarks X BG hL haff hq (fun adjr _ adjb _ adjΔ =>
    nonempty_ranKernel_iso_of_dictionary X BG hq (hasAffineDiagonal_of_isClassifyingStack hη)
      hL.1.2.1 haff (fun _ hB => exists_affine_of_connective hB)
      (connectiveHo_of_isUniversalArrowTo_prodFst_ranSpace X) adjr adjb adjΔ) ι hθ,
    fun κ _ _ u m hm => bijective_couniversal_restrictToTuple X BG hL haff u θ hθ m hm⟩

end SatakeTheory

end
