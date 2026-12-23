import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LocalTwistKept
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.OneStepTransport
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StrataReduction
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StratumDetect
import Canon.Lemmas.SatakeTheory.GivenTransport.WholeFamily

/-!
# Sheaves on the Hecke spaces are detected on strata

For a connected reductive group the chains over a restriction to a stratum are those over its
output, so a map of sheaves on the Hecke spaces over a tuple is invertible as soon as its transports
along all restrictions of the tuple to strata are.  This holds for all sheaves and for the
half-twisted ones.

## Main results

* `SatakeTheory.isDetectedOnStrata_localHeckeSheaves`: all sheaves.
* `SatakeTheory.isDetectedOnStrata_automorphicFamily`: half-twisted sheaves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory Simplicial SSet

namespace SatakeTheory

/-- Transports are jointly conservative on a family when they are so on its part of all objects. -/
theorem areConservative_of_allObjects {C : Type u} [Category.{0} C] {E : SSet.{u}}
    {q : E ⟶ nerve C} {z : C} {ι : Type*} {w : ι → C} {g : ∀ i, z ⟶ w i}
    (h : AreConservative ((allObjects E).ι ≫ q) g) (hq : IsCoCartesianFibration q) :
    AreConservative q g := by
  intro a b d hd hi
  let J : E ⟶ (allObjects E : SSet.{u}) :=
    Subcomplex.lift (𝟙 E) (range_le_fullSubcomplex _ fun _ => Set.mem_univ _)
  have hJ : ∀ e : E _⦋1⦌, IsCoCartesianEdge q e →
      IsCoCartesianEdge ((allObjects E).ι ≫ q) (J.app _ e) := fun e he =>
    isCoCartesianEdge_fullSubcomplex_ι_comp q _ _ he
  refine isCoCartesianEdge_of_fullSubfamily hq (fun _ _ _ => Set.mem_univ _)
    (h (d.map J) hd fun i => ?_)
  obtain ⟨c, e, e', he', hc, hc', ⟨t⟩⟩ := hi i
  exact ⟨_, e.map J, e'.map J, he', hJ _ hc, hJ _ hc', ⟨t.map J⟩⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Sheaves of a class that is kept by transport are detected on strata. -/
theorem isDetectedOnStrata_fullSubcomplex (hH : HopfAlgebra.IsReductive k H)
    {P : Set ((localHeckeSheaves k H X) _⦋0⦌)} (hP : IsClosedUnderEquivalences P)
    (hPk : ∀ e, IsUniversalLocalEdge k H X e → (localHeckeSheaves k H X).δ 1 e ∈ P →
      (localHeckeSheaves k H X).δ 0 e ∈ P)
    (hA : IsCoCartesianFibration ((InfinityCat.fullSubcomplex _ P).ι ≫ sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))) :
    IsDetectedOnStrata ((InfinityCat.fullSubcomplex _ P).ι ≫ sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) :=
  have hL := (leftFibrations_chains (X := X) hH).1
  LocalHecke.isDetectedOnStrata_of_crystals hL hP hPk hA
    (fun {_ _ f} hf s R _ => Hecke.isEquivalence_fiber_rootedTransport_of_isBijectivePart
      (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
      (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
      (isBijectivePart_pushHom (σ := ComposableArrows.mk₁ f) fun _ _ hp hq =>
        (hf.existsUnique s).unique hp hq) R)
    fun _ _ {_ _} e he => LocalHecke.isInvertibleEdge_of_strata hH hL e he

/-- **Sheaves on the Hecke spaces are detected on strata**, for a connected reductive group. -/
theorem isDetectedOnStrata_localHeckeSheaves (hH : HopfAlgebra.IsReductive k H) :
    IsDetectedOnStrata (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) := fun Z =>
  have hL := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  areConservative_of_allObjects (isDetectedOnStrata_fullSubcomplex hH
    (fun _ _ _ _ _ _ => Set.mem_univ _) (fun _ _ _ => Set.mem_univ _)
      (isCoCartesianFibration_allObjects hL) Z) hL

/-- **Half-twisted sheaves are detected on strata**, for a connected reductive group. -/
theorem isDetectedOnStrata_automorphicFamily (hH : HopfAlgebra.IsReductive k H)
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) :
    IsDetectedOnStrata (automorphicFamily.proj k H X) :=
  isDetectedOnStrata_fullSubcomplex hH isClosedUnderEquivalences_isHalfTwisted
    (fun e he hx => isHalfTwisted_end_of_isUniversalLocalEdge (leftFibrations_chains hH).1 e he hx)
      hA

end SatakeTheory

end
