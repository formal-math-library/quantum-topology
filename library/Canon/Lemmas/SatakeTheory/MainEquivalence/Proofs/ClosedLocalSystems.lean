import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PoleModel
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.SectionResolutions

/-!
# Local systems are closed in the bundles with a connection with poles

The zeros of a section of an affine map of prestacks are closed. Local systems are the zeros of the
polar part of the connections with poles.

## Main results

* `SatakeTheory.MainEquivalence.isAffineMorphismWith_fibreProduct_snd`: zeros of sections are closed.
* `SatakeTheory.MainEquivalence.isAffineMorphismWith_toOpenPole`: **local systems are closed**.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor
  AlgebraicGeometry LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack
open DerivedGeometry.animatedAlgebras (piZeroMap)

namespace DerivedGeometry

/-- Equivalences are affine with invertible base changes. -/
theorem isAffineMorphismWith_of_isEquivalence {B X Y : SSet.{u}} {S : Set (B _⦋1⦌)}
    [Quasicategory B] {q : Y ⟶ B}
    (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
    (hq : leftFibrations q) {f : X ⟶ Y} (hfq : leftFibrations (f ≫ q))
    (hf : InfinityCat.IsEquivalence f) : IsAffineMorphismWith q S f := by
  have := hf.1
  have := hf.2.1
  refine isAffineMorphismWith_of_forall hcomp hinv hq hfq fun y => ?_
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hs := HomInitial.isStronglyInitial_identity y
  obtain ⟨-, -, G, -, hG⟩ := id hf
  have h : InfinityCat.IsEquivalence (Limits.pullback.fst τ f) :=
    ((leftFibrations.isCoCartesianFibration hτ).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback τ f) hf hG.symm).1
  have := h.1
  have := h.2.1
  obtain ⟨v, j, hj⟩ := h.exists_invertible_edge_to (sliceIdentity y)
  obtain ⟨I⟩ := hj.nonempty_invStruct
  let I' : I.inv.InvStruct := ⟨j, I.invHomId, I.homInvId⟩
  exact ⟨_, τ, _, v, I.inv, hτ, hs, SSet.yonedaEquiv_const y,
    h.isStronglyInitial_of_app (hs.of_invStruct I'),
    hinv ((I.inv.map τ).map q) (((isInvertibleEdge_of_invStruct I').map τ).map q)⟩

end DerivedGeometry

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **The zeros of a section** of an affine map are closed. -/
theorem isAffineMorphismWith_fibreProduct_snd {Z V U : Prestack k} {f : V ⟶ Z} {z : Z ⟶ V}
    (hz : z ≫ f = 𝟙 Z) (hf : IsAffineMorphism (Hom.points f)) (s : U ⟶ V) :
    IsAffineMorphismWith U.proj {e | Function.Surjective (piZeroMap e)}
      (Hom.points (fibreProduct.snd z s)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Z.points := quasicategory_of_leftFibrations Z.property
  have : Quasicategory V.points := quasicategory_of_leftFibrations V.property
  have : Quasicategory U.points := quasicategory_of_leftFibrations U.property
  have hc {X Y : Prestack k} {e : X ⟶ Y} (he : InfinityCat.IsEquivalence (Hom.points e)) :
      IsAffineMorphismWith Y.proj {e | Function.Surjective (piZeroMap e)} (Hom.points e) :=
    isAffineMorphismWith_of_isEquivalence surjective_piZeroMap_δ_one
      surjective_piZeroMap_of_isInvertibleEdge Y.property
      (by rw [Hom.points_proj]; exact X.property) he
  have hz' : IsAffineMorphismWith V.proj {e | Function.Surjective (piZeroMap e)}
      (Hom.points z) := by
    have h := (hc (isEquivalence_points_incl z)).comp surjective_piZeroMap_δ_one
      surjective_piZeroMap_of_isInvertibleEdge V.property (pathReplacement z).property
      (Hom.points_proj _) (isAffineMorphismWith_pathReplacement_of_section hz hf)
    exact (congrArg Hom.points (pathReplacement.incl_proj z)) ▸ h
  have h := IsAffineMorphismWith.of_isPullback surjective_piZeroMap_δ_one
    surjective_piZeroMap_of_isInvertibleEdge V.property (Hom.points_proj (pathReplacement.proj s))
    hz' (isPullback_points_toPathReplacement z s).flip (pathReplacement.leftFibrations_points s)
  have hs : InfinityCat.IsEquivalence (Hom.points (fibreProduct.snd (𝟙 V) s)) :=
    isEquivalence_of_trivialFibration _ fun _ =>
      InfinityCat.pathFibreProduct.trivialFibrations_snd_id s.hom V.property _
        (MorphismProperty.monomorphisms.infer_property _)
  have h' := h.comp surjective_piZeroMap_δ_one surjective_piZeroMap_of_isInvertibleEdge
    U.property (pathReplacement s).property (Hom.points_proj _) (hc hs)
  exact (congrArg Hom.points (fibreProduct.toPathReplacement_snd z s)) ▸ h'

/-- **Local systems are closed** in the bundles with a connection with poles. -/
theorem isAffineMorphismWith_toOpenPole {H : Type u} [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) {P : PoleChart X} (hP : P.IsAdapted) {ι : Type (u + 1)}
    {u : ι → (P.bundleStack BG).points _⦋0⦌} (h : P.MeetsLocalSystems BG u)
    (hpolar : IsAffineMorphism (Hom.points (P.openForget BG u))) :
    IsAffineMorphismWith (P.openPole BG u).proj {e | Function.Surjective (piZeroMap e)}
      (Hom.points (toOpenPole h)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (localSystems X BG).property
  have := quasicategory_of_leftFibrations (P.openPole BG u).property
  have e : PoleChart.openToZeroLocus h ≫ fibreProduct.snd (P.openZero BG u) (P.openPolarPart BG u) =
      toOpenPole h := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (InfinityCat.pathFibreProduct.lift_projections _ _ (PoleChart.openRestrict_comm h)).2.1)
  have hf := isAffineMorphismWith_fibreProduct_snd (P.openZero_openForget BG u) hpolar
    (P.openPolarPart BG u)
  have he := isAffineMorphismWith_of_isEquivalence
    (S := {e | Function.Surjective (piZeroMap e)}) surjective_piZeroMap_δ_one
    surjective_piZeroMap_of_isInvertibleEdge (fibreProduct (P.openZero BG u)
      (P.openPolarPart BG u)).property
    (by rw [Hom.points_proj]; exact (localSystems X BG).property)
    (PoleChart.isEquivalence_openToZeroLocus h (PoleChart.isEquivalence_toZeroLocus hη hP))
  have h := he.comp surjective_piZeroMap_δ_one surjective_piZeroMap_of_isInvertibleEdge
    (P.openPole BG u).property (Prestack.fibreProduct _ _).property (Hom.points_proj _) hf
  exact (congrArg Hom.points e) ▸ h

end SatakeTheory.MainEquivalence
