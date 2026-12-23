import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BaseChangeGluing
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationRoundTrip
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.ClosedSheaf
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LocalDuals
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.RegularSheaf

/-!
# Closed affines in smooth stacks

An affine scheme over a smooth Artin stack is closed if its base changes to the smooth affines over
the stack are closed subschemes. Then its structure sheaf, pushed forward to the stack, has a dual.

## Main result

* `SatakeTheory.CoarseFunctor.exists_exactPairing_of_surjective`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open Limits (pullback.fst)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The structure sheaf of a closed affine in a smooth stack has a dual.** -/
theorem exists_exactPairing_of_surjective {U V : Prestack k} (hV : IsArtinStack V)
    (hs : IsSmoothStack V) (f : U ⟶ V) {x : U.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hf : ∀ w : DiscretePoint V.proj, IsSmoothPoint V w.pt →
      ∃ (q : DiscretePoint (chartBaseChange w f).hom)
        (e : Edge (DiscretePoint.identity w).pt ((pullback.fst (chartMap V w.pt)
          (Hom.points (pathReplacement.proj f))).app _ q.pt)), IsStronglyInitial q.pt ∧
        Function.Surjective
          (DiscretePoint.hom (x := DiscretePoint.identity w) (y := q.map _ rfl) e).hom)
    {R : ColoursQCoh hm U ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm f ⊣ R) :
    ∃ P, Nonempty (ExactPairing (R.obj (𝟙_ _)) P) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory U.obj.left := quasicategory_of_leftFibrations U.property
  have : Quasicategory V.obj.left := quasicategory_of_leftFibrations V.property
  have : Quasicategory (pathFibreProduct (𝟙 V.obj) f.hom).left :=
    quasicategory_of_leftFibrations (pathReplacement f).property
  let p := pathReplacement.proj f
  let ι := pathReplacement.incl f
  have hp : leftFibrations (Hom.points p) := pathReplacement.leftFibrations_points f
  have ha : IsAffineMorphism (Hom.points p) := isAffineMorphism_points_of_dgPointsMap _
    (Prestack.isAffineMorphism_pathReplacement_proj f (isEquivalence_toAnimated k) hV.2.1 ⟨x, hx⟩)
  obtain ⟨S, adjS, -⟩ := exists_affineProjection hm p hp ha
  let I := pullbackColourMap hm ι
  have hι : InfinityCat.IsEquivalence (Hom.points ι) := isEquivalence_section_of_rlp
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom V.property)
    (congrArg Hom.points (pathReplacement.incl_snd f))
  have : I.IsEquivalence := isEquivalence_pullbackColourMap hm ι hι
  have eι : ι ≫ p = f := pathReplacement.incl_proj f
  let a : pullbackColourMap hm f ⊣ I.inv ⋙ S :=
    (adjS.comp I.asEquivalence.toAdjunction).ofNatIsoLeft
      (pullbackColourMapComp hm ι p ≪≫ eqToIso (by rw [eι]))
  let i : R.obj (𝟙_ _) ≅ S.obj (𝟙_ _) := (adj.rightAdjointUniq a).app _ ≪≫
    S.mapIso (I.inv.mapIso (Functor.Monoidal.εIso I) ≪≫ (I.asEquivalence.unitIso.app _).symm)
  obtain ⟨P, ⟨_⟩⟩ := exists_exactPairing_of_smoothPoints (N := S.obj (𝟙_ _)) hV hs fun w hw => by
    obtain ⟨q, e, hq, he⟩ := hf w hw
    let t := Prestack.pointSlice.toBase V w.pt
    let g := strictPullback.fst t p hp
    have hsq := (strictPullback.isPullback_points t p hp).flip
    have hg : leftFibrations (Hom.points g) :=
      MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp
    have hga : IsAffineMorphism (Hom.points g) := ha.of_isPullback_over hp V.property
      (by rw [Hom.points_proj t]; exact (Prestack.pointSlice V w.pt).property) hsq
    obtain ⟨Γ, adjΓ, -⟩ := exists_affineProjection hm g hg hga
    obtain ⟨j⟩ := nonempty_pullback_pushforward_iso p hp ha adjS t
      (strictPullback.condition t p hp).symm hsq adjΓ
    have : Algebra.Smooth k (DiscretePoint.identity w).R := DiscretePoint.algebra_smooth hs w hw
    let x₀ : DiscretePoint (Prestack.pointSlice V w.pt).proj := DiscretePoint.identity w
    let q₀ : DiscretePoint (strictPullback t p hp).proj := q
    generalize hφ : DiscretePoint.hom (y := q.map _ rfl) e = φ at he
    have hφ' : DiscretePoint.hom (x := x₀) (y := q₀.map _ (Hom.points_proj g)) e = φ := hφ
    obtain ⟨P, ⟨_⟩⟩ := exists_exactPairing_of_isStronglyInitial g (x := x₀)
      (HomInitial.isStronglyInitial_identity w.pt) (q := q₀) hq e (hφ' ▸ he) adjΓ
    exact ⟨P, ⟨exactPairingCongrLeft j⟩⟩
  exact ⟨P, ⟨exactPairingCongrLeft i⟩⟩

end SatakeTheory.CoarseFunctor
