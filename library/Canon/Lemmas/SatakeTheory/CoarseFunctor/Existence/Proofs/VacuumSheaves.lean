import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.ImageOfSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactValues

/-!
# Sheaves over the Ran space from half-twisted crystals

Let `A` be a half-twisted crystal on the stack of bundles.  A half-twisted crystal `F` has a sheaf
over the Ran space such that, over tuples of points, the maps from a colour `K` to it are the maps
from the value of `K` on `A` to the pullback of `F`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsColourAdjoint`: the functor that takes `F` to this sheaf.
* `SatakeTheory.CoarseFunctor.isColourAdjoint_of_colourSections`: the sheaf with the sections of
  colours of `F`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- **The functor from half-twisted crystals `F` to sheaves over the Ran space** that is right
adjoint to the action of colours on `A`: over tuples of points, maps from a colour `K` to the sheaf
of `F` are maps from the value of `K` on `A` to the pullback of `F`. -/
def IsColourAdjoint (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
    (μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)) : Prop :=
  ∀ (m : ℕ) (b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))),
    IsColourValue hS hG b → ∃ R : (halfTwistedProd L (pointsStack X (Labels.{u} m)) :
        SSet.{u + 1}) ⟶ QCoh (spreadPrestack X BG (Labels.{u} m)),
      Nonempty ((hoFunctor.map (lift (𝟙 _) (SSet.const A) ≫ b)).toFunctor ⊣
        (hoFunctor.map R).toFunctor) ∧
      AreNaturallyEquivalent (μ ≫ underlyingPullback (spreadRange X BG (Labels.{u} m)))
        (halfTwistedFst L _ ≫ R)

variable {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  (ht : t ≫ representationFamily.proj X BG =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))

include ht' hL hA hi in
/-- **The sheaves with the sections of colours of half-twisted crystals** are right adjoint to the
action of colours. -/
theorem isColourAdjoint_of_colourSections {μ : (halfTwisted L : SSet.{u + 1}) ⟶
      QCoh (ranSpread X BG)}
    (hμ : Y.HasColourSections ht i μ) : IsColourAdjoint hS hG A μ := by
  intro m b hb
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ
  have := hq.1
  obtain ⟨M, hM, hM', hM₀⟩ := exists_newModuleCrystals hS hG hL hA hi Y.toColourEmbedding m
  obtain ⟨V, hV, hV'⟩ := exists_newColours_of_spreadSheaves X BG (Fin.elim0 : Fin 0 → Fin (m + 1))
  obtain ⟨R, ⟨a⟩, h⟩ := Y.exists_adjoint_ranSheaves ht ht' i hμ hV hV'
  have hT : AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const A) ≫ b) ≫ M)
      (V ≫ InfinityCat.fibreMap Y.orbit Y.orbit_comp _) := by
    obtain ⟨E, hE, hE₀, h₀⟩ := hb.exists_orbit hL hA hi Y hV'
    have e : M ≫ E = crystalsToFibre hG (m + 1) := (cancel_mono (fibre _ _).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (M ≫ ·) hE₀).trans hM'))
    have := hE.1
    have := hE.2.1
    exact hE.cancel_right ((congrArg (AreNaturallyEquivalent · _) ((congrArg (_ ≫ ·) e.symm).trans
      (Category.assoc _ M E).symm)).mp h₀.symm)
  have := hV.1
  have := hM.1
  have := hM.2.1
  refine ⟨M ≫ R, ?_, ?_⟩
  · have : (hoFunctor.map M).toFunctor.IsEquivalence := isEquivalence_hoFunctor_map hM
    obtain ⟨θ⟩ := hT.nonempty_iso_hoFunctor
    let E := (hoFunctor.map M).toFunctor.asEquivalence
    let T := (hoFunctor.map (lift (𝟙 _) (SSet.const A) ≫ b)).toFunctor
    have θ' : T ⋙ E.functor ≅ (hoFunctor.map (V ≫ InfinityCat.fibreMap Y.orbit
        Y.orbit_comp _)).toFunctor := eqToIso (by rw [hoFunctor.map_comp]; rfl) ≪≫ θ
    have b := (a.ofNatIsoLeft θ'.symm).comp E.symm.toAdjunction
    have e : (T ⋙ E.functor) ⋙ E.inverse ≅ T :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft T E.unitIso.symm ≪≫ T.rightUnitor
    exact ⟨(b.ofNatIsoLeft e).ofNatIsoRight
      (eqToIso (congrArg (fun f => f.toFunctor) (hoFunctor.map_comp M R)).symm)⟩
  · exact h.trans ((congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _)
      (Category.assoc _ _ _)).mp (hM₀.comp_right R))

end SatakeTheory.CoarseFunctor

end
