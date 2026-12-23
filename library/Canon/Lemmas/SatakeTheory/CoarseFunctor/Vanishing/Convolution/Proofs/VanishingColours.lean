import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.KilledPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExchangedIntegrals

/-!
# Powers of maps of colours vanish on half-twisted crystals

Colours over one point act on half-twisted crystals.  If an iterate of the map between the actions
of two colours vanishes on the crystal `A`, then a tensor power of the map between their framed
sheaves vanishes on the maps to the sheaves on framed bundles that `A` defines.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.tensorPowMap_colour_comp_eq_zero`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory BraidRep
  InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_dgAlgebra

variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing G] [HopfAlgebra k G]
  [Algebra.FiniteType k G] [ConnectedSpace (PrimeSpectrum G)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k G))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {B : Prestack k} {S : representationFamily X B ⟶ (automorphicFamily k G X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X B)
    (automorphicFamily.proj k G X) S}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {t : newColours (representationFamily.proj X B) ⟶ representationFamily X B}
  (ht : t ≫ representationFamily.proj X B =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X B) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  (hI : IsIdentityOnTuples S) {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hB : IsPerfectArtinStack (localSystems X B))
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X B)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
  {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X B)} (hμ : Y.HasColourSections ht i μ)
  (hμ' : SSet.PreservesSmallColimits.{u} μ)
  {b : (QCoh (spreadPrestack X B (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS hG' b)
  {T : (QCoh (spreadPrestack X B (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L}
  {τ : StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b ⟶
    StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwisted L) T ⋙
      (Functor.whiskeringRight _ _ _).obj (hoHalfTwistedFst L _)}
  (hτ : ∀ A F, (hoHalfTwistedFst L _).IsUniversalArrowTo ((τ.app A).app F))
  {R : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} 0))) →
    HoHalfTwisted L ⥤ HoHalfTwisted L}
  (adj : ∀ C, (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
    (isStableCategory_halfTwisted L) T).obj C ⊣ R C)

include ht' hI hU hi hμ hμ' hb hτ hH hη hB

/-- **Powers of maps of colours vanish on half-twisted crystals** if iterates of the action on one
of them do. -/
theorem tensorPowMap_colour_comp_eq_zero (hG : HopfAlgebra.IsReductive k G)
    {x : (algebraPoints X).sections}
    {C C' : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} 0)))}
    (hC : factorsFiniteSums.{u} _ C) (hC' : factorsFiniteSums.{u} _ C') (α : C' ⟶ C) {n : ℕ}
    {y : HoHalfTwisted L} (hA : hoObj A = y) (hy : toIterate (unitMap adj α) y n = 0)
    {Z : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x)))}
    (hZ : FramedConvolution.tuplePushes x _ _ Z) {F : HoHalfTwisted L}
    (f : tensorPow ((framedColours _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H))) (Labels.{u} 0)).obj C) n ⊗ Z ⟶
        (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
          hoPull (framedToRan x η)).obj F) :
    tensorPowMap ((framedColours _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H))) (Labels.{u} 0)).map α) n ▷ Z ≫ f = 0 := by
  have hL := (leftFibrations_chains (k := k) (X := X) hG).1
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (ranSpread X B)) hμ'
  have : (R C').IsRightAdjoint := ⟨_, ⟨adj C'⟩⟩
  let : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  obtain ⟨θ, -, -, hθ⟩ := exists_tupleArrows (isCoCartesianFamily_moduleFamilyProj k) ht ht' hI hU
    hi Y hμ hb hτ adj hG (fun n : ℕ => Option (ULift.{u} (Fin (n + 1))))
  exact tensorPowMap_framedColours_comp_eq_zero hH hη hB (θ := θ C) (θ' := θ C')
    (ρ := conjugateEquiv (adj C) (adj C') ((StableHomotopy.map₂ (isStableCategory_qcoh _)
      (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) T).map α))
    (fun F j => hθ α j F) hC hC' (fun m =>
      (isColourAdjoint_of_colourSections hS hG' ht ht' hL hF hi Y hμ).map_iterateMap_colour_eq_zero
        hG hI hU hb hτ adj α hA hy m F) hZ f

end SatakeTheory.CoarseFunctor

end
