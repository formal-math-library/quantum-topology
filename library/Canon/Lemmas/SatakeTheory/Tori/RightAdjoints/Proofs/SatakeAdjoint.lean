import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadPresentable
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ColourPoints
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OfHeckeFamily
import Canon.Lemmas.SatakeTheory.Tori.Orbit.RepresentationPairs
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SatakeColimits
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SmallMappingSpaces

/-!
# Acting with a Satake functor on one module has a right adjoint

The sheaves on a spread classifying stack are the colours of Hecke kind with some labels in one
cluster.  They form a presentable ∞-category and act on an object of the automorphic family by a
functor that preserves small colimits, to an ∞-category with small mapping spaces.  So the functor
has a right adjoint, and the objects over the module without labels have orbit embeddings.

See more: Lurie, *Higher topos theory*, Corollary 5.5.2.9.

## Main results

* `SatakeTheory.exists_rightAdjoint_heckeMap`
* `SatakeTheory.nonempty_orbitEmbedding_satakeFamily`
-/

noncomputable section

universe v u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory
  LanglandsStatement.HeckeActionOperad

namespace SatakeTheory

/-- **A functor out of a presentable ∞-category that preserves small colimits** has a right adjoint
if its target is equivalent to an ∞-category with small mapping spaces. -/
theorem exists_rightAdjoint_of_preservesSmallColimits {C D E : SSet.{u}} [Quasicategory C]
    [Quasicategory D] (hC : InfinityCat.IsPresentable.{v} C) (hE : HasSmallFillers.{v} E)
    {e : D ⟶ E} (he : IsEquivalence e) {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{v} F) :
    ∃ G : (⟨D, ‹_›⟩ : SSet.QCat.{u}) ⟶ ⟨C, ‹_›⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk F) G) := by
  have := he.2.1
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects
    (ObjectProperty.homMk (F ≫ e) : (⟨C, ‹_›⟩ : SSet.QCat.{u}) ⟶ ⟨E, ‹_›⟩)
    fun d => exists_isStronglyFinal_overObjects hC hE (F ≫ e)
      ((preservesSmallColimits_iff _).1
        (PresentableObj.preservesSmallColimits_comp hF he.preservesSmallColimits)) d
  exact exists_rightAdjoint_of_equivalence (C := ⟨C, ‹_›⟩) (D := ⟨D, ‹_›⟩) (ObjectProperty.homMk F)
    adj (ΦC := 𝟙 _) (ΦD := ObjectProperty.homMk e) (isEquivalence_of_isIso (𝟙 _)) he
    ((congrArg (AreNaturallyEquivalent _) (Category.id_comp _)).mpr (areNaturallyEquivalent_refl _))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : HopfAlgebra.IsReductive k Hd)
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG) (automorphicFamily.proj k H X)
    S)

include hH hHd hη hS

/-- **Acting with the sources of a Satake functor on one module has a right adjoint.** -/
theorem exists_rightAdjoint_heckeMap (m : ℕ)
    (y : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject 0)) : SSet.{u + 1}) _⦋0⦌)
    (s : (fibre (representationFamily.proj X BG) (nerveEquiv.symm (heckeObject m).points) :
        SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (heckeObject m)))
    (F : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (heckeObject m)) : SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject 0)))
    (T : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (heckeObject m)) : SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (m + 1))))
    (hF : IsAssociatedFunctor (satakeFamily.proj hχ S)
      (nerve.edgeMk (ModuleFibre.forgetColours (heckeObject m).points 0)) F)
    (hT : IsAssociatedFunctor (satakeFamily.proj hχ S) (nerve.edgeMk (heckeMap m)) T)
    (hs : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (s ≫ (fibre (satakeFamily.proj hχ S) _).ι ≫ pullback.snd _ S) (fibre _ _).ι)
    (hy : AreNaturallyEquivalent (s ≫ F) (SSet.const y)) :
    ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _) (G : (⟨_, h₂⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h₁⟩),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (s ≫ T)) G) := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  replace hG := hG L χ hχ
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have := hA.1
  have := hQ.1
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1
  have h₁ := quasicategory_fibre (representationFamily.proj X BG)
    (nerveEquiv.symm (heckeObject.{u + 1} m).points)
  have h₂ := quasicategory_fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm (moduleObject.{u + 1} (m + 1)))
  have hc : SSet.PreservesSmallColimits.{u} (s ≫ T) :=
    ModuleFibre.preservesSmallColimits_of_sources hS hL hG hA (P := (heckeObject m).points) (s := 0)
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) (r := ⟨0, Nat.one_pos⟩) rfl
      (f := heckeMap m) rfl (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG _ _)
      hs (y := y) ((carries_comp hF s).of_target hy) (carries_comp hT s)
  have hE := isEquivalence_fromSpreadSheaves X BG m
  let I : SurjectionIndex.{u} := ULift.up ⟨RanTuples.Labels m⟩
  have := hE.1
  have := hE.2.1
  have : Quasicategory ((spreadSheaves X BG).obj I) := hE.1
  have hR := hE.isPresentable_iff.1 (LanglandsSpectral.isPresentable_spreadSheaves X hη hHd I)
  obtain ⟨hN, hM, G, hG₁, hG₂⟩ := ModuleFibre.isEquivalence_crystalsToFibre hG (m + 1)
  have hGe : IsEquivalence G := ⟨hM, hN, _, hG₂.symm, hG₁.symm⟩
  have := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
    (Y := moduleObject (m + 1)) rfl
  have he := (isEquivalence_of_isIso (ModuleFibre.forgetSource hχ S (moduleObject (m + 1)))).comp
    hGe
  exact ⟨h₁, h₂, exists_rightAdjoint_of_preservesSmallColimits hR
    (hasSmallFillers_halfTwistedProd hH L _) he hc⟩

/-- **The objects of the family over the sources of a Satake functor have orbit embeddings.** -/
theorem nonempty_orbitEmbedding_satakeFamily
    (y : (fibre (pullback.snd (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke.{u + 1}))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (OrbitEmbedding
      (pullback.snd (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke.{u + 1}))
      (representationFamily.proj X BG) (pullback.fst _ _ ≫ pullback.snd _ S) y) := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  replace hG := hG L χ hχ
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  exact nonempty_orbitEmbedding_plainPart (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG)
    (satakeFamily_colours_proj hχ hS) (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA)
    (fun f hs hact hl => identifiesFibre_satakeFamily hχ hS hG hL hA
      (identifiesFibre_forgetting hχ hG hL hA f hs hact hl))
    (exists_isEquivalence_lift_representations X BG)
    (exists_rightAdjoint_heckeMap hH hχ hHd hη hS) y

end SatakeTheory

end
