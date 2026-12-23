import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.DetectedArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExteriorFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelSquares
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledAdjoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.PartExteriors

/-!
# Colours commute with integrals over other labels

Let a colour act on half-twisted crystals on the bundles and, at more labels, on such crystals with
a tuple of points at the other labels.  Integrals over the tuples at the other labels are left
adjoint to pullback.  The action commutes with them: it keeps universal arrows to pullbacks, and the
couniversal arrows of the action on the bundles stay couniversal after pullback.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_map_action`: universal arrows.
* `SatakeTheory.CoarseFunctor.bijective_map_comp_action`: couniversal arrows.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Pullback along a map of labels preserves small colimits. -/
theorem preservesSmallColimits_labelPullback {k H : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))}
    (L : StackLine (bunStack X (hopfGroup k H))) {n t : ℕ} (φ : Fin n → Fin t) :
    SSet.PreservesSmallColimits.{u} (labelPullback L φ) :=
  preservesSmallColimits_negatedPullback (γ := prodNegCentre L _) (δ := prodNegCentre L _) _
    (prodNegCentre_mul_self L _) _

section Action

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {n r t : ℕ}
  (hH : HopfAlgebra.IsReductive k H) (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  {φ : Fin (n + 1) → Fin (t + 1)} {ψ : Fin (r + 1) → Fin (t + 1)}
  (hφψ : Function.Bijective (Sum.elim φ ψ))
  {C : (QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) _⦋0⦌}
  {a : (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} t))}
  (ha : IsAction χ hχ ψ (SSet.const C ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _)
    (labelPullback L φ ≫ crystalsToFibre hG (t + 1)) (a ≫ crystalsToFibre hG (t + 1)))
  {b : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} r))}
  (hb : IsAction χ hχ id (SSet.const C ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _)
    (halfTwistedFst L _ ≫ crystalsToFibre hG (r + 1)) (b ≫ crystalsToFibre hG (r + 1)))
  (α : hoHalfTwistedFst L (pointsStack X (Labels.{u} n)) ⋙
      StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) a ≅
    StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L _) b ⋙
      StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) (labelPullback L ψ))

include hH hI hU hφψ ha hb

set_option maxHeartbeats 400000 in
/-- **Colours keep universal arrows from exterior products** to half-twisted crystals on the
bundles. -/
theorem exists_isUniversalArrowTo_action (W : exteriorProducts L (Labels.{u} n)) :
    ∃ (M : HoHalfTwisted L) (η : W.1 ⟶ (hoHalfTwistedFst L _).obj M),
      (hoHalfTwistedFst L _).IsUniversalArrowTo η ∧
        (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
          (isStableCategory_halfTwistedProd L _) (labelPullback L ψ)).IsUniversalArrowTo
            ((StableHomotopy.map _ _ a).map η ≫ α.hom.app M) := by
  obtain ⟨W, F, V, hW⟩ := W
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let φ' (i : Labels.{u} n) : Labels.{u} t := ULift.up (φ i.down)
  let ψ' (i : Labels.{u} r) : Labels.{u} t := ULift.up (ψ i.down)
  have hφψ' : Function.Bijective (Sum.elim φ' ψ') := by
    refine (congrArg Function.Bijective (funext fun i => ?_)).mp ((Equiv.sumCongr Equiv.ulift
      Equiv.ulift).trans ((Equiv.ofBijective _ hφψ).trans Equiv.ulift.symm)).bijective
    cases i <;> rfl
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct (qcohMonoidal hm (squareRootGerbe L).deRham)
  obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (rootedTuples L (n + 1)).deRham)
  obtain ⟨T₂, hT₂⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (rootedTuples L (r + 1)).deRham)
  obtain ⟨T₃, hT₃⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (rootedTuples L (t + 1)).deRham)
  obtain ⟨E, hE⟩ := exists_exteriorCrystals hT₁ ((halfTwistedFst L _).app _ F) (𝟙 _)
  rw [Category.comp_id] at hE
  obtain ⟨y, hy⟩ := exists_constantCrystals hT₀ F
  obtain ⟨E', hE'⟩ := exists_exteriorCrystals hT₃ ((labelPullback L ψ).app _ (b.app _ F))
    (tuplesDiagonal X φ')
  obtain ⟨y', hy'⟩ := exists_exteriorCrystals hT₂ (b.app _ F) (toPoint _)
  rw [toPoint_ext (_ ≫ toPoint _) (toPoint _)] at hy'
  have e := areNaturallyEquivalent_comp_exteriorCrystals hS hG hL hA hI hU hb ha hT₁ hT₃ hE hE'
  have e' := areNaturallyEquivalent_comp_constantCrystals hS hG hL hA hI hU hb hT₀ hy hT₂ hy'
  have hP₀ := full_faithful_partColours (hS := isStableCategory_halfTwisted L) rfl
  have hP (ι : Type u) := full_faithful_partColours
    (hS := isStableCategory_halfTwistedProd L (pointsStack X ι)) rfl
  have := hP₀.1
  have := hP₀.2
  have (ι : Type u) := (hP ι).1
  have (ι : Type u) := (hP ι).2
  obtain ⟨_, hL'⟩ := (isPresentablySymmetricMonoidal_qcoh_gerbeBun hH X L).1
  obtain ⟨_, hR'⟩ := exists_isPresentable_qcoh_gerbe_prod hH L (Labels.{u} r)
  have : LocallySmall.{u} (sheafColours (squareRootGerbe L).deRham) :=
    locallySmallColours_of_isPresentable (hm := hm) hL'
  have : LocallySmall.{u} (sheafColours (rootedTuples L (r + 1)).deRham) :=
    locallySmallColours_of_isPresentable (hm := hm) hR'
  exact exists_isUniversalArrowTo_exteriorProduct
    (isPullback_bundlePart (X := X) (squareRootGerbe L)).flip
    (isPullback_tuplePart_of_bijective (squareRootGerbe L) hφψ') (halfTwistedFst_ι L _)
    (labelPullback_ι L ψ) α (M := F) hT₀ hT₁ hT₂ hT₃ hE hy hE' hy' e e' V
    (nonempty_iso_exteriorCrystals hT₁ hE V hW).some

/-- **Colours commute with integrals over other labels**: they keep couniversal arrows. -/
theorem bijective_map_comp_action {R : HoHalfTwisted L}
    {Y : HoHalfTwistedProd L (pointsStack X (Labels.{u} r))}
    {κ : (StableHomotopy.map _ (isStableCategory_halfTwistedProd L _) b).obj R ⟶ Y}
    (hκ : ∀ M, Function.Bijective fun g : M ⟶ R =>
      (StableHomotopy.map _ (isStableCategory_halfTwistedProd L _) b).map g ≫ κ)
    (N : HoHalfTwistedProd L (pointsStack X (Labels.{u} n))) :
    Function.Bijective fun f : N ⟶ (hoHalfTwistedFst L _).obj R =>
      (StableHomotopy.map _ _ a).map f ≫ α.hom.app R ≫ (StableHomotopy.map _
        (isStableCategory_halfTwistedProd L _) (labelPullback L ψ)).map κ := by
  obtain ⟨_, hP⟩ := exists_isPresentable_halfTwistedProd hH L (Labels.{u} n)
  have := isLeftAdjoint_map_halfTwistedProd hH (isStableCategory_halfTwistedProd L _) hP
    (preservesSmallColimits_of_isAction (hS := hS) hH (preservesSmallColimits_labelPullback L φ) ha)
  exact bijective_map_comp_of_detects α (isIso_of_bijective_exteriorProducts hH L _)
    (exists_isUniversalArrowTo_action hS hH hI hU hφψ ha hb α) hκ N

/-- **Colours commute with integrals over other labels**: they keep universal arrows. -/
theorem isUniversalArrowTo_map_action {N : HoHalfTwistedProd L (pointsStack X (Labels.{u} n))}
    {M : HoHalfTwisted L} {ζ : N ⟶ (hoHalfTwistedFst L _).obj M}
    (hζ : (hoHalfTwistedFst L _).IsUniversalArrowTo ζ) :
    (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwistedProd L _) (labelPullback L ψ)).IsUniversalArrowTo
        ((StableHomotopy.map _ _ a).map ζ ≫ α.hom.app M) := by
  obtain ⟨_, hP⟩ := exists_isPresentable_halfTwistedProd hH L (Labels.{u} n)
  have := isLeftAdjoint_map_halfTwistedProd hH (isStableCategory_halfTwistedProd L _) hP
    (preservesSmallColimits_of_isAction (hS := hS) hH (preservesSmallColimits_labelPullback L φ) ha)
  have := quasicategory_dgAlgebra k
  obtain ⟨_, hP'⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hH X L).1
  have := isLeftAdjoint_map_halfTwistedProd hH (isStableCategory_halfTwisted L) hP'
    (preservesSmallColimits_of_isAction (hS := hS) hH
      (preservesSmallColimits_halfTwistedFst L _) hb)
  exact isUniversalArrowTo_map_comp_of_detects α (isIso_of_bijective_exteriorProducts hH L _)
    (exists_isUniversalArrowTo_action hS hH hI hU hφψ ha hb α) hζ

end Action

end SatakeTheory.CoarseFunctor

end
