import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.AdjointActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ActionPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CouniversalActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.RepresentationSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TupleActions
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Actions of colours over pairs of tuples

Half-twisted crystals on the stack of torsors are acted on by colours.  A colour with labels acts by
an integral functor, whose right adjoint is couniversal over the tuples with further labels.  Near
the entries of tuples these arrows do not depend on the order of the entries, and they are natural
in the colour.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tupleArrows`: the couniversal arrows.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  LanglandsSpectral.RankOne
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- The sheaves of half-twisted crystals near all finite subsets, with their tensor product. -/
abbrev subsetSheaf (μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)) :
    HoHalfTwisted L ⥤ ColoursQCoh hm ((spreads X BG).obj (.ofKind ⊤)) :=
  StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
    toColours hm _ ⋙ (colourPullbacks hm).map (allSpreadIso X BG).hom

variable (X BG) in
/-- Sheaves on tuples, as sheaves near the entries of tuples. -/
abbrev tupleColours (m : ℕ) :
    StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} m))) ⥤
      ColoursQCoh hm ((spreads X BG).obj (.tuples X (Labels.{u} m))) :=
  toColours hm _ ⋙ (colourPullbacks hm).map (tuplesSpreadIso X BG (Labels.{u} m)).hom

variable {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  (ht : t ≫ representationFamily.proj X BG =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {η₀ : classifyingPoints k Hd ⟶ BG.obj}
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η₀))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
  {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)} (hμ : Y.HasColourSections ht i μ)
  {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hb : IsColourValue hS hG b)
  {T : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L}
  {η : StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b ⟶
    StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwisted L) T ⋙
      (Functor.whiskeringRight _ _ _).obj (hoHalfTwistedFst L _)}
  (hη : ∀ A F, (hoHalfTwistedFst L _).IsUniversalArrowTo ((η.app A).app F))
  {R : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} m))) →
    HoHalfTwisted L ⥤ HoHalfTwisted L}
  (adj : ∀ C, (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
    (isStableCategory_halfTwisted L) T).obj C ⊣ R C)

include ht' hI hU hi hμ hb hη in
/-- **Couniversal arrows over pairs of tuples** for the actions of colours on half-twisted
crystals. -/
theorem exists_tupleArrows (hH : HopfAlgebra.IsReductive k H) {κ : Type*} (J : κ → Type u)
    [∀ i, Finite (J i)] [∀ i, Nonempty (J i)] :
    ∃ θ : ∀ C, TupleArrows hm BG J (subsetSheaf hm μ) ((tupleColours X BG hm m).obj C) (R C),
      (∀ C, (θ C).IsSymmetric) ∧
      (∀ {C C'} (s : Equiv.Perm (Labels.{u} m)) f F,
        ∃ ρ, (θ C).IsCompatibleWith (θ C') s (F := F) f ρ) ∧
      ∀ {C C'} (f : C ⟶ C') (i : κ) (F : HoHalfTwisted L),
        _ ◁ ((colourPullbacks hm).map _).map (((colourPullbacks hm).map _).map
            ((subsetSheaf hm μ).map ((conjugateEquiv (adj C') (adj C) ((StableHomotopy.map₂
              (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
                (isStableCategory_halfTwisted L) T).map f)).app F))) ≫ (θ C).arrow i F =
          ((colourPullbacks hm).map _).map ((tupleColours X BG hm m).map f) ▷ _ ≫
            (θ C').arrow i F := by
  -- the families
  have hL := (leftFibrations_chains (k := k) (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hq.1
  have := hr.1
  have : Quasicategory (representationFamily X BG) := quasicategory_of_innerFibration
    (representationFamily.proj X BG)
  have hc := isColouring_mapHo hq hr (plainPart_colours (satakeFamily_colours_proj hχ hS))
    (isCoCartesianEdge_plainPart_colours hQ
      (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
    fun X => exists_value_satakeFamily hχ hS hG hL hA X.toModule (fun _ => rfl)
      Function.bijective_id _
  have : Quasicategory (plainPart (satakeFamily.proj hχ S)) := quasicategory_of_innerFibration
    (plainProj (satakeFamily.proj hχ S))
  have hB := keepsLifts_mapHo hr Y.beside_comp Y.isCoCartesianEdge_beside
  obtain ⟨β, hβ⟩ := Y.exists_besideColours
  have hP := splitsColours_representationFamily X BG
  -- the sheaves
  obtain ⟨V, hV⟩ := Y.exists_sheafEvaluation hq hr (comp_fibre_ι i)
    (Y.areNaturallyEquivalentOver_labelledSheaves ht ht' i hμ)
  obtain ⟨K, e, he, hK⟩ := exists_sheafColours hm X BG
  have hK := hK μ
  rw [← hV] at hK
  obtain ⟨ν, hν, hν'⟩ := hK
  -- the actions
  let Q : NewLabels.{u + 1} 0 := ⟨m, Fin.elim0⟩
  obtain ⟨W, τ, γ, ω, hτ, hγ, hω, hu⟩ := exists_actionPairs hL hA hi Q hb hη V
  let γ' := γ ≪≫ Functor.isoWhiskerLeft (CategoryTheory.Prod.fst _ _) (e Q).symm
  have hγ' (Z) : (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (NewLabels.colour.obj Q)) (γ'.hom.app Z) :=
    (hγ Z).comp_right_id
      (@IsHomLift.lift_id_inv _ _ _ _ _ _ _ _ ((e Q).app Z.1) (he Q Z.1))
  obtain ⟨A, hA₁, hA₂, hA₃⟩ := exists_actionArrows hτ hγ' hω hu adj hc
  have hA₄ (C F) := isCouniversal_of_isUniversal (hS := hS) (hG := hG) hH hI hU hi _ (hA₁ C F)
  exact exists_tupleArrows_of_actions hc hB β hβ hP K (N := StableHomotopy.map
    (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙ toColours hm _) ν hν hν'
    (toColours hm _) A hA₁ hA₄ hA₂ _ hA₃ J

end SatakeTheory.CoarseFunctor

end
