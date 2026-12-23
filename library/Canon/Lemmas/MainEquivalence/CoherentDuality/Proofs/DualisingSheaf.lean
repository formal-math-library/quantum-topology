import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourSquare
import Canon.Lemmas.MainEquivalence.CoherentDuality.BaseChange
import Canon.Lemmas.MainEquivalence.CoherentDuality.SectionDual
import Canon.Lemmas.MainEquivalence.CoherentDuality.Proofs.SwappedCone
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ClosedApproximation

/-!
# Dualising sheaves of zero loci

Let `z : W ⟶ V` be an affine section of a map of perfect stacks, such that the pushforward of the
structure sheaf has a dual, and let `i : L ⟶ Y` be the base change of `z` along a map `Y ⟶ V`.  Then
the pushforward of the structure sheaf along `i` has a dual, and the right adjoint of pushforward
sends objects with duals to objects with duals.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.4, 5.1.

## Main results

* `SatakeTheory.MainEquivalence.isLeftAdjoint_pullbackColourMap`
* `SatakeTheory.MainEquivalence.isLeftAdjoint_pushforward`
* `SatakeTheory.MainEquivalence.exists_exactPairing_zeroLocus`
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
  SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {L W V Y : Prestack k}

/-- **Pullback along an affine map has a right adjoint.** -/
theorem isLeftAdjoint_pullbackColourMap {f : W ⟶ V} (hf : IsAffineMorphism (Hom.points f)) :
    (pullbackColourMap hm f).IsLeftAdjoint := by
  obtain ⟨R, a, -⟩ := exists_adjunction_of_isAffineMorphism hf
  let E := toColours hm W
  let E' := toColours hm V
  let i : E'.inv ⋙ hoPull f ⋙ E ≅ pullbackColourMap hm f :=
    Functor.isoWhiskerLeft _ (toColoursPull hm f) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E'.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _
  exact ⟨_, ⟨(E'.asEquivalence.symm.toAdjunction.comp
    (a.comp E.asEquivalence.toAdjunction)).ofNatIsoLeft i⟩⟩

/-- **Pushforward along a map of perfect stacks has a right adjoint.** -/
theorem isLeftAdjoint_pushforward (hW : IsPerfectArtinStack W) (hV : IsPerfectArtinStack V)
    {f : W ⟶ V} {S : ColoursQCoh hm W ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm f ⊣ S) :
    S.IsLeftAdjoint := by
  have := locallySmallColours hm hV
  have := locallySmallColours hm hW
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  obtain ⟨J, x, hx, hdet⟩ := exists_dualisable_generators hm hW
  obtain ⟨J', x', hx', hdet'⟩ := exists_dualisable_generators hm hV
  have h (j) (n : ℤ) : factorsFiniteSums.{u} (ColoursQCoh hm V) ((x' j)⟦n⟧) := by
    obtain ⟨P, ⟨_⟩⟩ := hx' j n
    exact factorsFiniteSums_of_exactPairing hV _ P
  have (I : Type u) : PreservesColimitsOfShape (Discrete I) S :=
    preservesCoproducts_of_compact adj (fun i : J' × ℤ => (x' i.1)⟦i.2⟧)
      (fun i n => ⟨⟨i.1, i.2 + n⟩, ⟨(shiftFunctorAdd _ i.2 n).app _⟩⟩)
      (fun Z hZ => hdet' Z fun i n => hZ ⟨i, n⟩) (fun i => h _ _) (fun i => by
        obtain ⟨P, ⟨_⟩⟩ := hx' i.1 i.2
        let _ := Functor.Monoidal.mapExactPairing (pullbackColourMap hm f) ((x' i.1)⟦i.2⟧) P
        exact factorsFiniteSums_of_exactPairing hW _ ((pullbackColourMap hm f).obj P)) I
  refine Triangulated.isLeftAdjoint_of_compact_generators x (fun j => ?_) hdet
  obtain ⟨P, ⟨_⟩⟩ := hx j 0
  exact (factorsFiniteSums.{u} _).prop_of_iso ((shiftFunctorZero _ ℤ).app _)
    (factorsFiniteSums_of_exactPairing hW _ P)

/-- **Zero loci.**  The pushforward of the structure sheaf has a dual, and the right adjoint of
pushforward sends objects with duals to objects with duals. -/
theorem exists_exactPairing_zeroLocus (hW : IsPerfectArtinStack W) (hV : IsPerfectArtinStack V)
    {z : W ⟶ V} (hz : IsAffineMorphism (Hom.points z)) {q : V ⟶ W} (hq : z ≫ q = 𝟙 W)
    {R : ColoursQCoh hm W ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm z ⊣ R)
    {d : ColoursQCoh hm V} [ExactPairing (R.obj (𝟙_ _)) d] {p : Y ⟶ V} {i : L ⟶ Y} {g : L ⟶ W}
    (w : g.hom ≫ z.hom = i.hom ≫ p.hom)
    (hL : InfinityCat.IsEquivalence (pathFibreProduct.lift g.hom i.hom w).left)
    {F : ColoursQCoh hm L ⥤ ColoursQCoh hm Y} (adjF : pullbackColourMap hm i ⊣ F)
    {G : ColoursQCoh hm Y ⥤ ColoursQCoh hm L} (adjG : F ⊣ G) :
    (∃ P, Nonempty (ExactPairing (F.obj (𝟙_ _)) P)) ∧
      ∀ K K', ∀ _ : ExactPairing K K', ∃ Q, Nonempty (ExactPairing (G.obj K) Q) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base V
  have := pointSlice.quasicategory_base W
  have : Quasicategory (pathFibreProduct (𝟙 V.obj) z.hom).left :=
    quasicategory_of_leftFibrations (pathReplacement z).property
  let π := pathReplacement.proj z
  let ι := pathReplacement.incl z
  have hπ : leftFibrations (Hom.points π) := pathReplacement.leftFibrations_points z
  have ha : IsAffineMorphism (Hom.points π) := isAffineMorphism_points_of_dgPointsMap _
    ((isAffineMorphism_pathReplacement_iff z).2 hz)
  obtain ⟨S, adjS, hS⟩ := exists_affineProjection hm π hπ ha
  -- pullback to the section and to its path replacement
  let I := pullbackColourMap hm ι
  have hι : InfinityCat.IsEquivalence (Hom.points ι) := isEquivalence_section_of_rlp
    (pathFibreProduct.trivialFibrations_snd_id z.hom V.property)
    (congrArg Hom.points (pathReplacement.incl_snd z))
  have : I.IsEquivalence := isEquivalence_pullbackColourMap hm ι hι
  have eι : ι ≫ π = z := pathReplacement.incl_proj z
  let a : pullbackColourMap hm π ⋙ I ≅ pullbackColourMap hm z :=
    pullbackColourMapComp hm ι π ≪≫ eqToIso (by rw [eι])
  let j : R.obj (𝟙_ _) ≅ S.obj (𝟙_ _) :=
    (adj.rightAdjointUniq ((adjS.comp I.asEquivalence.toAdjunction).ofNatIsoLeft a)).app _ ≪≫
      S.mapIso (I.inv.mapIso (Functor.Monoidal.εIso I) ≪≫ (I.asEquivalence.unitIso.app _).symm)
  let _ : ExactPairing (S.obj (𝟙_ _)) d := exactPairingCongrLeft j.symm
  have := isLeftAdjoint_pushforward (isPerfectArtinStack_of_equivalence ι hι hW) hV adjS
  let adjS' := Adjunction.ofIsLeftAdjoint S
  obtain ⟨σ⟩ := nonempty_pullbackColourMap_section (hq := hm) hq
  have : HasCoproductsOfShape ℕ (ColoursQCoh hm (pathReplacement z)) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have := Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts
    (C := ColoursQCoh hm (pathReplacement z))
  let s := I ⋙ pullbackColourMap hm q
  let τ : s ⋙ pullbackColourMap hm π ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft (s ⋙ pullbackColourMap hm π) I.asEquivalence.unitIso ≪≫
      Functor.isoWhiskerLeft s (Functor.isoWhiskerRight a I.inv) ≪≫
      Functor.isoWhiskerLeft I (Functor.isoWhiskerRight σ I.inv) ≪≫ I.asEquivalence.unitIso.symm
  obtain ⟨Q, ⟨_⟩⟩ := exists_exactPairing_of_section adjS adjS' τ (fun X => hS X _) d
  -- base change
  let T := fibreProduct p z
  let π' := fibreProduct.fst p z
  have sq := isPullback_points_toPathReplacement p z
  have hπ' : leftFibrations (Hom.points π') :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq hπ
  have ha' : IsAffineMorphism (Hom.points π') := ha.of_isPullback_over hπ V.property
    (by rw [Hom.points_proj p]; exact Y.property) sq
  obtain ⟨e, _, -, he⟩ := exists_baseChangeSquare hm π hπ ha p
    (fibreProduct.toPathReplacement_proj p z) sq
  obtain ⟨Γ, adjΓ, hΓ⟩ := exists_affineProjection hm π' hπ' ha'
  let l : L ⟶ T := ObjectProperty.homMk (pathFibreProduct.lift i.hom g.hom w.symm)
  have hl : InfinityCat.IsEquivalence (Hom.points l) :=
    pathFibreProduct.isEquivalence_lift_symm L.property W.property Y.property V.property w hL
  have el : l ≫ π' = i := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (pathFibreProduct.lift_projections i.hom g.hom w.symm).1)
  let Λ := pullbackColourMap hm l
  have : Λ.IsEquivalence := isEquivalence_pullbackColourMap hm l hl
  let b : pullbackColourMap hm π' ⋙ Λ ≅ pullbackColourMap hm i :=
    pullbackColourMapComp hm l π' ≪≫ eqToIso (by rw [el])
  let φ : Λ ⋙ F ≅ Γ := Functor.isoWhiskerLeft Λ (adjF.rightAdjointUniq
    ((adjΓ.comp Λ.asEquivalence.toAdjunction).ofNatIsoLeft b)) ≪≫
      Functor.isoWhiskerRight Λ.asEquivalence.unitIso.symm Γ
  let adjΓ' : Γ ⊣ G ⋙ Λ.inv := (Λ.asEquivalence.toAdjunction.comp adjG).ofNatIsoLeft φ
  have := reflectsIsomorphisms_pushforward ha' adjΓ
  have h₁ := he adjS adjΓ
  have h₂ (X) := hS X (𝟙_ _)
  have h₃ (x c) := hΓ x ((pullbackColourMap hm (fibreProduct.toPathReplacement p z)).obj c)
  obtain ⟨c⟩ := nonempty_iso_dualising_of_baseChange adjS adjΓ e.hom adjS' adjΓ' (d := d)
  let B := pullbackColourMap hm (fibreProduct.toPathReplacement p z)
  let _ := Functor.Monoidal.mapExactPairing (pullbackColourMap hm p) (S.obj (𝟙_ _)) d
  let f : F.obj (𝟙_ _) ≅ (pullbackColourMap hm p).obj (S.obj (𝟙_ _)) :=
    F.mapIso (Functor.Monoidal.εIso Λ) ≪≫ φ.app (𝟙_ _) ≪≫
      Γ.mapIso (Functor.Monoidal.εIso B) ≪≫ (asIso (adjS.exchangeMap adjΓ e.hom (𝟙_ _))).symm
  refine ⟨⟨(pullbackColourMap hm p).obj d, ⟨exactPairingCongrLeft f⟩⟩, fun K K' _ => ?_⟩
  let _ := Functor.Monoidal.mapExactPairing B (S.rightAdjoint.obj (𝟙_ _)) Q
  let _ : ExactPairing (Λ.inv.obj (G.obj (𝟙_ _))) (B.obj Q) := exactPairingCongrLeft c
  let _ := Functor.Monoidal.mapExactPairing Λ (Λ.inv.obj (G.obj (𝟙_ _))) (B.obj Q)
  let c' : G.obj (𝟙_ _) ≅ Λ.obj (Λ.inv.obj (G.obj (𝟙_ _))) :=
    (Λ.asEquivalence.counitIso.app _).symm
  exact exists_exactPairing_rightAdjoint adjF adjG ⟨Λ.obj (B.obj Q), ⟨exactPairingCongrLeft c'⟩⟩
    K K'

end SatakeTheory.MainEquivalence

end
