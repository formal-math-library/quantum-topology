import Canon.Lemmas.MainEquivalence.Reducible.IsomorphicDuals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ActingRepresentations
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LanglandsReadings
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReadWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RepresentationWords
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ColouredMaps
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.DualLabels
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.EmbeddedModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.BunGeneration

/-!
# Words and half-twisted crystals

Representations of the dual group act on half-twisted crystals by their duals, and so do words of
them.  A Langlands functor reads the values of these words on local systems.  Let `e` be its left
adjoint.  The maps from the products of `e B` with the crystal of a word to these values are the
maps from the values of `e` at the products of `B` with the word.

## Main results

* `SatakeTheory.MainEquivalence.exists_wordActions`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral ClassicalLanglands LanglandsTheory SatakeTheory.CoarseFunctor
  Function _root_.MainEquivalence
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]
  (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hη : IsClassifyingStack k Hd η)
  (hL : IsDetLine L) {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)} (x : point k ⟶ schemeDeRham X)
  {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] (K : 𝒱 ⥤ FDComod.{u, u} k Hd)

include hG hGd hη hL hS hc hc' in
/-- **Words of representations and half-twisted crystals.** -/
theorem exists_wordActions [K.Monoidal] {G : _} (hR : IsRealisation η G) {V : 𝒱 ⥤ sheafColours BG}
    [V.Monoidal] (i : K ⋙ hR.sheaves ≅ V) [NatTrans.IsMonoidal i.hom] (V₀ : 𝒱)
    (adj : ofSheafColours _ ⋙ e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ⋙ toSheafColours _) :
    let V₁ := (colourPullback (evaluationAt x BG)).obj (V.obj V₀)
    let S₁ := StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ⋙ toSheafColours _
    let e₁ := ofSheafColours (localSystems X BG) ⋙ e
    ∃ (W W' : HoHalfTwisted L ⥤ HoHalfTwisted L) (adjW : W ⊣ W') (w : W ⋙ S₁ ≅ S₁ ⋙ tensorLeft V₁)
      (s : tensorLeft V₁ ⋙ e₁ ≅ e₁ ⋙ W)
      (D : WordValues (LabelWord x 𝒱) (LabelWord.mul V₀).obj W' (squareRootGerbe L).deRham),
      IsDualAction hS x (K.obj V₀) W' ∧
      (∀ Z, _ ◁ adj.unit.app Z ≫ w.inv.app _ = adj.unit.app _ ≫ S₁.map (s.hom.app Z)) ∧
      -- the values
      IsWordValue x K hS D ∧ (∀ a, ∃ (Y : Prestack k) (c : Y ⟶ D.tuples a), IsPerfectCover c) ∧
      (∀ a T, vanishingValues X L ⊥ _ ((D.value a).obj T)) ∧
      ∀ B : sheafColours (localSystems X BG),
        let G := LabelWord.multiples (x := x) V B
        let μ (a) := s.inv.app _ ≫ e₁.map (LabelWord.mulMultiples V B V₀ a).hom
        (∃ φ : (D.maps (𝟙 _) ((halfTwistedSheaf L).obj (e₁.obj B))).Map
            (WordMaps.ofSheaves e₁ G adjW μ), ∀ a T, Bijective (φ.app (a := a) (T := T))) ∧
        ∀ {A : sheafColours (localSystems X BG)} (_ : e₁ ⋙ S₁ ≅ tensorRight A),
          ∃ ω : ∀ a, S₁.obj (e₁.obj (G.obj a)) ≅ G.obj a ⊗ A,
            (∀ {a b} (i : a ⟶ b),
              S₁.map (e₁.map (G.map i)) ≫ (ω b).hom = (ω a).hom ≫ G.map i ▷ A) ∧
            ∀ a, S₁.map (μ a) ≫ (ω _).hom = w.hom.app _ ≫ _ ◁ (ω a).hom ≫ (α_ _ _ _).inv ≫
              (LabelWord.mulMultiples V B V₀ a).hom ▷ A := by
  have : Algebra.Smooth k Hd := hGd.1
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  -- the map of families
  obtain ⟨j, -, hj⟩ := Tori.exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  rw [← SatakeTheory.fromSheaves_eq] at hj
  obtain ⟨-, χ, hχ, i', hi, Φ, hΦ, hcc, hcolim, hcol, hF⟩ :=
    exists_plainMap_of_hasLanglandsLaws hG hS hLS hc' hj
  obtain ⟨hr, hC⟩ := leftFibrations_chains (X := X) hG
  have hl := hC L χ hχ
  obtain ⟨hF'⟩ := nonempty_colouredFunctor (isCoCartesianFibration_satakeFamily hχ hS.1 hl hr
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ)) hΦ hcc hcol
  obtain ⟨x₀⟩ := Tori.nonempty_curvePoint X
  -- the words
  obtain ⟨V', _, ⟨d⟩⟩ := exists_dualPairing (K ⋙ hR.sheaves) fun U => by
    obtain ⟨q⟩ := FDComod.nonempty_hasRightDual (K.obj U)
    let _ : ExactPairing (K.obj U)ᘁ (K.obj U) := BraidedCategory.exactPairing_swap _ _
    exact ⟨_, ⟨Functor.Monoidal.mapExactPairing hR.sheaves (K.obj U)ᘁ (K.obj U)⟩⟩
  obtain ⟨W', hW', ⟨A₀⟩⟩ := exists_isDualAction_pointWords (hχ := hχ) (hG := hl) hG hη hS x d V₀
  obtain ⟨A, -⟩ := A₀.exists_crystalWords hG
    (satakeRead (hχ := hχ) hG (isCoCartesianFamily_moduleFamilyProj k) hS.1)
  obtain ⟨S₁, m, hm, ⟨γ⟩⟩ := A.embedding.exists_comp_module hG hS hj hi hΦ hcc hcolim hcol hF hl
    (hm := isCoCartesianFamily_moduleFamilyProj k) x₀
  obtain ⟨W, adjW, w, w', s, hs, hw, hw'⟩ :=
    A.toPointWords.exists_adjointAction (hS := hS) hG (d.ofIso i) hF' hm γ adj
  have hV (U : 𝒱ᵒᵖ) : ∃ A, Nonempty (ExactPairing (V'.obj U) A) := ⟨_, ⟨d.exact U.unop⟩⟩
  -- the functor has a right adjoint
  obtain ⟨_, hT⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L).1
  have := (isStableCategory_qcoh (localSystems X BG)).quasicategory
  have : (StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).IsLeftAdjoint :=
    isLeftAdjoint_hoFunctor_map hT hLS.2.1.isPresentable hc
  have : (toSheafColours (localSystems X BG)).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  let q := (toSheafColours (localSystems X BG)).asEquivalence
  let adjR := (Adjunction.ofIsLeftAdjoint (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)).comp q.toAdjunction
  let adj₀ : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c :=
    ((q.toAdjunction.comp adj).ofNatIsoLeft
      (Functor.isoWhiskerRight q.unitIso.symm e)).ofNatIsoRight
        (Functor.isoWhiskerLeft _ q.unitIso.symm)
  -- the values
  let D := A.modules.values (splitProd X (squareRootGerbe L))
  have hD : IsWordValue x K hS D := .of_crystalWords hG χ hχ hl G hR V' d A
  have hcov (a) : ∃ (Y : Prestack k) (c : Y ⟶ D.tuples a), IsPerfectCover c :=
    exists_isPerfectCover_pointTuples X a.length
  have hbot (a T) : vanishingValues X L ⊥ _ ((D.value a).obj T) :=
    A.modules.vanishingValues_bot (fun n => (crystalsAtStartIso L n).symm) a T
  refine ⟨W, W', adjW, w, s, D, hW', hs, hD, hcov, hbot, fun B => ?_⟩
  obtain ⟨Ψ, hΨ, hΨ'⟩ := A.exists_systemReading hG hη hLS hL hS hS.2.1 hc adj₀ hi hΦ hcc hcolim hcol
    hF' hj hF hV hm γ adj adjR w' hw' B
  exact ⟨LabelWord.exists_map_multiples (d.ofIso i) V₀ adj adjW w s hs w' hw Ψ hΨ, fun ν =>
    LabelWord.exists_iso_multiples (d.ofIso i) V₀ adj adjR adjW w s hs w' hw Ψ hΨ hΨ' (ν.app B)⟩

end SatakeTheory.MainEquivalence

end
