import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CouniversalAdjoints
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ModuleReadings
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PointIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemModules
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.DualLabels
import Canon.Lemmas.SatakeTheory.Unique.Representations.OutputSpaces

/-!
# The values of words under the Langlands functor

Words of labels act on the half-twisted crystals on the moduli of bundles.  Under the Langlands
functor, maps from exterior products of a crystal to the values of the words become maps from
exterior products of a sheaf on local systems to the values of the dual labels.  If the crystal is
the value of a left adjoint, they are the same maps after the unit, and if the value is that of a
right adjoint, they are the same maps after the counit.

## Main results

* `SatakeTheory.MainEquivalence.CrystalWords.exists_systemReading`: these maps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor LanglandsSpectral
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open MainEquivalence (LabelWord)
open Opposite (op)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.flat_hopfGroup
  Tori.locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  (hLS : IsPerfectArtinStack (localSystems X BG)) {L : StackLine (bunStack X (hopfGroup k H))}
  (hL : IsDetLine L) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P Pd η S) (hI : IsIdentityOnTuples S)
  -- the Langlands functor
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
  (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
    IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
  (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
  (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
    (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S))
  (hC : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    (indexFunctor (spectralFamily.proj X BG)) (mapHo (spectralFamily.keepColours X BG))
    (mapHo (Φ ≫ pullback.fst _ _)))
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
  (hF : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j))
  -- words
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  {V : 𝒱ᵒᵖ ⥤ sheafColours BG} [V.Monoidal] (hV : ∀ U, ∃ A, Nonempty (ExactPairing (V.obj U) A))
  {U : 𝒱} {W : HoHalfTwisted L ⥤ HoHalfTwisted L}
  (A : CrystalWords hS.1 hG x V U W
    (satakeRead hH (isCoCartesianFamily_moduleFamilyProj k) hS.1))
  -- their labels at `x`
  {x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {S₁ : HoHalfTwisted L ⥤ sheafColours (localSystemsWithTuples X BG (Labels.{u} 0))}
  {m : (A.embedding.functor ⋙ labelledModules hS.1 hG 1) ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
    S₁ ⋙ (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 1}
  (hm : ∀ T, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 1)) (m.hom.app T))

include hη hLS hL hI hc adj hi hΦ hcc hcolim hcol hC hj hF hV hm in
/-- **Maps to the values of words on bundles are maps to their values on local systems.** -/
theorem CrystalWords.exists_systemReading :
    let S' := StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ⋙ toSheafColours _
    let e' := ofSheafColours (localSystems X BG) ⋙ e
    ∀ (γ : S' ≅ S₁ ⋙ colourPullback (atPoint (localSystems X BG) A.tuple)) (adj₁ : e' ⊣ S')
      {R : sheafColours (localSystems X BG) ⥤ HoHalfTwisted L} (adjR : S' ⊣ R)
      (w' : W ⋙ S' ≅ S' ⋙ tensorLeft ((colourPullback (evaluationAt x BG)).obj (V.obj (op U))))
      (_ : hC.IsLabelValue hm A.words.labelValues γ
        (colourPullback_obj_of_comp_comp (atPoint_entryValue A.tuple_comp) (V.obj (op U))) w')
      (N : sheafColours (localSystems X BG)),
      ∃ Ψ : ((A.modules.values (splitProd X (squareRootGerbe L))).maps (𝟙 _)
          ((halfTwistedSheaf L).obj (e'.obj N))).Map
            (((LabelWord.systemValues x V U).maps (𝟙 _) (S'.obj (e'.obj N))).comap S' w'.inv),
        (∀ a T, Function.Bijective fun r =>
          (colourPullback (prod.fst _ (pointTuples X a.length))).map (adj₁.unit.app N) ▷ _ ≫
            Ψ.app (a := a) (T := T) r) ∧
        ∀ a Q, Function.Bijective fun r => ((LabelWord.systemValues x V U).maps (𝟙 _)
          (S'.obj (e'.obj N))).comp (Ψ.app (a := a) (T := R.obj Q) r) (adjR.counit.app Q) := by
  intro S' e' γ adj₁ R adjR w' hw' N
  obtain ⟨hx, hx'⟩ := isUniversallyLeftAdjointable_of_isProper x
  have := isRightAdjoint_prependPoint hx hx'
  obtain ⟨i₀, hi₀⟩ :=
    exists_iso_langlandsSheaves x₀ (isCoCartesianFamily_moduleFamilyProj k) hj hΦ hF
  -- the values on local systems
  obtain ⟨D, ε, κ, h₁, h₂⟩ := LabelWord.exists_valueReading (hasTuples_representationFamily X BG) hC
    A.words hm A.tuple_comp (prod.lift_fst _ _) (prod.lift_snd _ _) γ w' hw'
  -- the crystals of the words beside the module
  obtain ⟨hR, -⟩ := leftFibrations_chains (X := X) hH
  have hI₀ := isColouring_satakeFamily hχ hS.1 hG hR
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
  have hv : (indexFunctor (plainProj (satakeFamily.proj hχ S))).obj
      ((mapHo (i ≫ (fibre _ _).ι)).obj (e'.obj N)) = PlainOperator.moduleObject 0 :=
    Functor.congr_obj ((congrArg (· ⋙ indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo_comp i _)).trans (congrArg (mapHo i ⋙ ·) (indexFunctor_fibre _ _))) (e'.obj N)
  let y (a : LabelWord x 𝒱) := (nonempty_crystalPair (hm := isCoCartesianFamily_moduleFamilyProj k)
    (sheafFamily.pullback_proj (representationPoints X BG).hom rfl rfl) hI₀ (fullCrystal a) hv).some
  obtain ⟨Θ, hΘ⟩ := A.exists_fullMap x₀ hH hL hLS hI hc adj hi hΦ hcolim hC hi₀ ε adj₁ y
  refine BundleRead.WordModules.exists_reading hx hx' (dualOthers_toWordValues V U) κ Θ h₁
    (adj₁.unit.app N) (fun a T => (hΘ a T).1) (R := R.obj) (fun Q => adjR.counit.app Q)
      fun a Q => ?_
  obtain ⟨D₁, μ, j, hμ, hb⟩ := A.toPointWords.exists_couniversalWords hH hL hS hI hLS hc adj hi hΦ
    hcolim hC hη hcc hcol hj hF x₀ hi₀ hx hx' hV hm γ adjR Q
  obtain ⟨z, hz⟩ := h₂ a μ (adjR.counit.app Q) j hμ
  exact ⟨_, _, z, hz, (hΘ a (R.obj Q)).2 _ (hb a (ε.isHomLift_iso a (R.obj Q)) (y a))⟩

end SatakeTheory.MainEquivalence

end
