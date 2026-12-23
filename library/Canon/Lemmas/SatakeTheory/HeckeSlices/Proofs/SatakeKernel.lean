import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.PointColour
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.DualSatake

/-!
# The sheaves of the colours of irreducible representations

Under a Satake functor the colour of an irreducible representation is, on discs, the product of a
line bundle with a connection on the curve and a crystal with the windows of the highest weight.

## Main definition and results

* `SatakeTheory.HeckeSlices.HasWeightKernel`: the colour of a representation has the windows of a
  weight.
* `SatakeTheory.HeckeSlices.exists_hasWeightKernel`: each dominant weight is that of a representation.
* `SatakeTheory.HeckeSlices.exists_isDominant_hasWeightKernel`: each irreducible representation has a
  weight.
-/

universe w u

open ClassicalLanglands hiding schemePrestack
open CategoryTheory AlgebraicGeometry Limits Simplicial DerivedGeometry InfinityCat SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
  SatakeTheory.Tori SatakeTheory.OpenWindow SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass sheafClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.HeckeSlices

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section Disc

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)]
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- **The sheaf of a colour on discs** is the crystal of the half-twisted sheaf over one step. -/
theorem sheafClass_discSheaf {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hM : M.1 = ⟨_, v₀, hv₀⟩)
    (hx : (twistedIndex k H X).obj (HomotopyCategory.mk M) = steps 1) :
    sheafClass (discSheaf hL hv₀) = sheafClass ((stepCrystals hL).obj ⟨_, hx⟩).as.as := by
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  have e := objectClass_section (P := halfTwistedObjects k H X)
    (leftFibrations_localPoints hL) isClosedUnderEquivalences_isHalfTwisted hv₀ hM hx
    (alone (heckeColour.{u} 0))
  have e' := sheafClass_fibreSheaf_positionPart (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) hv₀ (alone (heckeColour.{u} 0)) (leaves_singlePart _)
  have h : HeckeAction.fibreSheaf (hlift := exists_isHomLift_of_leftFibrations hL)
      (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
      (leftFibrations_localPoints hL) hv₀ (colourPart.{u} 0) (leaves_singlePart _) =
        discSheaf hL hv₀ :=
    HeckeAction.sheaf_ext ((Hecke.sectionMap_pulledSheaf hv₀ _ _ _ _).trans
      (sectionMap_discSheaf hL hv₀).symm)
  exact (congrArg sheafClass h).symm.trans (e'.trans ((congrArg (pullbackClass _) e.symm).trans
    (sheafClass_stepCrystals hL ⟨_, hx⟩).symm))

end Disc

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  (hH : HopfAlgebra.IsReductive k H) (hA : HopfAlgebra.IsReductive k A)
  (θ : CanonicalSquareRoot X.hom) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]

/-- **The colour of a representation has the windows of a weight**, up to a line bundle with a
connection on the curve. -/
def HasWeightKernel (O : RepresentationSheaf X η) (l : Λ →+ ℤ) : Prop :=
  ∃ (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) (ρ : MatrixRealisation k H) (hρ : IsSelfDual ρ)
    (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      HoCrystals (schemePrestack Y.obj)),
    AreComparisons E ∧ ∀ v₀ hv₀,
      ((fibreMap S hS.1.choose _).app _ ((fromSpreadSheaves X W 0).app _ O.1)).1.1 =
        ⟨_, v₀, hv₀⟩ →
      ∃ (C C' : HoCrystals (schemePrestack X))
        (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))),
        sheafClass C.as.as * sheafClass C'.as.as = 1 ∧
        sheafClass (discSheaf hL hv₀) =
          pullbackClass (deRhamMap (stepPoint hL)) (sheafClass C.as.as) * sheafClass J.as.as ∧
        ∀ (V : X.left.Opens) (s : Γ(X.left, V)) (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s),
          HasWeightWindows hV hs hH 𝒜 F hL P.toBorelTorus hρ E J l

include hA θ hdual hη

private theorem exists_weights : ∃ T : FDComod.{u, u} k A → (Λ →+ ℤ) → Prop,
    (∀ l, P.toBorelTorus.IsDominant l → ∃ V, T V l) ∧
    (∀ V, Simple V → ∃ l, P.toBorelTorus.IsDominant l ∧ T V l) ∧
    ∀ {V l} {c : SheafClasses W} {O : RepresentationSheaf X η}, T V l →
      IsRepresentationClass η (degreeZero V) c →
      sheafClass O.1 = pullbackClass (entryValue X W ⟨0⟩) c → HasWeightKernel.{w} hH hL hS O l := by
  have := hA.1
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)
  have := hA₀.1
  obtain ⟨𝒜, F, ρ, hρ, E, L, C, R, G, hC, hE, hLE, hR, hG, key⟩ :=
    (exists_isSatakeMap_and_values.{w} hH hA θ hdual hη hL).2
  obtain ⟨m, -, hm⟩ := (key hS.hasSatakeValues).2
  refine ⟨fun V l => Simple V ∧ ρ.IsIntersectionCohomologySystem P.toBorelTorus l (C.obj V),
    fun l hl => exists_simple_isIntersectionCohomologySystem hH C hl, fun V hV => ?_,
    fun {V l c O} ⟨hV, hl⟩ hc hO => ⟨𝒜, F, ρ, hρ, E, hE, fun v₀ hv₀ h => ?_⟩⟩
  · have := (BraidRep.simple_map_iff C V).2 hV
    obtain ⟨l, hl, hl'⟩ := MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple hH
      P.toBorelTorus ρ (C.obj V)
    exact ⟨l, hl, hV, hl'⟩
  obtain ⟨v, hv, hv'⟩ := hR V
  obtain ⟨i, hi⟩ := hG V
  obtain ⟨K, hK⟩ := Prestack.exists_sheafClass_eq (m V).val.1
  obtain ⟨K', hK'⟩ := Prestack.exists_sheafClass_eq (m V).inv.1
  refine ⟨hoObj K, hoObj K', (stepCrystals hL).obj (G.toFiber.obj V),
    (congrArg₂ (· * ·) hK hK').trans (congrArg Subtype.val (m V).val_inv), ?_,
    fun U s hU hs => (hasWeightWindows_rootedCrystals hU hs hH 𝒜 F hL P.toBorelTorus L hρ hl
      hLE).of_iso (nonempty_stepCrystals_iso _ i hi).some.symm⟩
  have hT : mapHo S ⋙ twistedIndex k H X = indexFunctor (representationFamily.proj X W) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hS.1.choose)
  obtain ⟨e, he⟩ := exists_iso_of_isGivenByRepresentation hη
    (isGivenByRepresentation_ofComodule hc hO) hv'
  have hz := twistedIndex_app_eq hS.1.choose hv
  have he' := Hecke.isHomLift_map hT he
  have hy := @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ he'
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  have h₁ := objectClass_eq_of_iso (P := halfTwistedObjects k H X) (leftFibrations_localPoints hL)
    isClosedUnderEquivalences_isHalfTwisted hy hz ((mapHo S).mapIso e) he'
    (alone (heckeColour.{u} 0))
  have h₂ : LocalHecke.stepClass hL ⟨_, hy⟩ = pullbackClass (kindCurve hL true) (m V).val.1 *
      LocalHecke.stepClass hL (G.toFiber.obj V) := h₁.trans (hm V hV v hv hz)
  have h₃ := (sheafClass_discSheaf hL hv₀ h hy).trans ((stepClass_eq_mul_iff hL).1 h₂)
  rw [← hK] at h₃
  exact h₃

/-- **Each dominant weight** is that of a representation. -/
theorem exists_hasWeightKernel {l : Λ →+ ℤ} (hl : P.toBorelTorus.IsDominant l) :
    ∃ O : RepresentationSheaf X η, HasWeightKernel.{w} hH hL hS O l := by
  obtain ⟨T, hT, -, h⟩ := exists_weights.{w} hH hA θ hdual hη hL hS
  obtain ⟨V, hV⟩ := hT l hl
  have := hA.1
  obtain ⟨χ, hχ, -⟩ := exists_representationClass hη
  obtain ⟨M, hM⟩ := Prestack.exists_sheafClass_eq
    (pullbackClass (entryValue X W (⟨0⟩ : RanTuples.Labels.{u} 0)) (χ V))
  exact ⟨⟨M, V, χ V, hχ V, hM⟩, h hV (hχ V) hM⟩

/-- **Each irreducible representation** has a dominant weight. -/
theorem exists_isDominant_hasWeightKernel {O : RepresentationSheaf X η} {V : FDComod.{u, u} k A}
    {c : SheafClasses W} (hV : Simple V) (hc : IsRepresentationClass η (degreeZero V) c)
    (hO : sheafClass O.1 = pullbackClass (entryValue X W ⟨0⟩) c) :
    ∃ l, P.toBorelTorus.IsDominant l ∧ HasWeightKernel.{w} hH hL hS O l := by
  obtain ⟨T, -, hT, h⟩ := exists_weights.{w} hH hA θ hdual hη hL hS
  obtain ⟨l, hl, hl'⟩ := hT V hV
  exact ⟨l, hl, h hl' hc hO⟩

end SatakeTheory.HeckeSlices

end
