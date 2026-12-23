import Canon.Lemmas.MainEquivalence.Families.Proofs.IdentityFamilies
import Canon.Lemmas.MainEquivalence.Families.Proofs.TransportedReadings
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PushedAction

/-!
# Colours are read as their kernels

A colour that acts on the bundles is a family of sheaves on the chains of its action, its kernel.
The family of tuples of automorphic sheaves in which this colour stands beside the module is read,
at the position of the colour, as the inverse images of the kernel.

## Main definitions and results

* `SatakeTheory.MainEquivalence.imagedAction`: chains with chosen images, as chains on the curve.
* `SatakeTheory.MainEquivalence.exists_read_iso_chainSheaves`: colours, read where they act.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.ModuleFibre (mapOperation colourAction chainProjection colourRestriction)
open SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)

/-- The chains with their images over an action, as chains on the curve. -/
abbrev imagedAction {n s : ℕ} (e : Fin (n + 1) → Fin s) :
    (imagedPrestack q hlift hfac (ModuleOperation.toOperation.obj
      (mapOperation (colourAction.{u + 1} n e)))).toBasedCategory ⥤ᵇ
        (labelsActionFibre L e).toBasedCategory :=
  ((imagedMap (hlift' := exists_isHomLift_of_leftFibrations hG)
    (hfac' := existsUnique_factor_of_leftFibrations hG) hF _).comp
      (forgetImages _ _ _ _)).comp (chainProjection hG _)

/-- **The sheaf of a colour where it acts** is the inverse image of its kernel. -/
theorem exists_read_iso_chainSheaves {n s : ℕ} (e : Fin (n + 1) → Fin s) {K : SSet.{u + 1}}
    {C : K ⟶ sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points)}
    {a : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (besideLabels.{u} n s))}
    {g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (besideLabels.{u} n s)) : SSet.{u + 1})}
    (hC : a ≫ colourRestriction χ hχ (besideLabels.{u} n s) = C ≫ (sectionsInto _ _).ι)
    (hg : g ≫ (fibre _ _).ι ≫ (globalAutomorphicFamily χ hχ).ι = a ≫ toFamily _ _ _ _)
    (h : ∀ {A B} (f : A ⟶ B), (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift
      ((RootTuple.operator _).map (𝟙 (RootTuple.single (toColourPart e))))
        ((mapHo (g ≫ (fibre _ _).ι)).map f)) :
    ∃ η : BaseChange.lift (RootTuple.operator _) _
          ((Functor.const _).obj (RootTuple.single (toColourPart e)))
            (mapHo (g ≫ (fibre _ _).ι)) h ⋙
        (ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) (isPullback_globalChains χ hχ)
          hF hA (globalAutomorphicFamily χ hχ).ι rfl).read _ ≅
        mapHo (C ≫ chainSheaves hG e) ⋙ toSheafColours _ ⋙
          colourPullback (deRhamMap (imagedAction hG hF e)) ⋙ sheafValues _,
      ∀ A, (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (η.hom.app A) := by
  let N := (C ≫ (sectionsInto _ _).ι) ≫ colourSheaves hG n s
  have hN : a ≫ valueAt (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (besideLabels.{u} n s)) (colourPosition.{u} n s) =
        N ≫ labelsSections hG n s :=
    (a ≫= valueAt_colourPosition hG n s).trans ((Category.assoc _ _ _).symm.trans
      (((Category.assoc _ _ _).symm.trans (hC =≫ _)) =≫ _))
  have h₁ := exists_read_iso_single (hlift := hlift) (hfac := hfac)
    (hlift' := exists_isHomLift_of_leftFibrations hG)
    (hfac' := existsUnique_factor_of_leftFibrations hG) hF (isPullback_globalChains χ hχ) hA
    (globalAutomorphicFamily χ hχ).ι rfl (toColourPart.{u} e) (g := g ≫ (fibre _ _).ι) hg
    (w := toFamily_condition a) (toFamily_imagedReading (isPullback_globalChains χ hχ)
      (ModuleFibre.leftFibrations_globalPoints hG) a hN) h
  let A := (imagedMap (hlift := hlift) (hfac := hfac)
      (hlift' := exists_isHomLift_of_leftFibrations hG)
      (hfac' := existsUnique_factor_of_leftFibrations hG) hF
        (ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)))).comp
    (forgetImages _ _ _ _)
  have h₂ : (imagedAction (hlift := hlift) (hfac := hfac) hG hF e).comp (labelsChainColour hG e) =
      imagedTransport hlift hfac (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) hF (toColourPart.{u} e) :=
    congrArg (fun T : (ModuleFibre.chainFibre hG (mapOperation (colourAction.{u + 1}
        n e))).toBasedCategory ⥤ᵇ _ => A.comp (T.comp (labelsTransport hG e)))
      (ModuleFibre.projection_comp_inclusion hG (mapOperation (colourAction.{u + 1} n e)))
  have h₃ : mapHo N ⋙ toSheafColours _ ⋙ colourPullback (deRhamMap (imagedTransport hlift hfac
        (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) hF
          (toColourPart.{u} e))) ⋙ sheafValues _ =
      mapHo (C ≫ chainSheaves hG e) ⋙ toSheafColours _ ⋙
        colourPullback (deRhamMap (imagedAction hG hF e)) ⋙ sheafValues _ := by
    rw [← h₂]
    exact (mapHo_underlyingPullback_sheafValues N _ _ (deRhamMap_comp_eq _ _)).symm
  exact h₃ ▸ h₁

end SatakeTheory.MainEquivalence

end
