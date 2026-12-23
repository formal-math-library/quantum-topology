import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.CollidedColours
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.GluedChains
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.GluedEnds
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.JoinedSheaves
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.JoinedValues

/-!
# Products of representations at glued modifications

Let the kernel of a representation be the product of a sheaf `l` on the curve and a crystal with the
windows of a dominant cocharacter `κ`.  The Hecke colour of a power of the representation has, at a
modification that is glued by `κ` at the labels, the product of the pullbacks of `l` along them for
its value, smooth locally and up to the degree.

## Main result

* `MainEquivalence.agreeLocally_satake`: the values at glued modifications.
-/

noncomputable section

universe w u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry HopfAlgebra DerivedGeometry
  InfinityCat LanglandsStatement LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  schemePrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack hiding deRhamMap
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity Label Reaches heckeInputs)
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel SatakeTheory.LocalHecke
open SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.Tori
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

/-- The labels of a join of steps with one label each have multiplicity one. -/
theorem setMultiplicity_ownLabel (n : ℕ) (i : Fin (n + 1)) :
    setMultiplicity (ownLabel n) (heckeInputs (joinOperation.{u} n)) i = 1 := by
  classical
  have hi : i ∈ heckeInputs (joinOperation.{u} n) := ⟨rfl, rfl⟩
  refine (finsum_eq_single _ i fun a ha => ?_).trans ((finsum_eq_if).trans ?_)
  · exact (finsum_congr fun _ => if_neg (Ne.symm ha)).trans finsum_zero
  · rw [if_pos hi]
    exact if_pos rfl

attribute [local instance high] containsZero_isQuasicoherentDModule
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)} (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {κ : Λ →+ ℤ}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]
  {A : Type u} [CommRing A] [HopfAlgebra k A] {BG : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hE hloc hpull hE₀ in
/-- **The value of a product of representations** at a modification glued by the cocharacter. -/
theorem agreeLocally_satake (hκ : T.IsDominant κ)
    (hJ : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {U : FDComod.{u, u} k A} {l : SheafClasses (LanglandsStatement.schemeDeRham X)}
    (hU : IsKernelUpTo hL η S U l J) {c : SheafClasses BG}
    (hc : IsRepresentationClass η (degreeZero U) c) {n : ℕ}
    {N : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hN : sheafClass N = spreadClass X fun _ => c) {s : ℕ} {e : Fin (n + 1) → Fin s}
    {a : (labelsActionFibre L e).obj} (ha : IsGluedBy T κ ((labelsModification L e).obj a))
    [Algebra.Smooth k ((labelsActionFibre L e).p.obj a)] :
    AgreeLocally (pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj a)))
        (pullbackClass (chainsIso hL _).hom (valueClass hL hS N)))
      (∏ i, weightValue T κ l (labelPoint hL i ((labelsChainDisc hL hG e).obj a))) := by
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have hq' := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have := LanglandsSpectral.quasicategory_moduleBase k
  have := hq'.1
  have : Quasicategory (representationFamily X BG) :=
    quasicategory_of_innerFibration (representationFamily.proj X BG)
  have : Quasicategory (automorphicFamily k H X : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hk := keepsAt_of_preservesValuesAndColimits hq' hA hS
  obtain ⟨V, hV⟩ : ∃ V : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌,
    sheafClass V = pullbackClass (entryValue X BG ⟨0⟩) c := exists_sheafClass_eq _
  obtain ⟨x, θ, hθ, hx⟩ := exists_joinSteps_of_prod (N := N) (V := fun _ => V) (hN.trans (by
    refine Fintype.prod_equiv Equiv.ulift _ _ fun i => ?_
    rw [hV, pullbackClass_pullbackClass, spreadDiagonal_entryValue]
    rfl))
  have hv := isStandardEnd_of_isGluedBy hL hG (he := reaches_ownLabel n)
    (setMultiplicity_ownLabel n) ha
  have : Algebra.Smooth k ((localFibre hL (outputPart (joinOperation.{u} n))).p.obj
      ((labelsChainDisc hL hG e).obj a)) := by
    have h : Algebra.Smooth k ((localFibre hL (identity (heckeColour.{u} n))).p.obj
      ((labelsChainDisc hL hG e).obj a)) := (labelsChainDisc hL hG e).w_obj a ▸ inferInstance
    exact h
  have h₁ := hk _ _ _ hθ
  have h₃ := pullbackClass_valueClass hL hS hU (isGivenByRepresentation_ofComodule hc hV)
  refine agreeLocally_join hH 𝒜 F hσ hE hloc hpull hE₀ hA hκ hJ h₁
    (@IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ h₁.toIsHomLift) _ (fun j => ?_) hv
  obtain ⟨χ, hχ⟩ := hx j
  exact ⟨_, _, twistedIndex_value hS _, hk _ _ _ hχ, h₃⟩

end MainEquivalence

end
