import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.NonzeroProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Products of sections on quotients of integral affine schemes

Let a connected reductive group `Γ` act on an integral affine scheme `C`.  Products of sections of
representations on the quotient `C/Γ` are zero only if one of the factors is.

## Main results

* `CategoryTheory.tensorHom_ne_zero_of_exactPairing`: products of elements of objects with duals.
* `MainEquivalence.IsAffineQuotient.product_ne_zero`: products of sections on `C/Γ`.
-/

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations HopfAlgebra

noncomputable section

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- An element of an object with a dual gives a map from the dual to the unit. -/
theorem ExactPairing.comp_evaluation_ne_zero {X X' : C} [ExactPairing X X'] {κ : 𝟙_ C ⟶ X}
    (hκ : κ ≠ 0) : X' ◁ κ ≫ ε_ X X' ≠ 0 := by
  intro h
  have h₁ : η_ X X' ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ X ◁ (X' ◁ κ ≫ ε_ X X') = 0 := by simp [h]
  rw [whiskerLeft_comp, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ExactPairing.evaluation_coevaluation] at h₁
  refine hκ ?_
  simpa using h₁

variable [BraidedCategory C]

/-- **Products of elements of objects with duals** are not zero if those of maps from the duals to
the unit are not. -/
theorem tensorHom_ne_zero_of_exactPairing {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']
    (h : ∀ {a : X' ⟶ 𝟙_ C} {b : Y' ⟶ 𝟙_ C}, a ≠ 0 → b ≠ 0 → a ⊗ₘ b ≠ 0) {κ : 𝟙_ C ⟶ X}
    (hκ : κ ≠ 0) {κ' : 𝟙_ C ⟶ Y} (hκ' : κ' ≠ 0) : κ ⊗ₘ κ' ≠ 0 := by
  intro h₀
  refine h (a := (ρ_ X').inv ≫ X' ◁ κ ≫ ε_ X X') (b := (ρ_ Y').inv ≫ Y' ◁ κ' ≫ ε_ Y Y') ?_ ?_ ?_
  · simpa using ExactPairing.comp_evaluation_ne_zero hκ
  · simpa using ExactPairing.comp_evaluation_ne_zero hκ'
  · have h₁ : (X' ◁ κ) ⊗ₘ (Y' ◁ κ') = 0 := by
      simpa [h₀] using tensorμ_natural (𝟙 X') κ (𝟙 Y') κ' =≫ tensorδ _ _ _ _
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, h₁]
    simp

end CategoryTheory

namespace MainEquivalence

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} [IsAlgClosed k]

/-- **Products of sections are not zero** on the quotient of an integral affine scheme. -/
theorem IsAffineQuotient.product_ne_zero {B R : Type u} [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] [ConnectedSpace (PrimeSpectrum B)] [CommRing R] [Algebra k R]
    [IsDomain R] {Y Z : Prestack k} {θ : classifyingPoints k B ⟶ Y.obj} (hB : IsReductive k B)
    (hθ : IsClassifyingStack k B θ) {c : AffineCoaction k B R}
    {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ Y}
    (hf : IsAffineQuotient θ c ζ f) {V U : FDComod.{u, u} k B} {O E : ColoursQCoh hm Y}
    (hO : IsRepresentationClass θ (degreeZero V) (toSkeleton O))
    (hE : IsRepresentationClass θ (degreeZero U) (toSkeleton E))
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O} (hκ : κ ≠ 0)
    {κ' : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E} (hκ' : κ' ≠ 0) :
    (λ_ _).inv ≫ (κ ⊗ₘ κ') ≫ μ (pullbackColourMap hm f) O E ≠ 0 := by
  let F := pullbackColourMap hm f
  have key {V : FDComod.{u, u} k B} {O : ColoursQCoh hm Y}
      (hO : IsRepresentationClass θ (degreeZero V) (toSkeleton O)) :
      ∃ o o' : ColoursQCoh hm Y, Nonempty (ExactPairing o o') ∧ Nonempty (o ≅ O) ∧
        toSkeleton (F.obj o') ∈ Tori.connectiveClasses Z := by
    obtain ⟨-, o, o', p, ho, ho'⟩ := mem_bundleClasses_of_isRepresentationClass hθ hO
    refine ⟨o, o', p, CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ho, ?_⟩
    rw [toSkeleton_pullbackColourMap]
    exact Tori.pullbackClass_mem_connectiveClasses f ho'
  obtain ⟨o, o', ⟨p⟩, ⟨i⟩, ho⟩ := key hO
  obtain ⟨d, d', ⟨p'⟩, ⟨j⟩, hd⟩ := key hE
  let _ := Functor.Monoidal.mapExactPairing F o o'
  let _ := Functor.Monoidal.mapExactPairing F d d'
  intro h
  have h₀ : κ ⊗ₘ κ' = 0 := by
    rw [← cancel_epi (λ_ _).inv, ← cancel_mono (μ F O E)]
    simpa using h
  refine tensorHom_ne_zero_of_exactPairing (X := F.obj o) (X' := F.obj o') (Y := F.obj d)
    (Y' := F.obj d') (fun ha hb => hf.tensorHom_ne_zero hθ hB ho hd ha hb)
      (κ := κ ≫ F.map i.inv) (κ' := κ' ≫ F.map j.inv) ?_ ?_ ?_
  · simpa using hκ
  · simpa using hκ'
  · rw [← tensorHom_comp_tensorHom, h₀, Limits.zero_comp]

end MainEquivalence

end
