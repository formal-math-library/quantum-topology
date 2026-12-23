import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PoleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.RegularOperators

/-!
# The crystals of operators with poles at a point of a projective curve

The coefficients at the point are a basis of the fibre of the crystals of operators with poles.  The
functions and the vector fields on the complement of the point act on these crystals.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_coef_poleCrystals`,
  `SatakeTheory.CoarseFunctor.isSpanning_coef_poleCrystals`: the coefficients.
* `SatakeTheory.CoarseFunctor.exists_hasOperator_poleCrystals_function`,
  `SatakeTheory.CoarseFunctor.exists_hasOperator_poleCrystals_field`: the operators.
-/

universe w u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat Opposite SSet LaurentSeries
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveColours monoidalPreadditiveColours linearColours monoidalLinearColours
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] [CharZero k]
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {X : (smoothSeparatedFiniteType k).FullSubcategory} {x : smoothPoint k ⟶ X}
  {z : point k ⟶ (schemePrestack X.obj).deRham} (hR : ExtendsReductionPoints E)
  (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom) [X.obj.left.IsSeparated]
  {W₀ W₁ : X.obj.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
  (hW : W₀ ⊔ W₁ = ⊤) (hx : ratPointImage x.hom ∈ W₁) {s : Γ(X.obj.left, W₁)}
  (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁)

section Spanning

variable {σ : Γ(X.obj.left, W₁) →+* PowerSeries k}
  {δ : ℕ → (𝟙_ _ ⟶ (colourOf hm E X ⋙ pullbackColourMap hm z).obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ _ σ s δ) (hσ : σ s = PowerSeries.X)

/-- **The coefficients are a basis** of the fibre. -/
theorem bijective_coef_poleCrystals (n : ℤ) (Q) :
    Function.Bijective fun (g : (pullbackColourMap hm z).obj
      ((poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).obj n) ⟶ Q) (i : ℕ) =>
        (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).coef n (i - n) ≫ g := by
  have := isIso_fibreColour_gluedSnd hm hR hz h₀ h₁ hx hs
  exact (Equiv.arrowCongr Equiv.ulift.{0} (Equiv.refl _)).bijective.comp
    (hδ.bijective_poleCoef h₀ h₁ hs.ge n Q)

/-- The coefficients are a spanning family. -/
theorem isSpanning_coef_poleCrystals (n : ℤ) :
    IsSpanning fun i : ℕ => (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).coef n (i - n) :=
  isSpanning_of_bijective (fun M =>
    have := preservesCoproducts_tensorRight M (ULift.{u} ℕ)
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) _)
    (bijective_coef_poleCrystals hR hz h₀ h₁ hW hx hs hδ hσ n)

end Spanning

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.obj.hom]
  [AlgebraicGeometry.IsIntegral X.obj.left]
  [IsDiscreteValuationRing (X.obj.left.presheaf.stalk (ratPointImage x.hom))]
  (hs' : IsUniformizerAt x.hom (X.obj.left.presheaf.germ W₁ _ hx s))
  {δ : ℕ → (𝟙_ _ ⟶ (colourOf hm E X ⋙ pullbackColourMap hm z).obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ _ (seriesAt hs') s δ) [Nonempty (W₀ ⊓ W₁ : X.obj.left.Opens)]
  (hW₀ : (W₀ : Set X.obj.left) = {ratPointImage x.hom}ᶜ)

include hW₀

/-- **Functions on the complement of the point** act on the crystals. -/
theorem exists_hasOperator_poleCrystals_function {f : k⸨X⸩}
    (hf : f ∈ regularExpansions hs' {ratPointImage x.hom}ᶜ) : ∃ e : ℕ,
    (∀ i < (-e : ℤ), f.coeff i = 0) ∧
      (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hs'.expansion_self).HasOperator
        (fun i j => f.coeff (i - j)) e :=
  have := isIso_fibreColour_gluedSnd hm hR hz h₀ h₁ hx hs
  hδ.exists_hasOperator_function h₀ h₁ hs hs' (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ
    hs'.expansion_self).exists_mul hW₀ hf

/-- **Vector fields on the complement of the point** act on the crystals. -/
theorem exists_hasOperator_poleCrystals_field {θ : k⸨X⸩}
    (hθ : ∀ b ∈ regularExpansions hs' {ratPointImage x.hom}ᶜ,
      θ * derivative k b ∈ regularExpansions hs' {ratPointImage x.hom}ᶜ) : ∃ e : ℕ,
    (∀ i < (1 - e : ℤ), θ.coeff i = 0) ∧
      (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hs'.expansion_self).HasOperator
        (fun i j => j * θ.coeff (i - j + 1)) e :=
  have := isIso_fibreColour_gluedSnd hm hR hz h₀ h₁ hx hs
  hδ.exists_hasOperator_field h₀ h₁ hs hs' (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ
    hs'.expansion_self).exists_mul hW₀ hθ

end SatakeTheory.CoarseFunctor
end
