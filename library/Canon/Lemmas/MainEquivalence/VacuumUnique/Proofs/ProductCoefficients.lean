import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorFunctors
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProductBundles
import Canon.Lemmas.MainEquivalence.VacuumUnique.ProductDimension
import Canon.Lemmas.MainEquivalence.VacuumUnique.ProductPoints
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.BundleCharts
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.ChartRoots
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.ExponentialSums
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.ProductAtlases
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.ProductCharts

/-!
# The vacuum coefficient of a product of groups

The vacuum coefficients of the factors of a product of groups are maps from sheaves on charts of the
stacks of bundles.  The vacuum coefficient of the product is that of one factor after the maps from
the sheaf on the chart for the other factor.

## Main results

* `MainEquivalence.VacuumUnique.exists_productChart`: the product of two charts.
* `MainEquivalence.VacuumUnique.exists_productCharts`: the coefficient in two steps.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry InfinityCat ClassicalLanglands
  HopfAlgebra DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf toPoint point sheafPullback)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Frame SatakeTheory.MainEquivalence
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {X₁ X₂ X : Type u}
  [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂]
  [Module.Finite ℤ X₂] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P₁ : Pinning k H₁ X₁}
  {P₂ : Pinning k H₂ X₂} {P : Pinning k (H₁ ⊗[k] H₂) X} {j₁ : X₁ →+ X} {j₂ : X₂ →+ X}
  {θ : C.left.Modules} {L₁ : StackLine (bunStack C (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack C (hopfGroup k H₂))}
  {L : StackLine (bunStack C (hopfGroup k (H₁ ⊗[k] H₂)))}
  {F : ((bunStack C (hopfGroup k H₁)).prod (bunStack C (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
    (bunStack C (hopfGroup k (H₁ ⊗[k] H₂))).toBasedCategory}
  {coeff₁ : (halfTwisted L₁ : SSet.{u + 1}) ⟶ QCoh (point k)}
  {coeff₂ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ QCoh (point k)}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}

section Atlas

variable {E : SchemeTorsor P.toBorelTorus.torusGroup C}
  {E₁ : SchemeTorsor P₁.toBorelTorus.torusGroup C} {E₂ : SchemeTorsor P₂.toBorelTorus.torusGroup C}
  {χ : (bunUnipotentStack P.toBorelTorus C E).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  {χ₁ : (bunUnipotentStack P₁.toBorelTorus C E₁).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  {χ₂ : (bunUnipotentStack P₂.toBorelTorus C E₂).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  {V V₁ V₂ : ModuleCat.{u} k} [Module.Invertible k V] [Module.Invertible k V₁]
  [Module.Invertible k V₂]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus C E) V).tensor
    (StackLine.constant _ V)) (L.pullback (bunUnipotentToBunGroup P.toBorelTorus C E)))
  (i₁ : StackLine.Iso ((StackLine.constant (bunUnipotentStack P₁.toBorelTorus C E₁) V₁).tensor
    (StackLine.constant _ V₁)) (L₁.pullback (bunUnipotentToBunGroup P₁.toBorelTorus C E₁)))
  (i₂ : StackLine.Iso ((StackLine.constant (bunUnipotentStack P₂.toBorelTorus C E₂) V₂).tensor
    (StackLine.constant _ V₂)) (L₂.pullback (bunUnipotentToBunGroup P₂.toBorelTorus C E₂)))
  {e e₁ e₂ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

omit [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)] in
/-- **The chart of a product** is the product of the charts of the factors. -/
theorem exists_productChart [Algebra.FiniteType k (H₁ ⊗[k] H₂)]
    [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))] (h : IsReductive k (H₁ ⊗[k] H₂))
    (M : ProductAtlas χ χ₁ χ₂) (φ : StackLine.Iso
      ((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _))) (L.pullback F))
    (hF : BasedFunctor.id _ ⟶ (bundlePair H₁ H₂ C).comp F) (he : IsExponentialCrystal e)
    (he₁ : IsExponentialCrystal e₁) (he₂ : IsExponentialCrystal e₂) {n₁ n₂ : ℕ}
    (σ₁ : MvPolynomial (Fin n₁) k ≃ₐ[k] M.left.borel.algebra)
    (σ₂ : MvPolynomial (Fin n₂) k ≃ₐ[k] M.right.borel.algebra) {d₁ d₂ : ℤ}
    (hc : IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback
      (deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus C E) i)))
        ((underlyingPullback (deRhamMap χ)).app _ e) (d₁ + d₂) coeff)
    {y₁ : (QCoh (rootSpace (bundleRoot i₁ M.left)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy₁ : IsShiftedInverse
      ((underlyingPullback (deRhamMap (bundleFunction i₁ M.left χ₁))).app _ e₁) d₁ y₁)
    {y₂ : (QCoh (rootSpace (bundleRoot i₂ M.right)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy₂ : IsShiftedInverse
      ((underlyingPullback (deRhamMap (bundleFunction i₂ M.right χ₂))).app _ e₂) d₂ y₂) :
    ∃ (β₁ : (squareRootGerbe L₁).p.obj (bundleRoot i₁ M.left) ⟶
        (squareRootGerbe L).p.obj (bundleRoot i M.point))
      (β₂ : (squareRootGerbe L₂).p.obj (bundleRoot i₂ M.right) ⟶
        (squareRootGerbe L).p.obj (bundleRoot i M.point))
      (y : (QCoh (rootSpace (bundleRoot i M.point)).deRham : SSet.{u + 1}) _⦋0⦌),
      SatakeTheory.IsPointEquivalence (prodLift (specMap β₁) (specMap β₂)) ∧
      IsTensorWith ((underlyingPullback (deRhamMap (specMap β₁))).app _ y₁)
        (SSet.const ((underlyingPullback (deRhamMap (specMap β₂))).app _ y₂) :
          Δ[0] ⟶ QCoh (rootSpace (bundleRoot i M.point)).deRham) (SSet.const y) ∧
      AreNaturallyEquivalent (underlyingPullback (deRhamMap (chartRoots φ β₁ β₂)))
        (underlyingPullback (deRhamMap (rootMap (bundleRoot i M.point)))) ∧
      IsMapsAlong (toPoint (rootSpace (bundleRoot i M.point)).deRham) y
        ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (rootMap (bundleRoot i M.point))))
        coeff := by
  let σ : MvPolynomial (Fin (n₁ + n₂)) k ≃ₐ[k] M.point.borel.algebra :=
    (MvPolynomial.renameEquiv k finSumFinEquiv.symm).trans
      ((MvPolynomial.tensorEquivSum k (Fin n₁) (Fin n₂) k).symm.trans
        ((Algebra.TensorProduct.congr σ₁ σ₂).trans M.equiv))
  let b₁ : M.left.borel.algebra →ₐ[k] M.point.borel.algebra :=
    M.equiv.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let b₂ : M.right.borel.algebra →ₐ[k] M.point.borel.algebra :=
    M.equiv.toAlgHom.comp Algebra.TensorProduct.includeRight
  let β₁ : (squareRootGerbe L₁).p.obj (bundleRoot i₁ M.left) ⟶
    (squareRootGerbe L).p.obj (bundleRoot i M.point) := CommAlgCat.ofHom b₁
  let β₂ : (squareRootGerbe L₂).p.obj (bundleRoot i₂ M.right) ⟶
    (squareRootGerbe L).p.obj (bundleRoot i M.point) := CommAlgCat.ofHom b₂
  obtain ⟨y, hy⟩ := exists_isTensorWith_const
    ((underlyingPullback (deRhamMap (specMap β₂))).app _ y₂)
    ((underlyingPullback (deRhamMap (specMap β₁))).app _ y₁)
  have : Algebra.Smooth k (MvPolynomial (Fin (n₁ + n₂)) k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (bundleRoot i M.point)) :=
    Algebra.Smooth.of_equiv σ
  have hγ : β₁.hom (lineValue (bundleFunction i₁ M.left χ₁) (universalPoint _)) +
      β₂.hom (lineValue (bundleFunction i₂ M.right χ₂) (universalPoint _)) =
        lineValue (bundleFunction i M.point χ) (universalPoint _) :=
    (congrArg₂ (fun s t => b₁ s + b₂ t) (lineValue_pointFunctor χ₁ M.left)
      (lineValue_pointFunctor χ₂ M.right)).trans
        (M.lineValue_eq.trans (lineValue_pointFunctor χ M.point).symm)
  have hb : Algebra.TensorProduct.productMap b₁ b₂ = M.equiv.toAlgHom :=
    Algebra.TensorProduct.ext' fun x y => by simp [b₁, b₂, ← map_mul]
  exact ⟨β₁, β₂, y, isPointEquivalence_spec β₁ β₂ ((congrArg Function.Bijective
      (congrArg DFunLike.coe hb)).mpr M.equiv.bijective), hy,
    areNaturallyEquivalent_chartRoots (r₁ := bundleRoot i₁ M.left) (r₂ := bundleRoot i₂ M.right)
      (r := bundleRoot i M.point) φ hF M.toLeft M.toRight M.toLeft_map M.toRight_map
      (CommAlgCat.isoMk σ.symm),
    isMapsAlong_bundleRoot h i M.isFreeAtlas he hc σ
      (IsShiftedInverse.exterior hγ he he₁ he₂ hy₁ hy₂ hy)⟩

end Atlas

/-- **The vacuum coefficient of a product** is that of one factor after the maps from the sheaf on a
chart for the other one. -/
theorem exists_productCharts (hP : IsProduct P₁ P₂ P j₁ j₂) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) (φ : StackLine.Iso
      ((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _))) (L.pullback F))
    (hF : BasedFunctor.id _ ⟶ (bundlePair H₁ H₂ C).comp F) (hc₁ : IsVacuumCoefficient P₁ θ coeff₁)
    (hc₂ : IsVacuumCoefficient P₂ θ coeff₂) (hc : IsVacuumCoefficient P θ coeff) :
    ∃ (C₁ : VacuumChart P₁ θ coeff₁) (C₂ : VacuumChart P₂ θ coeff₂),
      (∀ κ : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L₁,
        IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L₁) (rootSpace C₂.root)))
          ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L₁) _))).app _ C₂.sheaf)
          ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (timesRoot φ (rootMap C₂.root))))
          (κ ≫ (halfTwisted L₁).ι) → AreNaturallyEquivalent (κ ≫ coeff₁) coeff) ∧
      ∀ κ : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L₂,
        IsMapsAlong (deRhamMap (prodSnd (rootSpace C₁.root) (squareRootGerbe L₂)))
          ((underlyingPullback (deRhamMap (prodFst _ (squareRootGerbe L₂)))).app _ C₁.sheaf)
          ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (rootTimes φ (rootMap C₁.root))))
          (κ ≫ (halfTwisted L₂).ι) → AreNaturallyEquivalent (κ ≫ coeff₂) coeff := by
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans (S := H₁) inferInstance inferInstance
  obtain ⟨h, _⟩ := isReductive_tensorProduct h₁ h₂
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  obtain ⟨E, χ, e, d, V, _, i, hE, hχ, he, hd, hc⟩ := hc
  obtain ⟨E₁, χ₁, e₁, d₁, V₁, _, i₁, hE₁, hχ₁, he₁, hd₁, hc₁⟩ := hc₁
  obtain ⟨E₂, χ₂, e₂, d₂, V₂, _, i₂, hE₂, hχ₂, he₂, hd₂, hc₂⟩ := hc₂
  obtain ⟨q₁⟩ := nonempty_torusBundleMap_of_sums (hP.isFactor_left.finsum_positiveCoroots h₁) hE hE₁
  obtain ⟨q₂⟩ :=
    nonempty_torusBundleMap_of_sums (hP.isFactor_right.finsum_positiveCoroots h₂) hE hE₂
  obtain rfl := dimension_eq_add hP h₁ h₂ q₁ q₂ hd hd₁ hd₂
  obtain ⟨M⟩ := nonempty_productAtlas hP h₁ h₂ q₁ q₂ hχ.isRootCharacter hχ₁.isRootCharacter
    hχ₂.isRootCharacter
  obtain ⟨n₁, ⟨σ₁⟩⟩ := M.exists_polynomial_left
  obtain ⟨n₂, ⟨σ₂⟩⟩ := M.exists_polynomial_right
  -- the sheaves on the charts
  obtain ⟨y₁, x₁, B₁, η₁, hy₁, hx₁, hη₁⟩ := exists_chartSheaf (χ := χ₁) (d := 2 * d₁) h₁ i₁ he₁ σ₁
  obtain ⟨y₂, x₂, B₂, η₂, hy₂, hx₂, hη₂⟩ := exists_chartSheaf (χ := χ₂) (d := 2 * d₂) h₂ i₂ he₂ σ₂
  have hm₁ := isMapsAlong_bundleRoot h₁ i₁ M.isFreeAtlas_left he₁ hc₁ σ₁ hy₁
  have hm₂ := isMapsAlong_bundleRoot h₂ i₂ M.isFreeAtlas_right he₂ hc₂ σ₂ hy₂
  rw [mul_add] at hc
  obtain ⟨β₁, β₂, y, hf, hy, hρ, hm⟩ :=
    exists_productChart i i₁ i₂ h M φ hF he he₁ he₂ σ₁ σ₂ hc hy₁ hy₂
  have := quasicategory_dgAlgebra k
  have hu₁ := hasCompactUnits_deRhamSpec (CommAlgCat.isoMk σ₁)
  have hu₂ := hasCompactUnits_deRhamSpec (CommAlgCat.isoMk σ₂)
  exact ⟨⟨bundleRoot i₁ M.left, n₁, CommAlgCat.isoMk σ₁, E₁, M.left, y₁, x₁, B₁, η₁, hE₁, rfl, hx₁,
      hη₁, hm₁⟩, ⟨bundleRoot i₂ M.right, n₂, CommAlgCat.isoMk σ₂, E₂, M.right, y₂, x₂, B₂, η₂, hE₂,
      rfl, hx₂, hη₂, hm₂⟩,
    fun κ hκ => areNaturallyEquivalent_comp_of_timesRoot hu₁ hu₂ hf hx₁ hx₂ hy φ hρ hm hm₁ hκ,
    fun κ hκ => areNaturallyEquivalent_comp_of_rootTimes hu₁ hu₂ hf hx₁ hx₂ hy φ hρ hm hm₂ hκ⟩

end MainEquivalence.VacuumUnique

end
