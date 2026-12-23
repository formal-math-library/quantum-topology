import Canon.Lemmas.ClassicalLanglands.SixOperations.Centre
import Canon.Lemmas.LanglandsStatement.RankOne.GmCoordinates
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.Proofs.ChartClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.TimesGmFrames

/-!
# Logarithmic forms of transgressed classes on charts

If a non-zero class of degree one on the de Rham prestack of `𝔾ₘ`, pulled back along a unit of an
algebra with one coordinate, is a difference of classes of two algebras mapping to it, then the
logarithmic differential of the unit is a sum of forms of the two algebras and an exact form.

See more: Hartshorne, *On the de Rham cohomology of algebraic varieties*, Chapter II.

## Main results

* `LanglandsSpectral.CurveClasses.exists_isClassForm_pullback_scalar`;
* `LanglandsSpectral.CurveClasses.exists_dlog_eq_add`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open CategoryTheory Limits Opposite SSet InfinityCat InfinityFoundations AlgebraicGeometry
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.RankOne.DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)
open LanglandsStatement (schemeDeRham)
open SatakeTheory.RankOne.LanglandsStatement.RankOne (gmSpec gmPointsEquiv laurentUnit
  bijective_map_laurentUnit)
open SatakeTheory.RankOne.LanglandsSpectral.RK1 LaurentPolynomial
open KaehlerDifferential (D)

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

open _root_.LanglandsSpectral.CurveClasses

attribute [local instance] SmoothCrystals.functionsModule DivisionRing.toRatAlgebra
    quasicategory_hoSheaves
  preadditive_hoSheaves hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves
  pretriangulated_hoSheaves

/-- A differential is the derivative times the differential of the coordinate. -/
theorem D_eq_deriv_smul {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (c : CoordinateSystem k R (Fin 1)) (f : R) : D k R f = c.deriv 0 f • D k R (c.coord 0) := by
  conv_lhs => rw [← c.basis.sum_repr (D k R f)]
  rw [Fin.sum_univ_one, c.basis_apply, c.deriv_apply]

/-- The form of a function times the differential of the pulled back coordinate. -/
theorem smul_coordinateSlope {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] [Algebra R S] [IsScalarTower k R S] (c : CoordinateSystem k R (Fin 1))
    (c' : CoordinateSystem k S (Fin 1)) (f : R) :
    (coordinateSlope c c' * algebraMap R S f) • D k S (c'.coord 0) =
      KaehlerDifferential.map k k R S (f • D k R (c.coord 0)) := by
  rw [map_smul, KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_smul S f, mul_comm, mul_smul]
  exact congrArg (algebraMap R S f • ·) (D_eq_deriv_smul c' _).symm

/-- The map of spectra of a unit, from the algebra map it defines. -/
theorem gmPointsEquiv_chartMap {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    [Algebra k[T;T⁻¹] R] [IsScalarTower k k[T;T⁻¹] R] :
    gmPointsEquiv (k := CommRingCat.of k) (CommAlgCat.of k R) (chartMap k k[T;T⁻¹] R) =
      Units.map (algebraMap k[T;T⁻¹] R).toMonoidHom (laurentUnit k) := by
  refine Units.ext ?_
  change (((algSpec.fullyFaithful (R := CommRingCat.of k)).homEquiv.symm
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).homEquiv
      (CommAlgCat.ofHom (structureMap k k[T;T⁻¹] R)).op)).unop.hom (T 1)) = _
  rw [Equiv.symm_apply_apply]
  rfl

variable {k R S : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing R] [Algebra k R]
  [Algebra.Smooth k R] [CommRing S] [Algebra k S] [Algebra.Smooth k S] [IsDomain S] [Algebra R S]
  [IsScalarTower k R S] (c : CoordinateSystem k R (Fin 1)) (c' : CoordinateSystem k S (Fin 1))
  {cS : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ) ⟶
    Prestack.QCoh (schemeDeRham (chartSpec k S))}
  (hcS : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
    (ModuleCat.{u} (differentialOperators k S)) (ComplexShape.up ℤ))) cS)
  (hS : AreNaturallyEquivalent (cS ≫ restrictSchemeDeRham (𝟙 (chartSpec k S)))
    (PointModels.crystalSections (PointModels.isResolved_standard k S) ≫ restrictFiniteType k S))
  {HS : CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ ⥤
    hoFunctor.obj (Prestack.QCoh (schemeDeRham (chartSpec k S)) : SSet.{u + 1})}
  (hHS : nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map cS) = HS)
  (b₀ : unitSheaf (schemeDeRham (chartSpec k S)) ≅ HS.obj (functionsAt k S 0))
  (b₁ : (hoPullback (Prestack.toPoint (schemeDeRham (chartSpec k S)))).obj
    ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧) ≅ HS.obj (functionsAt k S (-1)))

include c c' hcS hS hHS in
/-- **Forms of the classes of an algebra mapping to a fixed one**, up to one non-zero scalar. -/
theorem exists_isClassForm_pullback_scalar :
    ∃ l : k, l ≠ 0 ∧ ∀ e : unitSheaf (schemeDeRham (chartSpec k R)) ⟶
        (hoPullback (Prestack.toPoint (schemeDeRham (chartSpec k R)))).obj
          ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧),
      ∃ ω : R, IsClassForm c' HS b₀ b₁
          (pointClassPullback (schemeDeRhamPrestackMap (chartMap k R S)) e)
          (l • (coordinateSlope c c' * algebraMap R S ω)) ∧
        ((∃ g, c.deriv 0 g = ω) → e = 0) := by
  obtain ⟨cR, hcR, hR, HR, hHR, ⟨a₀⟩, ⟨a₁⟩⟩ := exists_chartLocalisation c
  obtain ⟨d₀, d₁, hd⟩ :=
    exists_isClassForm_pointClassPullback c c' hcR hR hcS hS hHR hHS a₀ a₁
  obtain ⟨l, hl, hs⟩ := exists_scalar_isClassForm c' hcS hHS d₀ d₁
    (fun v hv => c'.exists_algebraMap_eq_of_deriv_eq_zero fun i => Subsingleton.elim i 0 ▸ hv) b₀ b₁
  refine ⟨l, hl, fun e => ?_⟩
  obtain ⟨ω, hω⟩ := exists_isClassForm c hcR hHR a₀ a₁ e
  exact ⟨ω, hs _ _ (hd e ω hω), (IsClassForm.eq_zero_iff c hcR hHR a₀ a₁ hω).2⟩

omit [IsScalarTower k R S] [Algebra R S] [Algebra.Smooth k R] [Algebra k R] [CommRing R] in
/-- **The logarithmic differential of a transgressed unit is a sum of forms of the two algebras
and an exact one.** -/
theorem exists_dlog_eq_add {R₁ R₂ : Type u} [CommRing R₁] [Algebra k R₁] [Algebra.Smooth k R₁]
    [CommRing R₂] [Algebra k R₂] [Algebra.Smooth k R₂] [Algebra R₁ S] [IsScalarTower k R₁ S]
    [Algebra R₂ S] [IsScalarTower k R₂ S] (c₁ : CoordinateSystem k R₁ (Fin 1))
    (c₂ : CoordinateSystem k R₂ (Fin 1)) (c₀ : CoordinateSystem k S (Fin 1)) (v : Sˣ)
    {tG : unitSheaf (schemeDeRham (gmSpec (CommRingCat.of k))) ⟶
      (hoPullback (Prestack.toPoint (schemeDeRham (gmSpec (CommRingCat.of k))))).obj
        ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧)} (htG : tG ≠ 0)
    {ω₁ : unitSheaf (schemeDeRham (chartSpec k R₁)) ⟶
      (hoPullback (Prestack.toPoint (schemeDeRham (chartSpec k R₁)))).obj
        ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧)}
    {ω₂ : unitSheaf (schemeDeRham (chartSpec k R₂)) ⟶
      (hoPullback (Prestack.toPoint (schemeDeRham (chartSpec k R₂)))).obj
        ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧)}
    (h : pointClassPullback
        (schemeDeRhamPrestackMap ((gmPointsEquiv (k := CommRingCat.of k) (CommAlgCat.of k S)).symm
            v)) tG =
      pointClassPullback (schemeDeRhamPrestackMap (chartMap k R₂ S)) ω₂ -
        pointClassPullback (schemeDeRhamPrestackMap (chartMap k R₁ S)) ω₁) :
    ∃ (η₁ : Ω[R₁⁄k]) (η₂ : Ω[R₂⁄k]) (g : S), (↑v⁻¹ : S) • D k S v =
      KaehlerDifferential.map k k R₁ S η₁ + KaehlerDifferential.map k k R₂ S η₂ + D k S g := by
  have := CoordinateSystem.smooth_laurent k
  obtain ⟨φ, hφ⟩ := (bijective_map_laurentUnit k S).2 v
  let _ : Algebra k[T;T⁻¹] S := φ.toRingHom.toAlgebra
  have : IsScalarTower k k[T;T⁻¹] S := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have hv : (gmPointsEquiv (k := CommRingCat.of k) (CommAlgCat.of k S)).symm v =
      chartMap k k[T;T⁻¹] S :=
    (Equiv.symm_apply_eq _).2 (hφ.symm.trans gmPointsEquiv_chartMap.symm)
  rw [hv] at h
  obtain ⟨cS, hcS, hS, HS, hHS, ⟨b₀⟩, ⟨b₁⟩⟩ := exists_chartLocalisation c₀
  let cG := CoordinateSystem.laurent k
  obtain ⟨l, hl, hlG⟩ := exists_isClassForm_pullback_scalar cG c₀ hcS hS hHS b₀ b₁
  obtain ⟨l₁, -, hl₁⟩ := exists_isClassForm_pullback_scalar c₁ c₀ hcS hS hHS b₀ b₁
  obtain ⟨l₂, -, hl₂⟩ := exists_isClassForm_pullback_scalar c₂ c₀ hcS hS hHS b₀ b₁
  obtain ⟨η, hη, hη0⟩ := hlG tG
  obtain ⟨f₁, hf₁, -⟩ := hl₁ ω₁
  obtain ⟨f₂, hf₂, -⟩ := hl₂ ω₂
  have := additive_of_isLocalizationAt hcS hHS
  rw [h] at hη
  obtain ⟨q, hq⟩ := (IsClassForm.eq_zero_iff c₀ hcS hHS b₀ b₁
    (hη.sub c₀ HS b₀ b₁ (hf₂.sub c₀ HS b₀ b₁ hf₁))).1 (sub_self _)
  -- the forms as differentials
  have hT : algebraMap k[T;T⁻¹] S (T 1) = v := congrArg Units.val hφ
  have hT' : algebraMap k[T;T⁻¹] S (T (-1)) = ↑v⁻¹ :=
    congrArg (fun u : Sˣ => (↑u⁻¹ : S)) hφ
  have hdlog : KaehlerDifferential.map k k k[T;T⁻¹] S ((T (-1) : k[T;T⁻¹]) • D k k[T;T⁻¹]
      (cG.coord 0)) =
      (↑v⁻¹ : S) • D k S v := by
    rw [map_smul, KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_smul S (T (-1) : k[T;T⁻¹]),
      CoordinateSystem.laurent_coord, hT', hT]
  have hexact : ∀ p : k[T;T⁻¹], KaehlerDifferential.map k k k[T;T⁻¹] S
      (derivative p • D k k[T;T⁻¹] (cG.coord 0)) = D k S (φ p) := fun p => by
    rw [← CoordinateSystem.laurent_deriv k 0, ← D_eq_deriv_smul, KaehlerDifferential.map_D]
    rfl
  obtain ⟨b, -, hb⟩ := LaurentPolynomial.exists_residue (k := k)
  by_cases hb1 : b (T (-1) : k[T;T⁻¹]) = 0
  · obtain ⟨p, hp⟩ := (hb.le hb1 : _)
    exact ⟨0, 0, φ p, by rw [map_zero, map_zero, zero_add, zero_add, ← hdlog, ← hp, hexact]⟩
  let m := b η / b (T (-1))
  obtain ⟨p, hp⟩ := hb.le (show η - m • T (-1) ∈ LinearMap.ker b by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hb1, sub_self])
  have hm : m ≠ 0 := fun h0 => htG (hη0 ⟨p, by
    rw [CoordinateSystem.laurent_deriv, hp, h0, zero_smul, sub_zero]⟩)
  have key := congrArg (· • D k S (c₀.coord 0)) hq
  simp only [← D_eq_deriv_smul, sub_smul, smul_assoc, smul_coordinateSlope] at key
  rw [show η = derivative p + m • T (-1) from eq_add_of_sub_eq hp.symm, add_smul, smul_assoc,
    map_add, hexact, LinearMap.map_smul_of_tower, hdlog, smul_add, ← mul_smul] at key
  refine ⟨-(((l * m)⁻¹ * l₁) • (f₁ • D k R₁ (c₁.coord 0))),
    ((l * m)⁻¹ * l₂) • (f₂ • D k R₂ (c₂.coord 0)), (l * m)⁻¹ • (q - l • φ p), ?_⟩
  simp only [map_neg, LinearMap.map_smul_of_tower, Derivation.map_smul, map_sub] at key ⊢
  rw [key]
  generalize (↑v⁻¹ : S) • D k S v = A
  generalize f₁ • KaehlerDifferential.map k k R₁ S _ = B₁
  generalize f₂ • KaehlerDifferential.map k k R₂ S _ = B₂
  generalize D k S (φ p) = B₀
  match_scalars <;> field_simp <;> ring

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

end
