import Canon.Lemmas.RingTheory.SmoothReduced
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors

/-!
# The classical points of the affine charts of a curve

An affine chart of a smooth curve over a field has a reduced algebra of finite type, so it is a
classical point of the de Rham space whose only lift is the chart.  Every point with values in an
algebra and with parameters factors locally through the lift of the point of a chart, and two
charts at a point have a common smaller one.

## Main definitions

* `LanglandsStatement.IsChartPoint`: the lift of a classical point is a reduced open chart.

## Main results

* `LanglandsStatement.exists_isChartPoint`, `LanglandsStatement.exists_isChartPoint_hom`
* `LanglandsStatement.IsChartPoint.exists_away_parameterLift`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- A classical point is that of a chart. -/
def IsChartPoint (x : ReductionPoint X) : Prop :=
  _root_.IsReduced x.1.obj ∧ IsOpenImmersion (pointLift x).left

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- The inclusion of the reduction of a reduced algebra is an epimorphism. -/
theorem epi_reductionInclusion (A : CommAlgCat.{u} k) [_root_.IsReduced A] :
    Epi (ReductionPoint.reductionInclusion A) := by
  have : IsIso ((CommAlgCat.toReduction k).app A) := by
    have hb : Function.Bijective (Ideal.Quotient.mkₐ k (nilradical A)) :=
      ⟨fun a b h => sub_eq_zero.1 (IsReduced.eq_zero _
        (mem_nilradical.1 (Ideal.Quotient.eq.1 h))), Ideal.Quotient.mkₐ_surjective _ _⟩
    exact (CommAlgCat.isoMk (AlgEquiv.ofBijective _ hb)).isIso_hom
  infer_instance

/-- The classical point of a map from the spectrum of an algebra of finite type. -/
def chartPoint (S : Type u) [CommRing S] [Algebra k S] [hS : Algebra.FiniteType k S]
    (j : parameters (CommAlgCat.of k S) ⟶ X) : ReductionPoint X :=
  ⟨⟨CommAlgCat.of k S, hS⟩, ReductionPoint.reductionInclusion (CommAlgCat.of k S) ≫ j⟩

/-- For a reduced algebra its lift is the map. -/
theorem pointLift_chartPoint {S : Type u} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    [_root_.IsReduced S] (j : parameters (CommAlgCat.of k S) ⟶ X) :
    pointLift (chartPoint S j) = j :=
  have := epi_reductionInclusion (CommAlgCat.of k S)
  (cancel_epi (ReductionPoint.reductionInclusion (CommAlgCat.of k S))).1
    (reductionInclusion_pointLift (chartPoint S j))

/-- **Every point of the curve lies in a chart.** -/
theorem exists_isChartPoint (p : X.left) :
    ∃ x : ReductionPoint X, IsChartPoint x ∧ p ∈ Set.range (pointLift x).left := by
  obtain ⟨S, _, _, j, ⟨hj, φ, hφ⟩, hp⟩ := exists_coordinateChart (X := X) p
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) S := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.Etale (Polynomial k) S := hφ
  have : Algebra.Smooth k (Polynomial k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k S := Algebra.Smooth.comp k (Polynomial k) S
  have : _root_.IsReduced S := Algebra.Smooth.isReduced_of_field k
  have hl := pointLift_chartPoint (X := X) j
  exact ⟨chartPoint S j, ⟨‹IsReduced S›, hl.symm ▸ hj⟩, hl.symm ▸ hp⟩

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- A map of algebras that carries a chosen lift of a point to that of another one maps the
points. -/
theorem exists_hom_of_comp_eq {x x' : ReductionPoint X}
    {a : parameters x.1.obj ⟶ X} {a' : parameters x'.1.obj ⟶ X}
    (ha : ReductionPoint.reductionInclusion x.1.obj ≫ a = x.2)
    (ha' : ReductionPoint.reductionInclusion x'.1.obj ≫ a' = x'.2)
    (β : x.1.obj →ₐ[k] x'.1.obj) (h : algHomEquivSpec β ≫ a = a') :
    ∃ f : x ⟶ x', f.1.hom.hom = β :=
  ⟨CategoryOfElements.homMk x x' (ObjectProperty.homMk (CommAlgCat.ofHom β)) (by
    change (algSpec (CommRingCat.of k)).map
      ((CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom β)).op ≫ x.2 = x'.2
    rw [← ha, ← ha', ← h]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a)
      (ReductionPoint.reductionInclusion_naturality (CommAlgCat.ofHom β))).trans
        (Category.assoc _ _ _)))), rfl⟩

/-- **Two charts at a point have a smaller one.** -/
theorem exists_isChartPoint_hom {x x' : ReductionPoint X} (hx : IsChartPoint x)
    (hx' : IsChartPoint x') {p : X.left} (hp : p ∈ Set.range (pointLift x).left)
    (hp' : p ∈ Set.range (pointLift x').left) :
    ∃ (y : ReductionPoint X) (f : x ⟶ y) (f' : x' ⟶ y), IsChartPoint y ∧
      p ∈ Set.range (pointLift y).left ∧ algHomEquivSpec f.1.hom.hom ≫ pointLift x = pointLift y ∧
        algHomEquivSpec f'.1.hom.hom ≫ pointLift x' = pointLift y := by
  have := hx.2
  have := hx'.1
  have := hx'.2
  have : Algebra.FiniteType k x'.1.obj := x'.1.property
  obtain ⟨q, hq⟩ := hp'
  obtain ⟨r, hr, β, hβ⟩ := exists_away (pointLift x) (pointLift x') q (by rwa [hq])
  have : Algebra.FiniteType k (Localization.Away r) :=
    Algebra.FiniteType.trans (S := x'.1.obj) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers r) _)
  have : _root_.IsReduced (Localization.Away r) :=
    isReduced_localizationPreserves (Submonoid.powers r) _ ‹_›
  let loc := algHomEquivSpec (IsScalarTower.toAlgHom k x'.1.obj (Localization.Away r))
  have := isOpenImmersion_algHomEquivSpec_away (k := k) r
  let j : parameters (CommAlgCat.of k (Localization.Away r)) ⟶ X := loc ≫ pointLift x'
  have hl : pointLift (chartPoint (Localization.Away r) j) = j := pointLift_chartPoint j
  obtain ⟨f, hf⟩ := exists_hom_of_comp_eq (x' := chartPoint (Localization.Away r) j)
    (reductionInclusion_pointLift x) (a' := j) rfl β hβ
  obtain ⟨f', hf'⟩ := exists_hom_of_comp_eq (x' := chartPoint (Localization.Away r) j)
    (reductionInclusion_pointLift x') (a' := j) rfl _ rfl
  refine ⟨_, f, f', ⟨‹IsReduced (Localization.Away r)›, ?_⟩, ?_,
    (congrArg (algHomEquivSpec · ≫ pointLift x) hf).trans (hβ.trans hl.symm),
    (congrArg (algHomEquivSpec · ≫ pointLift x') hf').trans hl.symm⟩
  · rw [hl]
    exact inferInstanceAs (IsOpenImmersion (loc.left ≫ (pointLift x').left))
  · obtain ⟨q', hq'⟩ : q ∈
        Set.range (PrimeSpectrum.comap (algebraMap x'.1.obj (Localization.Away r))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
      exact hr
    refine ⟨q', ?_⟩
    rw [hl, ← hq, ← hq']
    rfl

variable {R : CommAlgCat.{u} k} {T : Type u} [CommRing T] [Algebra k T]

/-- **A point with parameters factors locally through the lift of a chart.** -/
theorem IsChartPoint.exists_away_parameterLift {x : ReductionPoint X} (hx : IsChartPoint x)
    (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R) (p : PrimeSpectrum T)
    (hp : (w ≫ fst _ _).left p ∈ Set.range (pointLift x).left) :
    ∃ r : T, r ∉ p.asIdeal ∧ ∃ ψ : R ⊗[k] x.1.obj →ₐ[k] Localization.Away r,
      algHomEquivSpec ψ ≫ parameterLift x R =
        algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ w := by
  have := hx.2
  obtain ⟨r, hr, β, hβ⟩ := exists_away (pointLift x) (w ≫ fst _ _) p hp
  obtain ⟨σ, hσ⟩ := algHomEquivSpec.surjective
    (algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ w ≫ snd _ _)
  refine ⟨r, hr, Algebra.TensorProduct.lift σ β fun _ _ => .all _ _, ?_⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      ((algHomEquivSpec_comp_assoc _ _ _).symm.trans (Eq.trans (congrArg
        (algHomEquivSpec · ≫ pointLift x)
          (Algebra.TensorProduct.lift_comp_includeRight σ β fun _ _ => .all _ _)) hβ)))).trans
        (Category.assoc _ _ _).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
      ((algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
        (Algebra.TensorProduct.lift_comp_includeLeft σ β fun _ _ => .all _ _)).trans hσ)))).trans
        (Category.assoc _ _ _).symm

/-- Factorisations through the lift of a chart are unique. -/
theorem IsChartPoint.eq_of_comp_parameterLift {x : ReductionPoint X} (hx : IsChartPoint x)
    {ψ ψ' : R ⊗[k] x.1.obj →ₐ[k] T}
    (h : algHomEquivSpec ψ ≫ parameterLift x R = algHomEquivSpec ψ' ≫ parameterLift x R) :
    ψ = ψ' := by
  have := hx.2
  have : Mono (pointLift x) :=
    (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (pointLift x).left))
  have h₁ : ψ.comp Algebra.TensorProduct.includeLeft =
      ψ'.comp (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] x.1.obj) := by
    refine algHomEquivSpec.injective ?_
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp]
    simpa [parameterLift] using congrArg (· ≫ snd _ _) h
  have h₂ : ψ.comp Algebra.TensorProduct.includeRight =
      ψ'.comp (Algebra.TensorProduct.includeRight : x.1.obj →ₐ[k] R ⊗[k] x.1.obj) := by
    refine algHomEquivSpec.injective ((cancel_mono (pointLift x)).1 ?_)
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc]
    simpa [parameterLift] using congrArg (· ≫ fst _ _) h
  exact Algebra.TensorProduct.ext h₁ h₂

end SatakeTheory.RankOne.LanglandsStatement

end
