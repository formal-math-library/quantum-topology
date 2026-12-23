import Canon.Lemmas.RingTheory.CommonExtension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ChartForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.BunExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CovectorExtensions
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.NegativeCovectors

/-!
# Residue forms of crystals on two charts

The characteristic variety of a crystal on the gerbe of square roots gives covectors of the stack of
bundles.  A bundle with frames on two charts and such a covector are given by the transition and the
residue form.  These pairs are stable under changes of the frames, multiples, and extensions of the
parameters.

## Main definitions

* `SatakeTheory.MainEquivalence.IsBunCovectorOf`
* `SatakeTheory.MainEquivalence.IsTransitionForm`

## Main results

* `SatakeTheory.MainEquivalence.IsTransitionForm.translate`
* `SatakeTheory.MainEquivalence.IsTransitionForm.smul`
* `SatakeTheory.MainEquivalence.IsTransitionForm.exists_baseChange`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open LanglandsStatement DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.MainEquivalence

/-- **The covectors of a crystal** extend to larger algebraically closed fields. -/
theorem IsCovectorOf.of_isExtension {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Y : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh Y.deRham)} {K : Type u}
    [CommRing K] [Algebra k K] {α : K →ₐ[k] End F} {x y : Y.obj} {m : x ⟶ y} {ξ : Covector x}
    {ζ : Covector y} (h : IsCovectorOf α ξ) (hζ : ξ.IsExtension m ζ) (hy : IsField (Y.p.obj y))
    (hc : letI := hy.toField; IsAlgClosed (Y.p.obj y)) : IsCovectorOf α ζ := by
  obtain ⟨hx, -, χ, w, hw, n, c, g, hs, i, h⟩ := h
  let _ := hx.toField
  let _ := hy.toField
  refine ⟨hy, hc, (Y.p.map m).hom.comp χ, w, hw, n, c, g ≫ m, hs, i, ?_⟩
  have h1 : ζ.coordinates c (g ≫ m) = (Y.p.map m).hom ∘ ξ.coordinates c g :=
    funext fun l => hζ g _ _ fun a => by
      rw [Functor.map_comp]
      rfl
  have h2 : Algebra.TensorProduct.productMap ((Y.p.map m).hom.comp χ) (Y.p.map (g ≫ m)).hom =
      (Y.p.map m).hom.comp (Algebra.TensorProduct.productMap χ (Y.p.map g).hom) := by
    refine Algebra.TensorProduct.ext' fun a b => ?_
    rw [Functor.map_comp]
    simp
  rw [h1]
  exact (congrArg (fun f => c.IsCharacteristic (Joint.chartAction α c i) (AlgHom.toRingHom f)
    ((Y.p.map m).hom ∘ ξ.coordinates c g)) h2).mpr ((c.isCharacteristic_comp_iff _
      (τ := (Y.p.map m).hom.toRingHom) (Y.p.map m).hom.toRingHom.injective _ _).2 h)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {M : HoHalfTwisted L} {K : Type u} [CommRing K] [Algebra k K]
  (α : K →ₐ[k] End ((onGerbe L).obj M))

/-- A covector of the stack of bundles belongs to the characteristic variety of a crystal on the
gerbe of square roots on which a ring acts if an extension does. -/
def IsBunCovectorOf {R : CommAlgCat.{u} k} {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
    (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint R E)) : Prop :=
  ∃ (y : (squareRootGerbe L).obj) (m : bunPoint R E ⟶ (squareRootGerbeProj L).obj y)
    (ζ : Covector ((squareRootGerbeProj L).obj y)),
    Function.Injective ((bunStack X (hopfGroup k H)).p.map m).hom ∧ η.IsExtension m ζ ∧
      IsCovectorOf α (ζ.pullback (squareRootGerbeProj L))

/-- A form on the tangent vectors of the group over the functions on the intersection of two charts
is the residue form of a covector of a crystal, at a bundle with the transition `g`. -/
def IsTransitionForm (D : TwoChartCover X.hom) [IsSmoothProjectiveCurve X.hom]
    [Algebra.FinitePresentation k H] {R : CommAlgCat.{u} k} (g : Points k H (overlapAlg D R))
    (θ : tangentSpace k H (overlapAlg D R) →+ R) : Prop :=
  ∃ (E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)) (s : ChartFrames D E g)
    (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint R E)),
    IsBunCovectorOf α η ∧ s.form η = θ

namespace IsTransitionForm

variable {α} {D : TwoChartCover X.hom} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FinitePresentation k H] {R : CommAlgCat.{u} k} {g : Points k H (overlapAlg D R)}
  {θ : tangentSpace k H (overlapAlg D R) →+ R}

/-- **Changes of the frames.** -/
theorem translate (h : IsTransitionForm α D g θ) (c₀ : Points k H (chartAlg₀ D R))
    (c₁ : Points k H (chartAlg₁ D R)) {g' : Points k H (overlapAlg D R)}
    (hg : pointsMap k H (overlapRes₀ D R).hom c₀ * g' =
      g * pointsMap k H (overlapRes₁ D R).hom c₁) : IsTransitionForm α D g'
      (θ.comp (tangentAdjoint (pointsMap k H (overlapRes₁ D R).hom c₁)).toAddMonoidHom) := by
  obtain ⟨E, s, η, hη, rfl⟩ := h
  obtain ⟨s', -, hs'⟩ := s.exists_translate c₀ c₁ hg
  exact ⟨E, s', η, hη, AddMonoidHom.ext (s.form_translate η s' c₁ hs')⟩

/-- **The characteristic variety is a cone.** -/
theorem smul (h : IsTransitionForm α D g θ) (a : R) :
    IsTransitionForm α D g ((AddMonoidHom.mulLeft a).comp θ) := by
  obtain ⟨E, s, η, ⟨y, m, ζ, hm, hη, hζ⟩, rfl⟩ := h
  let a : (bunStack X (hopfGroup k H)).p.obj (bunPoint R E) := a
  let b := ((bunStack X (hopfGroup k H)).p.map m).hom a
  refine ⟨E, s, a • η, ⟨y, m, b • ζ, hm, fun w g D D' hD => ?_, hζ.smul b⟩, rfl⟩
  exact (congrArg (b * ·) (hη g D D' hD)).trans (map_mul _ _ _).symm

end IsTransitionForm

/-- **Extensions of the parameters**: the form over the constants extends to all domains. -/
theorem IsTransitionForm.exists_baseChange [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H] (hG : IsReductive k H)
    {D : TwoChartCover X.hom} {α : K →ₐ[k] End ((onGerbe L).obj M)}
    {g : Points k H (overlapAlg D (.of k k))} {θ : tangentSpace k H (overlapAlg D (.of k k)) →+ k}
    (h : IsTransitionForm α D g θ) {R : CommAlgCat.{u} k} [IsDomain R] (φ : .of k k ⟶ R) :
    ∃ θ' : tangentSpace k H (overlapAlg D R) →+ R,
      IsTransitionForm α D (pointsMap k H (overlapMap D φ).hom g) θ' ∧
      ∀ v, θ' (tangentBaseChange (overlapMap D φ).hom v) = φ.hom (θ v) := by
  obtain ⟨E, s, η, ⟨y, m, ζ, -, hm, hζ⟩, rfl⟩ := h
  obtain ⟨E', ⟨s'⟩⟩ := nonempty_chartFrames D (pointsMap k H (overlapMap D φ).hom g)
  obtain ⟨e, -, he⟩ := s.exists_mapOver s' φ rfl
  obtain ⟨ξ, hξ, hξ'⟩ := exists_extensions_bunPoint hG η
  have hξ1 {z} (n : bunPoint (.of k k) E ⟶ z) : η.IsExtension n (ξ n) := by
    have h1 := hξ' (𝟙 _) n
    rwa [hξ, Category.id_comp] at h1
  -- a point of the gerbe over a larger field
  let P := squareRootGerbeProj L
  obtain ⟨hy, -⟩ := id hζ
  obtain ⟨Ω, _, _, _, j, j', -⟩ := hy.exists_common_extension (k := k)
    (Field.toIsField (FractionRing R))
  obtain ⟨y', n, i, hn⟩ := (squareRootGerbe L).exists_lift_iso y (CommAlgCat.ofHom j)
  let i' : Ω ≃ₐ[k] (squareRootGerbe L).p.obj y' := CommAlgCat.algEquivOfIso i
  have hy' : IsField ((squareRootGerbe L).p.obj y') :=
    i'.symm.toMulEquiv.isField (Field.toIsField Ω)
  let r : R ⟶ CommAlgCat.of k Ω :=
    CommAlgCat.ofHom (j'.comp (IsScalarTower.toAlgHom k R (FractionRing R)))
  obtain ⟨m', hm', h1⟩ := (bunStack X (hopfGroup k H)).exists_factor (bunHom φ e) (m ≫ P.map n)
    (r ≫ i.hom) (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _))
  -- extensions of covectors are unique
  have h2 : ζ = ξ m := by
    obtain ⟨w, l, c, hw, ⟨t⟩⟩ := exists_bunPoint_chart E hG
    refine hm.unique_of_coordinates c hw (fun b => ?_) t (hξ1 m)
    obtain ⟨v, p, q, hv, -⟩ := BunPoint.exists_coproduct w b
    exact ⟨v, p, q, fun _ f g => hv f g⟩
  refine ⟨s'.form (ξ (bunHom φ e)), ⟨E', s', ξ (bunHom φ e), ⟨y', m', ξ (m ≫ P.map n), ?_, ?_, ?_⟩,
    rfl⟩, s.form_map η s' φ e he fun N n δ δ' hδ => ?_⟩
  · rw [hm']
    exact i'.injective.comp (j'.toRingHom.injective.comp (IsFractionRing.injective R _))
  · exact h1 ▸ hξ' _ _
  · exact hζ.of_isExtension ((h2 ▸ hξ' m (P.map n)).pullback P) hy'
      (let _ := hy'.toField; IsAlgClosed.of_ringEquiv Ω _ i'.toRingEquiv)
  · exact hξ1 (bunHom φ e) (bunHom (dualπ _) n) δ δ' hδ

end SatakeTheory.MainEquivalence

end
