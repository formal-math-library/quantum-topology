import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Degeneration
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.FieldValues
import Canon.Lemmas.MainEquivalence.Frame.IsotropicPoints

/-!
# Specialisation of covectors over the ground field

A field acts on a half-twisted crystal whose covectors kill the derivations of their fields. Then
with a covector the crystal has all its specialisations over the ground field, also those that do
not respect the field that acts.

## Main result

* `SatakeTheory.MainEquivalence.IsCovectorOf.specialise`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open AlgebraicGeometry ClassicalLanglands TensorProduct
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}
  (hα : ∀ (E : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (_ : IsField E.algebra)
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) E),
    IsCovectorOf α ξ → ∀ D, ξ.toFun (𝟙 E) D = 0)

include hG hα in
/-- **Specialisation over the ground field**: a covector over an algebra that belongs to the crystal
over a larger field does so at every point of the algebra. -/
theorem IsCovectorOf.specialise {x y z : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {ζ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) y}
    {ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) z}
    {ξ' : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) x}
    {j : y ⟶ z} (hj : Function.Injective j.map.hom) (hz : IsField z.algebra)
    (h : ζ.IsMap j ξ) (hξ : IsCovectorOf α ξ) {p : y ⟶ x} (hx : IsField x.algebra)
    (h' : ζ.IsMap p ξ') : IsCovectorOf α ξ' := by
  let B := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  let := hx.toField
  let := hz.toField
  have : IsDomain y.algebra := hj.isDomain j.map.hom
  -- the local ring
  let 𝔭 := RingHom.ker p.map.hom
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime 𝔭
  obtain ⟨y', m, e, hm⟩ := B.exists_image y (IsScalarTower.toAlgHom k y.algebra R)
  have : IsLocalRing (B.p.obj y') := e.toRingEquiv.isLocalRing
  obtain ⟨Q, rfl⟩ := exists_squareRootPoint_of_isLocalRing L y'
  have hfac {t : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (q : y ⟶ t)
      (hq : ∀ a : 𝔭.primeCompl, IsUnit (q.map.hom a)) : ∃ q' : Q.point ⟶ t, m ≫ q' = q ∧
        ∀ a, (B.p.map q').hom (e a) = IsLocalization.lift hq a := by
    obtain ⟨q', h₁, h₂⟩ := B.exists_factor m q
      (CommAlgCat.ofHom ((IsLocalization.liftAlgHom (S := R) hq).comp e.symm.toAlgHom)) (by
        ext a
        exact (IsLocalization.lift_eq hq a).symm.trans (congrArg (IsLocalization.lift hq)
          ((congrArg e.symm (hm a)).trans (e.symm_apply_apply _)).symm))
    exact ⟨q', h₂, fun a ↦ (congrArg (fun v ↦ v.hom (e a)) h₁).trans
      (congrArg (IsLocalization.lift hq) (e.symm_apply_apply a))⟩
  obtain ⟨j', rfl, hj'⟩ := hfac j fun a ↦ isUnit_iff_ne_zero.2 fun h ↦
    a.2 (hj (h.trans (map_zero _).symm) ▸ zero_mem 𝔭)
  obtain ⟨p', hp', -⟩ := hfac p fun a ↦ isUnit_iff_ne_zero.2 a.2
  obtain ⟨ζ', hζ', -⟩ := existsUnique_isMap_bunStack hμ ζ m
  obtain ⟨N₁, hN₁, s₁, hs₁, j₁, rfl⟩ := LanglandsSpectral.exists_squareRootPoint_push Q j'
  obtain ⟨N₂, hN₂, s₂, hs₂, p₁, rfl⟩ := LanglandsSpectral.exists_squareRootPoint_push Q p'
  have : IsLocalRing ((squareRootGerbe L).p.obj Q) := ‹_›
  obtain ⟨w, n, c, g, hw, _⟩ := exists_chart hG Q
  obtain ⟨F, _, _, f, χ, i, hc⟩ := (isCovectorOf_iff α (P := ⟨z, N₁, hN₁, s₁, hs₁⟩) hz hw c
    (g ≫ j₁) ξ).1 hξ
  have hj₁ : Function.Injective ((squareRootGerbe L).p.map j₁).hom := by
    intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    refine congrArg e ((IsLocalization.lift_injective_iff _).2 (fun a b ↦ ?_)
      ((hj' a).symm.trans (hab.trans (hj' b))))
    exact (IsLocalization.injective R 𝔭.primeCompl_le_nonZeroDivisors).eq_iff.trans hj.eq_iff.symm
  have hζ₁ := isMap_rootCovector_iff.2 (isMap_of_comp hμ hζ' rfl h)
  have hζ₂ := isMap_rootCovector_iff.2 (isMap_of_comp hμ hζ' hp' h')
  have key {U : SquareRootPoint L} {u : Q ⟶ U} {Ξ : Covector (X := squareRootGerbe L) U}
      (hΞ : Covector.IsMap (X := squareRootGerbe L) (rootCovector ζ') u Ξ) {F : Type u} [Field F]
      [Algebra k F] (f : (squareRootGerbe L).p.obj U →ₐ[k] F) (χ : K →ₐ[k] F)
      (s : MvPolynomial (Fin n) ((squareRootGerbe L).p.obj w)) :
      MvPolynomial.eval₂ ((Algebra.TensorProduct.productMap χ
        (f.comp ((squareRootGerbe L).p.map (g ≫ u)).hom)).toRingHom.comp
          Algebra.TensorProduct.includeRight.toRingHom) (fun l ↦ f (Ξ.coordinates c (g ≫ u) l)) s =
      f (((squareRootGerbe L).p.map u).hom (MvPolynomial.eval₂
        ((squareRootGerbe L).p.map g).hom.toRingHom ((rootCovector ζ').coordinates c g) s)) := by
    refine Eq.trans ?_ (MvPolynomial.hom_eval₂ _ _
      (f.comp ((squareRootGerbe L).p.map u).hom).toRingHom _).symm
    refine congrArg₂ (MvPolynomial.eval₂ · · s) (RingHom.ext fun a ↦ ?_) (funext fun l ↦ ?_)
    · refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
      rw [map_one, one_mul]
      exact congrArg (fun v ↦ f (v.hom a)) ((squareRootGerbe L).p.map_comp g u)
    · exact congrArg f (hΞ.coordinates c g l)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (K ⊗[k] x.algebra)
  let := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ k M
  refine (isCovectorOf_iff α (P := ⟨x, N₂, hN₂, s₂, hs₂⟩) hx hw c (g ≫ p₁) ξ').2
    ⟨_, Ideal.Quotient.field M, inferInstance, q.comp Algebra.TensorProduct.includeRight,
      q.comp Algebra.TensorProduct.includeLeft, i, ?_⟩
  refine CoordinateSystem.IsCharacteristic.of_forall
    (fun F _ _ q η h δ ↦ sum_derivation_eq_zero α hw c hα i q h δ) hc fun s hs ↦ ?_
  have : IsSimpleRing ((squareRootGerbe L).p.obj ⟨z, N₁, hN₁, s₁, hs₁⟩) :=
    inferInstanceAs (IsSimpleRing z.algebra)
  have h₀ := (map_eq_zero_iff _ hj₁).1 (f.injective (((key hζ₁ f χ s).symm.trans hs).trans
    (map_zero f).symm))
  exact (key hζ₂ _ _ s).trans (by rw [h₀, map_zero, map_zero])

end SatakeTheory.MainEquivalence
