import Canon.Lemmas.MainEquivalence.Covectors.Proofs.LineTwist
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ClosedCovectors
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.PointRestriction

/-!
# Covectors of twists

Let `Spec B` be a smooth closed subscheme of a smooth affine scheme `Spec P`. A crystal on the
product of `Spec P` with a smooth affine scheme `Spec R` vanishes off `Spec B × Spec R`, and there
it is a twist of a crystal `F` on a prestack. Then each covector of `F` that agrees with a covector
of `Spec R` gives a point where the pullback of that covector belongs to the crystal.

## Main result

* `SatakeTheory.MainEquivalence.mem_characteristicPoints_of_covector`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  MonoidalCategory CartesianMonoidalCategory LanglandsTheory LanglandsSpectral
open LanglandsStatement (testScheme testHom)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

/-- Monoidal functors keep invertible objects. -/
theorem isUnit_toSkeleton_obj {𝒱 𝒟 : Type*} [Category* 𝒱] [Category* 𝒟] [MonoidalCategory 𝒱]
    [MonoidalCategory 𝒟] (Φ : 𝒱 ⥤ 𝒟) [Φ.Monoidal] {N : 𝒱} (h : IsUnit (toSkeleton N)) :
    IsUnit (toSkeleton (Φ.obj N)) := by
  obtain ⟨N', ⟨i⟩, ⟨j⟩⟩ := (isUnit_toSkeleton_iff N).1 h
  exact (isUnit_toSkeleton_iff _).2 ⟨Φ.obj N',
    ⟨Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso i ≪≫ (Functor.Monoidal.εIso Φ).symm⟩,
    ⟨Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso j ≪≫ (Functor.Monoidal.εIso Φ).symm⟩⟩

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {F : StableHomotopy (isStableCategory_qcoh W.deRham)} {α : A →ₐ[k] End F}
  {R P B : CommAlgCat.{u} k} [Algebra.Smooth k R] [Algebra.Smooth k P] [Algebra.Smooth k B]
  {q : P ⟶ B} (hq : Function.Surjective q.hom) {w x : W.obj} {ρ : B ⟶ W.p.obj w}
  {σ : R ⟶ W.p.obj w} {G : SchemeCrystals (testScheme P ⊗ testScheme R)} {δ : A →ₐ[k] End G}
  (hG : vanishesOff (testScheme P ⊗ testScheme R) (Set.range (testHom q ▷ testScheme R).left) G)
  [IsDomain (W.p.obj x)] (hx : IsField (W.p.obj x)) (hx' : ∀ p : Polynomial (W.p.obj x), p.Splits)
  {u : w ⟶ x} {χ : A →ₐ[k] W.p.obj x} {z : R ⟶ W.p.obj x} (hz : σ ≫ W.p.map u = z)
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z)}
  (hW : ∀ ⦃a b : W.obj⦄, Algebra.Smooth k (W.p.obj a) → Algebra.Smooth k (W.p.obj b) →
    W.HasInfinitesimalLifting a → W.HasInfinitesimalLifting b → HaveSmoothCoproduct a b)

include hq hG hx hx' hz hW

/-- **Covectors of twists**: at a point over an algebraically closed field, a covector of the
crystal on the prestack gives a covector of its twist. -/
theorem mem_characteristicPoints_of_covector (h : IsTwistAlong δ α (testHom q) ρ σ) {Φ : Covector x}
    (hΦ : IsCharacteristic α χ Φ) (hθ : Agrees σ u Φ θ) :
    lift (testHom (ρ ≫ W.p.map u) ≫ testHom q) (testHom z) ∈
      characteristicPoints ((Scheme.schemePoints (.of k)).map (snd (testScheme P) (testScheme R)))
        δ χ θ := by
  have : Algebra.Smooth k (W.p.obj w) := by
    rw [← RingHom.smooth_algebraMap,
      ← AlgHom.comp_algebraMap (Algebra.TensorProduct.productMap ρ.hom σ.hom)]
    exact (RingHom.smooth_algebraMap.2 (.comp k B (TensorProduct k B R))).comp h.smooth
  obtain ⟨h₁, h₂⟩ := (mem_characteristicPoints_pointInverse_iff
    h.hasRelativeLifting.hasInfinitesimalLifting hx hW hz hθ).2 hΦ
  let S := testScheme (W.p.obj w)
  let f : S ⟶ testScheme B ⊗ testScheme R := lift (testHom ρ) (testHom σ)
  have hf : lift (testHom ρ ≫ testHom q) (testHom σ) = f ≫ testHom q ▷ testScheme R :=
    (lift_whiskerRight _ _ _).symm
  have hN := h.isMultipleBy
  rw [hf, schemeInverse_comp] at hN
  obtain ⟨⟨N, hN⟩, e, he⟩ := hN
  let y : ((Scheme.schemePoints (.of k)).obj S).Elements := ⟨W.p.obj x, testHom (W.p.map u)⟩
  have : IsDomain ((ofFunctor ((Scheme.schemePoints (.of k)).obj S)).p.obj y) :=
    ‹IsDomain (W.p.obj x)›
  let N' := (colourPullback ((Prestack.schemeDeRham k).map (testHom ρ))).obj N
  have hN' : IsUnit (toSkeleton N') := isUnit_toSkeleton_obj _ hN
  have h₃ := (isCharacteristic_iff_of_isUnit (x := y) (χ := χ)
    (α := ((pointInverse w).mapEndAlgHom F).comp α)
    (β := ((schemeInverse f).mapEndAlgHom _).comp (((schemeInverse
      (testHom q ▷ testScheme R)).mapEndAlgHom G).comp δ))
    (ξ := θ.comap ((Scheme.schemePoints (.of k)).map (testHom σ)) h₁) hx (N := N') hN' e he).2 h₂
  have h₄ : testHom (W.p.map u) ∈ characteristicPoints ((Scheme.schemePoints (.of k)).map
      (f ≫ snd _ _)) (((schemeInverse f).mapEndAlgHom _).comp (((schemeInverse
        (testHom q ▷ testScheme R)).mapEndAlgHom G).comp δ)) χ θ := by
    rw [show f ≫ snd _ _ = testHom σ from lift_snd _ _]
    exact ⟨h₁, h₃⟩
  have : Smooth f.left := smooth_lift_testHom h.smooth
  have hR : Smooth (testScheme R).hom := smooth_testScheme R
  have hB : Smooth (testScheme B).hom := smooth_testScheme B
  have : Smooth (testScheme B ⊗ testScheme R).hom := smooth_tensor _ _
  have : IsSeparated (testScheme B ⊗ testScheme R).hom := (isSeparatedFiniteType_tensor
    (isSeparatedFiniteType_testScheme B) (isSeparatedFiniteType_testScheme R)).1
  have hS : IsSeparated S.hom := inferInstanceAs (IsSeparated (Spec.map _))
  let := hx.toField
  have : IsAlgClosed (W.p.obj x) := ⟨hx'⟩
  have h₅ := mem_characteristicPoints_of_closed (K := W.p.obj x) hq
    (isSeparatedFiniteType_testScheme R) hG ((mem_characteristicPoints_comp_of_smooth hx f _).1 h₄)
  have h₆ : lift (testHom (ρ ≫ W.p.map u) ≫ testHom q) (testHom z) =
      (testHom (W.p.map u) ≫ f) ≫ testHom q ▷ testScheme R := by
    have hcomp {R₁ R₂ R₃ : CommAlgCat.{u} k} (f : R₁ ⟶ R₂) (g : R₂ ⟶ R₃) :
        testHom (f ≫ g) = testHom g ≫ testHom f := (algSpec (CommRingCat.of k)).map_comp _ _
    rw [← hz, hcomp, hcomp, Category.assoc, Category.assoc, ← hf, comp_lift]
  exact h₆ ▸ h₅

end SatakeTheory.MainEquivalence

end
