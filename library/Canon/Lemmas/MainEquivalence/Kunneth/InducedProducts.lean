import Canon.Lemmas.MainEquivalence.Isogeny.ChainPoints
import Canon.Lemmas.MainEquivalence.Kunneth.FramedBundles

/-!
# Products with a bundle that has sections are induced

The product of a torsor with a torsor that has a section is induced along the inclusion of the first
group in the product.  So are the products of a chain of modifications with a bundle that has a
section on the curve.

## Main definitions

* `MainEquivalence.factorAlong`: the map of a torsor to its product with one that has a section.
* `MainEquivalence.inducedProducts`: the products of a chain with such a bundle, as induced bundles.

## Main results

* `MainEquivalence.map_inducedProducts`: maps of products are maps of induced bundles.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsStatement LanglandsSpectral AlgebraicGeometry.SchemeTorsor
open scoped MonObj

namespace MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {φ : H →ₐc[k] H₁}
  (h₁ : algHomEquivSpec (φ : H →ₐ[k] H₁) ≫ algHomEquivSpec (φ₁ : H₁ →ₐ[k] H) = 𝟙 (hopfGroup k H₁))
  (h₂ : algHomEquivSpec (φ : H →ₐ[k] H₁) ≫ algHomEquivSpec (φ₂ : H₂ →ₐ[k] H) =
    (1 : hopfGroup k H₁ ⟶ hopfGroup k H₂))

section Torsors

variable {Y Y' Z : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor (hopfGroup k H) Y}
  {E : SchemeTorsor (hopfGroup k H₁) Y} {P : SchemeTorsor (hopfGroup k H₂) Z} {y : Y ⟶ Z}
  (T : PairMaps (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) F E P y)
  {σ : Y ⟶ P.tot} (hσ : σ ≫ P.proj = y)

/-- **The map of a torsor to its product with a torsor that has a section.** -/
def factorAlong : TorsorMapAlong φ E F :=
  have w : 𝟙 E.tot ≫ E.proj ≫ y = (E.proj ≫ σ) ≫ P.proj := by
    rw [Category.id_comp, Category.assoc, hσ]
  have hl := T.isPullback.lift_fst (𝟙 _) (E.proj ≫ σ) w
  have hr := T.isPullback.lift_snd (𝟙 _) (E.proj ≫ σ) w
  { hom := T.isPullback.lift (𝟙 _) (E.proj ≫ σ) w
    hom_proj := by rw [← T.left_proj, IsPullback.lift_fst_assoc, Category.id_comp]
    act_hom := by
      apply T.hom_ext
      · rw [Category.assoc, hl, Category.assoc, T.act_left, comp_lift_assoc, lift_fst_assoc,
          lift_snd_assoc, Category.assoc, hl, Category.assoc, h₁]
        simp
      · rw [Category.assoc, hr, Category.assoc, T.act_right, comp_lift_assoc, lift_fst_assoc,
          lift_snd_assoc, Category.assoc, hr, Category.assoc, h₂, MonObj.comp_one]
        exact ((reassoc_of% E.act_proj) σ).trans (P.action.act_one_point _).symm }

@[reassoc]
theorem factorAlong_left : (factorAlong h₁ h₂ T hσ).hom ≫ T.left = 𝟙 _ :=
  T.isPullback.lift_fst _ _ _

theorem factorAlong_right : (factorAlong h₁ h₂ T hσ).hom ≫ T.right = E.proj ≫ σ :=
  T.isPullback.lift_snd _ _ _

/-- Maps of products are compatible with these maps. -/
theorem factorAlong_natural {F' : SchemeTorsor (hopfGroup k H) Y'}
    {E' : SchemeTorsor (hopfGroup k H₁) Y'} {y' : Y' ⟶ Z} (T' : PairMaps
      (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) F' E' P y')
    {f : Y' ⟶ Y} (hf : f ≫ y = y') (m : MapOver f E' E) {σ' : Y' ⟶ P.tot} (hσ' : σ' ≫ P.proj = y')
    (h : f ≫ σ = σ') : m.hom ≫ (factorAlong h₁ h₂ T hσ).hom =
      (factorAlong h₁ h₂ T' hσ').hom ≫ (T.mapOver T' hf m).hom := by
  apply T.hom_ext
  · rw [Category.assoc, factorAlong_left, Category.assoc, PairMaps.mapOver_left,
      factorAlong_left_assoc, Category.comp_id]
  · rw [Category.assoc, factorAlong_right, Category.assoc, PairMaps.mapOver_right,
      factorAlong_right, ← h, m.isPullback.w_assoc]

end Torsors

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}
  (T : ChainBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) A a)
  (S : ChainBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) B b)
  (σ : NodeLifts P A a) (τ : NodeLifts P B b)

/-- **Products of a chain with a bundle that has sections are induced.** -/
abbrev inducedProducts : InducedBundles φ A where
  torsor := T.torsor
  restrict := T.restrict
  restrict_refl := T.restrict_refl
  restrict_trans := T.restrict_trans
  along n := factorAlong h₁ h₂ (T.pairs n) (σ.lift_proj n)
  restrict_along {n n'} h := factorAlong_natural h₁ h₂ (T.pairs n) (σ.lift_proj n) (T.pairs n')
    (functionsTestHom_nodePoint A a h) (A.restrict h) (σ.lift_proj n') (σ.restrict h)

/-- Maps of products are the maps of induced bundles. -/
theorem map_inducedProducts (f : ChainPoint.Hom A B) (hf : a ≫ f.map = b)
    (h : ∀ n, functionsTestHom X (ChainPoint.liftDiscHom f.operation f.map f.points_eq n) ≫
      σ.lift (n.lift f.operation) = τ.lift n) :
    (inducedProducts h₁ h₂ T σ).map (inducedProducts h₁ h₂ S τ) f = T.map S f hf :=
  ChainPoint.Hom.ext' rfl rfl fun n => (ChainPoint.comp_restrict_self (A := T.chain) _ _).trans
    (hom_ext_along ((inducedProducts h₁ h₂ S τ).along n)
      (m := (inducedProducts h₁ h₂ T σ).mapTorsor (inducedProducts h₁ h₂ S τ) f n)
      (n := T.mapTorsor S f hf n) (((inducedProducts h₁ h₂ T σ).along_mapTorsor _ f n).trans
        (factorAlong_natural h₁ h₂ (T.pairs (n.lift f.operation)) (σ.lift_proj _) (S.pairs n)
          (liftDiscHom_nodePoint f hf n) (f.torsor n) (τ.lift_proj n) (h n))))

end MainEquivalence

end
