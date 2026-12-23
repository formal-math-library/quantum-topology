import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.Proofs.ChartResidues
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.Proofs.ChartTransgression

/-!
# Classes of degree two on schemes with a transition of non-zero residue

Let a map from a scheme to a prestack with automorphisms `𝔾ₘ` be trivialised on two affine charts.
If the logarithmic differential of the transition is no sum of forms of the charts and an exact
one, non-zero classes of degree two stay non-zero on the de Rham prestack of the scheme.

See more: Hartshorne, *On the de Rham cohomology of algebraic varieties*, Chapter II.

## Main results

* `LanglandsSpectral.FrameTorsor.pointClassPullback_ne_zero_of_charts`.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Opposite
open InfinityCat InfinityFoundations
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open LanglandsSpectral.RK1 SatakeTheory.RankOne.LanglandsSpectral.RK1 LanglandsSpectral.CurveClasses
  SatakeTheory.RankOne.LanglandsSpectral.CurveClasses AlgebraicGeometry
open SatakeTheory.RankOne.LanglandsStatement.RankOne (gmSpec gmPointsEquiv)
open DerivedGeometry.SmoothCrystals (structureMap)
open KaehlerDifferential (D)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.FrameTorsor

open _root_.LanglandsSpectral.FrameTorsor

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves
  preadditive_hoSheaves hasShift_hoSheaves hasZeroObject_hoSheaves
  additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The algebra under a map of points, without the identifications. -/
theorem map_base_hom {P : CommAlgCat.{u} k ⥤ Type u} {X : ClassicalPrestack k}
    (f : (ofFunctor P).toBasedCategory ⥤ᵇ X.toBasedCategory) {z z' : (ofFunctor P).obj}
    (m : z ⟶ z') : X.p.map (f.map m) =
      eqToHom (f.w_obj z) ≫ m.1 ≫ eqToHom (f.w_obj z').symm :=
  Functor.congr_hom f.w m

variable [IsAlgClosed k] {X : ClassicalPrestack k}
  (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
    ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj
      ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m →
      e R' ⟨g', hg'⟩ = ((Scheme.schemePoints (CommRingCat.of k)).obj
        (gmSpec (CommRingCat.of k))).map
          ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
  (hG : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
    ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include e he hG in
/-- **A transition of non-zero residue keeps classes of degree two non-zero.** -/
theorem pointClassPullback_ne_zero_of_charts
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf X.deRham ⟶ (hoPullback (toPoint X.deRham)).obj L) (hc : c ≠ 0)
    {Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (f : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y)).toBasedCategory ⥤ᵇ
      X.toBasedCategory)
    {A₁ A₂ A : Type u} [CommRing A₁] [Algebra k A₁] [Algebra.Smooth k A₁] [CommRing A₂]
    [Algebra k A₂] [Algebra.Smooth k A₂] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    [IsDomain A] [Algebra A₁ A] [IsScalarTower k A₁ A] [Algebra A₂ A] [IsScalarTower k A₂ A]
    (d₁ : CoordinateSystem k A₁ (Fin 1)) (d₂ : CoordinateSystem k A₂ (Fin 1))
    (d : CoordinateSystem k A (Fin 1))
    {z₁ z₂ z : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y)).obj}
    (m₁ : z₁ ⟶ z) (m₂ : z₂ ⟶ z) (hz₁ : z₁.1 = CommAlgCat.of k A₁)
    (hz₂ : z₂.1 = CommAlgCat.of k A₂) (hz : z.1 = CommAlgCat.of k A)
    (hm₁ : m₁.1 = eqToHom hz₁ ≫ CommAlgCat.ofHom (structureMap k A₁ A) ≫ eqToHom hz.symm)
    (hm₂ : m₂.1 = eqToHom hz₂ ≫ CommAlgCat.ofHom (structureMap k A₂ A) ≫ eqToHom hz.symm)
    (α₁ : G.obj z₁.1 ⟶ f.obj z₁)
    (hα₁ : X.p.map α₁ = eqToHom ((G.w_obj z₁.1).trans (f.w_obj z₁).symm))
    (α₂ : G.obj z₂.1 ⟶ f.obj z₂)
    (hα₂ : X.p.map α₂ = eqToHom ((G.w_obj z₂.1).trans (f.w_obj z₂).symm))
    (β₁ β₂ : G.obj z.1 ⟶ f.obj z)
    (hβ₁ : X.p.map β₁ = eqToHom ((G.w_obj z.1).trans (f.w_obj z).symm))
    (hβ₂ : X.p.map β₂ = eqToHom ((G.w_obj z.1).trans (f.w_obj z).symm))
    (h₁ : G.map m₁.1 ≫ β₁ = α₁ ≫ f.map m₁) (h₂ : G.map m₂.1 ≫ β₂ = α₂ ≫ f.map m₂)
    (g : {g : G.obj z.1 ⟶ G.obj z.1 // X.p.map g = 𝟙 _}) (hg : g.1 ≫ β₁ = β₂) (v : Aˣ)
    (hv : ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).map
      (eqToHom hz) (e z.1 g) = (gmPointsEquiv (k := CommRingCat.of k) (CommAlgCat.of k A)).symm v)
    (hne : ∀ (η₁ : Ω[A₁⁄k]) (η₂ : Ω[A₂⁄k]) (q : A), (↑v⁻¹ : A) • D k A v ≠
      KaehlerDifferential.map k k A₁ A η₁ + KaehlerDifferential.map k k A₂ A η₂ + D k A q) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) f) c ≠ 0 := by
  obtain ⟨⟨R₁, x₁⟩, rfl⟩ : ∃ p, z₁ = p := ⟨_, rfl⟩
  obtain ⟨R₂, x₂⟩ := z₂
  obtain ⟨R, x⟩ := z
  change R₁ = _ at hz₁
  change R₂ = _ at hz₂
  change R = _ at hz
  subst hz₁ hz₂ hz
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm₁ hm₂
  obtain ⟨ρ₁, hρ₁⟩ := m₁
  obtain ⟨ρ₂, hρ₂⟩ := m₂
  change ρ₁ = _ at hm₁
  change ρ₂ = _ at hm₂
  subst hm₁ hm₂
  intro hzero
  obtain ⟨tG, htG, key⟩ := exists_transgression_charts G e he hG iL c hc
  obtain ⟨ω₁, ω₂, hω⟩ := key f hzero _ _ x₁ x₂ x hρ₁ hρ₂
    (frameOfMap G (f.w_obj ⟨_, x₁⟩) α₁ hα₁) (frameOfMap G (f.w_obj ⟨_, x₂⟩) α₂ hα₂)
    ((gmPointsEquiv (k := CommRingCat.of k) (CommAlgCat.of k A)).symm v) (by
      refine (congrArg₂ (fun φ ψ => ((Scheme.schemePoints (CommRingCat.of k)).obj
          (gmSpec (CommRingCat.of k))).map (eqToHom (f.w_obj ⟨_, x⟩))
            (frameTransition G e he (f.obj ⟨_, x⟩) φ ψ))
        (frames_map_frameOfMap G (f.w_obj ⟨_, x₁⟩) (f.w_obj ⟨_, x⟩) α₁ hα₁ β₁ hβ₁ _ _
          (map_base_hom f _) h₁)
        (frames_map_frameOfMap G (f.w_obj ⟨_, x₂⟩) (f.w_obj ⟨_, x⟩) α₂ hα₂ β₂ hβ₂ _ _
          (map_base_hom f _) h₂)).trans
        ((frameTransition_frameOfMap G e he _ β₁ β₂ hβ₁ hβ₂ g hg).trans (Eq.trans ?_ hv))
      exact (ConcreteCategory.congr_hom (((Scheme.schemePoints (CommRingCat.of k)).obj
        (gmSpec (CommRingCat.of k))).map_id _) _).symm)
  obtain ⟨η₁, η₂, q, hq⟩ := exists_dlog_eq_add d₁ d₂ d v htG hω
  exact hne η₁ η₂ q hq

end SatakeTheory.RankOne.LanglandsSpectral.FrameTorsor

end
