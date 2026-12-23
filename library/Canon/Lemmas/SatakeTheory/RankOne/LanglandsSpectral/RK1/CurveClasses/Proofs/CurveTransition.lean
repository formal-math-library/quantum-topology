import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.Proofs.TransitionClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.TransitionUnit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TopDeRham.Cover

/-!
# Classes of degree two along a map of a curve to the classifying stack of `𝔾ₘ`

Let a map from a smooth projective curve to the classifying stack of `𝔾ₘ` be trivialised on two
affine opens with coordinates covering it.  If the logarithmic differential of the transition is no
sum of forms of the two opens, the map keeps non-zero classes of degree two non-zero.

See more: Hartshorne, *On the de Rham cohomology of algebraic varieties*, Chapter II.

## Main results

* `LanglandsSpectral.CurveClasses.pointClassPullback_ne_zero_of_transition`.
-/

universe u

open CategoryTheory SSet Opposite TopologicalSpace
open InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry
open ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands
open SatakeTheory.RankOne.LanglandsSpectral.RK1 (classifyingGm trivialPointGm autTrivialPointGmEquiv
  exists_smooth_reach_trivialPointGm autTrivialPointGmEquiv_natural pointClassPullback)
open SatakeTheory.RankOne.LanglandsStatement.RankOne (gmSpec gmPointsEquiv)
open KaehlerDifferential (D)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves
  RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves
  RK1.additive_shift_hoSheaves RK1.pretriangulated_hoSheaves

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [AlgebraicGeometry.IsIntegral X.left]

/-- A transition of non-zero residue on a curve, for any point with automorphisms `𝔾ₘ`. -/
theorem pointClassPullback_ne_zero_of_transition_aux {X₀ : ClassicalPrestack (CommRingCat.of k)}
    (G : (ClassicalPrestack.base (CommRingCat.of k)).toBasedCategory ⥤ᵇ X₀.toBasedCategory)
    (e : ∀ R : (ClassicalPrestack.base (CommRingCat.of k)).obj,
      {g : G.obj R ⟶ G.obj R // X₀.p.map g = 𝟙 _} ≃
        ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj
          ((ClassicalPrestack.base (CommRingCat.of k)).p.obj R))
    (he : ∀ {R R' : (ClassicalPrestack.base (CommRingCat.of k)).obj} (m : R ⟶ R')
      (g : G.obj R ⟶ G.obj R) (hg : X₀.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R')
      (hg' : X₀.p.map g' = 𝟙 _), G.map m ≫ g' = g ≫ G.map m →
        e R' ⟨g', hg'⟩ = ((Scheme.schemePoints (CommRingCat.of k)).obj
          (gmSpec (CommRingCat.of k))).map
            ((ClassicalPrestack.base (CommRingCat.of k)).p.map m) (e R ⟨g, hg⟩))
    (hG : ∀ (x : X₀.obj) (p : PrimeSpectrum (X₀.p.obj x)),
      ∃ (z : (ClassicalPrestack.base (CommRingCat.of k)).obj) (b : X₀.obj) (m : x ⟶ b),
        Nonempty (G.obj z ⟶ b) ∧ (X₀.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X₀.p.map m).hom.toRingHom))
    (F : (schemePrestack X).toBasedCategory ⥤ᵇ X₀.toBasedCategory)
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf (ClassicalPrestack.deRham (k := k) X₀) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) X₀))).obj L) (hc : c ≠ 0)
    {U₁ U₂ : X.left.Opens} [Nonempty U₁] [Nonempty U₂] [Nonempty ↑(U₁ ⊓ U₂)]
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hW : IsAffineOpen (U₁ ⊓ U₂))
    (hcov : U₁ ⊔ U₂ = ⊤)
    (d₁ : CoordinateSystem k Γ(X.left, U₁) (Fin 1)) (d₂ : CoordinateSystem k Γ(X.left, U₂) (Fin 1))
    (d : CoordinateSystem k Γ(X.left, U₁ ⊓ U₂) (Fin 1))
    {α₁ : G.obj (chartPoint hU₁).1 ⟶ F.obj (chartPoint hU₁)}
    {α₂ : G.obj (chartPoint hU₂).1 ⟶ F.obj (chartPoint hU₂)}
    {β₁ β₂ : G.obj (chartPoint hW).1 ⟶ F.obj (chartPoint hW)}
    (hα₁ : ∃ h, X₀.p.map α₁ = eqToHom h) (hα₂ : ∃ h, X₀.p.map α₂ = eqToHom h)
    (hβ₁ : ∃ h, X₀.p.map β₁ = eqToHom h) (hβ₂ : ∃ h, X₀.p.map β₂ = eqToHom h)
    (ea₁ : G.map (chartRestriction hU₁ hW inf_le_left).1 ≫ β₁ =
      α₁ ≫ F.map (chartRestriction hU₁ hW inf_le_left))
    (ea₂ : G.map (chartRestriction hU₂ hW inf_le_right).1 ≫ β₂ =
      α₂ ≫ F.map (chartRestriction hU₂ hW inf_le_right))
    (g : G.obj (chartPoint hW).1 ⟶ G.obj (chartPoint hW).1) (hgv : X₀.p.map g = 𝟙 _)
    (hg : g ≫ β₁ = β₂) (v : Γ(X.left, U₁ ⊓ U₂)ˣ)
    (hv : e (chartPoint hW).1 ⟨g, hgv⟩ =
      (gmPointsEquiv (k := CommRingCat.of k) (CommAlgCat.of k Γ(X.left, U₁ ⊓ U₂))).symm v)
    (hne : (↑v⁻¹ : Γ(X.left, U₁ ⊓ U₂)) • D k Γ(X.left, U₁ ⊓ U₂) v ∉
      LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
        LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂))) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) F) c ≠ 0 := by
  let _ := (restrictSections X (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).toRingHom.toAlgebra
  let _ := (restrictSections X (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U₁) Γ(X.left, U₁ ⊓ U₂) :=
    IsScalarTower.of_algebraMap_eq' (restrictSections X inf_le_left).comp_algebraMap.symm
  have : IsScalarTower k Γ(X.left, U₂) Γ(X.left, U₁ ⊓ U₂) :=
    IsScalarTower.of_algebraMap_eq' (restrictSections X inf_le_right).comp_algebraMap.symm
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := smooth_sections (X := X) hU₁
  have := smooth_sections (X := X) hU₂
  have := smooth_sections (X := X) hW
  refine FrameTorsor.pointClassPullback_ne_zero_of_charts (k := k) G e he hG iL c hc F d₁ d₂ d
    (chartRestriction hU₁ hW inf_le_left) (chartRestriction hU₂ hW inf_le_right) rfl rfl rfl rfl rfl
    α₁ hα₁.choose_spec α₂ hα₂.choose_spec β₁ β₂ hβ₁.choose_spec hβ₂.choose_spec ea₁ ea₂
    ⟨g, hgv⟩ hg v ?_ fun η₁ η₂ q hq => ?_
  · exact (ConcreteCategory.congr_hom (((Scheme.schemePoints (CommRingCat.of k)).obj
      (gmSpec (CommRingCat.of k))).map_id _) _).trans hv
  · obtain ⟨r, -, hD, hker⟩ := exists_overlapResidue hU₁ hU₂ hcov
    refine hne (hker ▸ ?_)
    rw [LinearMap.mem_ker, hq, map_add, hD, add_zero, ← LinearMap.mem_ker, hker]
    exact Submodule.mem_sup.2 ⟨_, ⟨η₁, rfl⟩, _, ⟨η₂, rfl⟩, rfl⟩

/-- **A transition of non-zero residue keeps classes of degree two non-zero on a curve.** -/
theorem pointClassPullback_ne_zero_of_transition
    (F : (schemePrestack X).toBasedCategory ⥤ᵇ
      (classifyingGm (CommRingCat.of k)).toBasedCategory)
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k))) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k)
        (classifyingGm (CommRingCat.of k))))).obj L) (hc : c ≠ 0)
    {U₁ U₂ : X.left.Opens} [Nonempty U₁] [Nonempty U₂] [Nonempty ↑(U₁ ⊓ U₂)]
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hW : IsAffineOpen (U₁ ⊓ U₂))
    (hcov : U₁ ⊔ U₂ = ⊤)
    (d₁ : CoordinateSystem k Γ(X.left, U₁) (Fin 1)) (d₂ : CoordinateSystem k Γ(X.left, U₂) (Fin 1))
    (d : CoordinateSystem k Γ(X.left, U₁ ⊓ U₂) (Fin 1))
    {α₁ : (trivialPointGm _).obj (chartPoint hU₁).1 ⟶ F.obj (chartPoint hU₁)}
    {α₂ : (trivialPointGm _).obj (chartPoint hU₂).1 ⟶ F.obj (chartPoint hU₂)}
    (hα₁ : IsTrivialisation α₁) (hα₂ : IsTrivialisation α₂)
    {α₁' α₂' : (trivialPointGm _).obj (chartPoint hW).1 ⟶ F.obj (chartPoint hW)}
    (hα₁' : IsTrivialisation α₁') (hα₂' : IsTrivialisation α₂')
    (ea₁ : (trivialPointGm _).map (chartRestriction hU₁ hW inf_le_left).1 ≫ α₁' =
      α₁ ≫ F.map (chartRestriction hU₁ hW inf_le_left))
    (ea₂ : (trivialPointGm _).map (chartRestriction hU₂ hW inf_le_right).1 ≫ α₂' =
      α₂ ≫ F.map (chartRestriction hU₂ hW inf_le_right))
    (hne : (↑(trivialisationRatio hα₁' hα₂')⁻¹ : Γ(X.left, U₁ ⊓ U₂)) •
        D k Γ(X.left, U₁ ⊓ U₂) (trivialisationRatio hα₁' hα₂' : Γ(X.left, U₁ ⊓ U₂)ˣ) ∉
      LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
        LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂))) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) F) c ≠ 0 := by
  obtain ⟨g, hgv, hg⟩ := exists_comparison hα₁' hα₂'
  have hv : autTrivialPointGmEquiv (chartPoint hW).1 ⟨g, hgv⟩ =
      (gmPointsEquiv (chartPoint hW).1).symm (trivialisationRatio hα₁' hα₂') := by
    rw [trivialisationRatio_eq hα₁' hα₂' g hgv hg, trivialUnit, Equiv.symm_apply_apply]
  have he := @autTrivialPointGmEquiv_natural (CommRingCat.of k)
  have hG := @exists_smooth_reach_trivialPointGm (CommRingCat.of k)
  generalize trivialisationRatio hα₁' hα₂' = v at hne hv
  obtain ⟨w₁, hw₁⟩ := hα₁
  obtain ⟨w₂, hw₂⟩ := hα₂
  obtain ⟨w₁', hw₁'⟩ := hα₁'
  obtain ⟨w₂', hw₂'⟩ := hα₂'
  revert he hv
  generalize @autTrivialPointGmEquiv (CommRingCat.of k) = e
  intro hv he
  revert e hG hw₁ hw₂ hw₁' hw₂' hgv hg ea₁ ea₂ g α₁ α₂ α₁' α₂' w₁ w₂ w₁' w₂'
  generalize trivialPointGm (CommRingCat.of k) = G
  revert G F c
  generalize classifyingGm (CommRingCat.of k) = X₀
  revert X₀
  -- the identity keeps the proof from being unfolded at the classifying stack
  refine @id _ ?_
  intro X₀ F c hc G α₁ α₂ α₁' α₂' ea₁ ea₂ g hgv hg hG w₁ hw₁ w₂ hw₂ w₁' hw₁' w₂' hw₂' e he hv
  exact pointClassPullback_ne_zero_of_transition_aux G e he hG F iL c hc hU₁ hU₂ hW hcov d₁ d₂ d
    ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ⟨w₁', hw₁'⟩ ⟨w₂', hw₂'⟩ ea₁ ea₂ g hgv hg v hv hne

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

end
