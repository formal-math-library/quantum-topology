import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.TestCharts
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.GermDifferential
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.OpenClassicalPoints

/-!
# An affine test point over two charts of a curve

Two affine opens of an integral scheme glued along a rational function `τ` receive a point of an
affine scheme covered by their two inverse images, such that a function on the overlap that is a
ratio of units upstairs is a ratio of units of the two opens.  It detects line bundles trivial at
every affine point.

Original citation: Jouanolou, Une suite exacte de Mayer-Vietoris en K-théorie algébrique.
See more: Asok, The Jouanolou-Thomason homotopy lemma, Theorem 1.1 and Corollary 3.2 (after
Jouanolou, 1973).

## Main results

* `LanglandsSpectral.CurveClasses.restrict_openPoint`: restrictions of the points of opens.
* `LanglandsSpectral.CurveClasses.exists_affineTestPoint`: the point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry Limits
open SatakeTheory.RankOne.SmoothCrystalsLight (openPoint)
open ClassicalLanglands (germAlgHom)
open AlgebraicSet (functionFieldAlgebra)

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

open _root_.LanglandsSpectral.CurveClasses

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Restriction of functions as a map of algebras in the category. -/
abbrev restrictionHom {U W : X.left.Opens} (h : W ≤ U) :
    CommAlgCat.of k Γ(X.left, U) ⟶ CommAlgCat.of k Γ(X.left, W) :=
  CommAlgCat.ofHom (restrictSections X h)

/-- **The point of an open restricts to that of a smaller one.** -/
theorem restrict_openPoint {U W : X.left.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (h : W ≤ U) :
    (algSpec (CommRingCat.of k)).map (restrictionHom h).op ≫ openPoint hU = openPoint hW :=
  Over.OverMorphism.ext (hU.map_fromSpec hW (homOfLE h).op)

/-- Two points of the localisations that agree on the localisation at the product glue. -/
theorem exists_glued_point {R : CommAlgCat.{u} k} {e : R} {Z : Over (Spec (CommRingCat.of k))}
    (p₁ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (Localization.Away (1 - e)))) ⟶ Z)
    (p₂ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (Localization.Away e))) ⟶ Z)
    (σ₁ : Localization.Away (1 - e) →ₐ[R] Localization.Away ((1 - e) * e))
    (σ₂ : Localization.Away e →ₐ[R] Localization.Away ((1 - e) * e))
    (h : (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (σ₁.restrictScalars k)).op ≫ p₁ =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (σ₂.restrictScalars k)).op ≫ p₂) :
    ∃ p : (algSpec (CommRingCat.of k)).obj (op R) ⟶ Z,
      (algSpec (CommRingCat.of k)).map
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away (1 - e)))).op ≫ p = p₁ ∧
        (algSpec (CommRingCat.of k)).map
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away e))).op ≫ p = p₂ := by
  let s : ULift.{u} Bool → R := fun b => cond b.down (1 - e) e
  have hs : Ideal.span (Set.range s) = ⊤ := (Ideal.eq_top_iff_one _).2 (by
    have h₁ : (1 - e) ∈ Ideal.span (Set.range s) := Ideal.subset_span ⟨⟨true⟩, rfl⟩
    have h₂ : e ∈ Ideal.span (Set.range s) := Ideal.subset_span ⟨⟨false⟩, rfl⟩
    simpa using Ideal.add_mem _ h₁ h₂)
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of R) s hs).openCover
  let m : ∀ b, 𝒰.X b ⟶ Z.left := fun ⟨b⟩ => match b with
    | true => p₁.left
    | false => p₂.left
  have key : pullback.fst (𝒰.f ⟨true⟩) (𝒰.f ⟨false⟩) ≫ m ⟨true⟩ =
      pullback.snd (𝒰.f ⟨true⟩) (𝒰.f ⟨false⟩) ≫ m ⟨false⟩ := by
    let i₁₂ : Spec (CommRingCat.of (Localization.Away ((1 - e) * e))) ⟶ Spec (CommRingCat.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R _))
    have : IsOpenImmersion i₁₂ := IsOpenImmersion.of_isLocalization ((1 - e) * e)
    let d := pullback.fst (𝒰.f ⟨true⟩) (𝒰.f ⟨false⟩) ≫ 𝒰.f ⟨true⟩
    have hr : Set.range d ⊆ Set.range i₁₂ := by
      rintro _ ⟨y, rfl⟩
      refine (PrimeSpectrum.localization_away_comap_range _ ((1 - e) * e)).ge ?_
      intro hy
      rcases (PrimeSpectrum.isPrime _).mem_or_mem hy with hy | hy
      · exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (1 - e)) (1 - e)).le
          ⟨pullback.fst (𝒰.f ⟨true⟩) (𝒰.f ⟨false⟩) y, rfl⟩ hy
      · refine (PrimeSpectrum.localization_away_comap_range (Localization.Away e) e).le
          ⟨pullback.snd (𝒰.f ⟨true⟩) (𝒰.f ⟨false⟩) y, ?_⟩ hy
        exact (congrArg (fun t : pullback (𝒰.f ⟨true⟩) (𝒰.f ⟨false⟩) ⟶
            Spec (CommRingCat.of R) => t y)
          pullback.condition).symm
    let l := IsOpenImmersion.lift i₁₂ d hr
    have e₁ : l ≫ Spec.map (CommRingCat.ofHom σ₁.toRingHom) =
        pullback.fst (𝒰.f ⟨true⟩) (𝒰.f ⟨false⟩) := by
      refine (cancel_mono (𝒰.f ⟨true⟩)).1 ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (l ≫ ·) ?_).trans (IsOpenImmersion.lift_fac i₁₂ d hr)
      exact (Spec.map_comp _ _).symm.trans
        (congrArg (fun t => Spec.map (CommRingCat.ofHom t)) σ₁.comp_algebraMap)
    have e₂ : l ≫ Spec.map (CommRingCat.ofHom σ₂.toRingHom) =
        pullback.snd (𝒰.f ⟨true⟩) (𝒰.f ⟨false⟩) := by
      refine (cancel_mono (𝒰.f ⟨false⟩)).1 ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (l ≫ ·) ?_).trans
        ((IsOpenImmersion.lift_fac i₁₂ d hr).trans pullback.condition)
      exact (Spec.map_comp _ _).symm.trans
        (congrArg (fun t => Spec.map (CommRingCat.ofHom t)) σ₂.comp_algebraMap)
    rw [← e₁, ← e₂, Category.assoc, Category.assoc]
    exact congrArg (l ≫ ·) (congrArg CommaMorphism.left h)
  have hm : ∀ a b, pullback.fst (𝒰.f a) (𝒰.f b) ≫ m a = pullback.snd (𝒰.f a) (𝒰.f b) ≫ m b := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩
    · rw [(cancel_mono (𝒰.f ⟨false⟩)).1 pullback.condition]
    · rw [← pullbackSymmetry_hom_comp_fst, ← pullbackSymmetry_hom_comp_snd, Category.assoc,
        Category.assoc, key]
    · exact key
    · rw [(cancel_mono (𝒰.f ⟨true⟩)).1 pullback.condition]
  refine ⟨Over.homMk (𝒰.glueMorphisms m hm) (𝒰.hom_ext _ _ ?_),
    Over.OverMorphism.ext (𝒰.ι_glueMorphisms m hm ⟨true⟩),
    Over.OverMorphism.ext (𝒰.ι_glueMorphisms m hm ⟨false⟩)⟩
  rintro ⟨_ | _⟩
  · rw [Scheme.Cover.ι_glueMorphisms_assoc]
    exact (Over.w p₂).trans (Over.w ((algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away e))).op)).symm
  · rw [Scheme.Cover.ι_glueMorphisms_assoc]
    exact (Over.w p₁).trans (Over.w ((algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away (1 - e)))).op)).symm

variable [AlgebraicGeometry.IsIntegral X.left]

/-- The germ of a restriction. -/
theorem germAlgHom_restrictSections {U W : X.left.Opens} [Nonempty U] [Nonempty W] (h : W ≤ U)
    (x : Γ(X.left, U)) : germAlgHom W (restrictSections X h x) = germAlgHom U x :=
  X.left.presheaf.germ_res_apply _ _ _ _

/-- **The affine test point.**  Two affine opens glued along `τ` receive an affine point whose
localisations go to the two opens, and a function on the overlap that becomes there a ratio of
units is a ratio of units of the opens. -/
theorem exists_affineTestPoint {U₁ U₂ : X.left.Opens} [Nonempty U₁] [Nonempty U₂]
    [Nonempty ↑(U₁ ⊓ U₂)] (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    (hW : IsAffineOpen (U₁ ⊓ U₂)) :
    letI := functionFieldAlgebra X.hom
    ∀ {τ : X.left.functionField}, τ ≠ 0 → τ ∈ (germAlgHom U₁).range →
      τ⁻¹ ∈ (germAlgHom U₂).range →
      (∀ x ∈ (germAlgHom U₁).range, ∃ n : ℕ, x * τ⁻¹ ^ n ∈ (germAlgHom U₂).range) →
      (∀ x ∈ (germAlgHom U₂).range, ∃ n : ℕ, x * τ ^ n ∈ (germAlgHom U₁).range) →
      (∀ x ∈ (germAlgHom (U₁ ⊓ U₂)).range, ∃ n : ℕ, x * τ ^ n ∈ (germAlgHom U₁).range) →
      ∃ (R R₁ R₂ R₁₂ : CommAlgCat.{u} k) (ρ₁ : R ⟶ R₁) (ρ₂ : R ⟶ R₂) (σ₁ : R₁ ⟶ R₁₂)
        (σ₂ : R₂ ⟶ R₁₂) (φ₁ : CommAlgCat.of k Γ(X.left, U₁) ⟶ R₁)
        (φ₂ : CommAlgCat.of k Γ(X.left, U₂) ⟶ R₂)
        (φ : CommAlgCat.of k Γ(X.left, U₁ ⊓ U₂) ⟶ R₁₂)
        (p : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X),
        ρ₁ ≫ σ₁ = ρ₂ ≫ σ₂ ∧ restrictionHom inf_le_left ≫ φ = φ₁ ≫ σ₁ ∧
        restrictionHom inf_le_right ≫ φ = φ₂ ≫ σ₂ ∧
        (algSpec (CommRingCat.of k)).map ρ₁.op ≫ p =
          (algSpec (CommRingCat.of k)).map φ₁.op ≫ openPoint hU₁ ∧
        (algSpec (CommRingCat.of k)).map ρ₂.op ≫ p =
          (algSpec (CommRingCat.of k)).map φ₂.op ≫ openPoint hU₂ ∧
        ∀ (c : Γ(X.left, U₁ ⊓ U₂)ˣ) (u : R₁ˣ) (v : R₂ˣ),
          σ₂.hom (v : R₂) * φ.hom (c : Γ(X.left, U₁ ⊓ U₂)) = σ₁.hom (u : R₁) →
            ∃ (r : Γ(X.left, U₁)ˣ) (s : Γ(X.left, U₂)ˣ),
              (c : Γ(X.left, U₁ ⊓ U₂)) * restrictSections X inf_le_right (s : Γ(X.left, U₂)) =
                restrictSections X inf_le_left (r : Γ(X.left, U₁)) := by
  let _ := functionFieldAlgebra X.hom
  intro τ hτ hτ₁ hτ₂ h₁₂ h₂₁ h₀
  obtain ⟨R, _, _, e, φ₁, φ₂, φ, σ₁, σ₂, hφ₁, hφ₂, hdesc⟩ :=
    exists_testCharts (germAlgHom U₁) (germAlgHom U₂) (germAlgHom (U₁ ⊓ U₂))
      (X.left.germToFunctionField_injective U₁) (X.left.germToFunctionField_injective U₂)
      (X.left.germToFunctionField_injective _) (restrictSections X inf_le_left)
      (restrictSections X inf_le_right) (germAlgHom_restrictSections inf_le_left)
      (germAlgHom_restrictSections inf_le_right) hτ hτ₁ hτ₂ h₁₂ h₂₁ h₀
  let R' := CommAlgCat.of k R
  let S₁ := CommAlgCat.of k (Localization.Away (1 - e))
  let S₂ := CommAlgCat.of k (Localization.Away e)
  let φ₁' : CommAlgCat.of k Γ(X.left, U₁) ⟶ S₁ := CommAlgCat.ofHom φ₁
  let φ₂' : CommAlgCat.of k Γ(X.left, U₂) ⟶ S₂ := CommAlgCat.ofHom φ₂
  let φ' : CommAlgCat.of k Γ(X.left, U₁ ⊓ U₂) ⟶
      CommAlgCat.of k (Localization.Away ((1 - e) * e)) := CommAlgCat.ofHom φ
  have e₁ : restrictionHom inf_le_left ≫ φ' = φ₁' ≫ CommAlgCat.ofHom (σ₁.restrictScalars k) :=
    CommAlgCat.hom_ext (AlgHom.ext hφ₁)
  have e₂ : restrictionHom inf_le_right ≫ φ' = φ₂' ≫ CommAlgCat.ofHom (σ₂.restrictScalars k) :=
    CommAlgCat.hom_ext (AlgHom.ext hφ₂)
  obtain ⟨p, hp₁, hp₂⟩ := exists_glued_point (R := R') (e := e)
    ((algSpec (CommRingCat.of k)).map φ₁'.op ≫ openPoint hU₁)
    ((algSpec (CommRingCat.of k)).map φ₂'.op ≫ openPoint hU₂) σ₁ σ₂ (by
      rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← op_comp, ← op_comp, ← e₁, ← e₂,
        op_comp, op_comp, Functor.map_comp_assoc, Functor.map_comp_assoc,
        restrict_openPoint hU₁ hW, restrict_openPoint hU₂ hW])
  exact ⟨R', S₁, S₂, _, CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away (1 - e))),
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away e)),
        CommAlgCat.ofHom (σ₁.restrictScalars k),
    CommAlgCat.ofHom (σ₂.restrictScalars k), φ₁', φ₂', φ', p,
    CommAlgCat.hom_ext (AlgHom.ext fun (r : R) =>
      show σ₁ (algebraMap R _ r) = σ₂ (algebraMap R _ r) from
        (σ₁.commutes r).trans (σ₂.commutes r).symm),
    e₁, e₂, hp₁, hp₂, hdesc⟩

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses
