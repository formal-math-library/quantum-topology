import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.TransitionUnit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TopDeRham.Cover

/-!
# Transitions of maps with the same values

Let two maps from the points of a curve to the classifying stack of `𝔾ₘ` have isomorphic values
at every affine point. If one is trivialised on two affine opens with a transition whose
logarithmic differential is no sum of forms of the two opens, then so is the other.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Schnell, Complex Manifolds; McMullen, Riemann Surfaces.

## Main results

* `LanglandsSpectral.CurveClasses.dlog_notMem_sup_of_mul_eq`: units of the two opens in the
  transition do not matter.
* `LanglandsSpectral.CurveClasses.exists_trivialisations_of_values`: the transfer.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClassicalLanglands
open AlgebraicSet (functionFieldAlgebra)
open SatakeTheory.RankOne.LanglandsSpectral.RK1 (classifyingGm trivialPointGm)
open KaehlerDifferential (D)

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- The logarithmic differential of a product of units is the sum. -/
theorem dlog_mul {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (a b : Rˣ) :
    (↑(a * b)⁻¹ : R) • D k R ↑(a * b) = (↑a⁻¹ : R) • D k R ↑a + (↑b⁻¹ : R) • D k R ↑b := by
  have ha : (↑(a * b)⁻¹ : R) * ↑b = ↑a⁻¹ := by
    rw [mul_inv, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  have hb : (↑(a * b)⁻¹ : R) * ↑a = ↑b⁻¹ := by
    rw [mul_inv, Units.val_mul, mul_right_comm, Units.inv_mul, one_mul]
  conv_lhs => rw [Units.val_mul a b, Derivation.leibniz, smul_add, smul_smul, smul_smul, ha, hb]
  rw [add_comm]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The logarithmic differential of a restricted unit is a restricted form. -/
theorem dlog_restriction_mem_range {U W : X.left.Opens} (h : W ≤ U) (r : Γ(X.left, U)ˣ) :
    (↑(Units.map (restrictionHom h).hom.toRingHom.toMonoidHom r)⁻¹ : Γ(X.left, W)) •
        D k Γ(X.left, W) ↑(Units.map (restrictionHom h).hom.toRingHom.toMonoidHom r) ∈
      LinearMap.range (restrictDifferentials h) := by
  let _ := (DerivedGeometry.restrictSections X h).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(X.left, W) :=
    IsScalarTower.of_algebraMap_eq' (DerivedGeometry.restrictSections X h).comp_algebraMap.symm
  refine ⟨(↑r⁻¹ : Γ(X.left, U)) • D k Γ(X.left, U) ↑r, ?_⟩
  change KaehlerDifferential.map k k Γ(X.left, U) Γ(X.left, W) _ = _
  rw [LinearMap.map_smul, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_smul Γ(X.left, W) (↑r⁻¹ : Γ(X.left, U))]
  rfl

/-- **Units of the two opens in a transition do not matter**: two units on the overlap that differ
by restricted units have logarithmic differentials that are sums of forms of the opens at once. -/
theorem dlog_notMem_sup_of_mul_eq {U₁ U₂ : X.left.Opens} {v v' : Γ(X.left, U₁ ⊓ U₂)ˣ}
    (r : Γ(X.left, U₁)ˣ) (s : Γ(X.left, U₂)ˣ)
    (e : v * Units.map (restrictionHom inf_le_right).hom.toRingHom.toMonoidHom s =
      v' * Units.map (restrictionHom inf_le_left).hom.toRingHom.toMonoidHom r)
    (hne : (↑v⁻¹ : Γ(X.left, U₁ ⊓ U₂)) • D k Γ(X.left, U₁ ⊓ U₂) ↑v ∉
      LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
        LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂))) :
    (↑v'⁻¹ : Γ(X.left, U₁ ⊓ U₂)) • D k Γ(X.left, U₁ ⊓ U₂) ↑v' ∉
      LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
        LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
  intro hv'
  have key := congrArg (fun w : Γ(X.left, U₁ ⊓ U₂)ˣ =>
    (↑w⁻¹ : Γ(X.left, U₁ ⊓ U₂)) • D k Γ(X.left, U₁ ⊓ U₂) ↑w) e
  simp only [dlog_mul] at key
  refine hne (eq_sub_of_add_eq key ▸ Submodule.sub_mem _ (Submodule.add_mem _ hv' ?_) ?_)
  · exact Submodule.mem_sup_left (dlog_restriction_mem_range inf_le_left r)
  · exact Submodule.mem_sup_right (dlog_restriction_mem_range inf_le_right s)

variable [AlgebraicGeometry.IsIntegral X.left]

/-- **The transfer.** A map with the same values as one with a transition of non-zero residue has
trivialisations on the same opens with such a transition. -/
theorem exists_trivialisations_of_values
    {F F₀ : (schemePrestack X).toBasedCategory ⥤ᵇ
      (classifyingGm (CommRingCat.of k)).toBasedCategory}
    (hiso : ∀ z, ∃ θ : F.obj z ⟶ F₀.obj z, (classifyingGm (CommRingCat.of k)).p.map θ =
      eqToHom ((F.w_obj z).trans (F₀.w_obj z).symm))
    {U₁ U₂ : X.left.Opens} [Nonempty U₁] [Nonempty U₂] [Nonempty ↑(U₁ ⊓ U₂)]
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hW : IsAffineOpen (U₁ ⊓ U₂))
    {β₁ : (trivialPointGm _).obj (chartPoint hU₁).1 ⟶ F₀.obj (chartPoint hU₁)}
    {β₂ : (trivialPointGm _).obj (chartPoint hU₂).1 ⟶ F₀.obj (chartPoint hU₂)}
    (hβ₁ : IsTrivialisation β₁) (hβ₂ : IsTrivialisation β₂)
    {β₁' β₂' : (trivialPointGm _).obj (chartPoint hW).1 ⟶ F₀.obj (chartPoint hW)}
    (hβ₁' : IsTrivialisation β₁') (hβ₂' : IsTrivialisation β₂')
    (eb₁ : (trivialPointGm _).map (chartRestriction hU₁ hW inf_le_left).1 ≫ β₁' =
      β₁ ≫ F₀.map (chartRestriction hU₁ hW inf_le_left))
    (eb₂ : (trivialPointGm _).map (chartRestriction hU₂ hW inf_le_right).1 ≫ β₂' =
      β₂ ≫ F₀.map (chartRestriction hU₂ hW inf_le_right))
    (hτ : letI := functionFieldAlgebra X.hom
      ∃ τ : X.left.functionField, τ ≠ 0 ∧ τ ∈ (germAlgHom U₁).range ∧
        τ⁻¹ ∈ (germAlgHom U₂).range ∧
        (∀ w ∈ (germAlgHom U₁).range, ∃ n : ℕ, w * τ⁻¹ ^ n ∈ (germAlgHom U₂).range) ∧
        (∀ w ∈ (germAlgHom U₂).range, ∃ n : ℕ, w * τ ^ n ∈ (germAlgHom U₁).range) ∧
        ∀ w ∈ (germAlgHom (U₁ ⊓ U₂)).range, ∃ n : ℕ, w * τ ^ n ∈ (germAlgHom U₁).range)
    (hne : (↑(trivialisationRatio hβ₁' hβ₂')⁻¹ : Γ(X.left, U₁ ⊓ U₂)) •
        D k Γ(X.left, U₁ ⊓ U₂) (trivialisationRatio hβ₁' hβ₂' : Γ(X.left, U₁ ⊓ U₂)ˣ) ∉
      LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
        LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂))) :
    ∃ (α₁ : (trivialPointGm _).obj (chartPoint hU₁).1 ⟶ F.obj (chartPoint hU₁))
      (α₂ : (trivialPointGm _).obj (chartPoint hU₂).1 ⟶ F.obj (chartPoint hU₂))
      (α₁' α₂' : (trivialPointGm _).obj (chartPoint hW).1 ⟶ F.obj (chartPoint hW))
      (_ : IsTrivialisation α₁) (_ : IsTrivialisation α₂)
      (hα₁' : IsTrivialisation α₁') (hα₂' : IsTrivialisation α₂'),
      (trivialPointGm _).map (chartRestriction hU₁ hW inf_le_left).1 ≫ α₁' =
        α₁ ≫ F.map (chartRestriction hU₁ hW inf_le_left) ∧
      (trivialPointGm _).map (chartRestriction hU₂ hW inf_le_right).1 ≫ α₂' =
        α₂ ≫ F.map (chartRestriction hU₂ hW inf_le_right) ∧
      (↑(trivialisationRatio hα₁' hα₂')⁻¹ : Γ(X.left, U₁ ⊓ U₂)) •
          D k Γ(X.left, U₁ ⊓ U₂) (trivialisationRatio hα₁' hα₂' : Γ(X.left, U₁ ⊓ U₂)ˣ) ∉
        LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
          LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
  let P := classifyingGm (CommRingCat.of k)
  have hback : ∀ z, ∃ θ : F₀.obj z ⟶ F.obj z, P.p.map θ =
      eqToHom ((F₀.w_obj z).trans (F.w_obj z).symm) := fun z => by
    obtain ⟨θ, hθ⟩ := hiso z
    have := P.isStronglyCocartesian θ
    have : IsIso (P.p.map θ) := hθ ▸ inferInstance
    have := Functor.IsStronglyCocartesian.isIso_of_base_isIso P.p (P.p.map θ) θ
    refine ⟨inv θ, ?_⟩
    rw [Functor.map_inv, IsIso.inv_eq_of_hom_inv_id]
    rw [hθ, eqToHom_trans, eqToHom_refl]
  obtain ⟨θ₁, hθ₁⟩ := hback (chartPoint hU₁)
  obtain ⟨θ₂, hθ₂⟩ := hback (chartPoint hU₂)
  have hα₁ := hβ₁.comp hθ₁
  have hα₂ := hβ₂.comp hθ₂
  obtain ⟨α₁', hα₁', ea₁⟩ := exists_pointRestriction hα₁ (chartRestriction hU₁ hW inf_le_left)
  obtain ⟨α₂', hα₂', ea₂⟩ := exists_pointRestriction hα₂ (chartRestriction hU₂ hW inf_le_right)
  obtain ⟨τ, hτ, hτ₁, hτ₂, h₁₂, h₂₁, h₀⟩ := hτ
  obtain ⟨r, s, e⟩ := exists_units_transition hiso hU₁ hU₂ hW hα₁ hα₂ hβ₁ hβ₂ hα₁' hα₂' hβ₁' hβ₂'
    ea₁ ea₂ eb₁ eb₂ hτ hτ₁ hτ₂ h₁₂ h₂₁ h₀
  exact ⟨_, _, α₁', α₂', hα₁, hα₂, hα₁', hα₂', ea₁, ea₂, dlog_notMem_sup_of_mul_eq r s e hne⟩

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

end
