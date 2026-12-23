import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TopDeRham.AffineForms
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TopDeRham.ResidueCriterion

/-!
# Forms on the overlap of two affine opens of a curve

Let two non-empty affine opens cover a smooth projective curve over an algebraically closed field
of characteristic zero.  The sum of the residues at the places outside the first identifies the
forms on their intersection, modulo those that extend to either of them, with the constants, and
kills the differentials of functions.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Debarre, Introduction to Mori theory, Example 3.1.

## Main definitions

* `LanglandsSpectral.restrictDifferentials`: restriction of differentials.

## Main results

* `LanglandsSpectral.exists_overlapResidue`: the top de Rham cohomology on the cover.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClassicalLanglands CurveField
  SatakeTheory.RankOne.CurveField
open AlgebraicSet (functionFieldAlgebra Place)
open KaehlerDifferential (D)

namespace SatakeTheory.RankOne.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Restriction of the differentials of functions. -/
def restrictDifferentials {U W : X.left.Opens} (h : W ≤ U) :
    Ω[Γ(X.left, U)⁄k] →ₗ[k] Ω[Γ(X.left, W)⁄k] :=
  letI := (DerivedGeometry.restrictSections X h).toRingHom.toAlgebra
  haveI : IsScalarTower k Γ(X.left, U) Γ(X.left, W) :=
    IsScalarTower.of_algebraMap_eq' (DerivedGeometry.restrictSections X h).comp_algebraMap.symm
  (KaehlerDifferential.map k k Γ(X.left, U) Γ(X.left, W)).restrictScalars k

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
    [AlgebraicGeometry.IsIntegral X.left]

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- The germ of a restricted differential. -/
theorem germDifferential_restrictDifferentials {U W : X.left.Opens} [Nonempty U] [Nonempty W]
    (h : W ≤ U) (w : Ω[Γ(X.left, U)⁄k]) :
    germDifferential W (restrictDifferentials h w) = germDifferential U w := by
  let _ := (DerivedGeometry.restrictSections X h).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(X.left, W) :=
    IsScalarTower.of_algebraMap_eq' (DerivedGeometry.restrictSections X h).comp_algebraMap.symm
  exact germDifferential_map U h (fun _ => rfl) w

omit [CharZero k] in
/-- There is a place outside an affine open. -/
theorem placesOff_nonempty (U : X.left.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    (placesOff U).Nonempty := by
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  by_contra h
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := X.left.functionField)
  have := AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X.left U hU
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(X.left, U)) t
  have hconst : ∀ c : Γ(X.left, U), ∃ e : k,
      X.left.germToFunctionField U c = algebraMap k _ e := fun c => by
    obtain ⟨e, he⟩ := exists_eq_algebraMap_of_forall_mem (k := k) fun P =>
      (mem_range_germAlgHom_iff U _).1 ⟨c, rfl⟩ P
        (by simp [Finset.not_nonempty_iff_eq_empty.1 h])
    exact ⟨e, he⟩
  obtain ⟨e, he⟩ := hconst a
  obtain ⟨e', he'⟩ := hconst b
  change t * X.left.germToFunctionField U b = X.left.germToFunctionField U a at hab
  rw [he, he'] at hab
  have hb : e' ≠ 0 := fun h0 => nonZeroDivisors.coe_ne_zero b
    (X.left.germToFunctionField_injective U (by rw [he', h0, map_zero, map_zero]))
  refine ht ?_
  have : t = algebraMap k _ (e / e') := by
    rw [map_div₀, eq_div_iff ((map_ne_zero _).2 hb), hab]
  exact this ▸ isAlgebraic_algebraMap _

/-- **The forms on the overlap of two affine opens covering a curve, modulo those extending to
either, are the constants, and differentials of functions are among the latter.** -/
theorem exists_overlapResidue {U₁ U₂ : X.left.Opens} (hU₁ : IsAffineOpen U₁)
    (hU₂ : IsAffineOpen U₂) [Nonempty U₁] [Nonempty U₂] (hcov : U₁ ⊔ U₂ = ⊤) :
    ∃ r : Ω[Γ(X.left, U₁ ⊓ U₂)⁄k] →ₗ[k] k, Function.Surjective r ∧
      (∀ g : Γ(X.left, U₁ ⊓ U₂), r (D k Γ(X.left, U₁ ⊓ U₂) g) = 0) ∧
      LinearMap.ker r = LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
        LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
  classical
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  have : IsSeparated (Limits.terminal.from X.left) := by
    rw [← Limits.terminal.comp_from X.hom]
    infer_instance
  have hW : IsAffineOpen (U₁ ⊓ U₂) := IsAffineOpen.inf hU₁ hU₂
  have hgen : ∀ (V : X.left.Opens) [Nonempty V], genericPoint X.left ∈ V := fun V hV =>
    ((genericPoint_spec X.left).mem_open_set_iff V.2).2
      (by simpa using hV.elim fun w => ⟨w.1, w.2⟩)
  have : Nonempty (U₁ ⊓ U₂ : X.left.Opens) := ⟨⟨_, hgen U₁, hgen U₂⟩⟩
  set S₁ := placesOff U₁ with hS₁
  set S₂ := placesOff U₂ with hS₂
  have hd : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun P h₁ h₂ => by
    obtain ⟨x, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    have : x.1 ∈ U₁ ⊔ U₂ := hcov ▸ trivial
    exact this.elim ((toPlace_mem_placesOff_iff U₁ x).1 h₁) ((toPlace_mem_placesOff_iff U₂ x).1 h₂)
  have hoff : placesOff (U₁ ⊓ U₂) = S₁ ∪ S₂ := by
    ext P
    obtain ⟨x, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    simp only [Finset.mem_union, hS₁, hS₂, toPlace_mem_placesOff_iff, ← not_and_or]
    rfl
  have hform : ∀ w : Ω[Γ(X.left, U₁ ⊓ U₂)⁄k], germDifferential (U₁ ⊓ U₂) w ∈ formsOff (S₁ ∪ S₂) :=
    fun w => hoff ▸ (range_germDifferential _ hW).le ⟨w, rfl⟩
  have hlin : ∀ (c : k) (w : Ω[Γ(X.left, U₁ ⊓ U₂)⁄k]),
      germDifferential (U₁ ⊓ U₂) (c • w) = c • germDifferential (U₁ ⊓ U₂) w := fun c w => by
    rw [← algebraMap_smul Γ(X.left, U₁ ⊓ U₂) c w, germDifferential_smul, AlgHom.commutes,
      algebraMap_smul]
  let r : Ω[Γ(X.left, U₁ ⊓ U₂)⁄k] →ₗ[k] k :=
    { toFun := fun w => ∑ x ∈ S₁, placeResidue x (germDifferential (U₁ ⊓ U₂) w)
      map_add' := fun v w => by simp only [map_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [hlin, map_smul, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
  refine ⟨r, fun c => ?_, fun g => ?_, Submodule.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · obtain ⟨ω, hω, hc⟩ := exists_sum_placeResidue_eq hd (placesOff_nonempty U₁ hU₁)
      (placesOff_nonempty U₂ hU₂) c
    obtain ⟨w, rfl⟩ := (range_germDifferential _ hW).ge (hoff.symm ▸ hω)
    exact ⟨w, hc⟩
  · exact Finset.sum_eq_zero fun x _ => by rw [germDifferential_D, placeResidue_D]
  · obtain ⟨a, ha, b, hb, hab⟩ :=
      (sum_placeResidue_eq_zero_iff_exists_add hd (hform w)).1 (LinearMap.mem_ker.1 hw)
    obtain ⟨v₁, rfl⟩ := (range_germDifferential U₁ hU₁).ge ha
    obtain ⟨v₂, rfl⟩ := (range_germDifferential U₂ hU₂).ge hb
    refine Submodule.mem_sup.2 ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩,
      germDifferential_injective_of_isAffineOpen _ hW ?_⟩
    rw [map_add, germDifferential_restrictDifferentials, germDifferential_restrictDifferentials,
      hab]
  · obtain ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
    refine LinearMap.mem_ker.2 ((sum_placeResidue_eq_zero_iff_exists_add hd (hform _)).2
      ⟨_, (range_germDifferential U₁ hU₁).le ⟨v₁, rfl⟩, _,
        (range_germDifferential U₂ hU₂).le ⟨v₂, rfl⟩, ?_⟩)
    rw [map_add, germDifferential_restrictDifferentials, germDifferential_restrictDifferentials]

end SatakeTheory.RankOne.LanglandsSpectral

end
