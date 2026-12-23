import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Free
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.ModuleOnMap
import Canon.Lemmas.RingTheory.FreeAction.Descent
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGeometry.FiniteQuotient.Descent.Invariants

/-!
# Effective descent along the quotient by a free action

A quasi-coherent module linearised for a free action of a finite group is the inverse image of its
invariant module on the quotient.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackInvariantsMap`: the canonical map.
* `AlgebraicGeometry.Scheme.Modules.isIso_pullbackInvariantsMap`: it is an isomorphism.
-/

universe u

open CategoryTheory TopologicalSpace TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} {G : Type*} [Group G] [Finite G] {σ : G →* Aut X} {q : X ⟶ Y}
  (hinv : ∀ g : G, (σ g).hom ≫ q = q) {M : X.Modules}
  (φ : ∀ g : G, (pullback (σ g).hom).obj M ≅ M)

/-- The map from the inverse image of the invariant module to the module. -/
def pullbackInvariantsMap : (pullback q).obj (invariants hinv φ) ⟶ M :=
  ((pullbackPushforwardAdjunction q).homEquiv _ _).symm (invariantsι hinv φ)

theorem pullbackInvariantsMap_pullbackSection (W : Y.Opens) (y : Γ(invariants hinv φ, W)) :
    (pullbackInvariantsMap hinv φ).app (q ⁻¹ᵁ W) (pullbackSectionHom q _ le_rfl y) =
      (invariantsι hinv φ).app W y := by
  have h := ((pullbackPushforwardAdjunction q).homEquiv _ _).apply_symm_apply
    (invariantsι hinv φ)
  rw [Adjunction.homEquiv_unit] at h
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (congrArg (fun t => Modules.Hom.app t W) h) y)
  exact congrArg ((pullbackInvariantsMap hinv φ).app (q ⁻¹ᵁ W)) (res_self _)

variable {φ} (hq : IsInvariantQuotient σ q) (hσ : IsFreeAction σ) (hφ : IsLinearisation σ φ)
  [M.IsQuasicoherent]

include hσ hφ

/-- Over an affine open the module is the base change of its invariant sections. -/
theorem bijective_pullbackInvariantsMap_app {W : Y.Opens} (hW : IsAffineOpen W) :
    Function.Bijective ((pullbackInvariantsMap hq.comp_eq φ).app (q ⁻¹ᵁ W)) := by
  have := hq.isAffineHom
  let U := q ⁻¹ᵁ W
  have hU : IsStableOpen σ U := Scheme.isStableOpen_preimage σ hq.comp_eq W
  let := hU.sectionsAction
  let := (q.app W).hom.toAlgebra
  obtain ⟨_, _, _⟩ := hq.isInvariant_app W
  let : Module Γ(Y, W) Γ(M, U) := Module.compHom _ (q.app W).hom
  have : IsScalarTower Γ(Y, W) Γ(X, U) Γ(M, U) := .of_algebraMap_smul fun _ _ => rfl
  let : DistribMulAction G Γ(M, U) :=
    { smul := fun g x => translateSection σ φ g⁻¹ (hU g⁻¹) x
      one_smul := fun x => by
        change translateSection σ φ 1⁻¹ (hU 1⁻¹) x = x
        rw [translateSection_congr σ φ inv_one, translateSection_one hφ _ le_rfl, res_self]
      mul_smul := fun g h x => by
        change translateSection σ φ (g * h)⁻¹ (hU _) x =
          translateSection σ φ g⁻¹ (hU _) (translateSection σ φ h⁻¹ (hU _) x)
        rw [translateSection_congr σ φ (mul_inv_rev g h), ← translateSection_mul hφ]
      smul_zero := fun g => map_zero (translateSection σ φ g⁻¹ (hU g⁻¹))
      smul_add := fun g => map_add (translateSection σ φ g⁻¹ (hU g⁻¹)) }
  have : SMulDistribClass G Γ(X, U) Γ(M, U) :=
    ⟨fun g r x => translateSection_smul σ φ g⁻¹ (hU g⁻¹) r x⟩
  let N := invariants hq.comp_eq φ
  have : N.IsQuasicoherent := isQuasicoherent_invariants hq.comp_eq φ
  let F := Algebra.IsInvariant.fixedSubmodule Γ(Y, W) Γ(X, U) G Γ(M, U)
  let ι : Γ(N, W) → Γ(M, U) := fun y => (invariantsι hq.comp_eq φ).app W y
  have hι (y : Γ(N, W)) : ι y ∈ F := fun g =>
    translateSection_invariantsι hq.comp_eq φ g⁻¹ W y
  let l : Γ(N, W) →ₗ[Γ(Y, W)] F :=
    { toFun := fun y => ⟨ι y, hι y⟩
      map_add' := fun a b => Subtype.ext (map_add ((invariantsι hq.comp_eq φ).app W).hom a b)
      map_smul' := fun r a => Subtype.ext (Hom.app_smul (invariantsι hq.comp_eq φ) r a) }
  have hl : Function.Bijective l := ⟨fun a b h => invariantsι_app_injective hq.comp_eq φ W
      (congrArg Subtype.val h), fun x => (exists_invariantsι_app_eq hq.comp_eq φ W x.1
        fun g => by simpa [show g⁻¹ • x.1 = translateSection σ φ (g⁻¹)⁻¹ (hU _) x.1 from rfl,
          translateSection_congr σ φ (inv_inv g)] using x.2 g⁻¹).imp fun y hy => Subtype.ext hy⟩
  let : Module Γ(Y, W) Γ((pullback q).obj N, U) := Module.compHom _ (q.app W).hom
  have : IsScalarTower Γ(Y, W) Γ(X, U) Γ((pullback q).obj N, U) :=
    .of_algebraMap_smul fun _ _ => rfl
  have hbc := isBaseChangeMap_pullbackSection q N hW (hW.preimage q) (V := U) le_rfl
  rw [← Scheme.Hom.app_eq_appLE] at hbc
  let p : Γ(N, W) →ₗ[Γ(Y, W)] Γ((pullback q).obj N, U) :=
    { toFun := pullbackSectionHom q N le_rfl
      map_add' := map_add _
      map_smul' := hbc.map_smul }
  let e := (hbc.isBaseChange rfl p fun _ => rfl).equiv
  let η : Γ((pullback q).obj N, U) →ₗ[Γ(X, U)] Γ(M, U) :=
    { toFun := (pullbackInvariantsMap hq.comp_eq φ).app U
      map_add' := map_add _
      map_smul' := Hom.app_smul _ }
  have key : η ∘ₗ e.toLinearMap =
      F.subtype.liftBaseChange Γ(X, U) ∘ₗ
        ((LinearEquiv.ofBijective l hl).baseChange Γ(Y, W) Γ(X, U) _ _).toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun b y => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, IsBaseChange.equiv_tmul,
      LinearEquiv.baseChange_tmul, LinearMap.liftBaseChange_tmul]
    exact (η.map_smul b (p y)).trans <| congrArg (b • ·)
      (pullbackInvariantsMap_pullbackSection hq.comp_eq φ W y)
  have hb : Function.Bijective (η ∘ₗ e.toLinearMap) := by
    rw [key]
    exact (Algebra.IsInvariant.bijective_liftBaseChange_fixedSubmodule Γ(Y, W) Γ(X, U)
      (hσ.span_smul_sub_eq_top hU (hW.preimage q))).comp (LinearEquiv.bijective _)
  exact (Function.Bijective.of_comp_iff η e.bijective).1 hb

/-- A linearised quasi-coherent module is the inverse image of its invariant module. -/
theorem isIso_pullbackInvariantsMap : IsIso (pullbackInvariantsMap hq.comp_eq φ) := by
  have := hq.isAffineHom
  have := isQuasicoherent_invariants hq.comp_eq φ
  have := isQuasicoherent_pullback_obj q (invariants hq.comp_eq φ)
  refine isIso_of_bijective_app_affine _
    (fun V => IsAffineOpen V ∧ ∃ W : Y.Opens, IsAffineOpen W ∧ V ≤ q ⁻¹ᵁ W)
    (fun x U hx => ?_) fun V ⟨hV, W, hW, hVW⟩ =>
      bijective_app_of_le _ (hW.preimage q) hV hVW
        (bijective_pullbackInvariantsMap_app hq hσ hφ hW)
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := q x) (U := ⊤) trivial
  obtain ⟨V, hV, hxV, hle⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := U ⊓ q ⁻¹ᵁ W) ⟨hx,
    hxW⟩
  exact ⟨V, ⟨hV, W, hW, fun z hz => (hle hz).2⟩, hxV, fun z hz => (hle hz).1⟩

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
