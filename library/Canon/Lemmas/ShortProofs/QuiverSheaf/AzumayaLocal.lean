/-
Being an Azumaya algebra is local on the base.
-/
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Azumaya algebras and localisation

A localisation of an Azumaya algebra is Azumaya, and an algebra whose localisations at elements
generating the unit ideal are Azumaya is Azumaya.

## Main results

* `ShortProofs.QuiverSheaf.isAzumaya_of_isLocalizedModule`: localisations of Azumaya algebras.
* `ShortProofs.QuiverSheaf.isAzumaya_of_span`: descent.
* `ShortProofs.QuiverSheaf.finite_and_isAzumaya_of_ringEquiv`: transport along isomorphisms.
-/

noncomputable section

open TensorProduct MulOpposite

namespace ShortProofs.QuiverSheaf

variable {R : Type*} [CommRing R] (M : Submonoid R) {R' : Type*} [CommRing R'] [Algebra R R']
  [IsLocalization M R'] {A A' : Type*} [Ring A] [Algebra R A] [Ring A'] [Algebra R A']
  [Algebra R' A'] [IsScalarTower R R' A'] (f : A →ₐ[R] A')
  [IsLocalizedModule M f.toLinearMap]

/-- The map of opposite algebras as a linear map. -/
abbrev opMap : Aᵐᵒᵖ →ₗ[R] A'ᵐᵒᵖ :=
  ((opLinearEquiv R (M := A')).toLinearMap ∘ₗ f.toLinearMap) ∘ₗ
    (opLinearEquiv R (M := A)).symm.toLinearMap

/-- The map from the enveloping algebra to the one of the localisation. -/
abbrev envMap : A ⊗[R] Aᵐᵒᵖ →ₗ[R] A' ⊗[R'] A'ᵐᵒᵖ :=
  ((IsLocalization.moduleTensorEquiv M R' A' A'ᵐᵒᵖ).symm.restrictScalars R).toLinearMap ∘ₗ
    TensorProduct.map f.toLinearMap (opMap f)

/-- It is a localisation. -/
instance isLocalizedModule_envMap : IsLocalizedModule M (envMap (R' := R') M f) := by
  have := IsLocalizedModule.of_linearEquiv M f.toLinearMap (opLinearEquiv R (M := A'))
  have : IsLocalizedModule M (opMap f) := IsLocalizedModule.of_linearEquiv_right M _ _
  exact IsLocalizedModule.of_linearEquiv M _ _

variable [Module.FinitePresentation R A]

/-- The localisation of the map to endomorphisms is the one of the localisation. -/
theorem map_mulLeftRight :
    IsLocalizedModule.map M (envMap (R' := R') M f)
        (IsLocalizedModule.mapExtendScalars M f.toLinearMap f.toLinearMap R')
        (AlgHom.mulLeftRight R A).toLinearMap =
      (AlgHom.mulLeftRight R' A').toLinearMap.restrictScalars R := by
  refine IsLocalizedModule.linearMap_ext M (envMap (R' := R') M f)
    (IsLocalizedModule.mapExtendScalars M f.toLinearMap f.toLinearMap R') ?_
  rw [IsLocalizedModule.map_comp]
  refine TensorProduct.ext' fun a b => ?_
  refine LinearMap.restrictScalars_injective R (IsLocalizedModule.linearMap_ext M f.toLinearMap
    f.toLinearMap (LinearMap.ext fun x => ?_))
  change IsLocalizedModule.map M f.toLinearMap f.toLinearMap
      (AlgHom.mulLeftRight R A (a ⊗ₜ b)) (f.toLinearMap x) =
    AlgHom.mulLeftRight R' A' ((f a : A') ⊗ₜ[R'] op (f b.unop)) (f x)
  rw [IsLocalizedModule.map_apply]
  simp

omit [Module.FinitePresentation R A] in
include M f in
/-- A localisation of a faithful finite module is faithful. -/
theorem faithfulSMul_of_isLocalizedModule [Module.Finite R A] [FaithfulSMul R A] :
    FaithfulSMul R' A' := by
  classical
  refine ⟨fun {x y} h => ?_⟩
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj M (x - y)
  have hr : ∀ a : A, ∃ t : M, (t : R) • r • a = 0 := fun a => by
    have h0 : f.toLinearMap (r • a) = f.toLinearMap 0 := by
      rw [map_smul, map_zero, ← IsScalarTower.algebraMap_smul R', ← hrs, mul_comm, mul_smul,
        sub_smul, h, sub_self, smul_zero]
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := M) h0
    exact ⟨t, by simpa [Submonoid.smul_def] using ht⟩
  choose t ht using hr
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := A)
  set u : R := ∏ a ∈ T, (t a : R)
  have hu : u * r = 0 := by
    refine FaithfulSMul.eq_of_smul_eq_smul (α := A) fun a => ?_
    rw [zero_smul]
    induction (hT ▸ Submodule.mem_top : a ∈ Submodule.span R (T : Set A)) using
      Submodule.span_induction with
    | mem a ha =>
      simp only [u]
      rw [← Finset.prod_erase_mul T _ ha, mul_assoc, mul_smul, mul_smul, ht, smul_zero]
    | zero => rw [smul_zero]
    | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_comm, ha, smul_zero]
  rw [← sub_eq_zero]
  refine ((IsLocalization.map_units R' (⟨u, M.prod_mem fun a _ => (t a).2⟩ * s)).mul_left_eq_zero).1
    ?_
  rw [Submonoid.coe_mul, map_mul, ← mul_assoc, mul_comm _ (algebraMap R R' u), mul_assoc, hrs,
    ← map_mul, hu, map_zero]

variable (R') in
omit [Module.FinitePresentation R A] in
include M f in
/-- **A localisation of an Azumaya algebra is Azumaya.** -/
theorem isAzumaya_of_isLocalizedModule [IsAzumaya R A] : IsAzumaya R' A' := by
  have : Module.FinitePresentation R A := Module.finitePresentation_of_projective R A
  have h1 := Module.projective_of_isLocalizedModule (Rₛ := R') M f.toLinearMap
  have h2 := Module.Finite.of_isLocalizedModule M (Rₚ := R') f.toLinearMap
  have h3 := faithfulSMul_of_isLocalizedModule (R' := R') M f
  refine { bij := ?_ }
  have h := IsAzumaya.bij (R := R) (A := A)
  have e := map_mulLeftRight (R' := R') M f
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · exact IsLocalizedModule.map_injective M _ _ _ h.1 (by rw [e]; exact hxy)
  · obtain ⟨x, hx⟩ := IsLocalizedModule.map_surjective M (envMap (R' := R') M f)
      (IsLocalizedModule.mapExtendScalars M f.toLinearMap f.toLinearMap R')
      (AlgHom.mulLeftRight R A).toLinearMap h.2 z
    exact ⟨x, by rw [← hx, e]; rfl⟩

/-- **An algebra that is Azumaya on a cover by localisations is Azumaya.** -/
theorem isAzumaya_of_span {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] (s : Set R)
    (hs : Ideal.span s = ⊤) (R' : s → Type*) [∀ r, CommRing (R' r)] [∀ r, Algebra R (R' r)]
    [∀ r : s, IsLocalization.Away r.1 (R' r)] (A' : s → Type*) [∀ r, Ring (A' r)]
    [∀ r, Algebra R (A' r)] [∀ r, Algebra (R' r) (A' r)]
    [∀ r, IsScalarTower R (R' r) (A' r)] (f : ∀ r, A →ₐ[R] A' r)
    [∀ r : s, IsLocalizedModule (Submonoid.powers r.1) (f r).toLinearMap]
    (H : ∀ r, IsAzumaya (R' r) (A' r)) : IsAzumaya R A := by
  have hFP : Module.FinitePresentation R A :=
    Module.FinitePresentation.of_localizationSpan' s hs (Rₚ := R')
      (fun r => (f r).toLinearMap) fun r =>
        have := H r
        Module.finitePresentation_of_projective (R' r) (A' r)
  have : Module.Flat R A :=
    Module.flat_of_isLocalized_span R A s hs A' (fun r => (f r).toLinearMap) fun r => by
      have := H r
      have := IsLocalization.flat (R' r) (Submonoid.powers r.1)
      exact Module.Flat.trans R (R' r) (A' r)
  have := Module.Flat.projective_of_finitePresentation (R := R) (M := A)
  have : FaithfulSMul R A := by
    refine ⟨fun {x y} h => ?_⟩
    refine Module.eq_of_isLocalized_span s hs (fun r => R' r)
      (fun r => (Algebra.linearMap R (R' r))) x y fun r => ?_
    have := H r
    refine FaithfulSMul.eq_of_smul_eq_smul (α := A' r) fun z => ?_
    obtain ⟨⟨a, t⟩, ht⟩ := IsLocalizedModule.surj (Submonoid.powers r.1) (f r).toLinearMap z
    refine (IsLocalizedModule.smul_injective (f r).toLinearMap t) ?_
    simp only [Algebra.linearMap_apply, algebraMap_smul, smul_comm t, ht, ← map_smul, h]
  refine { bij := ?_ }
  refine bijective_of_isLocalized_span s hs _
    (fun r => envMap (R' := R' r) (Submonoid.powers r.1) (f r)) _
    (fun r => IsLocalizedModule.mapExtendScalars (Submonoid.powers r.1) (f r).toLinearMap
      (f r).toLinearMap (R' r))
    (AlgHom.mulLeftRight R A).toLinearMap fun r => ?_
  rw [map_mulLeftRight]
  exact (H r).bij

/-- Finiteness and the Azumaya property pass along compatible isomorphisms of the ring and the
algebra. -/
theorem finite_and_isAzumaya_of_ringEquiv {R R' A A' : Type*} [CommRing R] [CommRing R'] [Ring A]
    [Ring A'] [Algebra R A] [Algebra R' A'] (τ : R ≃+* R') (e : A ≃+* A')
    (he : ∀ r, e (algebraMap R A r) = algebraMap R' A' (τ r)) :
    (Module.Finite R A → Module.Finite R' A') ∧ (IsAzumaya R A → IsAzumaya R' A') := by
  let := τ.toRingHom.toAlgebra
  let : Algebra R A' := RingHom.toAlgebra' ((algebraMap R' A').comp τ.toRingHom)
    fun r x => Algebra.commutes (τ r) x
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : A →ₐ[R] A' := { e.toRingHom with commutes' := he }
  have : IsLocalization (⊥ : Submonoid R) R' :=
    { map_units := fun ⟨y, hy⟩ => by
        rw [Submonoid.mem_bot] at hy
        subst hy
        simp
      surj := fun z => ⟨(τ.symm z, 1), by
        rw [OneMemClass.coe_one, map_one, mul_one]
        exact (τ.apply_symm_apply z).symm⟩
      exists_of_eq := fun h => ⟨1, by rw [τ.injective h]⟩ }
  have : IsLocalizedModule (⊥ : Submonoid R) f.toLinearMap := by
    refine ⟨fun ⟨y, hy⟩ => ?_, fun y => ⟨(e.symm y, 1), ?_⟩, fun {a b} h => ⟨1, ?_⟩⟩
    · rw [Submonoid.mem_bot] at hy
      subst hy
      simp
    · rw [one_smul]
      exact (e.apply_symm_apply y).symm
    · rw [e.injective h]
  exact ⟨fun _ => Module.Finite.of_isLocalizedModule ⊥ (Rₚ := R') f.toLinearMap,
    fun _ => isAzumaya_of_isLocalizedModule (⊥ : Submonoid R) R' f⟩

end ShortProofs.QuiverSheaf

end
