import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Duals along base change maps

Along a base change map `u : M → N` over `φ : R → S` a form on `M` extends to one on `N`.  When
`M` is finitely generated projective, so is `N`, and the duals are a base change map too.

## Main results

* `RingHom.IsBaseChangeMap.dualMap`: the extension of forms.
* `RingHom.IsBaseChangeMap.finite_projective`: base changes keep finite projective modules.
* `RingHom.IsBaseChangeMap.isBaseChangeMap_dualMap`: base change of duals.
-/

universe u

namespace Module

/-- A finitely generated projective module has a finite dual basis. -/
theorem exists_dualBasis_of_projective (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (f : Fin n → Module.Dual R M) (b : Fin n → M), ∀ x, ∑ i, f i x • b i = x := by
  classical
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  refine ⟨n, fun i => (LinearMap.proj i).comp σ, fun i => π (Pi.single i 1), fun x => ?_⟩
  conv_rhs => rw [show x = π (σ x) from (LinearMap.congr_fun hσ x).symm, pi_eq_sum_univ' (σ x)]
  simp

end Module

namespace RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] {u : M →+ N}

theorem exists_dual (hu : φ.IsBaseChangeMap u) (f : Module.Dual R M) :
    ∃! w : N →ₗ[S] S, ∀ x, w (u x) = φ (f x) :=
  hu.existsUnique S (φ.toAddMonoidHom.comp f.toAddMonoidHom) fun r x => by simp

/-- The extension of forms along a base change map. -/
noncomputable def dualMap (hu : φ.IsBaseChangeMap u) : Module.Dual R M →+ Module.Dual S N :=
  AddMonoidHom.mk' (fun f => (hu.exists_dual f).choose) fun f g => hu.hom_ext fun x => by
    rw [(hu.exists_dual (f + g)).choose_spec.1]
    simp [(hu.exists_dual f).choose_spec.1, (hu.exists_dual g).choose_spec.1]

theorem dualMap_apply (hu : φ.IsBaseChangeMap u) (f : Module.Dual R M) (x : M) :
    hu.dualMap f (u x) = φ (f x) :=
  (hu.exists_dual f).choose_spec.1 x

theorem dualMap_smul (hu : φ.IsBaseChangeMap u) (r : R) (f : Module.Dual R M) :
    hu.dualMap (r • f) = φ r • hu.dualMap f :=
  hu.hom_ext fun x => by simp [dualMap_apply]

/-- A dual basis extends to one of the base change. -/
theorem sum_dualMap_smul (hu : φ.IsBaseChangeMap u) {n : ℕ} {f : Fin n → Module.Dual R M}
    {b : Fin n → M} (h : ∀ x, ∑ i, f i x • b i = x) (y : N) :
    ∑ i, hu.dualMap (f i) y • u (b i) = y := by
  have e : ∑ i, (hu.dualMap (f i)).smulRight (u (b i)) = LinearMap.id := hu.hom_ext fun x => by
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, dualMap_apply, ← hu.map_smul,
      ← map_sum, h, LinearMap.id_apply]
  simpa using LinearMap.congr_fun e y

/-- Base changes keep finitely generated projective modules. -/
theorem finite_projective (hu : φ.IsBaseChangeMap u) [Module.Finite R M] [Module.Projective R M] :
    Module.Finite S N ∧ Module.Projective S N := by
  obtain ⟨n, f, b, h⟩ := Module.exists_dualBasis_of_projective R M
  let π : (Fin n → S) →ₗ[S] N := ∑ i, (LinearMap.proj i).smulRight (u (b i))
  let σ : N →ₗ[S] (Fin n → S) := LinearMap.pi fun i => hu.dualMap (f i)
  have hπσ : π ∘ₗ σ = LinearMap.id := LinearMap.ext fun y => by
    simpa [π, σ] using hu.sum_dualMap_smul h y
  exact ⟨Module.Finite.of_surjective π fun y => ⟨σ y, LinearMap.congr_fun hπσ y⟩,
    Module.Projective.of_split σ π hπσ⟩

/-- **The duals of a finitely generated projective module and its base change are a base change
map.** -/
theorem isBaseChangeMap_dualMap (hu : φ.IsBaseChangeMap u) [Module.Finite R M]
    [Module.Projective R M] : φ.IsBaseChangeMap hu.dualMap where
  map_smul := hu.dualMap_smul
  existsUnique P _ _ v hv := by
    obtain ⟨n, f, b, h⟩ := Module.exists_dualBasis_of_projective R M
    have hf : ∀ g : Module.Dual R M, ∑ i, g (b i) • f i = g := fun g => LinearMap.ext fun x => by
      conv_rhs => rw [← h x, map_sum]
      simp [mul_comm]
    have hF : ∀ g : Module.Dual S N, ∑ i, g (u (b i)) • hu.dualMap (f i) = g := fun g =>
      LinearMap.ext fun y => by
        conv_rhs => rw [← hu.sum_dualMap_smul h y, map_sum]
        simp [mul_comm]
    let w : Module.Dual S N →ₗ[S] P :=
      ∑ i, (Module.Dual.eval S N (u (b i))).smulRight (v (f i))
    have hw : ∀ g, w (hu.dualMap g) = v g := fun g => by
      conv_rhs => rw [← hf g, map_sum]
      simp [w, dualMap_apply, hv]
    refine ⟨w, hw, fun w' hw' => LinearMap.ext fun g => ?_⟩
    conv_lhs => rw [← hF g]
    conv_rhs => rw [← hF g]
    simp [map_sum, hw, hw']

end RingHom.IsBaseChangeMap
