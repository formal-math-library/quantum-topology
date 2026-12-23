import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.Finite

/-!
# Local algebras that the base approximates

Let `C` be a noetherian local algebra over a noetherian ring `A`, such that every element of `C` is
congruent to a member of `A` modulo each power of the maximal ideal, and members of `A` that are
small in `C` are small in `A`.  Then `C` has the completion of `A` at a maximal ideal, and it is
flat and unramified over `A`.

## Main results

* `Module.Flat.of_forall_exists_sub_mem_pow`
* `Algebra.FormallyUnramified.of_forall_exists_sub_mem_pow`
* `Algebra.FormallyEtale.of_isLocalRing`: flat and unramified local algebras, essentially of finite
  type over a noetherian ring, are étale.
-/

open IsLocalRing TensorProduct

variable {A C : Type*} [CommRing A] [CommRing C] [IsLocalRing C] [IsNoetherianRing C] [Algebra A C]

/-- If every element is approximated by the base, the maximal ideal comes from the base. -/
theorem IsLocalRing.map_comap_maximalIdeal_eq
    (h : ∀ c : C, ∃ a : A, c - algebraMap A C a ∈ maximalIdeal C ^ 2) :
    ((maximalIdeal C).comap (algebraMap A C)).map (algebraMap A C) = maximalIdeal C := by
  refine le_antisymm Ideal.map_comap_le ?_
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (maximalIdeal_le_jacobson ⊥) fun c hc => ?_
  obtain ⟨a, ha⟩ := h c
  have h1 : algebraMap A C a ∈ maximalIdeal C := by
    rw [← sub_sub_cancel c (algebraMap A C a)]
    exact sub_mem hc (Ideal.pow_le_self two_ne_zero ha)
  rw [← sub_add_cancel c (algebraMap A C a), add_comm]
  refine Submodule.add_mem_sup (Ideal.mem_map_of_mem _ h1) ?_
  rwa [smul_eq_mul, ← pow_two]

/-- **A local algebra with the completion of the base is flat.** -/
theorem Module.Flat.of_forall_exists_sub_mem_pow [IsNoetherianRing A]
    (h : ∀ n (c : C), ∃ a : A, c - algebraMap A C a ∈ maximalIdeal C ^ n)
    (h' : ∀ n, ∃ N, ∀ a : A, algebraMap A C a ∈ maximalIdeal C ^ N →
      a ∈ (maximalIdeal C).comap (algebraMap A C) ^ n) : Module.Flat A C := by
  rw [Module.Flat.iff_lTensor_injective']
  intro J
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  set p := (maximalIdeal C).comap (algebraMap A C)
  have hp : p.map (algebraMap A C) = maximalIdeal C := map_comap_maximalIdeal_eq (h 2)
  have happrox (n : ℕ) : ∃ i : J,
      z - 1 ⊗ₜ i ∈ maximalIdeal C ^ n • (⊤ : Submodule C (C ⊗[A] J)) := by
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul c i =>
      obtain ⟨a, ha⟩ := h n c
      refine ⟨a • i, ?_⟩
      have h1 : c ⊗ₜ[A] i - 1 ⊗ₜ (a • i) = (c - algebraMap A C a) • (1 ⊗ₜ[A] i : C ⊗[A] J) := by
        rw [← smul_tmul, smul_tmul', ← sub_tmul, Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
      rw [h1]
      exact Submodule.smul_mem_smul ha trivial
    | add y z hy hz =>
      obtain ⟨i, hi⟩ := hy
      obtain ⟨j, hj⟩ := hz
      exact ⟨i + j, by rw [tmul_add, add_sub_add_comm]; exact add_mem hi hj⟩
  suffices z ∈ (⨅ n, maximalIdeal C ^ n • ⊤ : Submodule C (C ⊗[A] J)) by
    rwa [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal C).ne_top] at this
  refine (Submodule.mem_iInf _).2 fun n => ?_
  obtain ⟨k, hk⟩ := p.exists_pow_inf_eq_pow_smul J
  obtain ⟨N, hN⟩ := h' (n + k)
  obtain ⟨i, hi⟩ := happrox (N + n)
  let μ : C ⊗[A] J →ₗ[C] C := (AlgebraTensorModule.rid A C C).toLinearMap ∘ₗ
    AlgebraTensorModule.map LinearMap.id J.subtype
  have hμ : μ z = 0 := (congrArg (TensorProduct.rid A C) hz).trans (map_zero _)
  have hi' : algebraMap A C i ∈ maximalIdeal C ^ (N + n) := by
    have h1 := Submodule.mem_map_of_mem (f := μ) hi
    rw [Submodule.map_smul'', map_sub, hμ, zero_sub] at h1
    have h2 := Ideal.mul_le_left (neg_mem_iff.1 h1)
    simpa [μ, Algebra.smul_def] using h2
  have h3 : (i : A) ∈ p ^ (n + k) • (⊤ : Submodule A A) ⊓ J :=
    ⟨by simpa using hN _ (Ideal.pow_le_pow_right (Nat.le_add_right _ _) hi'), i.2⟩
  rw [hk _ (Nat.le_add_left _ _), Nat.add_sub_cancel] at h3
  have h4 : i ∈ p ^ n • (⊤ : Submodule A J) := by
    have h4 : p ^ n • (p ^ k • ⊤ ⊓ J) ≤ (p ^ n • (⊤ : Submodule A J)).map J.subtype := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      exact smul_mono_right _ inf_le_right
    obtain ⟨j, hj, hji⟩ := h4 h3
    rwa [← Subtype.ext hji]
  have h5 : (1 : C) ⊗ₜ[A] i ∈ maximalIdeal C ^ n • (⊤ : Submodule C (C ⊗[A] J)) := by
    refine Submodule.smul_induction_on h4 (fun r hr j _ => ?_) fun i j hi hj => ?_
    · rw [tmul_smul, ← algebraMap_smul C r]
      refine Submodule.smul_mem_smul ?_ trivial
      rw [← hp, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hr
    · rw [tmul_add]
      exact add_mem hi hj
  rw [← sub_add_cancel z (1 ⊗ₜ i)]
  exact add_mem (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_left _ _)) hi) h5

omit [IsNoetherianRing C] in
/-- **A local algebra that the base approximates is unramified.** -/
theorem Algebra.FormallyUnramified.of_forall_exists_sub_mem_pow [Algebra.EssFiniteType A C]
    (h : ∀ c : C, ∃ a : A, c - algebraMap A C a ∈ maximalIdeal C ^ 2) :
    Algebra.FormallyUnramified A C := by
  have h1 : (⊤ : Submodule C Ω[C⁄A]) ≤ ⊥ ⊔ maximalIdeal C • ⊤ := by
    rw [bot_sup_eq, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    obtain ⟨a, ha⟩ := h c
    rw [← sub_add_cancel c (algebraMap A C a), map_add, Derivation.map_algebraMap, add_zero]
    rw [pow_two] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => ?_
    · rw [Derivation.leibniz]
      exact add_mem (Submodule.smul_mem_smul hx (Submodule.subset_span ⟨y, rfl⟩))
        (Submodule.smul_mem_smul hy (Submodule.subset_span ⟨x, rfl⟩))
    · rw [map_add]
      exact add_mem hx hy
  exact ⟨subsingleton_of_forall_eq 0 fun x => Submodule.le_of_le_smul_of_le_jacobson_bot
    Module.Finite.fg_top (maximalIdeal_le_jacobson ⊥) h1 trivial⟩

namespace Algebra

attribute [local instance] FormallyEtale.of_formallyUnramified_of_field in
/-- **Flat and unramified local algebras are étale**, over a noetherian ring. -/
theorem FormallyEtale.of_isLocalRing {A C : Type*} [CommRing A] [IsNoetherianRing A] [CommRing C]
    [IsLocalRing C] [Algebra A C] [EssFiniteType A C] [Module.Flat A C] [FormallyUnramified A C] :
    FormallyEtale A C := by
  let p := (maximalIdeal C).comap (algebraMap A C)
  let Ap := Localization.AtPrime p
  let f : Ap →+* C := IsLocalization.lift (M := p.primeCompl) (g := algebraMap A C) fun x =>
    notMem_maximalIdeal.1 x.2
  let _ : Algebra Ap C := f.toAlgebra
  have : IsScalarTower A Ap C := .of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  have : EssFiniteType A Ap := .of_isLocalization Ap p.primeCompl
  have : FormallyEtale A Ap := .of_isLocalization p.primeCompl
  have : Module.Flat Ap C := FormallyUnramified.flat_of_restrictScalars A Ap C
  have : FormallyUnramified Ap C := .of_restrictScalars A Ap C
  have : EssFiniteType Ap C := .of_comp A Ap C
  have : IsNoetherianRing Ap := IsLocalization.isNoetherianRing p.primeCompl _ ‹_›
  have : IsLocalHom (algebraMap Ap C) := by
    refine ((local_hom_TFAE (algebraMap Ap C)).out 0 2).2 ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    exact Ideal.map_comap_le
  have : FinitePresentation Ap (EssFiniteType.subalgebra Ap C) :=
    FinitePresentation.of_finiteType.1 inferInstance
  have : FormallySmooth Ap C := .of_formallySmooth_residueField_tensor
    (EssFiniteType.submonoid Ap C)
  have : FormallyEtale Ap C := .of_formallyUnramified_and_formallySmooth
  exact .comp A Ap C

end Algebra
