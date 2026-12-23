/-
The trace is additive on short exact sequences; traces on modules with a filtration.
-/
import Canon.Hopf.FDRep
import Canon.QuantumGroup.Restricted
import Canon.Lemmas.Tilting.FiltrationChain
import Mathlib.LinearAlgebra.Trace

/-!
# Traces and filtrations

* `LinearMap.trace_eq_add_of_exact`: for a short exact sequence `0 → V₁ → V₂ → V₃ → 0` of
  finite-dimensional vector spaces and endomorphisms `f₁`, `f₂`, `f₃` of its terms that commute
  with its maps, `tr f₂ = tr f₁ + tr f₃`.
* `Tilting.HasFiltration.trace_lsmul_eq_zero`: an element of an algebra over a field whose
  trace vanishes on every member of a family of finite-dimensional modules has trace zero on
  every finite-dimensional module with a filtration with subquotients in the family.
* `Tilting.trace_K_eq_zero_of_hasFiltration`: the case of the element `K_μ` of the restricted
  quantum group and a finite-dimensional representation.
-/

universe u

namespace LinearMap

variable {k : Type*} [Field k] {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃] [Module.Finite k V₁]
  [Module.Finite k V₂] [Module.Finite k V₃]

/-- The trace is additive on short exact sequences: for an exact sequence
`0 → V₁ → V₂ → V₃ → 0` of finite-dimensional vector spaces with maps `i` and `p`, and
endomorphisms `f₁`, `f₂`, `f₃` of its terms with `f₂ ∘ i = i ∘ f₁` and `p ∘ f₂ = f₃ ∘ p`, the
trace of `f₂` is the sum of the traces of `f₁` and `f₃`. -/
theorem trace_eq_add_of_exact {i : V₁ →ₗ[k] V₂} {p : V₂ →ₗ[k] V₃} (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p) {f₁ : Module.End k V₁}
    {f₂ : Module.End k V₂} {f₃ : Module.End k V₃} (h₁ : f₂ ∘ₗ i = i ∘ₗ f₁)
    (h₂ : p ∘ₗ f₂ = f₃ ∘ₗ p) :
    LinearMap.trace k V₂ f₂ = LinearMap.trace k V₁ f₁ + LinearMap.trace k V₃ f₃ := by
  obtain ⟨σ, hσ⟩ := p.exists_rightInverse_of_surjective (range_eq_top.2 hp)
  have hpσ : ∀ y, p (σ y) = y := fun y => congrArg (fun g : V₃ →ₗ[k] V₃ => g y) hσ
  -- a retraction `r` of `i` with `i ∘ r = 1 - σ ∘ p`
  obtain ⟨r, hir⟩ : ∃ r : V₂ →ₗ[k] V₁, ∀ x, i (r x) = x - σ (p x) := by
    let e : V₂ →ₗ[k] V₂ := LinearMap.id - σ ∘ₗ p
    have hmem : ∀ x, e x ∈ range i := fun x =>
      (hex _).1 (by rw [sub_apply, id_apply, comp_apply, map_sub, hpσ, sub_self])
    exact ⟨(LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ e.codRestrict (range i) hmem,
      fun x => LinearEquiv.ofInjective_symm_apply i (h := hi) (e.codRestrict (range i) hmem x)⟩
  have hri : r ∘ₗ i = LinearMap.id := by
    refine LinearMap.ext fun v => hi ?_
    rw [comp_apply, hir, (hex (i v)).2 ⟨v, rfl⟩, map_zero, sub_zero, id_apply]
  have hsum : f₂ = (f₂ ∘ₗ i) ∘ₗ r + (f₂ ∘ₗ σ) ∘ₗ p := by
    refine LinearMap.ext fun x => ?_
    rw [add_apply, comp_apply, comp_apply, comp_apply, comp_apply, hir, ← map_add,
      sub_add_cancel]
  have ht₁ : LinearMap.trace k V₂ ((f₂ ∘ₗ i) ∘ₗ r) = LinearMap.trace k V₁ f₁ := by
    rw [trace_comp_comm', h₁, ← comp_assoc, hri, id_comp]
  have ht₃ : LinearMap.trace k V₂ ((f₂ ∘ₗ σ) ∘ₗ p) = LinearMap.trace k V₃ f₃ := by
    rw [trace_comp_comm', ← comp_assoc, h₂, comp_assoc, hσ, comp_id]
  rw [← ht₁, ← ht₃, ← map_add, ← hsum]

end LinearMap

namespace Tilting

section Algebra

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {ι : Type*}
  {W : ι → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module A (W j)] [∀ j, Module k (W j)]
  [∀ j, IsScalarTower k A (W j)] [∀ j, Module.Finite k (W j)] {V : Type*} [AddCommGroup V]
  [Module k V] [Module A V] [IsScalarTower k A V] [Module.Finite k V]

/-- An element `a` of an algebra over a field whose trace vanishes on every member of a family
of finite-dimensional modules has trace zero on every finite-dimensional module that has a
filtration with subquotients in the family: the trace of `a` is additive on extensions. -/
theorem HasFiltration.trace_lsmul_eq_zero (h : HasFiltration A W V) (a : A)
    (hW : ∀ j, LinearMap.trace k (W j) (Algebra.lsmul k k (W j) a) = 0) :
    LinearMap.trace k V (Algebra.lsmul k k V a) = 0 := by
  rw [hasFiltration_iff_reflTransGen] at h
  suffices H : ∀ N : Submodule A V, Relation.ReflTransGen (IsFiltrationStep W) ⊥ N →
      LinearMap.trace k N (Algebra.lsmul k k N a) = 0 by
    have h1 := H ⊤ h
    have h2 := LinearMap.trace_conj' (Algebra.lsmul k k (⊤ : Submodule A V) a)
      ((Submodule.topEquiv (R := A) (M := V)).restrictScalars k)
    rw [h1] at h2
    rw [← h2]
    rfl
  intro N hN
  induction hN with
  | refl =>
    rw [Subsingleton.elim (Algebra.lsmul k k (⊥ : Submodule A V) a) 0, map_zero]
  | @tail N N' _ hstep ih =>
    obtain ⟨hle, j, ⟨e⟩⟩ := hstep
    have := finite_submodule (k := k) N
    have := finite_submodule (k := k) N'
    let f : N →ₗ[k] N' := (Submodule.inclusion hle).restrictScalars k
    let g : N' →ₗ[k] W j := (e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ).restrictScalars k
    have hex : Function.Exact f g := by
      intro y
      change e ((N.submoduleOf N').mkQ y) = 0 ↔ _
      rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hy
        exact ⟨⟨y.1, hy⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact x.2
    have key := LinearMap.trace_eq_add_of_exact (f₁ := Algebra.lsmul k k N a)
      (f₂ := Algebra.lsmul k k N' a) (f₃ := Algebra.lsmul k k (W j) a)
      (Submodule.inclusion_injective hle)
      (e.surjective.comp (Submodule.mkQ_surjective _)) hex
      (LinearMap.ext fun x => ((Submodule.inclusion hle).map_smul a x).symm)
      (LinearMap.ext fun x => (e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ).map_smul a x)
    rw [key, ih, hW j, add_zero]

end Algebra

open QuantumGroup

variable {I : Type*} (C : CartanDatum I) {k : Type u} [Field k] (ζ : kˣ)

/-- The trace of `K_μ` on a finite-dimensional representation with a filtration by modules on
which the trace of `K_μ` vanishes is zero: the trace is additive on extensions. -/
theorem trace_K_eq_zero_of_hasFiltration {ι : Type*} (W : ι → Type*)
    [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    [∀ j, Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (W j)]
    [∀ j, IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) (W j)]
    [∀ j, Module.Finite k (W j)] (μ : I →₀ ℤ)
    (hW : ∀ j, LinearMap.trace k (W j) (Algebra.lsmul k k (W j)
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ μ)) = 0)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
    (hM : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ) W M.V) :
    LinearMap.trace k M.V (M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ μ)) = 0 := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun c a v => by
      change M.ρ (c • a) v = c • M.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  exact hM.trace_lsmul_eq_zero _ hW

end Tilting
