import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Quotients by the powers of an element, up to bounded factors

Let `M` be a module with maps to modules `N m`. Up to a power of `a` that does not depend on `m`,
the modules `N m` can be the quotients of `M` by `a ^ m`. In exact sequences this property passes
from four modules to the middle one.

## Main definitions

* `WebsterWilliamson.IsAdicUpTo a c p`: the property with the power `a ^ c`.

## Main results

* `WebsterWilliamson.IsAdicUpTo.exists_of_exact`: exact sequences.
-/

namespace WebsterWilliamson

variable {O : Type*} [CommRing O] {a : O}

/-- In a Noetherian module, one power of `a` maps all elements to a submodule that some power of `a`
maps there. -/
theorem exists_pow_smul_mem {M : Type*} [AddCommGroup M] [Module O M] [IsNoetherian O M] (a : O)
    (S : Submodule O M) : ∃ e : ℕ, ∀ (n : ℕ) (x : M), a ^ n • x ∈ S → a ^ e • x ∈ S := by
  obtain ⟨e, he⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherian O M›
    ⟨fun n ↦ S.comap (LinearMap.lsmul O M (a ^ n)), fun m n h x hx ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [Submodule.mem_comap, LinearMap.lsmul_apply, pow_add, mul_smul]
      exact S.smul_mem _ hx⟩
  refine ⟨e, fun n x hx ↦ ?_⟩
  obtain h | h := le_total e n
  · exact (he n h).ge hx
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [pow_add, mul_smul]
    exact S.smul_mem _ hx

section
variable {M : Type*} [AddCommGroup M] [Module O M] {N : ℕ → Type*} [∀ m, AddCommGroup (N m)]
  [∀ m, Module O (N m)]

/-- Up to the factor `a ^ c`, the modules `N m` are the quotients of `M` by `a ^ m`. -/
def IsAdicUpTo (a : O) (c : ℕ) (p : ∀ m, M →ₗ[O] N m) : Prop :=
  ∀ m, (∀ x, a ^ (m + c) • x = 0 ∧ ∃ y, p m y = a ^ c • x) ∧
    ∀ y, p m y = 0 → ∃ z, a ^ c • y = a ^ m • z

theorem IsAdicUpTo.mono {p : ∀ m, M →ₗ[O] N m} {c d : ℕ} (h : IsAdicUpTo a c p) (hc : c ≤ d) :
    IsAdicUpTo a d p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
  refine fun m ↦ ⟨fun x ↦ ⟨?_, ?_⟩, fun y hy ↦ ?_⟩
  · rw [add_left_comm, pow_add, mul_smul, ((h m).1 x).1, smul_zero]
  · obtain ⟨y, hy⟩ := ((h m).1 x).2
    exact ⟨a ^ k • y, by rw [map_smul, hy, pow_add, mul_smul]⟩
  · obtain ⟨z, hz⟩ := (h m).2 y hy
    exact ⟨a ^ k • z, by rw [pow_add, mul_smul, hz, smul_comm]⟩

end

variable {M₁ M₂ M₃ M₄ M₅ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [AddCommGroup M₄] [AddCommGroup M₅] [Module O M₁] [Module O M₂] [Module O M₃] [Module O M₄]
  [Module O M₅] {N₁ N₂ N₃ N₄ N₅ : ℕ → Type*} [∀ m, AddCommGroup (N₁ m)] [∀ m, AddCommGroup (N₂ m)]
  [∀ m, AddCommGroup (N₃ m)] [∀ m, AddCommGroup (N₄ m)] [∀ m, AddCommGroup (N₅ m)]
  [∀ m, Module O (N₁ m)] [∀ m, Module O (N₂ m)] [∀ m, Module O (N₃ m)] [∀ m, Module O (N₄ m)]
  [∀ m, Module O (N₅ m)] {p₁ : ∀ m, M₁ →ₗ[O] N₁ m} {p₂ : ∀ m, M₂ →ₗ[O] N₂ m}
  {p₃ : ∀ m, M₃ →ₗ[O] N₃ m} {p₄ : ∀ m, M₄ →ₗ[O] N₄ m} {p₅ : ∀ m, M₅ →ₗ[O] N₅ m}
  {f₁ : M₁ →ₗ[O] M₂} {f₂ : M₂ →ₗ[O] M₃} {f₃ : M₃ →ₗ[O] M₄} {f₄ : M₄ →ₗ[O] M₅}
  {g₁ : ∀ m, N₁ m →ₗ[O] N₂ m} {g₂ : ∀ m, N₂ m →ₗ[O] N₃ m} {g₃ : ∀ m, N₃ m →ₗ[O] N₄ m}
  {g₄ : ∀ m, N₄ m →ₗ[O] N₅ m}

open Function in
/-- If four modules of an exact sequence are nearly adic, then the middle one is, too. -/
theorem IsAdicUpTo.exists_of_exact [IsNoetherian O M₅] {c : ℕ} (h₁ : IsAdicUpTo a c p₁)
    (h₂ : IsAdicUpTo a c p₂) (h₄ : IsAdicUpTo a c p₄) (h₅ : IsAdicUpTo a c p₅)
    (hp : ∀ m y, p₃ (m + 1) y = 0 → p₃ m y = 0)
    (e₁ : ∀ m y, g₁ m (p₁ m y) = p₂ m (f₁ y)) (e₂ : ∀ m y, g₂ m (p₂ m y) = p₃ m (f₂ y))
    (e₃ : ∀ m y, g₃ m (p₃ m y) = p₄ m (f₃ y)) (e₄ : ∀ m y, g₄ m (p₄ m y) = p₅ m (f₄ y))
    (hf₂ : Exact f₁ f₂) (hf₃ : Exact f₂ f₃) (hf₄ : Exact f₃ f₄) (hg₂ : ∀ m, Exact (g₁ m) (g₂ m))
    (hg₃ : ∀ m, Exact (g₂ m) (g₃ m)) (hg₄ : ∀ m, Exact (g₃ m) (g₄ m)) :
    ∃ d, IsAdicUpTo a d p₃ := by
  obtain ⟨e, he⟩ := exists_pow_smul_mem a (LinearMap.range f₄)
  obtain ⟨e', he'⟩ := exists_pow_smul_mem a (⊥ : Submodule O M₅)
  have key (m : ℕ) (v : M₂) (hv : p₃ m (f₂ v) = 0) :
      ∃ w, a ^ (c + c) • f₂ v = a ^ m • f₂ w := by
    obtain ⟨u₁, hu₁⟩ := (hg₂ m _).1 ((e₂ m v).trans hv)
    obtain ⟨u, hu⟩ := ((h₁ m).1 u₁).2
    obtain ⟨w, hw⟩ := (h₂ m).2 (a ^ c • v - f₁ u) (by
      rw [map_sub, map_smul, ← e₁, hu, map_smul, hu₁, sub_self])
    refine ⟨w, ?_⟩
    have := congrArg f₂ hw
    rw [map_smul, map_smul, map_sub, map_smul, hf₂.apply_apply_eq_zero, sub_zero] at this
    rw [pow_add, mul_smul, this]
  have gen (m : ℕ) (x : N₃ m) : ∃ y, p₃ m y = a ^ (4 * c + e) • x := by
    obtain ⟨y₄, hy₄⟩ := ((h₄ m).1 (g₃ m x)).2
    obtain ⟨w₅, hw₅⟩ := (h₅ m).2 (f₄ y₄) (by
      rw [← e₄, hy₄, map_smul, (hg₄ m).apply_apply_eq_zero, smul_zero])
    obtain ⟨v₄, hv₄⟩ := he m w₅ ⟨a ^ c • y₄, by rw [map_smul, hw₅]⟩
    obtain ⟨y, hy⟩ := (hf₄ (a ^ (c + e) • y₄ - a ^ m • v₄)).1 (by
      rw [map_sub, map_smul, map_smul, hv₄]
      linear_combination (norm := module) (a ^ e) • hw₅)
    obtain ⟨x₂, hx₂⟩ := (hg₃ m (a ^ c • p₃ m y - a ^ (3 * c + e) • x)).1 (by
      have h := ((h₄ m).1 (p₄ m v₄)).1
      rw [map_sub, map_smul, map_smul, e₃, hy, map_sub, map_smul, map_smul, hy₄]
      linear_combination (norm := module) -h)
    obtain ⟨y₂, hy₂⟩ := ((h₂ m).1 x₂).2
    refine ⟨a ^ (2 * c) • y - f₂ y₂, ?_⟩
    rw [map_sub, map_smul, ← e₂, hy₂, map_smul, hx₂]
    module
  have zero (m : ℕ) (y : M₃) : a ^ (m + 5 * c + 1) • p₃ m y = 0 := by
    have h (m : ℕ) : ∃ v, p₃ m (f₂ v) = a ^ (m + 2 * c) • p₃ m y := by
      obtain ⟨x₂, hx₂⟩ := (hg₃ m (a ^ (m + c) • p₃ m y)).1 (by
        rw [map_smul, ((h₄ m).1 _).1])
      obtain ⟨v, hv⟩ := ((h₂ m).1 x₂).2
      refine ⟨v, ?_⟩
      rw [← e₂, hv, map_smul, hx₂]
      module
    choose v hv using h
    have h (m : ℕ) : ∃ w, a ^ (2 * c + 1) • f₂ (v m) = a ^ m • f₂ w := by
      induction m with
      | zero => exact ⟨a ^ (2 * c + 1) • v 0, by rw [map_smul, pow_zero, one_smul]⟩
      | succ m ih =>
        obtain ⟨w, hw⟩ := ih
        have h := hp m (f₂ (v (m + 1)) - a ^ (m + 1 + 2 * c) • y) (by
          rw [map_sub, hv, map_smul, sub_self])
        obtain ⟨w', hw'⟩ := key m (v (m + 1) - a • v m) (by
          rw [map_sub, map_smul] at h
          rw [map_sub, map_smul, map_sub, map_smul, hv m]
          linear_combination (norm := module) h)
        refine ⟨w + w', ?_⟩
        rw [map_sub, map_smul] at hw'
        rw [map_add]
        linear_combination (norm := module) a • hw + a • hw'
    obtain ⟨w, hw⟩ := h m
    have h₀ := congrArg (g₂ m) ((h₂ m).1 (p₂ m w)).1
    rw [map_smul, e₂, map_zero] at h₀
    have h₁ := congrArg (p₃ m) hw
    rw [map_smul, map_smul, hv] at h₁
    linear_combination (norm := module) a ^ c • h₁ + h₀
  refine ⟨9 * c + e + e' + 1, fun m ↦ ⟨fun x ↦ ⟨?_, ?_⟩, fun y hy ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := gen m x
    have h := zero m y
    rw [hy] at h
    linear_combination (norm := module) a ^ e' • h
  · obtain ⟨y, hy⟩ := gen m x
    exact ⟨a ^ (5 * c + e' + 1) • y, by rw [map_smul, hy]; module⟩
  · obtain ⟨w₄, hw₄⟩ := (h₄ m).2 (f₃ y) (by rw [← e₃, hy, map_zero])
    have h₀ : a ^ e' • f₄ w₄ = 0 := he' m _ (by
      rw [← map_smul, ← hw₄, map_smul, hf₄.apply_apply_eq_zero, smul_zero]
      exact zero_mem _)
    obtain ⟨w, hw⟩ := (hf₄ (a ^ e' • w₄)).1 (by rw [map_smul, h₀])
    obtain ⟨v, hv⟩ := (hf₃ (a ^ (c + e') • y - a ^ m • w)).1 (by
      rw [map_sub, map_smul, map_smul, hw]
      linear_combination (norm := module) a ^ e' • hw₄)
    obtain ⟨v', hv'⟩ := key m (a ^ (5 * c + 1) • v) (by
      rw [map_smul, hv, map_smul, map_sub, map_smul, hy, map_smul]
      linear_combination (norm := module) -zero m w)
    rw [map_smul, hv] at hv'
    refine ⟨a ^ (c + e) • f₂ v' + a ^ (8 * c + e + 1) • w, ?_⟩
    linear_combination (norm := module) a ^ (c + e) • hv'

end WebsterWilliamson
