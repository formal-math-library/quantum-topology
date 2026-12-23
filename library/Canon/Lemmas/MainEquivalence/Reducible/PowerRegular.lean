import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.Module

/-!
# Sequences that are regular in all powers

Let `f, f₁, …, fₙ` be elements of a ring that are a regular sequence on a module `N`, together with
all sequences of their powers. Then `f₁, …, fₙ` are one on the fractions of elements of `N` with
powers of `f` as denominators, modulo `N`: the first local cohomology of `N` with supports in the
zeros of `f`.

## Main definitions

* `RingTheory.Sequence.IsPowerRegular`: sequences that are weakly regular in all powers.

## Main results

* `RingTheory.Sequence.IsPowerRegular.of_fractions`: the fractions modulo the module.
-/

open Submodule

namespace RingTheory.Sequence

variable {R : Type*} [CommRing R]

/-- A sequence that is weakly regular on a module together with all sequences of powers of its
members. -/
def IsPowerRegular (M : Type*) [AddCommGroup M] [Module R M] (fs : List R) : Prop :=
  ∀ gs, List.Forall₂ (fun g f => ∃ m : ℕ, g = f ^ m) gs fs → IsWeaklyRegular M gs

/-- Weakly regular sequences in terms of elements. -/
theorem isWeaklyRegular_iff_mem {M : Type*} [AddCommGroup M] [Module R M] {gs : List R} :
    IsWeaklyRegular M gs ↔ ∀ (i : ℕ) (hi : i < gs.length) (x : M),
      gs[i] • x ∈ (Ideal.ofList (gs.take i) • ⊤ : Submodule R M) →
        x ∈ (Ideal.ofList (gs.take i) • ⊤ : Submodule R M) := by
  refine (isWeaklyRegular_iff M gs).trans (forall₂_congr fun i hi => ?_)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]

variable {N L Q : Type*} [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
  [AddCommGroup Q] [Module R Q] {f : R} {fs : List R}

/-- The first member is regular. -/
theorem IsPowerRegular.isSMulRegular (h : IsPowerRegular N (f :: fs)) : IsSMulRegular N f :=
  ((isWeaklyRegular_cons_iff N f fs).1
    (h (f :: fs) (List.forall₂_same.2 fun g _ => ⟨1, (pow_one g).symm⟩))).1

/-- **The fractions modulo the module**: a sequence that is regular in all powers on a module, after
a further element, is so on the fractions with powers of this element as denominators, modulo the
module. -/
theorem IsPowerRegular.of_fractions (h : IsPowerRegular N (f :: fs)) {i : N →ₗ[R] L}
    [IsLocalizedModule (Submonoid.powers f) i] {p : L →ₗ[R] Q} (hp : Function.Surjective p)
    (hip : Function.Exact i p) : IsPowerRegular Q fs := by
  have hi : Function.Injective i := fun x y hxy => by
    obtain ⟨⟨_, c, rfl⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f) hxy
    exact h.isSMulRegular.pow c hc
  intro gs hgs
  refine isWeaklyRegular_iff_mem.2 fun j hj x hx => ?_
  obtain ⟨l, rfl⟩ := hp x
  set I := Ideal.ofList (gs.take j)
  -- powers of `f` can be cancelled
  have hdiv (m : ℕ) (l : L) (hl : f ^ m • l ∈ (I • ⊤ : Submodule R L)) :
      l ∈ (I • ⊤ : Submodule R L) := by
    obtain ⟨u, hu⟩ : IsUnit (algebraMap R (Module.End R L) (f ^ m)) :=
      IsLocalizedModule.map_units i (⟨f ^ m, m, rfl⟩ : Submonoid.powers f)
    have h₁ : (↑u⁻¹ : Module.End R L) (f ^ m • l) = l := by
      have h₂ : (u : Module.End R L) l = f ^ m • l := by rw [hu]; rfl
      rw [← h₂, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
    rw [← h₁]
    exact smul_top_le_comap_smul_top I (↑u⁻¹ : Module.End R L) hl
  -- denominators can be cleared
  have hclear (l : L) (hl : l ∈ (I • ⊤ : Submodule R L)) :
      ∃ m : ℕ, ∃ n ∈ (I • ⊤ : Submodule R N), f ^ m • l = i n := by
    induction hl using Submodule.smul_induction_on' with
    | smul a ha l _ =>
      obtain ⟨⟨n, ⟨_, m, rfl⟩⟩, hn⟩ := IsLocalizedModule.surj (Submonoid.powers f) i l
      exact ⟨m, a • n, smul_mem_smul ha mem_top, by
        rw [smul_comm, map_smul]; exact congrArg (a • ·) hn⟩
    | add l _ l' _ hl hl' =>
      obtain ⟨m, n, hn, h₁⟩ := hl
      obtain ⟨m', n', hn', h₂⟩ := hl'
      refine ⟨m + m', f ^ m' • n + f ^ m • n', add_mem (smul_mem _ _ hn) (smul_mem _ _ hn'), ?_⟩
      rw [map_add, map_smul, map_smul, ← h₁, ← h₂]
      module
  have hmap : (I • ⊤ : Submodule R Q) = (I • ⊤ : Submodule R L).map p := by
    rw [map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hp]
  rw [hmap] at hx ⊢
  obtain ⟨l', hl', h₁⟩ := hx
  obtain ⟨n₀, h₂⟩ := (hip (gs[j] • l - l')).1 (by rw [map_sub, map_smul, h₁, sub_self])
  obtain ⟨m', n', hn', h₃⟩ := hclear l' hl'
  obtain ⟨⟨n, ⟨_, m, rfl⟩⟩, hn⟩ := IsLocalizedModule.surj (Submonoid.powers f) i l
  replace hn : f ^ m • l = i n := hn
  have h₄ := isWeaklyRegular_iff_mem.1 (h (f ^ (m + m') :: gs) (.cons ⟨_, rfl⟩ hgs)) (j + 1)
    (Nat.succ_lt_succ hj) (f ^ m' • n)
  rw [List.take_succ_cons, Ideal.ofList_cons_smul] at h₄
  have h₅ : gs[j] • f ^ m' • n = f ^ (m + m') • n₀ + f ^ m • n' := hi (by
    rw [map_add, map_smul, map_smul, map_smul, map_smul, ← hn, ← h₃, h₂]
    module)
  obtain ⟨_, ⟨n₁, -, rfl⟩, n₂, hn₂, h₆⟩ := mem_sup.1 (h₄ (by
    change gs[j] • f ^ m' • n ∈ _
    rw [h₅]
    exact add_mem_sup (smul_mem_pointwise_smul _ _ _ mem_top) (smul_mem _ _ hn')))
  refine ⟨l - i n₁, hdiv (m + m') _ ?_, by rw [map_sub, hip.apply_apply_eq_zero, sub_zero]⟩
  have h₇ : f ^ (m + m') • n₁ + n₂ = f ^ m' • n := h₆
  have h₈ : f ^ (m + m') • (l - i n₁) = i n₂ := by
    rw [eq_sub_of_add_eq' h₇, map_sub, map_smul, map_smul, ← hn]
    module
  rw [h₈]
  exact smul_top_le_comap_smul_top I i hn₂

end RingTheory.Sequence
