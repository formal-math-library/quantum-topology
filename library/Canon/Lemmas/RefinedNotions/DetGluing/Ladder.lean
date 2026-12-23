/-
The Mayer–Vietoris sequence of two exact sequences with isomorphic terms.
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# The Mayer–Vietoris sequence of a ladder

In a map of exact sequences `P → Z → T → P' → Z' → T'` and `Q → S → A → Q' → S' → 0` let the maps
`P → Q` and `P' → Q'` be isomorphisms.  Then the sequence
`0 → Z → T × S → A → Z' → T' × S' → 0` is exact.

## Main statements

* `RefinedNotions.DetGluing.Ladder.injective`, `exact_zero`, `exact_connecting`, `exact_one`,
  `surjective`: its exactness at the five terms.
-/

open Function LinearMap

namespace RefinedNotions.DetGluing

/-- A map of exact sequences with isomorphic terms. -/
structure Ladder (R : Type*) [CommRing R] (P Z T P' Z' T' Q S A Q' S' : Type*) [AddCommGroup P]
    [AddCommGroup Z] [AddCommGroup T] [AddCommGroup P'] [AddCommGroup Z'] [AddCommGroup T']
    [AddCommGroup Q] [AddCommGroup S] [AddCommGroup A] [AddCommGroup Q'] [AddCommGroup S']
    [Module R P] [Module R Z] [Module R T] [Module R P'] [Module R Z'] [Module R T'] [Module R Q]
    [Module R S] [Module R A] [Module R Q'] [Module R S'] where
  /-- The maps of the first sequence. -/
  i₀ : P →ₗ[R] Z
  r₀ : Z →ₗ[R] T
  c : T →ₗ[R] P'
  i₁ : P' →ₗ[R] Z'
  r₁ : Z' →ₗ[R] T'
  /-- The maps of the second sequence. -/
  j₀ : Q →ₗ[R] S
  s₀ : S →ₗ[R] A
  e : A →ₗ[R] Q'
  j₁ : Q' →ₗ[R] S'
  /-- The maps from the first sequence to the second. -/
  a₀ : P ≃ₗ[R] Q
  b₀ : Z →ₗ[R] S
  k : T →ₗ[R] A
  a₁ : P' ≃ₗ[R] Q'
  b₁ : Z' →ₗ[R] S'
  b₀_i₀ x : b₀ (i₀ x) = j₀ (a₀ x)
  s₀_b₀ x : s₀ (b₀ x) = k (r₀ x)
  a₁_c x : a₁ (c x) = e (k x)
  b₁_i₁ x : b₁ (i₁ x) = j₁ (a₁ x)
  injective_j₀ : Injective j₀
  exact_i₀ : Exact i₀ r₀
  exact_r₀ : Exact r₀ c
  exact_c : Exact c i₁
  exact_i₁ : Exact i₁ r₁
  surjective_r₁ : Surjective r₁
  exact_j₀ : Exact j₀ s₀
  exact_s₀ : Exact s₀ e
  exact_e : Exact e j₁
  surjective_j₁ : Surjective j₁

namespace Ladder

variable {R P Z T P' Z' T' Q S A Q' S' : Type*} [CommRing R] [AddCommGroup P]
  [AddCommGroup Z] [AddCommGroup T] [AddCommGroup P'] [AddCommGroup Z'] [AddCommGroup T']
  [AddCommGroup Q] [AddCommGroup S] [AddCommGroup A] [AddCommGroup Q'] [AddCommGroup S']
  [Module R P] [Module R Z] [Module R T] [Module R P'] [Module R Z'] [Module R T'] [Module R Q]
  [Module R S] [Module R A] [Module R Q'] [Module R S'] (L : Ladder R P Z T P' Z' T' Q S A Q' S')

/-- The connecting map of the Mayer–Vietoris sequence. -/
def connecting : A →ₗ[R] Z' := L.i₁ ∘ₗ L.a₁.symm.toLinearMap ∘ₗ L.e

theorem injective : Injective (L.r₀.prod L.b₀) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨h, h'⟩ := Prod.mk.inj hx
  obtain ⟨y, rfl⟩ := (L.exact_i₀ x).1 h
  rw [L.b₀_i₀] at h'
  rw [L.a₀.map_eq_zero_iff.1 ((injective_iff_map_eq_zero _).1 L.injective_j₀ _ h'), map_zero]

theorem exact_zero : Exact (L.r₀.prod L.b₀) (L.s₀ ∘ₗ snd R T S - L.k ∘ₗ fst R T S) := by
  rintro ⟨t, s⟩
  refine ⟨fun h => ?_, ?_⟩
  · have h : L.s₀ s = L.k t := sub_eq_zero.1 h
    obtain ⟨z, rfl⟩ := (L.exact_r₀ t).1 (L.a₁.map_eq_zero_iff.1 (by
      rw [L.a₁_c, ← h, L.exact_s₀.apply_apply_eq_zero]))
    obtain ⟨q, hq⟩ := (L.exact_j₀ (s - L.b₀ z)).1 (by rw [map_sub, h, L.s₀_b₀, sub_self])
    refine ⟨z + L.i₀ (L.a₀.symm q), Prod.ext ?_ ?_⟩
    · simp [L.exact_i₀.apply_apply_eq_zero]
    · simp [L.b₀_i₀, hq]
  · rintro ⟨z, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact sub_eq_zero.2 (L.s₀_b₀ z)

theorem exact_connecting : Exact (L.s₀ ∘ₗ snd R T S - L.k ∘ₗ fst R T S) L.connecting := by
  refine fun a => ⟨fun h => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := (L.exact_c _).1 h
    have h' : L.e (a - L.k t) = 0 := by
      rw [map_sub, ← L.a₁_c, ht, LinearMap.coe_comp, comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, sub_self]
    obtain ⟨s, hs⟩ := (L.exact_s₀ _).1 h'
    exact ⟨(-t, s), by simp [hs]⟩
  · rintro ⟨⟨t, s⟩, rfl⟩
    simp [connecting, L.exact_s₀.apply_apply_eq_zero, ← L.a₁_c, L.exact_c.apply_apply_eq_zero]

theorem exact_one : Exact L.connecting (L.r₁.prod L.b₁) := by
  refine fun z => ⟨fun h => ?_, ?_⟩
  · obtain ⟨h, h'⟩ := Prod.mk.inj h
    obtain ⟨p, rfl⟩ := (L.exact_i₁ z).1 h
    rw [L.b₁_i₁] at h'
    obtain ⟨a, ha⟩ := (L.exact_e _).1 h'
    exact ⟨a, by simp [connecting, ha]⟩
  · rintro ⟨a, rfl⟩
    exact Prod.ext (L.exact_i₁.apply_apply_eq_zero _) (by
      simp [connecting, L.b₁_i₁, L.exact_e.apply_apply_eq_zero])

theorem surjective : Surjective (L.r₁.prod L.b₁) := fun ⟨t, s⟩ => by
  obtain ⟨z, rfl⟩ := L.surjective_r₁ t
  obtain ⟨q, hq⟩ := L.surjective_j₁ (s - L.b₁ z)
  refine ⟨z + L.i₁ (L.a₁.symm q), Prod.ext ?_ ?_⟩
  · simp [L.exact_i₁.apply_apply_eq_zero]
  · simp [L.b₁_i₁, hq]

end Ladder

end RefinedNotions.DetGluing
