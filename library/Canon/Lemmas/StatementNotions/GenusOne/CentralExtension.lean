/-
Homomorphisms from an algebra that a subalgebra and central units generate.
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Homomorphisms along central units

## Main result

* `StatementNotions.GenusOne.existsUnique_algHom_of_central`: an algebra `A` over the complex numbers
  is the sum of the products of a subalgebra `A₀` with central units `z x`, for `x` in a group `P`,
  of different degrees in `P / D`.  A homomorphism from `A₀` and the values of the units determine
  a homomorphism from `A`.
-/

open Finset

namespace StatementNotions.GenusOne

/-- **Extension of homomorphisms along central units.** The characters of `P / D` act on the algebra
by multiplying the part `z x * A₀` by their values. -/
theorem existsUnique_algHom_of_central {A B P : Type*} [Ring A] [Algebra ℂ A] [Ring B]
    [Algebra ℂ B] [AddCommGroup P] {A₀ : Subalgebra ℂ A} {z : Multiplicative P →* A}
    (hz : ∀ x a, Commute (z x) a) {D : AddSubgroup P} [Finite (P ⧸ D)]
    (hD : ∀ x ∈ D, z (.ofAdd x) ∈ A₀)
    (hspan : ∀ a, a ∈ Submodule.span ℂ {a | ∃ x, ∃ b ∈ A₀, z (.ofAdd x) * b = a})
    (hσ : ∀ ε : AddChar (P ⧸ D) ℂ, ∃ σ : A →ₗ[ℂ] A, ∀ x, ∀ b ∈ A₀,
      σ (z (.ofAdd x) * b) = ε x • (z (.ofAdd x) * b))
    (f : A₀ →ₐ[ℂ] B) (g : Multiplicative P →* B) (hg : ∀ x a, Commute (g x) (f a))
    (hfg : ∀ x (hx : x ∈ D), f ⟨_, hD x hx⟩ = g (.ofAdd x)) :
    ∃! F : A →ₐ[ℂ] B, (∀ a : A₀, F a = f a) ∧ ∀ x, F (z x) = g x := by
  classical
  have := Fintype.ofFinite (P ⧸ D)
  choose σ hσ using hσ
  -- the parts of an element
  let π (γ : P ⧸ D) : A →ₗ[ℂ] A := LinearMap.mulLeft ℂ (z (.ofAdd (-γ.out))) ∘ₗ
    ((Fintype.card (P ⧸ D) : ℂ)⁻¹ • ∑ ε : AddChar (P ⧸ D) ℂ, ε (-γ) • σ ε)
  have hπ (γ : P ⧸ D) (x : P) {b : A} (hb : b ∈ A₀) : π γ (z (.ofAdd x) * b) =
      if γ = x then z (.ofAdd (x - γ.out)) * b else 0 := by
    have h : ∑ ε : AddChar (P ⧸ D) ℂ, ε (-γ) • σ ε (z (.ofAdd x) * b) =
        (if γ = x then (Fintype.card (P ⧸ D) : ℂ) else 0) • (z (.ofAdd x) * b) := by
      have h := AddChar.sum_apply_eq_ite (-γ + (x : P ⧸ D))
      simp only [neg_add_eq_zero] at h
      rw [← h, Finset.sum_smul]
      exact Finset.sum_congr rfl fun ε _ => by rw [hσ ε x b hb, smul_smul, AddChar.map_add_eq_mul]
    simp only [π, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, h,
      LinearMap.mulLeft_apply]
    split_ifs
    · rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul,
        ← mul_assoc, ← map_mul, ← ofAdd_add, neg_add_eq_sub]
    · rw [zero_smul, smul_zero, mul_zero]
  have hx {x : P} {γ : P ⧸ D} (h : γ = x) : x - γ.out ∈ D := by
    rw [← QuotientAddGroup.eq_iff_sub_mem, ← h, QuotientAddGroup.out_eq']
  have hmem (γ : P ⧸ D) (a : A) : π γ a ∈ A₀ := by
    induction hspan a using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, b, hb, rfl⟩ := ha
      rw [hπ γ x hb]
      split_ifs with h
      · exact mul_mem (hD _ (hx h)) hb
      · exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Subalgebra.smul_mem _ ha c
  let F : A →ₗ[ℂ] B := ∑ γ : P ⧸ D, LinearMap.mulLeft ℂ (g (.ofAdd γ.out)) ∘ₗ f.toLinearMap ∘ₗ
    (π γ).codRestrict (Subalgebra.toSubmodule A₀) (hmem γ)
  have hF (x : P) {b : A} (hb : b ∈ A₀) : F (z (.ofAdd x) * b) = g (.ofAdd x) * f ⟨b, hb⟩ := by
    have h (γ : P ⧸ D) : g (.ofAdd γ.out) * f ⟨π γ (z (.ofAdd x) * b), hmem γ _⟩ =
        if γ = x then g (.ofAdd x) * f ⟨b, hb⟩ else 0 := by
      split_ifs with h
      · have h' : (⟨π γ (z (.ofAdd x) * b), hmem γ _⟩ : A₀) = ⟨_, hD _ (hx h)⟩ * ⟨b, hb⟩ :=
          Subtype.ext ((hπ γ x hb).trans (if_pos h))
        rw [h', map_mul, hfg _ (hx h), ← mul_assoc, ← map_mul, ← ofAdd_add, add_sub_cancel]
      · have h' : (⟨π γ (z (.ofAdd x) * b), hmem γ _⟩ : A₀) = 0 :=
          Subtype.ext ((hπ γ x hb).trans (if_neg h))
        rw [h', map_zero, mul_zero]
    have h' : F (z (.ofAdd x) * b) =
        ∑ γ : P ⧸ D, g (.ofAdd γ.out) * f ⟨π γ (z (.ofAdd x) * b), hmem γ _⟩ := by
      simp only [F, LinearMap.sum_apply]
      rfl
    rw [h', Finset.sum_congr rfl fun γ _ => h γ, Finset.sum_ite_eq' univ (x : P ⧸ D),
      if_pos (mem_univ _)]
  have hF0 (a : A₀) : F a = f a := by
    have h := hF 0 a.2
    rwa [ofAdd_zero, map_one, map_one, one_mul, one_mul] at h
  have hFz (x) : F (z x) = g x := by
    have h := hF x.toAdd (one_mem A₀)
    rwa [mul_one, ofAdd_toAdd, show (⟨1, one_mem A₀⟩ : A₀) = 1 from rfl, map_one, mul_one] at h
  refine ⟨AlgHom.ofLinearMap F ((hF0 1).trans (map_one f)) fun a b => ?_, ⟨hF0, hFz⟩, ?_⟩
  · induction hspan a using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, a, ha, rfl⟩ := ha
      induction hspan b using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨y, b, hb, rfl⟩ := hb
        rw [(hz _ a).symm.mul_mul_mul_comm, ← map_mul, ← ofAdd_add, hF _ (mul_mem ha hb), hF x ha,
          hF y hb, (hg _ ⟨a, ha⟩).symm.mul_mul_mul_comm, ← map_mul g, ← ofAdd_add, ← map_mul f]
        rfl
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add b c _ _ hb hc => rw [mul_add, map_add, hb, hc, map_add, mul_add]
      | smul c b _ hb => rw [mul_smul_comm, map_smul, hb, map_smul, mul_smul_comm]
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add a c _ _ ha hc => rw [add_mul, map_add, ha, hc, map_add, add_mul]
    | smul c a _ ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]
  · rintro F' ⟨h0, h1⟩
    ext a
    change F' a = F a
    induction hspan a using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, a, ha, rfl⟩ := ha
      rw [hF x ha, map_mul, h1, ← h0]
    | zero => rw [map_zero, map_zero]
    | add a c _ _ ha hc => rw [map_add, ha, hc, map_add]
    | smul c a _ ha => rw [map_smul, ha, map_smul]

end StatementNotions.GenusOne
