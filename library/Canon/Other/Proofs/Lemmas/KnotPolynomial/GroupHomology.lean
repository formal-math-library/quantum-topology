import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# Computing first group homology from generators

A one-chain is homologous to one supported on any generating set, and a crossed homomorphism into
the linear maps to a module gives a functional which vanishes on boundaries.
-/

noncomputable section

open Finsupp

namespace Canon

open groupHomology

variable {k π : Type} [CommRing k] [Group π] (A : Rep.{0} k π)

/-- The class of `(g h, v)` splits. -/
theorem single_mul_sub_mem_boundaries₁ (g h : π) (v : A) :
    single (g * h) v - single h (A.ρ g⁻¹ v) - single g v ∈ boundaries₁ A := by
  refine ⟨-single (g, h) v, ?_⟩
  rw [map_neg, d₂₁_single]
  abel

/-- The one-chains supported on a set of group elements. -/
def chainsOn (S : Set π) : Submodule k (π →₀ A) :=
  Submodule.span k {x | ∃ s ∈ S, ∃ v : A, x = single s v}

/-- Modulo boundaries every one-chain is supported on a generating set. -/
theorem chains₁_eq_boundaries₁_sup_chainsOn {S : Set π} (hS : Subgroup.closure S = ⊤) :
    boundaries₁ A ⊔ chainsOn A S = ⊤ := by
  have key : ∀ g : π, ∀ v : A, single g v ∈ boundaries₁ A ⊔ chainsOn A S := by
    intro g
    have hg : g ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      exact fun v => Submodule.mem_sup_right (Submodule.subset_span ⟨s, hs, v, rfl⟩)
    | one => exact fun v => Submodule.mem_sup_left (single_one_mem_boundaries₁ v)
    | mul a b _ _ ha hb =>
      intro v
      have h := Submodule.mem_sup_left (T := chainsOn A S)
        (single_mul_sub_mem_boundaries₁ A a b v)
      have := add_mem (add_mem h (hb (A.ρ a⁻¹ v))) (ha v)
      convert this using 1
      abel
    | inv a _ ha =>
      intro v
      have h := Submodule.mem_sup_left (T := chainsOn A S)
        (single_ρ_self_add_single_inv_mem_boundaries₁ a v)
      have := sub_mem h (ha (A.ρ a v))
      simpa using this
  rw [eq_top_iff]
  intro x _
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | single g v => exact key g v

/-- With two generators every class is that of a cycle supported on them. -/
theorem H1_exists_pair {a b : π} (hS : Subgroup.closure {a, b} = ⊤) (z : H1 A) :
    ∃ (v w : A) (h : single a v + single b w ∈ cycles₁ A),
      z = H1π A ⟨_, h⟩ := by
  induction z using H1_induction_on with
  | h x =>
    obtain ⟨c, hc, y, hy, hxy⟩ := Submodule.mem_sup.1
      (chains₁_eq_boundaries₁_sup_chainsOn A hS ▸ Submodule.mem_top (x := x.1))
    have hy' : ∃ v w : A, y = single a v + single b w := by
      clear hxy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, hs, v, rfl⟩ := hy
        rcases hs with rfl | rfl
        · exact ⟨v, 0, by simp⟩
        · exact ⟨0, v, by simp⟩
      | zero => exact ⟨0, 0, by simp⟩
      | add y y' _ _ ih ih' =>
        obtain ⟨v, w, rfl⟩ := ih
        obtain ⟨v', w', rfl⟩ := ih'
        exact ⟨v + v', w + w', by simp only [single_add]; abel⟩
      | smul r y _ ih =>
        obtain ⟨v, w, rfl⟩ := ih
        exact ⟨r • v, r • w, by simp⟩
    obtain ⟨v, w, rfl⟩ := hy'
    have hmem : single a v + single b w ∈ cycles₁ A := by
      rw [show single a v + single b w = x.1 - c from eq_sub_of_add_eq' hxy]
      exact sub_mem x.2 (boundaries₁_le_cycles₁ A hc)
    refine ⟨v, w, hmem, (H1π_eq_iff x _).2 ?_⟩
    show x.1 - (single a v + single b w) ∈ boundaries₁ A
    rw [← hxy]
    simpa using hc

/-- A crossed homomorphism to the linear maps kills boundaries. -/
theorem lsum_eq_zero_of_mem_boundaries₁ {Q : Type*} [AddCommGroup Q] [Module k Q]
    (δ : π → A →ₗ[k] Q) (hδ : ∀ g h v, δ (g * h) v = δ h (A.ρ g⁻¹ v) + δ g v)
    {x : π →₀ A} (hx : x ∈ boundaries₁ A) : Finsupp.lsum k δ x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single p v =>
    erw [d₂₁_single]
    rw [map_add, map_sub, Finsupp.lsum_single, Finsupp.lsum_single, Finsupp.lsum_single, hδ]
    abel

/-- Two chains representing one class have the same value under such a functional. -/
theorem eq_zero_of_H1π_eq_zero {Q : Type*} [AddCommGroup Q] [Module k Q]
    (δ : π → A →ₗ[k] Q) (hδ : ∀ g h v, δ (g * h) v = δ h (A.ρ g⁻¹ v) + δ g v)
    {x : cycles₁ A} (hx : H1π A x = 0) : Finsupp.lsum k δ x.1 = 0 :=
  lsum_eq_zero_of_mem_boundaries₁ A δ hδ ((H1π_eq_zero_iff x).1 hx)

/-- The condition on a chain supported on two elements to be a cycle. -/
theorem single_add_single_mem_cycles₁_iff (a b : π) (v w : A) :
    single a v + single b w ∈ cycles₁ A ↔ A.ρ a⁻¹ v - v + (A.ρ b⁻¹ w - w) = 0 := by
  rw [cycles₁, LinearMap.mem_ker, map_add]
  erw [d₁₀_single, d₁₀_single]

end Canon

end
