/-
Cycles modulo two of degree two as triangles whose sides are equal in pairs.
-/
import Canon.Lemmas.SingularHomology.Subdivision
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Cycles modulo two of degree two as triangles glued in pairs

The boundary of a singular 2-chain is even exactly when every singular 1-simplex is a side of an
even number of its triangles with odd coefficients, and then the sides of these triangles can be
matched in pairs.

## Main results

* `SingularSubdivision.exists_involution_of_even_card`
* `SingularSubdivision.exists_pairing_of_sbdry_eq_two_smul`
-/

open Finsupp

noncomputable section

namespace SingularSubdivision

/-- If the fibres of a map of a finite set are even, then some involution without fixed points keeps
the fibres. -/
theorem exists_involution_of_even_card {α β : Type*} [Finite α] {g : α → β}
    (h : ∀ b, Even (Nat.card {a // g a = b})) :
    ∃ p : α → α, (∀ a, p (p a) = a) ∧ (∀ a, p a ≠ a) ∧ ∀ a, g (p a) = g a := by
  have he : ∀ b, ∃ m, Nonempty ({a // g a = b} ≃ Fin m ⊕ Fin m) := fun b => by
    obtain ⟨m, hm⟩ := h b
    exact ⟨m, ⟨(Finite.equivFinOfCardEq hm).trans finSumFinEquiv.symm⟩⟩
  choose m e using he
  let q : ∀ b, {a // g a = b} → {a // g a = b} := fun b a => (e b).some.symm ((e b).some a).swap
  have hq : ∀ a, g (q (g a) ⟨a, rfl⟩).1 = g a := fun a => (q (g a) ⟨a, rfl⟩).2
  have hp : ∀ b (a : {a // g a = b}), (q (g a.1) ⟨a.1, rfl⟩).1 = (q b a).1 := by
    rintro _ ⟨a, rfl⟩
    rfl
  refine ⟨fun a => (q (g a) ⟨a, rfl⟩).1, fun a => ?_, fun a ha => ?_, hq⟩
  · refine (hp (g a) (q (g a) ⟨a, rfl⟩)).trans ?_
    simp [q]
  · have h1 : q (g a) ⟨a, rfl⟩ = ⟨a, rfl⟩ := Subtype.ext ha
    have h2 := congrArg (e (g a)).some h1
    simp only [q, Equiv.apply_symm_apply] at h2
    rcases hx : (e (g a)).some ⟨a, rfl⟩ with x | x <;> rw [hx] at h2 <;> simp at h2

/-- **A cycle modulo two as triangles glued in pairs.**  A singular 2-chain with even boundary is,
up to an even chain, a sum of triangles whose sides are equal in pairs. -/
theorem exists_pairing_of_sbdry_eq_two_smul {X : Type*} [TopologicalSpace X] {c : SChain X 2}
    {e : SChain X 1} (h : sbdry X 1 c = (2 : ℤ) • e) :
    ∃ (n : ℕ) (σ : Fin n → C(Splx 2, X)) (p : Fin n × Fin 3 → Fin n × Fin 3) (b : SChain X 2),
      (∀ a, p (p a) = a) ∧ (∀ a, p a ≠ a) ∧
      (∀ a, (σ (p a).1).comp (face 1 (p a).2) = (σ a.1).comp (face 1 a.2)) ∧
      c = ∑ i, single (σ i) 1 + (2 : ℤ) • b := by
  classical
  let T := c.support.filter fun σ => Odd (c σ)
  let k := T.equivFin
  let σ : Fin T.card → C(Splx 2, X) := fun i => (k.symm i).1
  let b : SChain X 2 := c.mapRange (· / 2) (by simp)
  have hsum : ∀ f : C(Splx 2, X) → SChain X 2, ∑ i, f (σ i) = ∑ τ ∈ T, f τ := fun f => by
    rw [← Finset.sum_coe_sort T]
    exact Equiv.sum_comp k.symm fun τ : T => f τ.1
  have hc : c = ∑ i, single (σ i) 1 + (2 : ℤ) • b := by
    rw [hsum fun τ => single τ 1]
    ext τ
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.mapRange_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', smul_eq_mul]
    have hT : τ ∈ T ↔ Odd (c τ) := by
      simp only [T, Finset.mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
      rintro h1 h2
      rw [h2] at h1
      exact absurd h1 (by decide)
    split_ifs with h1
    · have := Int.odd_iff.1 (hT.1 h1)
      omega
    · have := Int.even_iff.1 (Int.not_odd_iff_even.1 fun h2 => h1 (hT.2 h2))
      omega
  have heven : ∀ a : C(Splx 1, X), Even (∑ x : Fin T.card × Fin 3,
      if (σ x.1).comp (face 1 x.2) = a then (1 : ℤ) else 0) := fun a => by
    have h1 : sbdry X 1 (∑ i, single (σ i) 1) = (2 : ℤ) • (e - sbdry X 1 b) := by
      rw [smul_sub, ← h, ← map_smul, ← map_sub, sub_eq_of_eq_add hc]
    have h2 := congrArg (fun z : SChain X 1 => z a) h1
    simp only [map_sum, sbdry_single, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at h2
    rw [← Fintype.sum_prod_type' fun i (j : Fin 3) => (-1 : ℤ) ^ (j : ℕ) *
      if (σ i).comp (face 1 j) = a then (1 : ℤ) else 0] at h2
    have h3 : Even (∑ x : Fin T.card × Fin 3,
        ((if (σ x.1).comp (face 1 x.2) = a then (1 : ℤ) else 0) -
          (-1 : ℤ) ^ (x.2 : ℕ) * if (σ x.1).comp (face 1 x.2) = a then (1 : ℤ) else 0)) :=
      Finset.even_sum _ fun x _ => by
        rcases neg_one_pow_eq_or ℤ (x.2 : ℕ) with h3 | h3 <;> rw [h3] <;> split_ifs <;> decide
    rw [Finset.sum_sub_distrib, h2] at h3
    simpa using h3.add (even_two_mul ((e - sbdry X 1 b) a))
  obtain ⟨p, hp, hne, hg⟩ := exists_involution_of_even_card
    (g := fun x : Fin T.card × Fin 3 => (σ x.1).comp (face 1 x.2)) fun a => by
      have h1 := heven a
      rw [Finset.sum_boole, Int.even_coe_nat] at h1
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact ⟨_, σ, p, b, hp, hne, hg, hc⟩

end SingularSubdivision
