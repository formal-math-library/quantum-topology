import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalSymmetry
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalTensor

/-!
# Faithfulness of the products of extremal representations at `ℏ = 0`

Given for all `l` a lowest weight representation of weight `-l` and a highest weight one of weight
`l` of the classical limit, of the expected sizes in degrees up to `l`, their tensor products
detect the PBW monomials in the classical root vectors of a reduced word of the longest element.

## Main statements

* `Canon.FormalQuantumGroup.Classical.linearIndependent_monomials_extremal`
-/

noncomputable section

open scoped TensorProduct
open Canon.CartanDatum.ChevalleyRelations

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FormalQuantumGroup.Classical

/-- Exponents in a finite set have degrees bounded by a common natural number. -/
theorem exists_degree_bound {I : Type*} [Fintype I] {N : ℕ} (β : Fin N → I →₀ ℤ)
    (P : Finset (Fin N → ℕ)) : ∃ b : ℕ, ∀ m ∈ P, ∀ i, (∑ r, m r • β r) i ≤ (b : ℤ) :=
  ⟨P.sup fun m => ∑ i, ((∑ r, m r • β r) i).toNat, fun m hm i => by
    have h1 := Finset.le_sup (f := fun m => ∑ i, ((∑ r, m r • β r) i).toNat) hm
    have h2 := Finset.single_le_sum (f := fun i => ((∑ r, m r • β r) i).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (Int.self_le_toNat _).trans (Nat.cast_le.2 (h2.trans h1))⟩

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k]
  [CharZero k] [Algebra ℚ k] {w : List I} {n₁ n₂ : (I → ℕ) → ℕ}

/-- The PBW monomials in the classical root vectors of a reduced word of the longest element act
independently on the tensor products of lowest and highest weight representations: for every `l`
the first has lowest weight `-l` and the second highest weight `l` on cyclic coordinate vectors,
with as many coordinates as monomials in the degrees up to `l`. -/
theorem linearIndependent_monomials_extremal (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (ρ₁ : ∀ l, Classical D.a k →ₐ[k] Module.End k (Fin (n₁ l) → k))
    (μ₁ : ∀ l, Fin (n₁ l) → I → ℤ) (t₁ : ∀ l, Fin (n₁ l))
    (hH₁ : ∀ l i u t, ρ₁ l (H D.a k i) u t = (μ₁ l t i : k) * u t)
    (hlow : ∀ l i, μ₁ l (t₁ l) i = -(l i : ℤ))
    (hcyc₁ : ∀ l u, ∃ a, ρ₁ l a (Pi.single (t₁ l) 1) = u)
    (habove : ∀ l t, ∃ η, 0 ≤ η ∧ μ₁ l t = μ₁ l (t₁ l) + D.weightLattice.rootHom η)
    (hcard₁ : ∀ l (η : I →₀ ℤ), (∀ i, η i ≤ (l i : ℤ)) →
      Nat.card {t // μ₁ l t = μ₁ l (t₁ l) + D.weightLattice.rootHom η} =
        Nat.card {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η})
    (ρ₂ : ∀ l, Classical D.a k →ₐ[k] Module.End k (Fin (n₂ l) → k))
    (μ₂ : ∀ l, Fin (n₂ l) → I → ℤ) (t₂ : ∀ l, Fin (n₂ l))
    (hH₂ : ∀ l i u t, ρ₂ l (H D.a k i) u t = (μ₂ l t i : k) * u t)
    (hhigh : ∀ l i, μ₂ l (t₂ l) i = (l i : ℤ))
    (hcyc₂ : ∀ l u, ∃ a, ρ₂ l a (Pi.single (t₂ l) 1) = u)
    (hbelow : ∀ l t, ∃ η, 0 ≤ η ∧ μ₂ l t = μ₂ l (t₂ l) - D.weightLattice.rootHom η)
    (hcard₂ : ∀ l (η : I →₀ ℤ), (∀ i, η i ≤ (l i : ℤ)) →
      Nat.card {t // μ₂ l t = μ₂ l (t₂ l) - D.weightLattice.rootHom η} =
        Nat.card {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η}) :
    LinearIndependent k
      fun (p : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) (s : (I → ℕ) × (I → ℕ)) =>
        tensorRep (ρ₁ s.1) (ρ₂ s.2)
          ((List.ofFn fun r : Fin w.length =>
              wordApply (symmetry D k) (w.take r) (F D.a k (w.get r)) ^ p.1 r).reverse.prod *
            (Finset.univ.toList.map fun i => H D.a k i ^ p.2.1 i).prod *
            (List.ofFn fun r : Fin w.length =>
              wordApply (symmetry D k) (w.take r) (E D.a k (w.get r)) ^ p.2.2 r).reverse.prod)
          (Pi.single (t₁ s.1) 1 ⊗ₜ[k] Pi.single (t₂ s.2) 1) := by
  classical
  have hσH : ∀ i j, symmetry D k i (H D.a k j) = H D.a k j - (D.a j i : k) • H D.a k i :=
    symmetry_H
  have hC := D.chevalleyRelations_classical k
  refine linearIndependent_rootMonomials hσH (fun i x hx => (symmetry_mem_lieSpan D k i x hx).1) w
    (fun s : (I → ℕ) × (I → ℕ) => ρ₁ s.1) (fun s => ρ₂ s.2)
    (u := fun s => Pi.single (t₁ s.1) 1) (v := fun s => Pi.single (t₂ s.2) 1)
    (x := fun s i => (μ₁ s.1 (t₁ s.1) i : k)) (y := fun s i => (μ₂ s.2 (t₂ s.2) i : k))
    ?_ ?_ ?_ ?_
  · intro s i
    funext t
    rw [hH₁, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne t (t₁ s.1) with rfl | h <;> simp [*]
  · intro s i
    funext t
    rw [hH₂, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne t (t₂ s.2) with rfl | h <;> simp [*]
  · intro s r
    funext t
    refine apply_support (hH₂ s.2) (β := D.wordRoot w r)
      (fun j => by rw [Ring.lie_def, H_mul_wordApply_E hC hσH]) (χ := μ₂ s.2 (t₂ s.2))
      (fun t' ht' => Pi.single_eq_of_ne (fun h => ht' (congrArg (μ₂ s.2) h)) _) t fun e => ?_
    obtain ⟨η, hη, he⟩ := hbelow s.2 t
    rw [he, sub_eq_add_neg, add_right_inj, ← map_neg, hD.rootHom_injective.eq_iff] at e
    refine CartanDatum.wordRoot_ne_zero (D := D) w r
      (le_antisymm ?_ (hw.1.wordRoot_nonneg hD r))
    rw [← e]
    exact neg_nonpos.2 hη
  · intro P Q
    obtain ⟨b₁, hb₁⟩ := exists_degree_bound (D.wordRoot w) P
    obtain ⟨b₂, hb₂⟩ := exists_degree_bound (D.wordRoot w) Q
    refine ⟨fun _ => Set.range (Nat.cast : ℕ → k),
      fun _ => Set.infinite_range_of_injective Nat.cast_injective, fun z hz => ?_⟩
    choose c hc using fun i => hz i (Set.mem_univ i)
    let l₁ : I → ℕ := fun _ => b₁ + b₂
    let l₂ : I → ℕ := fun i => b₁ + b₂ + c i
    refine ⟨(l₁, l₂), funext fun i => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, hlow, hhigh, l₁, l₂, ← hc i]
      push_cast
      ring
    · have h := linearIndependent_monomials_highest (hH₂ l₂) (hcyc₂ l₂) hσH hD hC
        (D.adjoin_classical k) (symmetry_mem_lieSpan D k) hw (hbelow l₂)
        (fun η hη => hcard₂ l₂ η fun i => (hhigh l₂ i) ▸ hη i)
      let emb : P → {m : Fin w.length → ℕ //
          ∀ i, (∑ r, m r • D.wordRoot w r) i ≤ μ₂ l₂ (t₂ l₂) i} := fun m =>
        ⟨m.1, fun i => by rw [hhigh]; exact (hb₁ m.1 m.2 i).trans (by simp [l₂]; omega)⟩
      have hemb : Function.Injective emb := fun p q e => Subtype.ext (Subtype.mk.inj e)
      exact h.comp emb hemb
    · have h := linearIndependent_monomials_lowest (hH₁ l₁) (hcyc₁ l₁) hσH hD hC
        (D.adjoin_classical k) (symmetry_mem_lieSpan D k) hw (habove l₁)
        (fun η hη => hcard₁ l₁ η fun i => by
          have := hη i
          rw [hlow] at this
          omega)
      let emb : Q → {m : Fin w.length → ℕ //
          ∀ i, (∑ r, m r • D.wordRoot w r) i ≤ -μ₁ l₁ (t₁ l₁) i} := fun m =>
        ⟨m.1, fun i => by rw [hlow]; exact (hb₂ m.1 m.2 i).trans (by simp [l₁])⟩
      have hemb : Function.Injective emb := fun p q e => Subtype.ext (Subtype.mk.inj e)
      exact h.comp emb hemb

end Canon.FormalQuantumGroup.Classical

end
