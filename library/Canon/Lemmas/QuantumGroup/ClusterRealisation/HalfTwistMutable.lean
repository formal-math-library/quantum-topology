import Canon.QuantumGroup.ClusterRealisation.HalfTwist.Mutations
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum

/-!
# The mutations of the half twist: their number, and that they are at mutable vertices

Each of the four flips has `C(n + 2, 3)` mutations, all at vertices inside the quadrilateral, and
no such vertex lies on a boundary arc of the twice punctured disc.

## Main results

* `length_halfTwistMutations`: the number of mutations.
* `not_isFrozen_of_mem_halfTwistMutations`: they are at mutable vertices.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster

variable {n : ℕ}

/-- The number of vertices of the steps of one flip. -/
theorem sum_range_square (n : ℕ) :
    ∑ s ∈ Finset.range n, (s + 1) * (n - s) = (n + 2).choose 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∑ s ∈ Finset.range (n + 1), (s + 1) = (n + 2).choose 2 := by
      rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range_succ' (fun i => i) (n + 1),
        add_zero]
    rw [Nat.choose_succ_succ' (n + 2) 2, ← h, ← ih, Finset.sum_range_succ (fun s => s + 1),
      Finset.sum_range_succ, add_right_comm, ← Finset.sum_add_distrib]
    simp only [add_tsub_cancel_left, mul_one]
    refine congrArg (· + (n + 1)) (Finset.sum_congr rfl fun s hs => ?_)
    rw [Finset.mem_range] at hs
    rw [show n + 1 - s = (n - s) + 1 by omega, mul_add, mul_one, add_comm]

/-- The number of mutations of a flip. -/
theorem length_flip_mutations {I : Type*} (T₁ T₂ : TriangleVertex (n + 1) → I) :
    (Flip.mutations T₁ T₂).length = (n + 2).choose 3 := by
  rw [← sum_range_square, ← Fin.sum_univ_eq_sum_range (fun s => (s + 1) * (n - s))]
  simp [Flip.mutations, List.length_flatMap, Fin.sum_univ_def]

/-- **The half twist has `4 C(n + 2, 3)` mutations.** -/
theorem length_halfTwistMutations (n : ℕ) :
    (halfTwistMutations n).length = 4 * (n + 2).choose 3 := by
  simp only [halfTwistMutations, List.length_append, length_flip_mutations]
  ring

/-- Only the outer sides of the first and of the last triangle are frozen. -/
theorem not_isFrozen_initialTriangle (t : Fin 4) (p : TriangleVertex (n + 1))
    (h : t = 1 ∨ t = 2 ∨ 0 < p.x) : ¬ IsFrozen (initialTriangle n t p) := by
  have := p.sum_eq
  have := p.x_lt
  have := p.z_lt
  intro hf
  fin_cases t <;> simp only [initialTriangle, IsFrozen, IsBoundary, amalgMap, discLabel] at hf <;>
    simp at h hf <;> split_ifs at hf <;> simp_all <;> omega

/-- The new upper triangle of a flip meets only the vertices of the old ones. -/
theorem flip_upper_cases {I : Type*} {P : I → Prop} (T₁ T₂ : TriangleVertex (n + 1) → I)
    (h₁ : ∀ q : TriangleVertex (n + 1), 0 < q.x → P (T₁ q))
    (h₂ : ∀ q : TriangleVertex (n + 1), P (T₂ q)) (p : TriangleVertex (n + 1)) :
    P (Flip.upper T₁ T₂ p) := by
  have := p.sum_eq
  have := p.x_lt
  unfold Flip.upper
  split_ifs with h
  · exact h₁ _ (show 0 < p.y + p.z by omega)
  · exact h₂ _

/-- The centres of the steps of a flip lie off the outer sides. -/
theorem flip_mutations_cases {I : Type*} {P : I → Prop} {T₁ T₂ : TriangleVertex (n + 1) → I}
    (h₁ : ∀ q : TriangleVertex (n + 1), 0 < q.x → 0 < q.y → P (T₁ q))
    (h₂ : ∀ q : TriangleVertex (n + 1), 0 < q.x → 0 < q.y → P (T₂ q)) :
    ∀ a ∈ Flip.mutations T₁ T₂, P a := by
  intro a ha
  simp only [Flip.mutations, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, -, c, -, b, -, rfl⟩ := ha
  have := s.isLt
  have := c.isLt
  have := b.isLt
  unfold Flip.squareCentre
  split_ifs with h
  · exact h₁ _ (show 0 < (c : ℕ) + b + 1 by omega)
      (show 0 < n + 1 - 1 - (s : ℕ) + c - b by omega)
  · exact h₂ _ (show 0 < n + 1 - 1 - (c : ℕ) - b by omega)
      (show 0 < (s : ℕ) + 1 - c + b by omega)

/-- **The half twist mutates at mutable vertices.** -/
theorem not_isFrozen_of_mem_halfTwistMutations :
    ∀ a ∈ halfTwistMutations n, ¬ IsFrozen a := by
  have i₁ : ∀ q, ¬ IsFrozen (initialTriangle n 1 q) := fun q =>
    not_isFrozen_initialTriangle 1 q (Or.inl rfl)
  have i₂ : ∀ q, ¬ IsFrozen (initialTriangle n 2 q) := fun q =>
    not_isFrozen_initialTriangle 2 q (Or.inr (Or.inl rfl))
  have o₀ : ∀ q : TriangleVertex (n + 1), 0 < q.y → ¬ IsFrozen (initialTriangle n 0 q.fromCAB) :=
    fun q hq => not_isFrozen_initialTriangle 0 _ (Or.inr (Or.inr hq))
  have o₃ : ∀ q : TriangleVertex (n + 1), 0 < q.y → ¬ IsFrozen (initialTriangle n 3 q.fromCAB) :=
    fun q hq => not_isFrozen_initialTriangle 3 _ (Or.inr (Or.inr hq))
  have first_upper : ∀ q, ¬ IsFrozen (Flip.upper (firstPair n).1 (firstPair n).2 q) :=
    flip_upper_cases (P := fun x => ¬ IsFrozen x) (firstPair n).1 (firstPair n).2
      (fun _ _ => i₁ _) fun _ => i₂ _
  have first_lower : ∀ q, ¬ IsFrozen (Flip.lower (firstPair n).1 (firstPair n).2 q) := by
    intro q
    unfold Flip.lower
    split_ifs
    exacts [i₁ _, i₂ _]
  have lower_of : ∀ (T₁ T₂ : TriangleVertex (n + 1) → TwiceVertex n),
      (∀ q : TriangleVertex (n + 1), 0 < q.y → ¬ IsFrozen (T₁ q)) → (∀ q, ¬ IsFrozen (T₂ q)) →
      ∀ q, ¬ IsFrozen (Flip.lower T₁ T₂ q) := by
    intro T₁ T₂ h₁ h₂ q
    have := q.sum_eq
    have := q.z_lt
    unfold Flip.lower
    split_ifs with h
    · exact h₁ _ (show 0 < q.x + q.y by omega)
    · exact h₂ _
  intro a ha
  simp only [halfTwistMutations, List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exact flip_mutations_cases (P := fun x => ¬ IsFrozen x) (fun q _ _ => i₁ _) (fun q _ _ => i₂ _) a ha
  · exact flip_mutations_cases (P := fun x => ¬ IsFrozen x) (fun q _ hy => o₀ q hy) (fun q _ _ => first_upper q) a ha
  · exact flip_mutations_cases (P := fun x => ¬ IsFrozen x) (fun q _ hy => o₃ q hy) (fun q _ _ => first_lower q) a ha
  · exact flip_mutations_cases (P := fun x => ¬ IsFrozen x) (fun q _ _ => lower_of _ _ o₀ first_upper q)
      (fun q _ _ => lower_of _ _ o₃ first_lower q) a ha

end QuantumGroup.ClusterRealisation
