import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting on families of permutations of the vertices

Small-set mixing of a family of maps `f : A → G → G` (the edge count between two small vertex sets
is at most `e` times their sizes) and the two counts drawn from it for square complexes.
-/

open Finset

namespace QuantumTanner

variable {G A B : Type*}

/-- Between any two vertex sets of size at most `η`, the maps of the family send at most `e` times
their total size many labelled vertices of the first into the second. -/
def SmallSetMixing [DecidableEq G] [Fintype A] (f : A → G → G) (η e : ℝ) : Prop :=
  ∀ S T : Finset G, (S.card : ℝ) ≤ η → (T.card : ℝ) ≤ η →
    (#((S ×ˢ (univ : Finset A)).filter fun x => f x.2 x.1 ∈ T) : ℝ) ≤ e * (S.card + T.card)

/-- A finset whose points map into `t` with every fibre of size at most `h` has size at most
`h * |t|`. -/
theorem card_le_mul_of_fibres {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ}
    (f : ι → κ) {h : ℝ} (hmap : ∀ i ∈ s, f i ∈ t)
    (hfib : ∀ x ∈ t, (#(s.filter fun i => f i = x) : ℝ) ≤ h) : (s.card : ℝ) ≤ h * t.card := by
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  exact (sum_le_sum hfib).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])

/-- A finset whose points map into `t`, and within each fibre inject into a set of size at most
`h` given at that point, has size at most `h * |t|`. -/
theorem card_le_mul_of_injective_fibres {ι κ μ : Type*} [DecidableEq κ] {s : Finset ι}
    {t : Finset κ} (f : ι → κ) (g : ι → μ) (u : κ → Finset μ) {h : ℝ} (h0 : 0 ≤ h)
    (hmap : ∀ i ∈ s, f i ∈ t) (hg : ∀ i ∈ s, g i ∈ u (f i))
    (hu : ∀ i ∈ s, (#(u (f i)) : ℝ) ≤ h)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i = f j → g i = g j → i = j) : (s.card : ℝ) ≤ h * t.card := by
  refine card_le_mul_of_fibres f hmap fun x _ => ?_
  rcases (s.filter fun i => f i = x).eq_empty_or_nonempty with he | ⟨i, hi⟩
  · simpa [he] using h0
  · obtain ⟨his, hix⟩ := mem_filter.1 hi
    refine (Nat.cast_le.2 (card_le_card_of_injOn g (fun j hj => ?_) fun j hj l hl hjl => ?_)).trans
      (hu i his)
    · obtain ⟨hjs, hjx⟩ := mem_filter.1 hj
      exact hix.trans hjx.symm ▸ hg j hjs
    · obtain ⟨hjs, hjx⟩ := mem_filter.1 hj
      obtain ⟨hls, hlx⟩ := mem_filter.1 hl
      exact hinj j hjs l hls (hjx.trans hlx.symm) hjl

/-- Summing the sizes of the fibres of a family of permutations over all vertices gives the size
of the edge set. -/
theorem sum_card_fibre [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A]
    (σ : A → Equiv.Perm G) (L : Finset (G × A)) :
    ∑ g, #({a | (σ a g, a) ∈ L} : Finset A) = L.card := by
  classical
  let e : G × A ≃ G × A :=
    { toFun := fun x => (σ x.2 x.1, x.2)
      invFun := fun x => ((σ x.2).symm x.1, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  calc ∑ g, #({a | (σ a g, a) ∈ L} : Finset A)
      = ∑ g, ∑ a, if e (g, a) ∈ L then 1 else 0 := by
        refine sum_congr rfl fun g _ => ?_
        rw [card_filter]
        rfl
    _ = ∑ x, if e x ∈ L then 1 else 0 := by rw [← Fintype.sum_prod_type']
    _ = ∑ x, if x ∈ L then 1 else 0 := Equiv.sum_comp e fun x => if x ∈ L then 1 else 0
    _ = L.card := by rw [← card_filter, filter_univ_mem]

/-- Two edge sets labelled by `A`, each of size at most `η`, form at most `e` times their total
size many squares in which they are opposite sides. -/
theorem SmallSetMixing.card_parallel_le [Fintype A] [Fintype B] [Fintype G] [DecidableEq G]
    [DecidableEq A] {f : B → G → G} {η e : ℝ} (hf : SmallSetMixing f η e)
    (L₀ L₁ : Finset (G × A)) (h₀ : (L₀.card : ℝ) ≤ η) (h₁ : (L₁.card : ℝ) ≤ η) :
    (#({q | (q.1, q.2.1) ∈ L₀ ∧ (f q.2.2 q.1, q.2.1) ∈ L₁} : Finset (G × A × B)) : ℝ) ≤
      e * (L₀.card + L₁.card) := by
  classical
  let S : A → Finset G := fun a => {g | (g, a) ∈ L₀}
  let T : A → Finset G := fun a => {g | (g, a) ∈ L₁}
  have hS : ∀ a, (#(S a) : ℝ) ≤ η := fun a => le_trans (Nat.cast_le.2
    (card_le_card_of_injOn (fun g => (g, a)) (fun g hg => by simpa [S] using hg)
      fun x _ y _ hxy => congrArg Prod.fst hxy)) h₀
  have hT : ∀ a, (#(T a) : ℝ) ≤ η := fun a => le_trans (Nat.cast_le.2
    (card_le_card_of_injOn (fun g => (g, a)) (fun g hg => by simpa [T] using hg)
      fun x _ y _ hxy => congrArg Prod.fst hxy)) h₁
  have hsum : ∀ (L : Finset (G × A)), ∑ a, (#({g | (g, a) ∈ L} : Finset G) : ℝ) = L.card := by
    intro L
    rw [← Nat.cast_sum]
    congr 1
    simp only [card_filter]
    rw [← Fintype.sum_prod_type_right', ← card_filter, filter_univ_mem]
  let sq : A → Finset (G × A × B) := fun a =>
    ((S a ×ˢ univ).filter fun x => f x.2 x.1 ∈ T a).image fun x => (x.1, a, x.2)
  calc (#({q | (q.1, q.2.1) ∈ L₀ ∧ (f q.2.2 q.1, q.2.1) ∈ L₁} : Finset (G × A × B)) : ℝ)
      ≤ (∑ a, #((S a ×ˢ (univ : Finset B)).filter fun x => f x.2 x.1 ∈ T a) : ℕ) := by
        refine Nat.cast_le.2 ((card_le_card (t := univ.biUnion sq) fun q hq => ?_).trans
          (card_biUnion_le.trans (sum_le_sum fun a _ => card_image_le)))
        obtain ⟨g, a, b⟩ := q
        simp only [mem_filter, mem_univ, true_and] at hq
        simp [sq, S, T, hq.1, hq.2]
    _ ≤ ∑ a, e * ((#(S a) : ℝ) + #(T a)) := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun a _ => hf _ _ (hS a) (hT a)
    _ = e * (L₀.card + L₁.card) := by
        rw [← mul_sum, sum_add_distrib, hsum, hsum]

end QuantumTanner
