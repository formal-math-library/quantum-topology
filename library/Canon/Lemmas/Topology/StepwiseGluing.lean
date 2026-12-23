import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Gluing maps that satisfy a local condition

A map that satisfies a local condition near all points is built step by step, if it can be changed
outside a finite union of given sets so that it satisfies the condition on the next one.

## Main results

* `exists_forall_of_extend`
-/

open Set Filter Topology

/-- **Local sections glue.**  Let `p` be a local condition on maps at the points of a space.  If a
map that satisfies it on finitely many of the sets `L n` can be changed outside them so that it also
satisfies it on the next one, then there is a map that satisfies it in the interior of each. -/
theorem exists_forall_of_extend {T α : Type*} [TopologicalSpace T] {p : (T → α) → T → Prop}
    (hp : ∀ {f g : T → α} {y}, f =ᶠ[𝓝 y] g → p f y → p g y) {L : ℕ → Set T} [Nonempty α]
    (h : ∀ n f, (∀ i < n, ∀ y ∈ L i, p f y) →
      ∃ g, (∀ i ≤ n, ∀ y ∈ L i, p g y) ∧ ∀ i < n, EqOn g f (L i)) :
    ∃ f, ∀ i, ∀ y ∈ interior (L i), p f y := by
  classical
  let S (n : ℕ) := {f : T → α // ∀ i < n, ∀ y ∈ L i, p f y}
  choose! G hG hGf using h
  let F : ∀ n, S n := fun n => Nat.rec
    ⟨fun _ => Classical.arbitrary α, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    (fun n f => ⟨G n f.1, fun i hi => hG n f.1 f.2 i (Nat.le_of_lt_succ hi)⟩) n
  have hF (n : ℕ) : ∀ i < n, EqOn (F (n + 1)).1 (F n).1 (L i) := hGf n (F n).1 (F n).2
  have hF' {i n : ℕ} (hn : i + 1 ≤ n) : EqOn (F n).1 (F (i + 1)).1 (L i) := by
    induction n, hn using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hn ih => exact (hF n i hn).trans ih
  let f (z : T) : α := if hz : ∃ i, z ∈ L i then (F (Nat.find hz + 1)).1 z else (F 0).1 z
  have hf (i : ℕ) : EqOn f (F (i + 1)).1 (L i) := fun z hz => by
    have hz' : ∃ i, z ∈ L i := ⟨i, hz⟩
    refine (dif_pos hz').trans (hF' (Nat.succ_le_succ (Nat.find_min' hz' hz)) ?_).symm
    exact Nat.find_spec hz'
  refine ⟨f, fun i y hy => hp ?_ ((F (i + 1)).2 i (Nat.lt_succ_self i) y (interior_subset hy))⟩
  filter_upwards [isOpen_interior.mem_nhds hy] with z hz
  exact (hf i (interior_subset hz)).symm
