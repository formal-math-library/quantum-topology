/-
Increasing labels of two vertex sets which agree along two words.
-/
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# Common labels of two numberings

Two words of vertices ordered alike place by place get common labels from increasing numberings
of the two sets of vertices.

## Main results

* `exists_labels`: the labels.
-/

open Function

namespace ShortProofs.TuraevViroExtended

/-- Increasing labels for which every vertex of `A` gets the multiple of `N` of its rank. -/
theorem exists_ranked_labels {n N : ℕ} (hN : n < N) (A : Finset (Fin n)) :
    ∃ ρ : Fin n → ℕ, StrictMono ρ ∧ ∀ i ∈ A, ρ i = (A.filter (· ≤ i)).card * N := by
  refine ⟨fun i => (A.filter (· ≤ i)).card * N + if i ∈ A then 0 else (i : ℕ) + 1,
    fun i j hij => ?_, fun i hi => by simp [hi]⟩
  have hsub : A.filter (· ≤ i) ⊆ A.filter (· ≤ j) := fun k hk => by
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.trans hij.le⟩
  have hij' : (i : ℕ) < j := hij
  have hbound : (if i ∈ A then 0 else (i : ℕ) + 1) < N := by
    have := i.2
    split_ifs <;> omega
  rcases (Finset.card_le_card hsub).lt_or_eq with h | h
  · calc (A.filter (· ≤ i)).card * N + (if i ∈ A then 0 else (i : ℕ) + 1)
        < ((A.filter (· ≤ i)).card + 1) * N := by rw [Nat.succ_mul]; omega
      _ ≤ (A.filter (· ≤ j)).card * N := Nat.mul_le_mul_right N h
      _ ≤ _ := Nat.le_add_right _ _
  · have hj : j ∉ A := fun hj => by
      have := Finset.eq_of_subset_of_card_le hsub h.ge
      have hmem : j ∈ A.filter (· ≤ i) := this ▸ Finset.mem_filter.2 ⟨hj, le_rfl⟩
      exact hij.not_ge (Finset.mem_filter.1 hmem).2
    show _ + (if i ∈ A then 0 else (i : ℕ) + 1) < _ + (if j ∈ A then 0 else (j : ℕ) + 1)
    rw [h, if_neg hj]
    split_ifs <;> omega

/-- **Common labels.**  Two words of one length whose vertices compare alike place by place have
the same labels for some increasing labellings of the two sets of vertices. -/
theorem exists_labels {n n₂ : ℕ} {U U₂ : Type*} {w : List U} {w₂ : List U₂} {π : U → Fin n}
    {π₂ : U₂ → Fin n₂} (hlen : w.length = w₂.length)
    (hord : ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
      π w[i] ≤ π w[j] ↔ π₂ (w₂[i]'(hlen ▸ hi)) ≤ π₂ (w₂[j]'(hlen ▸ hj))) :
    ∃ (ρ : Fin n → ℕ) (ρ₂ : Fin n₂ → ℕ), StrictMono ρ ∧ StrictMono ρ₂ ∧
      w.map (ρ ∘ π) = w₂.map (ρ₂ ∘ π₂) := by
  classical
  let a : Fin w.length → Fin n := fun k => π w[k.1]
  let b : Fin w.length → Fin n₂ := fun k => π₂ (w₂[k.1]'(hlen ▸ k.2))
  obtain ⟨ρ, hρ, hρA⟩ := exists_ranked_labels (N := n + n₂ + 1) (by omega) (Finset.univ.image a)
  obtain ⟨ρ₂, hρ₂, hρB⟩ := exists_ranked_labels (N := n + n₂ + 1) (by omega) (Finset.univ.image b)
  refine ⟨ρ, ρ₂, hρ, hρ₂, List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_⟩
  have hi : i < w.length := by simpa using h₁
  simp only [List.getElem_map, comp_apply]
  show ρ (a ⟨i, hi⟩) = ρ₂ (b ⟨i, hi⟩)
  rw [hρA _ (Finset.mem_image_of_mem a (Finset.mem_univ _)),
    hρB _ (Finset.mem_image_of_mem b (Finset.mem_univ _))]
  congr 1
  have hab : ∀ k l, a k ≤ a l ↔ b k ≤ b l := fun k l => hord _ _ k.2 l.2
  have heq : ∀ k l, a k = a l ↔ b k = b l := fun k l => by
    rw [le_antisymm_iff, le_antisymm_iff, hab, hab]
  -- the vertices up to the given one correspond
  let s := Finset.univ.filter fun k => a k ≤ a ⟨i, hi⟩
  have hA : (Finset.univ.image a).filter (· ≤ a ⟨i, hi⟩) = s.image a := Finset.filter_image
  have hB : (Finset.univ.image b).filter (· ≤ b ⟨i, hi⟩) = s.image b := by
    rw [Finset.filter_image]
    exact congrArg (Finset.image b) (Finset.filter_congr fun k _ => (hab k _).symm)
  rw [hA, hB]
  refine Finset.card_bij (fun y hy => b (Finset.mem_image.1 hy).choose) (fun y hy => ?_)
    (fun y hy z hz e => ?_) fun z hz => ?_
  · exact Finset.mem_image_of_mem b (Finset.mem_image.1 hy).choose_spec.1
  · rw [← (Finset.mem_image.1 hy).choose_spec.2, ← (Finset.mem_image.1 hz).choose_spec.2]
    exact (heq _ _).2 e
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    have hy := Finset.mem_image_of_mem a hk
    exact ⟨a k, hy, (heq _ _).1 (Finset.mem_image.1 hy).choose_spec.2⟩

end ShortProofs.TuraevViroExtended
