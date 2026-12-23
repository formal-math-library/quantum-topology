/-
Codes of vertical shapes.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Code

/-!
# Codes of vertical shapes

The data of every shape of a vertical vertex are those of a valid code.

## Main results

* `LowDimensionalTopology.Fibred.IsVerticalShape.exists_code`.
-/

open LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {full : Fin n → Bool}
  {len : Fin n → ℕ}

/-- **A shape has a valid code.** -/
theorem IsVerticalShape.exists_code (hs : IsVerticalShape ε g α β full len) :
    ∃ c : VerticalCode, c.IsValid ∧ c.1 = (ε, g) ∧
      ∃ (hr : c.numCones = r) (hn : c.numCircles = n), c.orders = α ∘ Fin.cast hr ∧
        c.invariants = β ∘ Fin.cast hr ∧ c.full = full ∘ Fin.cast hn ∧
        c.len = len ∘ Fin.cast hn := by
  let circ : Fin n → VerticalCircle := fun j =>
    if full j = true then .inl (Nat.pair j 0, some (j : ℕ))
    else if len j = 0 then .inl (Nat.pair j 0, none)
    else .inr ((List.range (len j)).map (Nat.pair j))
  set c : VerticalCode := ((ε, g), List.ofFn fun i => (α i, β i), List.ofFn circ) with hcdef
  have hr : c.numCones = r := List.length_ofFn
  have hn : c.numCircles = n := List.length_ofFn
  have hcirc : ∀ j : Fin c.numCircles, c.circle j = circ (Fin.cast hn j) := fun j => by
    rw [VerticalCode.circle, List.getD_eq_getElem _ _ j.isLt]
    exact List.getElem_ofFn _
  have hcone : ∀ i : Fin c.numCones, c.coneData i =
      (α (Fin.cast hr i), β (Fin.cast hr i)) := fun i => by
    rw [VerticalCode.coneData, List.getD_eq_getElem _ _ i.isLt]
    exact List.getElem_ofFn _
  have hα : c.orders = α ∘ Fin.cast hr := funext fun i => by simp [VerticalCode.orders, hcone i]
  have hβ : c.invariants = β ∘ Fin.cast hr :=
    funext fun i => by simp [VerticalCode.invariants, hcone i]
  have hkind : ∀ j, (circleMirror (circ j)).isSome = full j ∧ circleLen (circ j) = len j := by
    intro j
    by_cases hf : full j = true
    · simp [circ, hf, circleMirror, circleLen, hs.full_len j hf]
    · by_cases h0 : len j = 0 <;> simp [circ, hf, h0, circleMirror, circleLen]
  have hf : c.full = full ∘ Fin.cast hn :=
    funext fun j => by simp [VerticalCode.full, hcirc j, hkind]
  have hl : c.len = len ∘ Fin.cast hn :=
    funext fun j => by simp [VerticalCode.len, hcirc j, hkind]
  have hmove : ∀ {r' n' : ℕ} (hr' : r' = r) (hn' : n' = n) {α' : Fin r' → ℕ} {β' : Fin r' → ℤ}
      {full' : Fin n' → Bool} {len' : Fin n' → ℕ}, α' = α ∘ Fin.cast hr' →
      β' = β ∘ Fin.cast hr' → full' = full ∘ Fin.cast hn' → len' = len ∘ Fin.cast hn' →
      IsVerticalShape ε g α' β' full' len' := by
    rintro r' n' rfl rfl α' β' full' len' rfl rfl rfl rfl
    exact hs
  have hends : ∀ j k, k ∈ circleEnds (circ j) → (Nat.unpair k).1 = (j : ℕ) := by
    intro j k hk
    by_cases hf : full j = true
    · simp [circ, hf, circleEnds] at hk
      simp [hk]
    · by_cases h0 : len j = 0 <;> simp [circ, hf, h0, circleEnds] at hk
      · simp [hk]
      · obtain ⟨i, -, rfl⟩ := hk
        simp
  refine ⟨c, ⟨hmove hr hn hα hβ hf hl, ?_, ?_, ?_⟩, rfl, hr, hn, hα, hβ, hf, hl⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    by_cases hf : full j = true
    · simp [circ, hf]
    · by_cases h0 : len j = 0 <;> simp [circ, hf, h0]
  · refine List.nodup_flatMap.2 ⟨fun x hx => ?_, List.pairwise_ofFn.2 fun i j hij k hk hk' => ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      by_cases hf : full j = true
      · simp [circ, hf, circleEnds]
      · by_cases h0 : len j = 0 <;> simp only [circ, hf, h0, circleEnds]
        · simp
        · exact List.Nodup.map (fun a b h => (Nat.pair_eq_pair.1 h).2) List.nodup_range
    · exact absurd ((hends i k hk).symm.trans (hends j k hk')) (Fin.val_ne_of_ne hij.ne)
  · refine List.pairwise_filterMap.2 (List.pairwise_ofFn.2 fun i j hij a ha b hb hab => ?_)
    have hmir : ∀ l a, circleMirror (circ l) = some a → a = (l : ℕ) := fun l a h => by
      by_cases hf : full l = true
      · simp [circ, hf, circleMirror] at h
        exact h.symm
      · by_cases h0 : len l = 0 <;> simp [circ, hf, h0, circleMirror] at h
    exact hij.ne (Fin.ext ((hmir i a ha).symm.trans (hab.trans (hmir j b hb))))

end LowDimensionalTopology.Fibred
