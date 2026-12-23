/-
Two bands of one shape match their spines.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineTransport

/-!
# Spines of two bands of one shape

Two bands of one shape, whose rims have the same sides in pairs and the same sides at discs, give a
map of their spines: the sides of the one rim go to those of the other, and their reverses to the
reverses.

## Main results

* `IsBandIn.exists_spineMap`: the map.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv CategoryTheory Function
open StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm : Type t} {ι : Type*}
  {S : BandShape C Rm ι} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {Γ : Set E} {j : Rm → D} {disc : ι → F}
  {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {o' : Orientation M'}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Y' : F' → Option (Center C)}
  {Γ' : Set E'} {j' : Rm → D'} {disc' : ι → F'}

/-- **The map of the spines of two bands of one shape.**  Every spine edge has a cell of the cut
surface beside it, and `pair` gives the sides of an edge with two of them. -/
theorem IsBandIn.exists_spineMap [Nonempty Rm] (h : IsBandIn S M o base Y Γ j disc)
    (h' : IsBandIn S M' o' base' Y' Γ' j' disc')
    (hside : ∀ d, M.edge d ∈ Γ → Y (M.face d) = none ∨ Y (M.face (M.flip d)) = none)
    (hside' : ∀ d, M'.edge d ∈ Γ' → Y' (M'.face d) = none ∨ Y' (M'.face (M'.flip d)) = none)
    {pair : Rm → Rm} (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hrim : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none)
    (hpair' : ∀ b, pair b ≠ b → M'.flip (j' b) = j' (pair b))
    (hrim' : ∀ b, pair b = b → Y' (M'.face (M'.flip (j' b))) ≠ none) :
    ∃ g, IsSpineMap M {f | Y f = none} Γ M' {f | Y' f = none} Γ' g ∧
      ∀ b, g (j b) = j' b ∧ g (M.flip (j b)) = M'.flip (j' b) := by
  classical
  let g : D → D' := fun d => if hd : ∃ b, j b = d then j' hd.choose else
    if hd' : ∃ b, M.flip (j b) = d then M'.flip (j' hd'.choose) else j' (Classical.arbitrary Rm)
  have hj : ∀ b, g (j b) = j' b := fun b => by
    have hd : ∃ c, j c = j b := ⟨b, rfl⟩
    simp only [g, dif_pos hd]
    rw [h.cutRim.injective hd.choose_spec]
  have hf : ∀ b, g (M.flip (j b)) = M'.flip (j' b) := fun b => by
    by_cases hp : pair b = b
    · have hd : ¬∃ c, j c = M.flip (j b) := fun ⟨c, hc⟩ =>
        hrim b hp (hc ▸ h.cutRim.face_rim c :)
      have hd' : ∃ c, M.flip (j c) = M.flip (j b) := ⟨b, rfl⟩
      simp only [g, dif_neg hd, dif_pos hd']
      rw [h.cutRim.injective (M.flip.injective hd'.choose_spec)]
    · rw [hpair b hp, hj, hpair' b hp]
  have hcases : ∀ d, M.edge d ∈ Γ → ∃ b, d = j b ∨ d = M.flip (j b) := fun d hd => by
    rcases hside d hd with e | e
    · obtain ⟨b, hb⟩ := h.cutRim.mem_range.2 ⟨e, hd⟩
      exact ⟨b, Or.inl hb.symm⟩
    · obtain ⟨b, hb⟩ := h.cutRim.mem_range.2 ⟨e, by rwa [M.edge_flip_eq]⟩
      exact ⟨b, Or.inr (by rw [hb, M.flip_flip])⟩
  have hback : ∀ b b', M'.flip (j' b) = j' b' → M.flip (j b) = j b' := fun b b' e => by
    by_cases hp : pair b = b
    · exact absurd (e ▸ h'.cutRim.face_rim b' :) (hrim' b hp)
    · rw [hpair b hp, h'.cutRim.injective ((hpair' b hp).symm.trans e)]
  refine ⟨g, ⟨fun d hd => ?_, fun d d' hd hd' e => ?_, fun d' hd' => ?_, fun d hd => ?_,
    fun d hd => ?_, fun d n hd he hmin => ?_⟩, fun b => ⟨hj b, hf b⟩⟩
  · obtain ⟨b, rfl | rfl⟩ := hcases d hd
    · rw [hj]; exact h'.cutRim.edge_rim b
    · rw [hf, M'.edge_flip_eq]; exact h'.cutRim.edge_rim b
  · obtain ⟨b, rfl | rfl⟩ := hcases d hd <;> obtain ⟨b', rfl | rfl⟩ := hcases d' hd'
    · rw [hj, hj] at e
      rw [h'.cutRim.injective e]
    · rw [hj, hf] at e
      exact (hback b' b e.symm).symm
    · rw [hf, hj] at e
      exact hback b b' e
    · rw [hf, hf] at e
      rw [h'.cutRim.injective (M'.flip.injective e)]
  · rcases hside' d' hd' with e | e
    · obtain ⟨b, rfl⟩ := h'.cutRim.mem_range.2 ⟨e, hd'⟩
      exact ⟨j b, h.cutRim.edge_rim b, hj b⟩
    · obtain ⟨b, hb⟩ := h'.cutRim.mem_range.2 ⟨e, by rwa [M'.edge_flip_eq]⟩
      exact ⟨M.flip (j b), by rw [M.edge_flip_eq]; exact h.cutRim.edge_rim b,
        by rw [hf, hb, M'.flip_flip]⟩
  · obtain ⟨b, rfl | rfl⟩ := hcases d hd
    · rw [hf, hj]
    · rw [M.flip_flip, hf, hj, M'.flip_flip]
  · obtain ⟨b, rfl | rfl⟩ := hcases d hd
    · rw [hj]
      exact iff_of_true (h'.cutRim.face_rim b) (h.cutRim.face_rim b)
    · rw [hf]
      by_cases hp : pair b = b
      · exact iff_of_false (hrim' b hp) (hrim b hp)
      · rw [hpair b hp, hpair' b hp]
        exact iff_of_true (h'.cutRim.face_rim _) (h.cutRim.face_rim _)
  · -- after a side of the rim, the rim; after a side of a disc, the reverse of the side before
    by_cases hrd : ∃ b, j b = d
    · obtain ⟨b, rfl⟩ := hrd
      obtain ⟨n₀, hn₀, hmin₀⟩ := h.cutRim.next b
      obtain rfl : n = n₀ := by
        rcases lt_trichotomy n n₀ with hlt | rfl | hlt
        · exact absurd he (hmin₀ n hlt)
        · rfl
        · refine absurd ?_ (hmin n₀ hlt)
          rw [← hn₀, M.edge_flip_eq]
          exact h.cutRim.edge_rim _
      obtain ⟨n', hn', hmin'⟩ := h'.cutRim.next b
      exact ⟨n', by rw [hj, ← hn₀, hf, hn'], by rw [hj]; exact hmin'⟩
    have hout : Y (M.face d) ≠ none := fun e => hrd (h.cutRim.mem_range.2 ⟨e, hd⟩)
    obtain ⟨i, hi⟩ := h.exists_disc _ hout
    have hw : d ∈ walk M (base.1 (disc i)) := (mem_walk_base_iff M base.2 _ _).2 hi.symm
    obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem hw
    simp only [walk, List.getElem_iterate] at hkd
    simp only [walk, List.length_iterate] at hk
    let p := Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 (disc i))
    let k₀ := if k = 0 then p - 1 else k - 1
    have hk₀ : k₀ < p := by simp only [k₀]; split_ifs <;> omega
    have hprev : M.rot d = M.flip ((M.rot⁻¹ * M.flip)^[k₀] (base.1 (disc i))) := by
      have e : (M.rot⁻¹ * M.flip)^[k₀ + 1] (base.1 (disc i)) = d := by
        simp only [k₀]
        split_ifs with h0
        · subst h0
          rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Function.iterate_minimalPeriod]
          simpa using hkd
        · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
          exact hkd
      rw [← e, Function.iterate_succ_apply', Perm.mul_apply M.rot⁻¹]
      exact M.rot.apply_symm_apply _
    have hlen : (S.side i).length = p := by
      have e := congrArg List.length (h.side_eq i)
      rwa [List.length_map, walk, List.length_iterate] at e
    have hlen' : (S.side i).length =
        Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base'.1 (disc' i)) := by
      have e := congrArg List.length (h'.side_eq i)
      rwa [List.length_map, walk, List.length_iterate] at e
    have hget : ∀ (l : ℕ) (hl : l < (S.side i).length),
        M.flip (j (S.side i)[l]) = (M.rot⁻¹ * M.flip)^[l] (base.1 (disc i)) ∧
          M'.flip (j' (S.side i)[l]) = (M'.rot⁻¹ * M'.flip)^[l] (base'.1 (disc' i)) :=
      fun l hl => by
      have e₁ := List.getElem_of_eq (h.side_eq i) (i := l) (by simpa using hl)
      have e₂ := List.getElem_of_eq (h'.side_eq i) (i := l) (by simpa using hl)
      simp only [walk, List.getElem_map, List.getElem_iterate] at e₁ e₂
      exact ⟨e₁, e₂⟩
    obtain rfl : n = 0 := by
      by_contra hn
      refine hmin 0 (Nat.pos_of_ne_zero hn) ?_
      rw [Function.iterate_one, hprev, ← (hget k₀ (hlen ▸ hk₀)).1, M.flip_flip]
      exact h.cutRim.edge_rim _
    have hkl : k < (S.side i).length := hlen ▸ hk
    have hkl₀ : k₀ < (S.side i).length := hlen ▸ hk₀
    refine ⟨0, ?_, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
    rw [Function.iterate_one, Function.iterate_one, hprev, ← (hget k₀ hkl₀).1, M.flip_flip, hj,
      ← hkd, ← (hget k hkl).1, hf, (hget k hkl).2]
    have hstep : (M'.rot⁻¹ * M'.flip)^[k₀ + 1] (base'.1 (disc' i)) =
        (M'.rot⁻¹ * M'.flip)^[k] (base'.1 (disc' i)) := by
      simp only [k₀]
      split_ifs with h0
      · subst h0
        rw [Nat.sub_add_cancel (by omega : 1 ≤ p), ← hlen, hlen', Function.iterate_minimalPeriod]
        simp
      · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
    rw [← hstep, Function.iterate_succ_apply', Perm.mul_apply M'.rot⁻¹, ← (hget k₀ hkl₀).2,
      M'.flip_flip]
    exact M'.rot.apply_symm_apply _

end ShortProofs.TuraevViroExtended
