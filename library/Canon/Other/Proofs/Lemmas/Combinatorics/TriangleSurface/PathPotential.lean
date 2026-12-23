import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds

/-!
# Potentials along the paths of a graph

Along the path that starts at a vertex with one edge there is a function of the edges mod 2 with
prescribed sums at the inner vertices.

## Main results

* `Canon.TriangleSurface.exists_pathPotential`
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α]

/-- **Potentials along a path.** If no vertex has more than two edges, there is a function of the
edges whose sum at each vertex with two edges reached from an end is a given value. -/
theorem exists_pathPotential {Z : Finset (Finset α)} (h2 : ∀ e ∈ Z, e.card = 2)
    (hdeg : ∀ u, (Z.filter (u ∈ ·)).card ≤ 2) {v : α} (hv : (Z.filter (v ∈ ·)).card = 1)
    (μ : α → ZMod 2) :
    ∃ d : Finset α → ZMod 2, ∀ u, Relation.ReflTransGen (EdgeLinked Z) v u →
      (Z.filter (u ∈ ·)).card = 2 → ∑ e ∈ Z.filter (u ∈ ·), d e = μ u := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, Z.card = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing Z v with
  | _ k ih =>
  obtain ⟨e, he⟩ := card_eq_one.1 hv
  have hev : e ∈ Z ∧ v ∈ e := mem_filter.1 (he ▸ mem_singleton_self e)
  obtain ⟨w, hwv, rfl⟩ : ∃ w, w ≠ v ∧ e = {v, w} := by
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (h2 e hev.1)
    rcases mem_insert.1 hev.2 with rfl | h
    · exact ⟨b, hab.symm, rfl⟩
    · exact ⟨a, (mem_singleton.1 h) ▸ hab, by rw [mem_singleton.1 h, pair_comm]⟩
  set e : Finset α := {v, w}
  set Z' := Z.erase e
  have hZ' : ∀ u, u ∉ e → Z'.filter (u ∈ ·) = Z.filter (u ∈ ·) := fun u hu => by
    rw [filter_erase]
    exact erase_eq_of_notMem fun h => hu (mem_filter.1 h).2
  -- what is reached is reached beyond the first edge
  have hreach : ∀ u, Relation.ReflTransGen (EdgeLinked Z) v u →
      u = v ∨ Relation.ReflTransGen (EdgeLinked Z') w u := fun u hu => by
    induction hu with
    | refl => exact .inl rfl
    | @tail a b _ hab ih =>
      obtain ⟨f, hf, haf, hbf⟩ := hab
      rcases eq_or_ne f e with rfl | hfe
      · rcases mem_insert.1 hbf with h | h
        exacts [.inl h, .inr (mem_singleton.1 h ▸ .refl)]
      refine .inr ((ih.resolve_left fun hav => hfe ?_).tail ⟨f, mem_erase.2 ⟨hfe, hf⟩, haf, hbf⟩)
      exact mem_singleton.1 (he ▸ mem_filter.2 ⟨hf, hav ▸ haf⟩)
  by_cases hw : (Z.filter (w ∈ ·)).card = 1
  · refine ⟨0, fun u hu hu2 => absurd hu2 ?_⟩
    rcases hreach u hu with rfl | h
    · omega
    rcases h.cases_head with rfl | ⟨c, ⟨f, hf, hwf, -⟩, -⟩
    · omega
    · obtain ⟨g, hg⟩ := card_eq_one.1 hw
      have h₁ : e = g := mem_singleton.1 (hg ▸ mem_filter.2 ⟨hev.1, by simp [e]⟩)
      have h₂ : f = g := mem_singleton.1 (hg ▸ mem_filter.2 ⟨mem_of_mem_erase hf, hwf⟩)
      exact absurd (h₂.trans h₁.symm) (mem_erase.1 hf).1
  have hwe : e ∈ Z.filter (w ∈ ·) := mem_filter.2 ⟨hev.1, by simp [e]⟩
  have hwpos := card_pos.2 ⟨e, hwe⟩
  have hwd := hdeg w
  have hwZ' : Z'.filter (w ∈ ·) = (Z.filter (w ∈ ·)).erase e := filter_erase _ _ _
  obtain ⟨d', hd'⟩ := ih Z'.card (hk ▸ card_erase_lt_of_mem hev.1)
    (fun f hf => h2 f (mem_of_mem_erase hf))
    (fun u => le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) (hdeg u))
    (v := w) (by rw [hwZ', card_erase_of_mem hwe]; omega) rfl
  refine ⟨Function.update d' e (∑ f ∈ Z'.filter (w ∈ ·), d' f + μ w), fun u hu hu2 => ?_⟩
  have hsum : ∀ X : Finset (Finset α), e ∉ X →
      ∑ f ∈ X, Function.update d' e (∑ f ∈ Z'.filter (w ∈ ·), d' f + μ w) f = ∑ f ∈ X, d' f :=
    fun X hX => sum_congr rfl fun f hf => Function.update_of_ne (ne_of_mem_of_not_mem hf hX) _ _
  rcases eq_or_ne u w with rfl | huw
  · rw [← add_sum_erase _ _ hwe, ← hwZ', hsum _ fun h => notMem_erase e Z (mem_filter.1 h).1,
      Function.update_self, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  rcases hreach u hu with rfl | h
  · omega
  have hue : u ∉ e := fun hue => by
    rcases mem_insert.1 hue with rfl | h'
    · omega
    · exact huw (mem_singleton.1 h')
  rw [hsum _ fun h => hue (mem_filter.1 h).2, ← hZ' u hue]
  exact hd' u h (hZ' u hue ▸ hu2)

end Canon.TriangleSurface
