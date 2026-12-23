/-
Finite connected graphs of valence two, listed round.
-/
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Cyclic listings

The points of a finite connected graph in which every point has two neighbours are listed round a
cycle.

## Main results

* `StatementNotions.ShadowCircles.exists_cyclic_listing`.
-/

namespace StatementNotions.ShadowCircles

open SimpleGraph

/-- **A finite connected graph of valence two is a cycle.** -/
theorem exists_cyclic_listing {α : Type*} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a)
    (hi : ∀ a, ¬R a a) {K : Set α} (hf : K.Finite) (hK : ∀ a b, R a b → a ∈ K → b ∈ K)
    (h2 : ∀ a ∈ K, {b | R a b}.ncard = 2) {a : α} (ha : a ∈ K)
    (hc : ∀ b ∈ K, Relation.ReflTransGen R a b) :
    ∃ (n : ℕ) (c : Fin (n + 3) → α), Function.Injective c ∧ Set.range c = K ∧
      ∀ i, R (c i) (c (i + 1)) := by
  have := hf.to_subtype
  let G : SimpleGraph K :=
    { Adj := fun a b => R a b
      symm := ⟨fun a b => hs a b⟩
      loopless := ⟨fun a => hi a⟩ }
  have hn : ∀ v : K, (G.neighborSet v).ncard = 2 := fun v => by
    rw [← h2 v v.2, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext b
    exact ⟨fun ⟨c, hc, e⟩ => e ▸ hc, fun h => ⟨⟨b, hK _ _ h v.2⟩, h, rfl⟩⟩
  have hG : G.IsCycles := fun v _ => hn v
  obtain ⟨p, hp, hv⟩ := hG.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk ⟨a, ha⟩) (v := ⟨a, ha⟩) rfl
    (Set.nonempty_of_ncard_ne_zero (by rw [hn]; decide))
  have hr : ∀ b (hb : b ∈ K), G.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := fun b hb => by
    have := hc b hb
    clear hv
    induction this with
    | refl => rfl
    | @tail b c _ h ih => exact (ih (hK _ _ (hs _ _ h) hb)).trans (Adj.reachable (G := G) h)
  obtain ⟨n, hl⟩ := Nat.exists_eq_add_of_le' hp.three_le_length
  have hR : ∀ i : Fin (n + 3), p.getVert (i + 1 : Fin (n + 3)) = p.getVert (i.val + 1) := by
    intro i
    obtain h | h := Nat.lt_or_ge (i.val + 1) (n + 3)
    · rw [Fin.val_add_one_of_lt' h]
    · have : i = Fin.last (n + 2) := Fin.ext (by simp; omega)
      subst this
      simp [← hl]
  refine ⟨n, fun i => p.getVert i, fun i j hij => ?_, ?_, fun i => ?_⟩
  · exact Fin.ext (hp.getVert_injOn' (by simp; omega) (by simp; omega) (Subtype.ext hij))
  · ext b
    refine ⟨?_, fun hb => ?_⟩
    · rintro ⟨i, rfl⟩
      exact (p.getVert i).2
    · have h : (⟨b, hb⟩ : K) ∈ p.toSubgraph.verts := hv ▸ ConnectedComponent.sound (hr b hb).symm
      rw [Walk.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert] at h
      obtain ⟨i, hi, hil⟩ := h
      obtain h | rfl := hil.lt_or_eq
      · exact ⟨⟨i, by omega⟩, congrArg Subtype.val hi⟩
      · refine ⟨0, ?_⟩
        rw [Walk.getVert_length] at hi
        simpa using congrArg Subtype.val hi
  · have h := p.adj_getVert_succ (i := i) (by omega)
    rw [← hR] at h
    exact h

end StatementNotions.ShadowCircles
