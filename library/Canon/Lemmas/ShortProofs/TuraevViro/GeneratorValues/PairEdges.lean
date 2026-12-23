/-
The edges of a closed surface over the steps of lists of vertices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Fan
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutRim
import Canon.TuraevViro.Extended.DiscClosure
import Mathlib.Data.Set.Card

/-!
# Edges over pairs of vertices

A spine of a triangulated surface is given by walks of vertices.  Their edges, the vertices on
them and their number are read from the pairs of consecutive vertices.

## Main definitions

* `pairEdges K ps`: the edges over the pairs `ps`, in either direction.

## Main results

* `onSpine_pairEdges`: the vertices on the edges.
* `ncard_pairEdges`: the edges are as many as the unordered pairs, read by any labels.
* `ncard_pairEdges_pairs`: a simple walk has one edge less than vertices.
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex DiscMoves

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {ps qs : List (Fin n × Fin n)}

variable (K) in
/-- The edges with the ends of one of the pairs. -/
def pairEdges (ps : List (Fin n × Fin n)) : Set K.OrdEdge :=
  {e | e.1 ∈ ps ∨ e.1.swap ∈ ps}

/-- A dart is on the edges when its ends are one of the pairs, in either order. -/
theorem edge_mem_pairEdges {d : K.Dart} :
    d.edge ∈ pairEdges K ps ↔ d.1 ∈ ps ∨ d.1.swap ∈ ps := by
  have key : d.edge.1 = d.1 ∨ d.edge.1 = d.1.swap := by
    by_cases h : d.1.1 < d.1.2
    · exact Or.inl (congrArg Subtype.val (dif_pos h : d.edge = ⟨d.1, h, d.2.2⟩))
    · exact Or.inr (congrArg Subtype.val (dif_neg h :
        d.edge = ⟨d.swap.1, lt_of_le_of_ne (not_lt.1 h) d.2.1.symm, d.swap.2.2⟩))
  show d.edge.1 ∈ ps ∨ d.edge.1.swap ∈ ps ↔ _
  rcases key with e | e <;> rw [e]
  rw [Prod.swap_swap, or_comm]

/-- The edges over two lists of pairs. -/
theorem pairEdges_append : pairEdges K (ps ++ qs) = pairEdges K ps ∪ pairEdges K qs := by
  ext e
  simp only [pairEdges, Set.mem_ofPred_eq, List.mem_append, Set.mem_union]
  tauto

section Map

variable {ι : Type} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  (S : _root_.TuraevViro.DiscClosure K P v)
  (hps : ∀ p ∈ ps, p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K.faces)

include hps

/-- The vertices on the edges are the members of the pairs. -/
theorem onSpine_pairEdges {x : Fin n} :
    OnSpine S.toMap (pairEdges K ps) x ↔ ∃ p ∈ ps, x = p.1 ∨ x = p.2 := by
  constructor
  · rintro ⟨d, rfl, hd⟩
    rcases edge_mem_pairEdges.1 hd with h | h
    exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact ⟨⟨p, hps p hp⟩, rfl, edge_mem_pairEdges.2 (Or.inl hp)⟩
    · exact ⟨Dart.swap (K := K) ⟨p, hps p hp⟩, rfl,
        edge_mem_pairEdges.2 (Or.inr (show p ∈ ps from hp))⟩

omit S in
/-- The edges are as many as the unordered pairs of their labels. -/
theorem ncard_pairEdges {W : Type*} {f : Fin n → W} (hf : Function.Injective f) :
    (pairEdges K ps).ncard = ((fun p => s(f p.1, f p.2)) '' {p | p ∈ ps}).ncard := by
  rw [← Set.ncard_image_of_injective (f := fun e : K.OrdEdge => s(f e.1.1, f e.1.2))]
  · congr 1
    ext z
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases he with he | he
      exacts [⟨_, he, rfl⟩, ⟨_, he, Sym2.eq_swap⟩]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hne, hfaces⟩ := hps p hp
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨⟨p, h, hfaces⟩, Or.inl hp, rfl⟩
      · exact ⟨⟨p.swap, h, Finset.pair_comm p.1 p.2 ▸ hfaces⟩, Or.inr hp, Sym2.eq_swap⟩
  · intro e e' h
    rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext (Prod.ext (hf h₁) (hf h₂))
    · have a := e.2.1
      rw [hf h₁, hf h₂] at a
      exact absurd a e'.2.1.not_gt

/-- Members of a walk on the edges are joined along it, in both directions. -/
theorem reflTransGen_pairs {L : List (Fin n)} (hL : ∀ p ∈ pairs L, p ∈ ps)
    {Γ : Set K.OrdEdge} (hΓ : pairEdges K ps ⊆ Γ) {a b : Fin n} (ha : a ∈ L) (hb : b ∈ L) :
    Relation.ReflTransGen
      (fun x y => ∃ d, S.toMap.edge d ∈ Γ ∧ S.toMap.vert d = x ∧
        S.toMap.vert (S.toMap.flip d) = y) a b := by
  induction L generalizing a b with
  | nil => exact absurd ha List.not_mem_nil
  | cons x L ih =>
    cases L with
    | nil =>
      rw [List.mem_singleton] at ha hb
      rw [ha, hb]
    | cons y L =>
      have hp : (x, y) ∈ ps := hL _ (by simp [pairs_cons_cons])
      let d : K.Dart := ⟨(x, y), hps _ hp⟩
      have hd : d.edge ∈ Γ := hΓ (edge_mem_pairEdges.2 (Or.inl hp))
      have hxy : Relation.ReflTransGen
          (fun x y => ∃ d, S.toMap.edge d ∈ Γ ∧ S.toMap.vert d = x ∧
            S.toMap.vert (S.toMap.flip d) = y) x y := .single ⟨d, hd, rfl, rfl⟩
      have hyx : Relation.ReflTransGen
          (fun x y => ∃ d, S.toMap.edge d ∈ Γ ∧ S.toMap.vert d = x ∧
            S.toMap.vert (S.toMap.flip d) = y) y x :=
        .single ⟨d.swap, (S.toMap.edge_flip_eq d).symm ▸ hd, rfl, rfl⟩
      have ih' : ∀ {a b}, a ∈ y :: L → b ∈ y :: L → Relation.ReflTransGen
          (fun x y => ∃ d, S.toMap.edge d ∈ Γ ∧ S.toMap.vert d = x ∧
            S.toMap.vert (S.toMap.flip d) = y) a b := fun {a b} =>
        ih fun p hp => hL p (List.mem_cons_of_mem _ hp)
      rcases List.mem_cons.1 ha with e | ha <;> rcases List.mem_cons.1 hb with e' | hb
      · rw [e, e']
      · exact e ▸ hxy.trans (ih' List.mem_cons_self hb)
      · exact e' ▸ (ih' ha List.mem_cons_self).trans hyx
      · exact ih' ha hb

end Map

/-- **A simple walk has one edge less than vertices.** -/
theorem ncard_pairEdges_pairs {L : List (Fin n)} (hn : L.Nodup)
    (hps : ∀ p ∈ pairs L, p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K.faces) :
    (pairEdges K (pairs L)).ncard = L.length - 1 := by
  rw [ncard_pairEdges hps Function.injective_id]
  clear hps
  induction L with
  | nil => simp [pairs_nil]
  | cons a L ih =>
    cases L with
    | nil => simp [pairs_singleton]
    | cons b L =>
      have e : {p | p ∈ pairs (a :: b :: L)} = insert (a, b) {p | p ∈ pairs (b :: L)} := by
        ext p
        simp [pairs_cons_cons]
      rw [e, Set.image_insert_eq, Set.ncard_insert_of_notMem _
        ((List.finite_toSet _).image _), ih (List.nodup_cons.1 hn).2]
      · simp
      · rintro ⟨q, hq, hq'⟩
        have ha : a ∈ b :: L := by
          rcases Sym2.eq_iff.1 hq' with ⟨h, -⟩ | ⟨-, h⟩
          exacts [(show q.1 = a from h) ▸ (mem_of_mem_pairs hq).1,
            (show q.2 = a from h) ▸ (mem_of_mem_pairs hq).2]
        exact (List.nodup_cons.1 hn).1 ha

end ShortProofs.TuraevViroExtended
