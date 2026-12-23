/-
The combinatorics of the star graphs.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.Strata

/-!
# Star graphs

In genus `g + G` the strata of the star graphs have a centre of dimension at least `3 G - 1`,
and the dimensions of the vertices and the edges add up to that of the space.  So every other
vertex is at most as large as `(g, n)`, with equality for one graph only: one edge from a vertex
of type `(g, n)` to a centre of type `(G, 2)`.

## Main results

* `StableMappingClass.Recon.exists_twoVertexStar`: that graph.
* `StableMappingClass.Recon.starDim_add_sum_add_numEdges`: the dimensions add up.
* `StableMappingClass.Recon.IsStarGraph.le_starDim`: the centre is large.
* `StableMappingClass.Recon.IsStarGraph.genus_valence_le`: the other vertices are small.
* `StableMappingClass.Recon.IsStarGraph.numEdges_le`: the number of edges is bounded.
-/

open Finset

noncomputable section

namespace StableMappingClass.Recon

variable {g G n : ℕ}

/-- **The top star graph**: a vertex `v` of genus `g` with the first legs, one edge, and a centre
of genus `G` with the last leg. -/
theorem exists_twoVertexStar (hn : 1 ≤ n) (h : 2 < 2 * g + n) (hG : 1 ≤ G) :
    ∃ (Γ : StableGraph (g + G) n) (v : Fin Γ.numVertices) (k : Fin Γ.numEdges),
      let q : Fin n := ⟨n - 1, by omega⟩
      IsStarGraph Γ G q ∧ Γ.numVertices = 2 ∧ Γ.numEdges = 1 ∧ starDim Γ q = 3 * G - 1 ∧
      v ≠ Γ.legVertex q ∧ Γ.genus v = g ∧ Γ.valence v = n ∧
      Γ.genus (Γ.legVertex q) = G ∧ Γ.valence (Γ.legVertex q) = 2 ∧
      Γ.slots v = ((List.finRange (n - 1)).map fun i =>
        Sum.inl (⟨i.val, by omega⟩ : Fin n)) ++ [Sum.inr (k, false)] ∧
      Γ.slots (Γ.legVertex q) = [Sum.inl q, Sum.inr (k, true)] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let leg : Fin (m + 1) → Fin 2 := fun i => if i = Fin.last m then 1 else 0
  have hf₀ : (List.finRange (m + 1)).filter (leg · = 0) =
      (List.finRange m).map Fin.castSucc := by
    rw [List.finRange_succ_last, List.filter_append, List.filter_map]
    simp [leg, Function.comp_def, Fin.castSucc_ne_last]
  have hf₁ : (List.finRange (m + 1)).filter (leg · = 1) = [Fin.last m] := by
    rw [List.finRange_succ_last, List.filter_append, List.filter_map]
    simp [leg, Function.comp_def, Fin.castSucc_ne_last]
  have h₁ : List.finRange 1 = [0] := rfl
  let Γ : StableGraph (g + G) (m + 1) :=
    { numVertices := 2
      numEdges := 1
      genus := ![g, G]
      endVertex := fun _ b => if b then 1 else 0
      legVertex := leg
      numVertices_pos := by omega
      connected := fun v w => by
        have h01 : Relation.EqvGen (fun a b : Fin 2 => ∃ _e : Fin 1,
            (if false then (1 : Fin 2) else 0) = a ∧ (if true then (1 : Fin 2) else 0) = b) 0 1 :=
          .rel _ _ ⟨0, by simp, by simp⟩
        fin_cases v <;> fin_cases w
        exacts [.refl _, h01, .symm _ _ h01, .refl _]
      genus_eq := by simp [Fin.sum_univ_two]
      stable := fun v => by
        obtain rfl | rfl : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by omega
        · rw [hf₀]
          simp [h₁]; omega
        · rw [hf₁]
          simp [h₁]; omega }
  have hq : Γ.legVertex ⟨m + 1 - 1, by omega⟩ = (1 : Fin 2) := by simp [Γ, leg, Fin.last]
  have hs₀ : Γ.slots (0 : Fin 2) = ((List.finRange m).map fun i =>
      Sum.inl (⟨i.val, by omega⟩ : Fin (m + 1))) ++ [Sum.inr ((0 : Fin 1), false)] := by
    rw [StableGraph.slots]
    simp only [Γ, hf₀]
    simp [h₁, Function.comp_def, Fin.castSucc, Fin.castAdd, Fin.castLE]
  have hs₁ : Γ.slots (1 : Fin 2) =
      [Sum.inl (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)), Sum.inr ((0 : Fin 1), true)] := by
    rw [StableGraph.slots]
    simp only [Γ, hf₁]
    simp [h₁, Fin.last]
  have hv₀ : Γ.valence (0 : Fin 2) = m + 1 := by simp [StableGraph.valence, hs₀]
  have hv₁ : Γ.valence (1 : Fin 2) = 2 := by simp [StableGraph.valence, hs₁]
  refine ⟨Γ, (0 : Fin 2), (0 : Fin 1), ⟨?_, ?_⟩, rfl, rfl, ?_, ?_, rfl, hv₀, ?_, ?_, ?_, ?_⟩
  · rw [hq]; simp [Γ]
  · exact fun k => Or.inr (by rw [hq]; rfl)
  · rw [starDim, hq, hv₁]; simp [Γ]
  · rw [hq]; exact zero_ne_one
  · rw [hq]; rfl
  · rw [hq]; exact hv₁
  · exact hs₀
  · rw [hq]; exact hs₁

/-- The number `3 g + m - 3` of a stable type is not negative. -/
theorem three_le_genus_valence (Γ : StableGraph g n) (v : Fin Γ.numVertices) :
    3 ≤ 3 * Γ.genus v + Γ.valence v := by
  have := Γ.two_lt_valence v
  omega

/-- **The dimensions add up**: centre, other vertices and edges. -/
theorem starDim_add_sum_add_numEdges (Γ : StableGraph (g + G) n) (q : Fin n) :
    starDim Γ q + ∑ v ∈ univ.erase (Γ.legVertex q), (3 * Γ.genus v + Γ.valence v - 3) +
      Γ.numEdges = 3 * (g + G) + n - 3 := by
  rw [starDim, Finset.add_sum_erase univ (fun v => 3 * Γ.genus v + Γ.valence v - 3) (mem_univ _)]
  have h1 : ∑ v, (3 * Γ.genus v + Γ.valence v - 3) + 3 * Γ.numVertices =
      3 * ∑ v, Γ.genus v + ∑ v, Γ.valence v := by
    have h3 : 3 * Γ.numVertices = ∑ _v : Fin Γ.numVertices, 3 := by simp [mul_comm]
    rw [h3, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (three_le_genus_valence Γ v)
  have h2 := Γ.sum_valence
  have h3 := Γ.genus_eq
  omega

/-- An end of an edge is a slot at its vertex. -/
theorem inr_mem_slots (Γ : StableGraph g n) (k : Fin Γ.numEdges) (b : Bool) :
    Sum.inr (k, b) ∈ Γ.slots (Γ.endVertex k b) := by
  cases b <;> simp [StableGraph.slots]

/-- A vertex other than a given one is an end of an edge. -/
theorem exists_endVertex_eq (Γ : StableGraph g n) {v w : Fin Γ.numVertices} (h : v ≠ w) :
    ∃ (k : Fin Γ.numEdges) (b : Bool), Γ.endVertex k b = v := by
  have key : ∀ {a b}, Relation.EqvGen
      (fun a b => ∃ e, Γ.endVertex e false = a ∧ Γ.endVertex e true = b) a b →
      ((a = w ∨ ∃ k s, Γ.endVertex k s = a) ↔ (b = w ∨ ∃ k s, Γ.endVertex k s = b)) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨e, h₁, h₂⟩ := hab
      exact iff_of_true (Or.inr ⟨e, _, h₁⟩) (Or.inr ⟨e, _, h₂⟩)
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact ((key (Γ.connected v w)).2 (Or.inl rfl)).resolve_left h

namespace IsStarGraph

variable {Γ : StableGraph (g + G) n} {q : Fin n}

/-- With an edge, the centre has valence at least two. -/
theorem two_le_valence (hΓ : IsStarGraph Γ G q) (hE : Γ.numEdges ≠ 0) :
    2 ≤ Γ.valence (Γ.legVertex q) := by
  obtain ⟨b, hb⟩ : ∃ b, Γ.endVertex ⟨0, by omega⟩ b = Γ.legVertex q :=
    (hΓ.endVertex_eq ⟨0, by omega⟩).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have h1 : Sum.inl q ∈ Γ.slots (Γ.legVertex q) := by simp [StableGraph.slots]
  have h2 := inr_mem_slots Γ ⟨0, by omega⟩ b
  rw [hb] at h2
  unfold StableGraph.valence
  match hs : Γ.slots (Γ.legVertex q), h1, h2 with
  | [a], h1, h2 =>
    rw [List.mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) Sum.inl_ne_inr
  | _ :: _ :: _, _, _ => exact Nat.le_add_left 2 _

/-- **The centre has dimension at least `3 G - 1`** when there is an edge. -/
theorem le_starDim (hΓ : IsStarGraph Γ G q) (hE : Γ.numEdges ≠ 0) :
    3 * G - 1 ≤ starDim Γ q := by
  have := hΓ.two_le_valence hE
  have := hΓ.genus_le
  rw [starDim]
  omega

/-- **There are at most `3 g + n - 2` edges.** -/
theorem numEdges_le (hΓ : IsStarGraph Γ G q) : Γ.numEdges ≤ 3 * g + n - 2 := by
  by_cases hE : Γ.numEdges = 0
  · omega
  have := hΓ.le_starDim hE
  have := starDim_add_sum_add_numEdges Γ q
  have := hΓ.two_le_valence hE
  have := three_le_genus_valence Γ (Γ.legVertex q)
  omega

/-- **A vertex other than the centre is at most as large as `(g, n)`**, with equality only for
one edge from a vertex of type `(g, n)` to a centre of type `(G, 2)`; in particular it is smaller
when the centre has dimension above `3 G - 1`. -/
theorem genus_valence_le (hΓ : IsStarGraph Γ G q) (hG : 1 ≤ G) {v : Fin Γ.numVertices}
    (hv : v ≠ Γ.legVertex q) :
    3 * Γ.genus v + Γ.valence v ≤ 3 * g + n ∧
    (3 * Γ.genus v + Γ.valence v = 3 * g + n → Γ.numVertices = 2 ∧ Γ.numEdges = 1 ∧
      Γ.genus v = g ∧ Γ.valence v = n ∧ Γ.genus (Γ.legVertex q) = G ∧
      Γ.valence (Γ.legVertex q) = 2) ∧
    (3 * G - 1 < starDim Γ q → 3 * Γ.genus v + Γ.valence v < 3 * g + n) := by
  obtain ⟨k, b, hk⟩ := exists_endVertex_eq Γ hv
  have hE : Γ.numEdges ≠ 0 := Nat.pos_iff_ne_zero.1 k.pos
  have hsd := hΓ.le_starDim hE
  have hsum := starDim_add_sum_add_numEdges Γ q
  have hsingle := Finset.single_le_sum (s := univ.erase (Γ.legVertex q))
    (f := fun v => 3 * Γ.genus v + Γ.valence v - 3) (fun _ _ => Nat.zero_le _)
    (mem_erase.2 ⟨hv, mem_univ v⟩)
  have h3 := three_le_genus_valence Γ v
  refine ⟨by omega, fun heq => ?_, fun hlt => by omega⟩
  have hE1 : Γ.numEdges = 1 := by omega
  have hcentre : Γ.genus (Γ.legVertex q) = G ∧ Γ.valence (Γ.legVertex q) = 2 := by
    have hd : starDim Γ q = 3 * G - 1 := by omega
    have := hΓ.two_le_valence hE
    have := hΓ.genus_le
    rw [starDim] at hd
    omega
  have huniq : ∀ w, w ≠ Γ.legVertex q → w = v := by
    intro w hw
    obtain ⟨k', b', hk'⟩ := exists_endVertex_eq Γ hw
    have hkk : k' = k := Fin.ext (by omega)
    subst hkk
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    · rw [← hk', hk]
    · rcases hΓ.endVertex_eq k' with h | h <;> cases b <;> simp_all
  have huniv : (univ : Finset (Fin Γ.numVertices)) = {Γ.legVertex q, v} := by
    ext w
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact (em (w = Γ.legVertex q)).imp id (huniq w)
  have hV : Γ.numVertices = 2 := by
    have := congrArg Finset.card huniv
    rwa [Finset.card_univ, Fintype.card_fin, Finset.card_pair (Ne.symm hv)] at this
  have hg := Γ.genus_eq
  rw [huniv, Finset.sum_pair (Ne.symm hv), hcentre.1, hV, hE1] at hg
  refine ⟨hV, hE1, by omega, by omega, hcentre.1, hcentre.2⟩

end IsStarGraph

end StableMappingClass.Recon
