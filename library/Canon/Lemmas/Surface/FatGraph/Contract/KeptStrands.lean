/-
The strands of a fat map which lie off an edge of the target.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Position

/-!
# Deleting the letters of an edge from paths

* `Surface.FatGraph.keptWord`: an edge path without the darts of a collapsed edge.
* `Surface.FatGraph.FatMap.keepStrand`: a letter which stays, as a strand of the given map.
* `Surface.FatGraph.FatMap.exists_keepStrand`, `Surface.FatGraph.FatMap.keepStrand_isRev`: the
  strands off the edge are exactly these, in their order.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G K : FatGraph} {e : G.Dart} (he : G.IsCollapsibleEdge e)

/-- An edge path without the darts of the edge `e`. -/
def keptWord (l : List G.Dart) : List (G.collapseEdge he).Dart :=
  l.filterMap fun x => if h : G.OnEdge e x then none else some ⟨x, h⟩

theorem map_val_keptWord (l : List G.Dart) :
    (keptWord he l).map (fun x => (x.1 : G.Dart)) = l.filter fun x => ¬ G.OnEdge e x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : G.OnEdge e a <;> simp only [keptWord] at ih <;>
      simp [keptWord, h, ih]

theorem keptWord_revWalk (l : List G.Dart) :
    keptWord he (G.revWalk l) = (G.collapseEdge he).revWalk (keptWord he l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [keptWord] at ih
    by_cases h : G.OnEdge e a
    · simp [keptWord, h, ih, h.τ]
    · have h' : ¬ G.OnEdge e (G.τ a) := fun k => h (onEdge_τ_iff.1 k)
      simp [keptWord, h, ih, h']
      exact (revWalk_cons (G := G.collapseEdge he) ⟨a, h⟩ _).symm

theorem keptWord_ne_nil {l : List G.Dart} (h : ∃ x ∈ l, ¬ G.OnEdge e x) : keptWord he l ≠ [] := by
  obtain ⟨x, hx, hxe⟩ := h
  intro h'
  have : x ∈ (keptWord he l).map (fun x => (x.1 : G.Dart)) := by
    rw [map_val_keptWord]
    simp [hx, hxe]
  simp [h'] at this

namespace FatMap

variable (g : FatMap K G)

/-- The places of the letters off the edge. -/
def keptPlaces (e : G.Dart) (d : K.Dart) : List (Fin (g.word d).length) :=
  (List.finRange (g.word d).length).filter fun i => ¬ G.OnEdge e (g.word d)[i]

theorem mem_keptPlaces {d : K.Dart} {i : Fin (g.word d).length} :
    i ∈ g.keptPlaces e d ↔ ¬ G.OnEdge e (g.word d)[i] := by
  simp [keptPlaces]

theorem keptPlaces_pairwise (d : K.Dart) :
    (g.keptPlaces e d).Pairwise fun i j : Fin (g.word d).length => (i : ℕ) < j := by
  refine List.Pairwise.filter _ (List.pairwise_iff_getElem.2 fun i j hi hj h => ?_)
  simpa using h

theorem map_keptPlaces (d : K.Dart) :
    (g.keptPlaces e d).map (fun i : Fin (g.word d).length => (g.word d)[i]) =
      (g.word d).filter fun x => ¬ G.OnEdge e x := by
  have h : (List.finRange (g.word d).length).map
      (fun i : Fin (g.word d).length => (g.word d)[i]) = g.word d :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  conv_rhs => rw [← h, List.filter_map]
  rfl

/-- The words with the letters of the edge deleted. -/
abbrev deleteWord (d : K.Dart) : List (G.collapseEdge he).Dart :=
  keptWord he (g.word d)

theorem length_deleteWord (d : K.Dart) :
    (g.deleteWord he d).length = (g.keptPlaces e d).length := by
  simpa using congrArg List.length ((map_val_keptWord he _).trans (g.map_keptPlaces d).symm)

/-- A letter which stays, as a strand of the given map. -/
def keepStrand (s : Strand (g.deleteWord he)) : g.Strands :=
  ⟨s.1, (g.keptPlaces e s.1)[(s.2 : ℕ)]'(g.length_deleteWord he s.1 ▸ s.2.2)⟩

theorem over_keepStrand (s : Strand (g.deleteWord he)) :
    (g.keepStrand he s).over = s.over.1 := by
  have h := List.getElem_of_eq ((map_val_keptWord he (g.word s.1)).trans (g.map_keptPlaces
    s.1).symm)
    (i := (s.2 : ℕ)) (by simp)
  simpa [Strand.over, keepStrand] using h.symm

theorem keepStrand_lt_of_lt {s t : Strand (g.deleteWord he)} (h : s.1 = t.1)
    (hlt : (s.2 : ℕ) < t.2) : ((g.keepStrand he s).2 : ℕ) < (g.keepStrand he t).2 := by
  obtain ⟨d, i⟩ := s
  obtain ⟨d', j⟩ := t
  simp only at h
  subst h
  exact List.pairwise_iff_getElem.1 (g.keptPlaces_pairwise d) _ _ _ _ hlt

theorem keepStrand_injective : Function.Injective (g.keepStrand he) := by
  intro s t h
  have h₁ : s.1 = t.1 := congrArg (fun x : g.Strands => x.1) h
  refine FatMap.strand_ext h₁ ?_
  rcases lt_trichotomy (s.2 : ℕ) t.2 with k | k | k
  · exact absurd (by rw [h]) (g.keepStrand_lt_of_lt he h₁ k).ne
  · exact k
  · exact absurd (by rw [h]) (g.keepStrand_lt_of_lt he h₁.symm k).ne

/-- Every strand off the edge stays. -/
theorem exists_keepStrand (s : g.Strands) (h : ¬ G.OnEdge e s.over) :
    ∃ t, g.keepStrand he t = s := by
  obtain ⟨n, hn, hg⟩ := List.getElem_of_mem ((g.mem_keptPlaces (i := s.2)).2 h)
  exact ⟨⟨s.1, ⟨n, g.length_deleteWord he s.1 ▸ hn⟩⟩, congrArg (Sigma.mk s.1) hg⟩

theorem not_onEdge_keepStrand (s : Strand (g.deleteWord he)) :
    ¬ G.OnEdge e (g.keepStrand he s).over := by
  rw [over_keepStrand]
  exact s.over.2

/-- The strands before the first one which stays lie over the edge. -/
theorem onEdge_of_lt_keepStrand {t : Strand (g.deleteWord he)} {s : g.Strands}
    (hs : s.1 = t.1) (h : (s.2 : ℕ) < (g.keepStrand he t).2)
    (hlow : ∀ u : Strand (g.deleteWord he), u.1 = t.1 → (u.2 : ℕ) < t.2 →
      ((g.keepStrand he u).2 : ℕ) < s.2) : G.OnEdge e s.over := by
  by_contra hne
  obtain ⟨u, rfl⟩ := g.exists_keepStrand he s hne
  rcases lt_trichotomy (u.2 : ℕ) t.2 with k | k | k
  · exact _root_.lt_irrefl _ (hlow u hs k)
  · rw [FatMap.strand_ext hs k] at h
    exact _root_.lt_irrefl _ h
  · exact (g.keepStrand_lt_of_lt he hs.symm k).not_gt h

theorem keepStrand_isRev {s t : Strand (g.deleteWord he)} (h : s.IsRev t) :
    (g.keepStrand he s).IsRev (g.keepStrand he t) := by
  obtain ⟨d, i⟩ := s
  obtain ⟨d', j⟩ := t
  obtain ⟨rfl, hij⟩ := h
  refine ⟨rfl, ?_⟩
  simp only at hij
  have hL := g.length_word_reverse d
  let mirror : List ℕ :=
    (g.keptPlaces e d).reverse.map fun i : Fin (g.word d).length => (g.word d).length - 1 - i
  have hsort : ((g.keptPlaces e (K.τ d)).map Fin.val).Pairwise (· < ·) :=
    List.pairwise_map.2 (g.keptPlaces_pairwise _)
  have hsort' : mirror.Pairwise (· < ·) := by
    refine List.pairwise_map.2 (List.pairwise_reverse.2 ((g.keptPlaces_pairwise d).imp ?_))
    intro a b hab
    have := b.2
    omega
  have hrev : ∀ (a : ℕ) (ha : a < (g.word d).length) (hb : a < (g.word (K.τ d)).length),
      (g.word (K.τ d))[a] = G.τ ((g.word d)[(g.word d).length - 1 - a]'(by omega)) := by
    intro a ha hb
    rw [List.getElem_of_eq (g.word_τ d) hb]
    simp [revWalk, List.getElem_map, List.getElem_reverse]
  have hmem : (g.keptPlaces e (K.τ d)).map Fin.val = mirror := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd (h.trans h') (_root_.lt_irrefl _))
      hsort hsort' ((List.perm_ext_iff_of_nodup (hsort.imp fun h => h.ne)
        (hsort'.imp fun h => h.ne)).2 fun a => ?_)
    simp only [mirror, List.mem_map, List.mem_reverse, mem_keptPlaces]
    constructor
    · rintro ⟨⟨a, ha⟩, hk, rfl⟩
      refine ⟨⟨(g.word d).length - 1 - a, by omega⟩, ?_, by simp only; omega⟩
      rw [Fin.getElem_fin, hrev a (by omega) ha, onEdge_τ_iff] at hk
      exact hk
    · rintro ⟨⟨b, hb⟩, hk, rfl⟩
      refine ⟨⟨(g.word d).length - 1 - b, by omega⟩, ?_, rfl⟩
      rw [Fin.getElem_fin, hrev _ (by omega) (by omega), onEdge_τ_iff]
      simp only [show (g.word d).length - 1 - ((g.word d).length - 1 - b) = b by omega]
      exact hk
  have hlen := g.length_deleteWord he d
  have hj : (j : ℕ) < (g.keptPlaces e (K.τ d)).length := g.length_deleteWord he (K.τ d) ▸ j.2
  have hi : (i : ℕ) < (g.keptPlaces e d).length := g.length_deleteWord he d ▸ i.2
  have hget := List.getElem_of_eq hmem (i := (j : ℕ)) (by simpa using hj)
  simp only [mirror, List.getElem_map, List.getElem_reverse] at hget
  simp only [show (g.keptPlaces e d).length - 1 - (j : ℕ) = i by omega] at hget
  simp only [keepStrand]
  have := ((g.keptPlaces e d)[(i : ℕ)]).2
  omega

end FatMap

end FatGraph

end Surface

end
