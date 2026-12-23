/-
Maps whose images are those of a fat map with some letters deleted.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Position

/-!
# Deleting letters

Let the images of some darts be obtained from those of a fat map by deleting the letters which
are not darts of another graph.  The strands of the new images are some of the given strands, in
their order and with their reverses.

## Main definitions

* `Surface.FatGraph.FatMap.IsLetterDeletion`: the new images.
* `Surface.FatGraph.FatMap.IsLetterDeletion.keep`: a new strand as a given one.

## Main results

* `Surface.FatGraph.FatMap.IsLetterDeletion.exists_keep`: every strand over a kept dart stays.
* `Surface.FatGraph.FatMap.IsLetterDeletion.keep_isRev`: reverses stay reverses.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H K K' : FatGraph}

namespace FatMap

/-- The images `word` arise from those of `g` by deleting the letters outside `H`. -/
structure IsLetterDeletion (g : FatMap K G) (val : H.Dart → G.Dart) (ι : K'.Dart → K.Dart)
    (word : K'.Dart → List H.Dart) : Prop where
  /-- The kept darts are darts of the given target. -/
  val_injective : Function.Injective val
  /-- Kept darts have kept reverses. -/
  val_τ : ∀ x, val (H.τ x) = G.τ (val x)
  /-- The darts with new images are darts of the given source. -/
  ι_injective : Function.Injective ι
  /-- Their reverses too. -/
  ι_τ : ∀ x, ι (K'.τ x) = K.τ (ι x)
  /-- The letters outside the new target are deleted. -/
  map_word : ∀ x, (word x).map val = (g.word (ι x)).filter fun a => a ∈ Set.range val

namespace IsLetterDeletion

variable {g : FatMap K G} {val : H.Dart → G.Dart} {ι : K'.Dart → K.Dart}
  {word : K'.Dart → List H.Dart} (D : g.IsLetterDeletion val ι word)
include D

/-- The places of the letters which stay. -/
def places (_D : g.IsLetterDeletion val ι word) (x : K'.Dart) :
    List (Fin (g.word (ι x)).length) :=
  (List.finRange (g.word (ι x)).length).filter fun i => (g.word (ι x))[i] ∈ Set.range val

theorem mem_places {x : K'.Dart} {i : Fin (g.word (ι x)).length} :
    i ∈ D.places x ↔ (g.word (ι x))[i] ∈ Set.range val := by
  simp [places]

theorem places_pairwise (x : K'.Dart) :
    (D.places x).Pairwise fun i j : Fin (g.word (ι x)).length => (i : ℕ) < j := by
  refine List.Pairwise.filter _ (List.pairwise_iff_getElem.2 fun i j hi hj h => ?_)
  simpa using h

theorem map_places (x : K'.Dart) :
    (D.places x).map (fun i : Fin (g.word (ι x)).length => (g.word (ι x))[i]) =
      (word x).map val := by
  have h : (List.finRange (g.word (ι x)).length).map
      (fun i : Fin (g.word (ι x)).length => (g.word (ι x))[i]) = g.word (ι x) :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  rw [D.map_word]
  conv_rhs => rw [← h, List.filter_map]
  rfl

theorem length_eq (x : K'.Dart) : (word x).length = (D.places x).length := by
  simpa using congrArg List.length (D.map_places x).symm

/-- A strand of the new images as a strand of the given map. -/
def keep (s : Strand word) : g.Strands :=
  ⟨ι s.1, (D.places s.1)[(s.2 : ℕ)]'(D.length_eq s.1 ▸ s.2.2)⟩

theorem over_keep (s : Strand word) : (D.keep s).over = val s.over := by
  have h := List.getElem_of_eq (D.map_places s.1).symm (i := (s.2 : ℕ)) (by simp)
  simpa [Strand.over, keep] using h.symm

theorem keep_lt_of_lt {s t : Strand word} (h : s.1 = t.1) (hlt : (s.2 : ℕ) < t.2) :
    ((D.keep s).2 : ℕ) < (D.keep t).2 := by
  obtain ⟨d, i⟩ := s
  obtain ⟨d', j⟩ := t
  simp only at h
  subst h
  exact List.pairwise_iff_getElem.1 (D.places_pairwise d) _ _ _ _ hlt

theorem keep_injective : Function.Injective D.keep := by
  intro s t h
  have h₁ : s.1 = t.1 := D.ι_injective (congrArg (fun x : g.Strands => x.1) h)
  refine FatMap.strand_ext h₁ ?_
  rcases lt_trichotomy (s.2 : ℕ) t.2 with k | k | k
  · exact absurd (by rw [h]) (D.keep_lt_of_lt h₁ k).ne
  · exact k
  · exact absurd (by rw [h]) (D.keep_lt_of_lt h₁.symm k).ne

/-- Every strand over a kept dart stays. -/
theorem exists_keep {x : K'.Dart} (s : g.Strands) (hs : s.1 = ι x)
    (h : s.over ∈ Set.range val) : ∃ t : Strand word, t.1 = x ∧ D.keep t = s := by
  obtain ⟨d, i⟩ := s
  simp only at hs
  subst hs
  obtain ⟨n, hn, hg⟩ := List.getElem_of_mem (D.mem_places.2 h)
  exact ⟨⟨x, ⟨n, D.length_eq x ▸ hn⟩⟩, rfl, congrArg (Sigma.mk (ι x)) hg⟩

/-- The letters before a strand which stays, after the ones before it which stay, are deleted. -/
theorem notMem_range_of_lt {t : Strand word} {k : ℕ} (hk : k < ((D.keep t).2 : ℕ))
    (hlow : ∀ u : Strand word, u.1 = t.1 → (u.2 : ℕ) < t.2 → ((D.keep u).2 : ℕ) < k) :
    (g.word (ι t.1))[k]'(hk.trans (D.keep t).2.2) ∉ Set.range val := by
  intro hmem
  obtain ⟨u, hu, he⟩ := D.exists_keep ⟨ι t.1, ⟨k, hk.trans (D.keep t).2.2⟩⟩ rfl hmem
  have hval : ((D.keep u).2 : ℕ) = k := by rw [he]
  rcases lt_trichotomy (u.2 : ℕ) t.2 with h | h | h
  · exact (hlow u hu h).ne hval
  · rw [FatMap.strand_ext hu h] at hval
    omega
  · have := D.keep_lt_of_lt hu.symm h
    omega

/-- The letters before the first one which stays are deleted. -/
theorem notMem_range_of_first {t : Strand word} (ht : (t.2 : ℕ) = 0) {k : ℕ}
    (hk : k < ((D.keep t).2 : ℕ)) :
    (g.word (ι t.1))[k]'(hk.trans (D.keep t).2.2) ∉ Set.range val :=
  D.notMem_range_of_lt hk fun u _ hu => absurd hu (by omega)

theorem keep_isRev {s t : Strand word} (h : s.IsRev t) : (D.keep s).IsRev (D.keep t) := by
  obtain ⟨d, i⟩ := s
  obtain ⟨d', j⟩ := t
  obtain ⟨rfl, hij⟩ := h
  refine ⟨D.ι_τ d, ?_⟩
  simp only at hij
  have hτ := D.ι_τ d
  have hL : (g.word (ι (K'.τ d))).length = (g.word (ι d)).length := by
    rw [hτ]
    exact g.length_word_reverse (ι d)
  let mirror : List ℕ := (D.places d).reverse.map
    fun i : Fin (g.word (ι d)).length => (g.word (ι d)).length - 1 - i
  have hsort : ((D.places (K'.τ d)).map Fin.val).Pairwise (· < ·) :=
    List.pairwise_map.2 (D.places_pairwise _)
  have hsort' : mirror.Pairwise (· < ·) := by
    refine List.pairwise_map.2 (List.pairwise_reverse.2 ((D.places_pairwise d).imp ?_))
    intro a b hab
    have := b.2
    omega
  have hrev : ∀ (a : ℕ) (ha : a < (g.word (ι d)).length)
      (hb : a < (g.word (ι (K'.τ d))).length), (g.word (ι (K'.τ d)))[a] =
        G.τ ((g.word (ι d))[(g.word (ι d)).length - 1 - a]'(by omega)) := by
    intro a ha hb
    have hw : g.word (ι (K'.τ d)) = G.revWalk (g.word (ι d)) := by rw [hτ, g.word_τ]
    rw [List.getElem_of_eq hw hb]
    simp [revWalk, List.getElem_map, List.getElem_reverse]
  have hsym : ∀ a, G.τ a ∈ Set.range val ↔ a ∈ Set.range val := fun a =>
    ⟨fun ⟨x, hx⟩ => ⟨H.τ x, by rw [D.val_τ, hx, G.τ_τ]⟩,
      fun ⟨x, hx⟩ => ⟨H.τ x, by rw [D.val_τ, hx]⟩⟩
  have hmem : (D.places (K'.τ d)).map Fin.val = mirror := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd (h.trans h') (_root_.lt_irrefl _))
      hsort hsort' ((List.perm_ext_iff_of_nodup (hsort.imp fun h => h.ne)
        (hsort'.imp fun h => h.ne)).2 fun a => ?_)
    simp only [mirror, List.mem_map, List.mem_reverse, D.mem_places]
    constructor
    · rintro ⟨⟨a, ha⟩, hk, rfl⟩
      refine ⟨⟨(g.word (ι d)).length - 1 - a, by omega⟩, ?_, by simp only; omega⟩
      rw [Fin.getElem_fin, hrev a (by omega) ha, hsym] at hk
      exact hk
    · rintro ⟨⟨b, hb⟩, hk, rfl⟩
      refine ⟨⟨(g.word (ι d)).length - 1 - b, by omega⟩, ?_, rfl⟩
      rw [Fin.getElem_fin, hrev _ (by omega) (by omega), hsym]
      simp only [show (g.word (ι d)).length - 1 - ((g.word (ι d)).length - 1 - b) = b by omega]
      exact hk
  have hlen := D.length_eq d
  have hj : (j : ℕ) < (D.places (K'.τ d)).length := D.length_eq (K'.τ d) ▸ j.2
  have hi : (i : ℕ) < (D.places d).length := D.length_eq d ▸ i.2
  have hget := List.getElem_of_eq hmem (i := (j : ℕ)) (by simpa using hj)
  simp only [mirror, List.getElem_map, List.getElem_reverse] at hget
  simp only [show (D.places d).length - 1 - (j : ℕ) = i by omega] at hget
  simp only [keep]
  have := ((D.places d)[(i : ℕ)]).2
  omega

end IsLetterDeletion

end FatMap

end FatGraph

end Surface

end
