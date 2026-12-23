/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Plane.Unzip
import Canon.Lemmas.WFoam.SKTG.Sliced.Heights

/-!
# The Gauss diagram of a sliced diagram is planar

Every flow on the Gauss diagram of a sliced diagram comes from heights of the regions of the plane.
So the Gauss diagram is that of a diagram in the plane.

## Main result

* `WFoamB.SKTG.Sliced.Marked.isDiagram`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered Function

variable {I : Type*} {L : List Foot} {W : List (SimpleTangle I ℕ × ℕ)} {G : Port → ℚ}
  {H : Port → ℚ × ℚ}

/-- The heights on one horizontal line. -/
theorem exists_climbs (hL : (L.map Prod.fst).Nodup) (a : ℚ) : ∃ H b, Climbs G H a L b := by
  induction L generalizing a with
  | nil => exact ⟨fun _ => (0, 0), a, rfl⟩
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.nodup_cons.1 hL
    obtain ⟨H, b, h⟩ := ih hL (a + G x.1)
    refine ⟨update H x.1 (a + G x.1, a), b, by simp, h.congr fun y hy => update_of_ne ?_ _ _⟩
    exact fun e => hx (e ▸ List.mem_map_of_mem hy)

/-- The heights at the upper row of ends. -/
def top (n : ℕ) (L : List Foot) (H : Port → ℚ × ℚ) : Port → ℚ × ℚ
  | .inr (.tangle k) => if n ≤ k then (L[k - n]?).elim (0, 0) fun x => (H x.1).swap
      else H (.inr (.tangle k))
  | p => H p

theorem top_of_ne {n : ℕ} {p : Port} (hp : ∀ k ≥ n, p ≠ .inr (.tangle k)) : top n L H p = H p := by
  rcases p with p | k | p
  · rfl
  · exact if_neg fun h => hp k h rfl
  · rfl

theorem top_of_mem {n k : ℕ} {x : Foot} (h : (x, k) ∈ L.zipIdx n) :
    top n L H (.inr (.tangle k)) = (H x.1).swap := by
  rw [List.mk_mem_zipIdx_iff_le_and_getElem?_sub] at h
  exact (if_pos h.1).trans (by rw [h.2]; rfl)

/-- The heights on the two sides of a piece differ by the flow. -/
theorem Climbs.sub_eq {a b : ℚ} (h : Climbs G H a L b) :
    ∀ x ∈ L, (H x.1).1 - (H x.1).2 = G x.1 := by
  induction L generalizing a with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons x L ih => exact List.forall_mem_cons.2 ⟨by rw [h.1]; simp, ih h.2⟩

/-- The heights at the two ends of a sliced diagram belong to the same two regions. -/
theorem swap_of_climbs {s : List (TangleEnd I)} {R : List Foot} {H' : Port → ℚ × ℚ} {b : ℚ}
    (h : s.length + R.length = 2) (hs : Climbs G H 0 (start s) b) (hR : Climbs G H 0 R b)
    (h₁ : ∀ k < s.length, H' (.inr (.tangle k)) = H (.inr (.tangle k)))
    (h₂ : ∀ {x k}, (x, k) ∈ R.zipIdx s.length → H' (.inr (.tangle k)) = (H x.1).swap) :
    H' (.inr (.tangle 1)) = (H' (.inr (.tangle 0))).swap := by
  rcases s with - | ⟨u, - | ⟨v, - | ⟨w, s⟩⟩⟩
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 (by simpa using h)
    obtain rfl : b = 0 := hs
    obtain ⟨hx, hy, hR⟩ := hR
    rw [h₂ (x := y) (by simp), h₂ (x := x) (by simp), hx, hy, ← hR]
    simp
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (show R.length = 1 by simp at h; omega)
    obtain ⟨h0, hb⟩ := hs
    obtain ⟨hx, hb'⟩ := hR
    rw [h₂ (x := x) (by simp), h₁ 0 (by simp), hx]
    refine Eq.trans ?_ (congrArg Prod.swap h0).symm
    exact Prod.ext rfl (hb'.symm.trans hb)
  · obtain rfl : R = [] := by simpa using h
    obtain ⟨h0, h1, hb⟩ := hs
    obtain rfl : b = 0 := hR
    rw [h₁ 0 (by simp), h₁ 1 (by simp)]
    refine h1.trans (Eq.trans ?_ (congrArg Prod.swap h0).symm)
    exact Prod.ext hb.symm rfl
  · simp at h
    omega

/-- The only mark at a minimum is the passage `over`. -/
theorem eq_over_of_mem_minima (hn : (W.map Prod.snd).Nodup) {x : Mark}
    (hx : x ∈ (W.flatMap coloured).map Prod.fst) {j : ℕ} (hj : j ∈ minima W)
    (hxj : x.chord = some j) : x = .over j := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨l, hl, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨l', hl', hj⟩ := List.mem_filterMap.1 hj
  obtain ⟨⟨p', v | x' | x' | x', q'⟩, j'⟩ := l' <;> cases hj
  have h1 := chord_of_mem_coloured ha
  rw [hxj] at h1
  cases List.inj_on_of_nodup_map hn hl' hl (Option.some.inj h1)
  exact congrArg Prod.fst (List.mem_singleton.1 ha)

variable {n : ℕ} {vs : List Bool} {c : List I} {s : List (TangleEnd I)} {σ : ℕ → Bool}
  {D e : Diagram Bool} {f : ℕ → ℕ}

/-- **The Gauss diagram of a sliced diagram is planar.** -/
theorem Marked.isDiagram (h : Marked n vs c s σ W D) (hW : Fits (start s) W)
    (hv : (nodes W).Perm (List.range vs.length)) (hn : s.length + (row (start s) W).length = n)
    (hn' : n = 1 ∨ n = 2) (he : Numbers f σ (without (minima W) D) e) : IsDiagram e := by
  have hX := marks_without_minima h hW
  have hve : e.vertices = vs := (congrArg Diagram.vertices he.relabel_eq).symm.trans h.vertices
  have hwen : Mark.wen ∉ e.marks := fun hw => by
    rw [he.marks_eq] at hw
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hw
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 (hX.subset hx)
    rcases List.mem_pair.1 hj with rfl | rfl <;> cases e
  refine he.isDiagram ⟨he.valid, (congrArg Diagram.caps he.relabel_eq).symm.trans h.caps, hwen, ?_⟩
    fun F E hF hc hvx => ?_
  · rw [(congrArg Diagram.ends he.relabel_eq).symm.trans h.ends]
    exact hn'
  have hnd := (marks_perm_of_links h.links hW).nodup_iff.2 (nodup_coloured h.nodup)
  set P : Mark → Bool := fun x => decide (∀ c ∈ minima W, x.chord ≠ some c) with hP
  obtain ⟨F₂, hF₂, hFF⟩ := hF.exists_of_filter (d := D) (P := P) neg_involutive hnd
  set G : Port → ℚ := Sum.elim (fun p => F₂ p.1 p.2) E with hG
  have hl := (forall_mem_links_iff neg_involutive (G := G)).2 hF₂
  have hl' := fun l hl' => hl l (h.links.symm.subset hl')
  rw [List.forall_mem_append] at hl'
  have hcr : ∀ j ∈ crossings W, F₂ (.over j) = F (.over j) ∧ F₂ (.under j) = F (.under j) ∧
      j ∈ names (without (minima W) D) := fun j hj => by
    have h1 : ∀ x ∈ [Mark.over j, .under j], x ∈ (without (minima W) D).marks := fun x hx =>
      hX.symm.subset (List.mem_flatMap.2 ⟨j, hj, hx⟩)
    have h2 : ∀ x ∈ [Mark.over j, .under j], F₂ x = F x := fun x hx => by
      have h3 := h1 x hx
      rw [marks_without, List.mem_filter] at h3
      have := hFF x
      rwa [if_pos h3.2] at this
    exact ⟨h2 _ (by simp), h2 _ (by simp), Or.inl (h1 _ (by simp))⟩
  have hnv : ∀ v, v ∈ nodes W ↔ v < (without (minima W) D).vertices.length := fun v => by
    rw [hv.mem_iff, List.mem_range]
    exact iff_of_eq (congrArg (fun l : List Bool => v < l.length) h.vertices.symm)
  have hflow : Flow G σ (start s) W := by
    refine ⟨hl'.1, fun j hj => ?_, fun v hv => hvx v ((hnv v).1 hv), fun j hj => ?_⟩
    · have h1 := hcr j hj
      have h2 := hc j h1.2.2
      rw [← h1.1, ← h1.2.1] at h2
      exact h2
    · have h1 := hFF (.over j)
      rw [show P (.over j) = false from decide_eq_false fun h => h j hj rfl] at h1
      exact h1
  obtain ⟨H₀, b, h₀⟩ := exists_climbs (G := G) (L := start s) (by
    rw [map_fst_start]
    exact List.nodup_range.map fun i j h => Sum.inl.inj (Sum.inr.inj h)) 0
  have hst : ∀ a ∈ start s, ¬ Made W a.1 := fun a ha hm => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    exact hm
  obtain ⟨H, h1, hR, h3⟩ := exists_fill hW hflow h.sign h.nodup (hv.nodup_iff.2 List.nodup_range)
    hst h₀
  set H' := top s.length (row (start s) W) H with hH'
  have hm : ∀ p, Made W p → H' p = H p := fun p hp => top_of_ne fun k _ e => by
    subst e
    exact hp
  have ht : ∀ k < s.length, H' (.inr (.tangle k)) = H (.inr (.tangle k)) := fun k hk =>
    top_of_ne fun j hj e => absurd (Sum.inl.inj (Sum.inr.inj e)) (by omega)
  have hp : ∀ p, p ∈ places (pieces (start s) W) ∨ p ∈ (row (start s) W).map Prod.fst →
      H' p = H p := fun p hp => (mem_or_made hW hp).elim (fun h => by
    rw [map_fst_start] at h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    exact ht k (List.mem_range.1 hk)) (hm p)
  have htop : ∀ {x k}, (x, k) ∈ (row (start s) W).zipIdx s.length →
      H' (.inr (.tangle k)) = (H x.1).swap := fun hx => top_of_mem hx
  have hl₂ : ∀ l ∈ SKTG.links D, H' l.2 = (H' l.1).swap := fun l hl => by
    rcases List.mem_append.1 (h.links.subset hl) with hl | hl
    · rw [hp _ (Or.inl (mem_places.2 ⟨l, hl, Or.inl rfl⟩)),
        hp _ (Or.inl (mem_places.2 ⟨l, hl, Or.inr rfl⟩)), h3.link l hl]
    · obtain ⟨⟨x, k⟩, hx, rfl⟩ := List.mem_map.1 hl
      rw [piece_iff (ι := Prod.swap) Prod.swap_swap, htop hx,
        hp _ (Or.inr (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx hx)))]
  have hf₂ := (forall_mem_links_iff (ι := Prod.swap) Prod.swap_swap (G := H')).1 hl₂
  refine ⟨fun x i => H' (.inl (x, i)), fun e => H' (.inr e), ?_, fun j hj => ?_, fun v hv => ?_,
    fun k hk => ?_, fun h2 => ?_⟩
  · refine hf₂.filter (P := P) Prod.swap_swap fun x hx hPx => ?_
    obtain ⟨j, hj, hxj⟩ : ∃ j ∈ minima W, x.chord = some j := by simpa [hP] using hPx
    obtain rfl := eq_over_of_mem_minima h.nodup ((marks_perm_of_links h.links hW).subset hx) hj hxj
    rw [hm _ (made_of_mem_minima hj _), hm _ (made_of_mem_minima hj _)]
    exact h3.minimum j hj
  · have hj' : j ∈ crossings W := by
      rcases hj with hj | hj <;> obtain ⟨k, hk, e⟩ := List.mem_flatMap.1 (hX.subset hj) <;>
        rcases List.mem_pair.1 e with e | e <;> cases e <;> exact hk
    have h4 := hcr j hj'
    have h5 := made_of_mem_crossings hj'
    simp only [hm _ (h5 _).1, hm _ (h5 _).2, ← h4.1, ← h4.2.1]
    exact ⟨h3.crossing j hj', fun i => ⟨h3.sub _ (h5 i).1, h3.sub _ (h5 i).2⟩⟩
  · have h4 : ∀ k, Made W (.inr (.leg v k)) := fun k => (hnv v).2 hv
    simp only [hm _ (h4 _)]
    exact ⟨h3.vertex v ((hnv v).2 hv), fun k => h3.sub _ (h4 k)⟩
  · have hk' : k < s.length + (row (start s) W).length := hn ▸ h.ends ▸ hk
    show (H' (.inr (.tangle k))).1 - (H' (.inr (.tangle k))).2 = G (.inr (.tangle k))
    by_cases hks : k < s.length
    · have hx : (.inr (.tangle k), s[k].2) ∈ start s :=
        List.mem_map.2 ⟨(s[k], k), List.mk_mem_zipIdx_iff_getElem?.2 (by simp), rfl⟩
      rw [ht k hks, h1 _ (hst _ hx)]
      exact h₀.sub_eq _ hx
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hks)
      have hi : i < (row (start s) W).length := by omega
      have hx : ((row (start s) W)[i], s.length + i) ∈ (row (start s) W).zipIdx s.length :=
        List.mk_add_mem_zipIdx_iff_getElem?.2 (by simp [hi])
      have h4 := hR.sub_eq _ (List.getElem_mem hi)
      rw [htop hx, (piece_iff neg_involutive _ _ _).1 (hl'.2 _ (List.mem_map_of_mem hx)), ← h4]
      simp
  · exact swap_of_climbs (hn.trans (h.ends.symm.trans h2)) (h₀.congr fun x hx => h1 _ (hst x hx))
      hR ht htop

end WFoamB.SKTG.Sliced
