import Canon.Lemmas.WFoam.CongParity

/-!
# The unzips of a renumbered foam diagram

The vertices and the caps of a diagram on a foam skeleton are numbered, and the unzip of an
edge (`WFoamB.unzipAt`) removes one or two vertices, numbers the vertices that remain in the
order of their old numbers, and, for a capped edge, gives the new cap the first unused number.
This file shows that these numbers are a labelling for the unzips, as they are for the
relations and the other operations (`Canon.Lemmas.WFoam.Renumber`):

* exchanging the numbers of two caps of a valid diagram commutes with the unzip of the edge at
  the renamed end (`WFoamB.unzipAt_renumber_caps`);
* exchanging the numbers of two consecutive vertices of a valid diagram and unzipping the edge
  at the renamed end gives the unzip of the diagram, up to an exchange of the numbers of two
  consecutive vertices (`WFoamB.unzipAt_renumber_succ`).

Both are cases of `WFoamB.unzipAt_renumber_adjacent`. The renumberings that exchange two
consecutive numbers or none (`WFoamB.IsAdjacentSwap`) are stable under the removal of a number
(`WFoamB.IsAdjacentSwap.exists_single`, `WFoamB.IsAdjacentSwap.exists_pair`); the steps of an
unzip before the removal of the vertices commute with the renumbering
(`WFoamB.foldr_fuse_renumber`, `WFoamB.doubled_renumber`), and after them no end of an edge is
left at a leg of a removed vertex (`WFoamB.Diagram.edgeFused_ends_ne`,
`WFoamB.Diagram.discFused_ends_ne`), so that the removal is carried to the removal in the
renumbered diagram (`WFoamB.edgeUnzipWith_renumber`, `WFoamB.discUnzipWith_renumber`).
-/

namespace WFoamB

open Diagram

/-! ### Renumberings that exchange two consecutive numbers -/

/-- The function `g` exchanges two consecutive numbers below `n`, or it is the identity. -/
def IsAdjacentSwap (n : ℕ) (g : ℕ → ℕ) : Prop :=
  g = id ∨ ∃ k, k + 1 < n ∧ g = Equiv.swap k (k + 1)

/-- An exchange of two consecutive numbers, or of none, is an involution. -/
theorem IsAdjacentSwap.involutive {n : ℕ} {g : ℕ → ℕ} (hg : IsAdjacentSwap n g) (k : ℕ) :
    g (g k) = k := by
  rcases hg with rfl | ⟨j, -, rfl⟩
  · rfl
  · exact Equiv.swap_apply_self j (j + 1) k

/-- An exchange of two consecutive numbers below `n`, or of none, keeps the numbers below
`n`. -/
theorem IsAdjacentSwap.lt {n : ℕ} {g : ℕ → ℕ} (hg : IsAdjacentSwap n g) {k : ℕ} (hk : k < n) :
    g k < n := by
  rcases hg with rfl | ⟨j, hj, rfl⟩
  · exact hk
  · exact swap_lt (by omega) hj hk

/-- An exchange of two consecutive numbers, or of none, is injective. -/
theorem IsAdjacentSwap.injective {n : ℕ} {g : ℕ → ℕ} (hg : IsAdjacentSwap n g) :
    Function.Injective g := fun a b hab => by
  rw [← hg.involutive a, hab, hg.involutive]

/-- The renumbering of the numbers that remain when one number is removed, for a renumbering
that exchanges two consecutive numbers or none: it exchanges two consecutive numbers or
none. -/
theorem IsAdjacentSwap.exists_single {n : ℕ} {g : ℕ → ℕ} (hg : IsAdjacentSwap n g) {r : ℕ}
    (hr : r < n) :
    ∃ g', IsAdjacentSwap (n - 1) g' ∧ (g = id → g' = id) ∧
      ∀ x, x ≠ r → shiftDown [g r] (g x) = g' (shiftDown [r] x) := by
  rcases hg with rfl | ⟨k, hk, rfl⟩
  · exact ⟨id, Or.inl rfl, fun _ => rfl, fun x _ => rfl⟩
  · have hne : (Equiv.swap k (k + 1) : ℕ → ℕ) = id → False := fun h => by
      have := congrFun h k
      simp at this
    by_cases h1 : r = k ∨ r = k + 1
    · refine ⟨id, Or.inl rfl, fun h => (hne h).elim, fun x hx => ?_⟩
      simp only [id, shiftDown_single, Equiv.swap_apply_def]
      split_ifs <;> omega
    · by_cases h2 : r < k
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        refine ⟨Equiv.swap j (j + 1), Or.inr ⟨j, by omega, rfl⟩, fun h => (hne h).elim,
          fun x hx => ?_⟩
        simp only [shiftDown_single, Equiv.swap_apply_def]
        split_ifs <;> omega
      · refine ⟨Equiv.swap k (k + 1), Or.inr ⟨k, by omega, rfl⟩, fun h => (hne h).elim,
          fun x hx => ?_⟩
        simp only [shiftDown_single, Equiv.swap_apply_def]
        split_ifs <;> omega

/-- The entries of the list of the types of the renumbered vertices. -/
theorem getElem?_renumberTypes (g : ℕ → ℕ) (vs : List Bool) (i : ℕ) :
    (renumberTypes g vs)[i]? = if i < vs.length then some (vs.getD (g i) true) else none := by
  unfold renumberTypes
  by_cases hi : i < vs.length
  · rw [if_pos hi, List.getElem?_map, List.getElem?_range hi]
    rfl
  · rw [if_neg hi, List.getElem?_eq_none (by simpa using hi)]

/-- The types of the vertices that remain when one vertex is removed, after a renumbering of
the vertices: the types that remain, renumbered by the renumbering of the vertices that
remain. -/
theorem eraseIdx_renumberTypes {g g' : ℕ → ℕ} (hg : ∀ k, g (g k) = k) (hg' : ∀ k, g' (g' k) = k)
    {vs : List Bool} (hlt : ∀ k < vs.length, g k < vs.length) {r : ℕ} (hr : r < vs.length)
    (hE : ∀ x, x ≠ r → shiftDown [g r] (g x) = g' (shiftDown [r] x)) :
    (renumberTypes g vs).eraseIdx (g r) = renumberTypes g' (vs.eraseIdx r) := by
  have hgr := hlt r hr
  have key : ∀ i, g (if i < g r then i else i + 1) = if g' i < r then g' i else g' i + 1 := by
    intro i
    obtain ⟨y, hy⟩ : ∃ y, y = if i < g r then i else i + 1 := ⟨_, rfl⟩
    rw [← hy]
    have hy1 : y ≠ g r := by
      rw [hy]
      split_ifs <;> omega
    have hy2 : shiftDown [g r] y = i := by
      rw [hy, shiftDown_single]
      split_ifs <;> omega
    have hx : g y ≠ r := fun h => hy1 (by
      have := congrArg g h
      rw [hg] at this
      exact this)
    have h1 := hE _ hx
    rw [hg, hy2] at h1
    have h2 : g' i = shiftDown [r] (g y) := by
      have := congrArg g' h1
      rw [hg'] at this
      exact this
    rw [h2, shiftDown_single]
    split_ifs <;> omega
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_eraseIdx, getElem?_renumberTypes, getElem?_renumberTypes,
    getElem?_renumberTypes, List.length_eraseIdx, if_pos hr]
  have e : (vs.eraseIdx r).getD (g' i) true =
      vs.getD (g (if i < g r then i else i + 1)) true := by
    rw [key, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
    split_ifs <;> rfl
  rw [e]
  split_ifs <;> first | rfl | omega

/-- The removal of two numbers is the removal of the first followed by the removal of the new
number of the second. -/
theorem shiftDown_pair_eq {a b x : ℕ} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    shiftDown [a, b] x = shiftDown [shiftDown [a] b] (shiftDown [a] x) := by
  rw [shiftDown_pair, shiftDown_single, shiftDown_single, shiftDown_single]
  split_ifs <;> omega

/-- The renumbering after the removal of one number is injective on the other numbers. -/
theorem shiftDown_single_ne {a b x : ℕ} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    shiftDown [a] x ≠ shiftDown [a] b := by
  rw [shiftDown_single, shiftDown_single]
  split_ifs <;> omega

/-- The renumbering after the removal of one of the first `n` numbers sends the others to the
first `n - 1` numbers. -/
theorem shiftDown_single_lt {n a b : ℕ} (hb : b < n) (ha : a < n) (hab : a ≠ b) :
    shiftDown [a] b < n - 1 := by
  rw [shiftDown_single]
  split_ifs <;> omega

/-- The removal of two entries of a list is the removal of the first followed by the removal
of the second at its new place. -/
theorem eraseIdx_max_min {α : Type} (l : List α) {a b : ℕ} (hab : a ≠ b) :
    (l.eraseIdx (max a b)).eraseIdx (min a b) = (l.eraseIdx a).eraseIdx (shiftDown [a] b) := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_eraseIdx, shiftDown_single]
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    split_ifs <;> first | omega | rfl
  · rw [min_eq_right h.le, max_eq_left h.le]
    split_ifs <;> first | omega | rfl

/-- The renumbering of the numbers that remain when two numbers are removed, for a renumbering
that exchanges two consecutive numbers or none: it exchanges two consecutive numbers or none,
and the types of the vertices that remain are renumbered by it. -/
theorem IsAdjacentSwap.exists_pair {g : ℕ → ℕ} {vs : List Bool} (hg : IsAdjacentSwap vs.length g)
    {v v' : ℕ} (hv : v < vs.length) (hv' : v' < vs.length) (hvv : v ≠ v') :
    ∃ g', IsAdjacentSwap (vs.length - 2) g' ∧ (g = id → g' = id) ∧
      (∀ x, x ≠ v → x ≠ v' → shiftDown [g v, g v'] (g x) = g' (shiftDown [v, v'] x)) ∧
      ((renumberTypes g vs).eraseIdx (max (g v) (g v'))).eraseIdx (min (g v) (g v')) =
        renumberTypes g' ((vs.eraseIdx (max v v')).eraseIdx (min v v')) := by
  obtain ⟨g₁, a₁, i₁, e₁⟩ := hg.exists_single hv
  have hv₁ : shiftDown [v] v' < vs.length - 1 := shiftDown_single_lt hv' hv hvv
  obtain ⟨g₂, a₂, i₂, e₂⟩ := a₁.exists_single hv₁
  have hgvv : g v ≠ g v' := fun h => hvv (hg.injective h)
  refine ⟨g₂, Nat.sub_sub _ 1 1 ▸ a₂, fun h => i₂ (i₁ h), fun x hx hx' => ?_, ?_⟩
  · rw [shiftDown_pair_eq hgvv (fun h => hx (hg.injective h)) (fun h => hx' (hg.injective h)),
      e₁ v' (Ne.symm hvv), e₁ x hx, e₂ _ (shiftDown_single_ne hvv hx hx'),
      ← shiftDown_pair_eq hvv hx hx']
  · have hl : (vs.eraseIdx v).length = vs.length - 1 := by
      rw [List.length_eraseIdx, if_pos hv]
    rw [eraseIdx_max_min _ hgvv, eraseIdx_max_min _ hvv, e₁ v' (Ne.symm hvv),
      eraseIdx_renumberTypes hg.involutive a₁.involutive (fun k hk => hg.lt hk) hv e₁,
      eraseIdx_renumberTypes a₁.involutive a₂.involutive
        (fun k hk => by rw [hl] at hk ⊢; exact a₁.lt hk) (by rw [hl]; exact hv₁) e₂]

/-- The renumbering of the numbers that remain when one number is removed, for a renumbering
that exchanges two consecutive numbers or none, with the types of the vertices that remain. -/
theorem IsAdjacentSwap.exists_single_types {g : ℕ → ℕ} {vs : List Bool}
    (hg : IsAdjacentSwap vs.length g) {v : ℕ} (hv : v < vs.length) :
    ∃ g', IsAdjacentSwap (vs.length - 1) g' ∧ (g = id → g' = id) ∧
      (∀ x, x ≠ v → shiftDown [g v] (g x) = g' (shiftDown [v] x)) ∧
      (renumberTypes g vs).eraseIdx (g v) = renumberTypes g' (vs.eraseIdx v) := by
  obtain ⟨g₁, a₁, i₁, e₁⟩ := hg.exists_single hv
  exact ⟨g₁, a₁, i₁, e₁,
    eraseIdx_renumberTypes hg.involutive a₁.involutive (fun k hk => hg.lt hk) hv e₁⟩

/-! ### Joining edges and forgetting chords commute with the renumbering -/

section Transport

variable {σ : Type} {g h : ℕ → ℕ}

/-- Joining two edges at an end commutes with the renumbering of the vertices and the caps. -/
theorem fuse_renumber (hf : Function.Injective (End.map id g h)) (ε : End) (d : Diagram σ) :
    fuse (End.map id g h ε) (d.renumber g h) = (fuse ε d).renumber g h := by
  unfold Diagram.renumber
  rw [fuse_setVertices, fuse_mapEnds hf, vertices_fuse]

/-- Joining edges at several ends commutes with the renumbering of the vertices and the
caps. -/
theorem foldr_fuse_renumber (hf : Function.Injective (End.map id g h)) (εs : List End)
    (d : Diagram σ) :
    (εs.map (End.map id g h)).foldr fuse (d.renumber g h) = (εs.foldr fuse d).renumber g h := by
  induction εs with
  | nil => rfl
  | cons ε εs ih => rw [List.map_cons, List.foldr_cons, ih, fuse_renumber hf, List.foldr_cons]

/-- Forgetting the chords without marks commutes with the renumbering of the vertices and the
caps. -/
theorem compact_renumber (d : Diagram σ) :
    compact (d.renumber g h) = (compact d).renumber g h := by
  unfold Diagram.renumber
  rw [← compact_mapEnds]
  rfl

/-- The edge that starts at a renamed end of a renumbered diagram. -/
theorem strandFrom_renumber (hf : Function.Injective (End.map id g h)) (ε : End)
    (d : Diagram σ) :
    (d.renumber g h).strandFrom (End.map id g h ε) =
      (d.strandFrom ε).map fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2) :=
  strandFrom_mapEnds hf ε d

/-- The edge that stops at a renamed end of a renumbered diagram. -/
theorem strandInto_renumber (hf : Function.Injective (End.map id g h)) (ε : End)
    (d : Diagram σ) :
    (d.renumber g h).strandInto (End.map id g h ε) =
      (d.strandInto ε).map fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2) :=
  strandInto_mapEnds hf ε d

/-- The renumbering of the vertices and the caps keeps the direction of every end. -/
theorem isOut_renumber (hf : Function.Injective (End.map id g h)) (ε : End) (d : Diagram σ) :
    (d.renumber g h).isOut (End.map id g h ε) = d.isOut ε :=
  isOut_mapEnds hf ε d

/-- Removing vertices from a renumbered diagram is renumbering the diagram from which they are
removed, when the two renamings of the ends agree on the ends of the edges. -/
theorem mapEnds_renumber_eq {X : Diagram σ} {g' r r' : ℕ → ℕ} (T : List Bool)
    (hE : ∀ s ∈ X.strands,
      End.map id r' id (End.map id g h s.1) = End.map id g' h (End.map id r id s.1) ∧
      End.map id r' id (End.map id g h s.2.2) = End.map id g' h (End.map id r id s.2.2)) :
    ((X.renumber g h).mapEnds (End.map id r' id)).setVertices (renumberTypes g' T) =
      ((X.mapEnds (End.map id r id)).setVertices T).renumber g' h := by
  change Diagram.mk X.ends (renumberTypes g' T) X.caps
      ((X.strands.map fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2)).map
        fun s => (End.map id r' id s.1, s.2.1, End.map id r' id s.2.2)) X.loops X.chords =
    Diagram.mk X.ends (renumberTypes g' T) X.caps
      ((X.strands.map fun s => (End.map id r id s.1, s.2.1, End.map id r id s.2.2)).map
        fun s => (End.map id g' h s.1, s.2.1, End.map id g' h s.2.2)) X.loops X.chords
  rw [List.map_map, List.map_map]
  refine congrArg (fun L => Diagram.mk X.ends (renumberTypes g' T) X.caps L X.loops X.chords)
    (List.map_congr_left fun s hs => ?_)
  dsimp only [Function.comp_def]
  rw [(hE s hs).1, (hE s hs).2]

end Transport

/-! ### The ends of the edges after the edges are joined at the legs of the removed vertices -/

namespace Diagram

variable {σ : Type}

/-- When an edge between the stems of two vertices is unzipped, no end of an edge is left at a
leg of either vertex after the edges are joined. -/
theorem edgeFused_ends_ne {d : Diagram σ} (hd : d.HasSkeleton) {v v' : ℕ} {w : List Mark}
    (hvv : v ≠ v') (ho1 : d.isOut (End.leg v 1) = true) (ho2 : d.isOut (End.leg v 2) = true)
    (hf1 : (d.strandFrom (End.leg v' 1)).isSome) (hf2 : (d.strandFrom (End.leg v' 2)).isSome)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) (wi wo : List Mark)
    {e : End}
    (he : e ∈ (List.foldr fuse (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
          (End.leg v 2, wo, End.leg v' 2) :: d.strands.erase (End.leg v 0, w, End.leg v' 0)))
        [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1]).starts ∨
      e ∈ (List.foldr fuse (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
          (End.leg v 2, wo, End.leg v' 2) :: d.strands.erase (End.leg v 0, w, End.leg v' 0)))
        [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1]).stops) (l : Leg) :
    e ≠ End.leg v l ∧ e ≠ End.leg v' l := by
  have hvv' : v' ≠ v := Ne.symm hvv
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  have m1 : End.leg v 1 ∈ d.stops := isOut_iff.1 ho1
  have m2 : End.leg v 2 ∈ d.stops := isOut_iff.1 ho2
  have m3 : End.leg v' 1 ∈ d.starts := strandFrom_isSome_iff.1 hf1
  have m4 : End.leg v' 2 ∈ d.starts := strandFrom_isSome_iff.1 hf2
  have m5 : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hsm, rfl⟩
  have m6 : End.leg v' 0 ∈ d.stops := List.mem_map.2 ⟨_, hsm, rfl⟩
  have k1 : End.leg v 1 ∉ d.starts := fun h => hd.not_mem_stops h m1
  have k2 : End.leg v 2 ∉ d.starts := fun h => hd.not_mem_stops h m2
  have k3 : End.leg v' 1 ∉ d.stops := hd.not_mem_stops m3
  have k4 : End.leg v' 2 ∉ d.stops := hd.not_mem_stops m4
  have k5 : End.leg v 0 ∉ d.stops := hd.not_mem_stops m5
  have k6 : End.leg v' 0 ∉ d.starts := fun h => hd.not_mem_stops h m6
  have hS : ∀ e, e ∈ (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).starts ↔
      e = End.leg v 1 ∨ e = End.leg v 2 ∨ (e ∈ d.starts ∧ e ≠ End.leg v 0) :=
    fun e => (mem_replace hd hsm _ _ e).1
  have hT : ∀ e, e ∈ (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).stops ↔
      e = End.leg v' 1 ∨ e = End.leg v' 2 ∨ (e ∈ d.stops ∧ e ≠ End.leg v' 0) :=
    fun e => (mem_replace hd hsm _ _ e).2
  have nS : (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).starts.Nodup := by
    change (End.leg v 1 :: End.leg v 2 ::
      (d.strands.erase (End.leg v 0, w, End.leg v' 0)).map (fun t => t.1)).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, fun h => k2 ((List.erase_sublist.map _).subset h),
      hd.nodup_starts.sublist (List.erase_sublist.map _)⟩
    rcases List.mem_cons.1 h with h | h
    · exact absurd (leg_inj.1 h).2 (by decide)
    · exact k1 ((List.erase_sublist.map _).subset h)
  have nT : (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).stops.Nodup := by
    change (End.leg v' 1 :: End.leg v' 2 ::
      (d.strands.erase (End.leg v 0, w, End.leg v' 0)).map (fun t => t.2.2)).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, fun h => k4 ((List.erase_sublist.map _).subset h),
      hd.nodup_stops.sublist (List.erase_sublist.map _)⟩
    rcases List.mem_cons.1 h with h | h
    · exact absurd (leg_inj.1 h).2 (by decide)
    · exact k3 ((List.erase_sublist.map _).subset h)
  have hn : [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1].Nodup := by
    simp [leg_inj, hvv, hvv']
  have hm : ∀ ε ∈ [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1],
      ε ∈ (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
        (End.leg v 2, wo, End.leg v' 2) ::
          d.strands.erase (End.leg v 0, w, End.leg v' 0))).starts ∧
      ε ∈ (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
        (End.leg v 2, wo, End.leg v' 2) ::
          d.strands.erase (End.leg v 0, w, End.leg v' 0))).stops := by
    intro ε h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rw [hS, hT]
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inr ⟨m4, fun h => hvv' (leg_inj.1 h).1⟩), Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨m2, fun h => hvv (leg_inj.1 h).1⟩)⟩
    · exact ⟨Or.inr (Or.inr ⟨m3, fun h => hvv' (leg_inj.1 h).1⟩), Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨m1, fun h => hvv (leg_inj.1 h).1⟩)⟩
  rw [(mem_foldr_fuse hn nS nT hm _).1, (mem_foldr_fuse hn nS nT hm _).2, hS, hT] at he
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at he
  constructor
  · rintro rfl
    fin_cases l
    · simp [leg_inj, hvv, k5] at he
    · simp [leg_inj] at he
    · simp [leg_inj] at he
  · rintro rfl
    fin_cases l
    · simp [leg_inj, hvv', k6] at he
    · simp [leg_inj] at he
    · simp [leg_inj] at he

/-- When a capped edge at the stem of a vertex is unzipped, no end of an edge is left at a leg
of the vertex after the edges are joined. -/
theorem discFused_ends_ne {d : Diagram σ} (hd : d.HasSkeleton) {v c : ℕ} {w : List Mark}
    (ho1 : d.isOut (End.leg v 1) = true) (ho2 : d.isOut (End.leg v 2) = true)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)) (wi wo : List Mark)
    {e : End}
    (he : e ∈ (List.foldr fuse (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
          (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
          d.loops d.chords) [End.leg v 2, End.leg v 1]).starts ∨
      e ∈ (List.foldr fuse (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
          (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
          d.loops d.chords) [End.leg v 2, End.leg v 1]).stops) (l : Leg) :
    e ≠ End.leg v l := by
  have hsm : (End.leg v 0, w, End.cap c) ∈ d.strands := List.mem_of_find?_eq_some hs
  have m1 : End.leg v 1 ∈ d.stops := isOut_iff.1 ho1
  have m2 : End.leg v 2 ∈ d.stops := isOut_iff.1 ho2
  have m5 : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hsm, rfl⟩
  have m6 : End.cap c ∈ d.stops := List.mem_map.2 ⟨_, hsm, rfl⟩
  have k1 : End.leg v 1 ∉ d.starts := fun h => hd.not_mem_stops h m1
  have k2 : End.leg v 2 ∉ d.starts := fun h => hd.not_mem_stops h m2
  have k5 : End.leg v 0 ∉ d.stops := hd.not_mem_stops m5
  have k7 : End.cap d.caps ∉ d.stops := fun h =>
    cap_caps_not_mem_skeletonEnds d (hd.mem_iff.1 (mem_strandEnds_of_mem_stops h))
  have hS : ∀ e, e ∈ (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).starts ↔
      e = End.leg v 1 ∨ e = End.leg v 2 ∨ (e ∈ d.starts ∧ e ≠ End.leg v 0) :=
    fun e => (mem_replace hd hsm _ _ e).1
  have hT : ∀ e, e ∈ (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).stops ↔
      e = End.cap c ∨ e = End.cap d.caps ∨ (e ∈ d.stops ∧ e ≠ End.cap c) :=
    fun e => (mem_replace hd hsm _ _ e).2
  have nS : (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).starts.Nodup := by
    change (End.leg v 1 :: End.leg v 2 ::
      (d.strands.erase (End.leg v 0, w, End.cap c)).map (fun t => t.1)).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, fun h => k2 ((List.erase_sublist.map _).subset h),
      hd.nodup_starts.sublist (List.erase_sublist.map _)⟩
    rcases List.mem_cons.1 h with h | h
    · exact absurd (leg_inj.1 h).2 (by decide)
    · exact k1 ((List.erase_sublist.map _).subset h)
  have nT : (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).stops.Nodup := by
    change (End.cap c :: End.cap d.caps ::
      (d.strands.erase (End.leg v 0, w, End.cap c)).map (fun t => t.2.2)).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, fun h => k7 ((List.erase_sublist.map _).subset h),
      hd.nodup_stops.sublist (List.erase_sublist.map _)⟩
    rcases List.mem_cons.1 h with h | h
    · exact k7 (h ▸ m6)
    · exact ((mem_erase_ends hd hsm _).2.1 h).2 rfl
  have hn : [End.leg v 2, End.leg v 1].Nodup := by
    simp [leg_inj]
  have hm : ∀ ε ∈ [End.leg v 2, End.leg v 1],
      ε ∈ (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
          d.loops d.chords).starts ∧
      ε ∈ (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
          d.loops d.chords).stops := by
    intro ε h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rw [hS, hT]
    rcases h with rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨m2, leg_ne_cap _ _ _⟩)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨m1, leg_ne_cap _ _ _⟩)⟩
  rw [(mem_foldr_fuse hn nS nT hm _).1, (mem_foldr_fuse hn nS nT hm _).2, hS, hT] at he
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at he
  rintro rfl
  fin_cases l
  · simp [leg_inj, leg_ne_cap, k5] at he
  · simp [leg_inj] at he
  · simp [leg_inj] at he

end Diagram

/-! ### The two unzips of a renumbered diagram -/

section Unzip

variable {g h : ℕ → ℕ}

/-- The unzip of an edge between the stems of two vertices, on a renumbered diagram: the unzip
of the diagram, renumbered by a renumbering `g'` of the vertices that remain which agrees with
`g` on them. -/
theorem edgeUnzipWith_renumber {σ : Type} {d : Diagram σ} (hd : d.HasSkeleton)
    (hf : Function.Injective (End.map id g h)) {g' : ℕ → ℕ} {v v' : ℕ} {w : List Mark}
    (hvv : v ≠ v') (ho1 : d.isOut (End.leg v 1) = true) (ho2 : d.isOut (End.leg v 2) = true)
    (hf1 : (d.strandFrom (End.leg v' 1)).isSome) (hf2 : (d.strandFrom (End.leg v' 2)).isSome)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) (wi wo : List Mark)
    (hE : ∀ x, x ≠ v → x ≠ v' → shiftDown [g v, g v'] (g x) = g' (shiftDown [v, v'] x))
    (hT : ((renumberTypes g d.vertices).eraseIdx (max (g v) (g v'))).eraseIdx (min (g v) (g v')) =
      renumberTypes g' ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v'))) :
    edgeUnzipWith (g v) (g v') wi wo (d.renumber g h) =
      (edgeUnzipWith v v' wi wo d).renumber g' h := by
  have hs' : (d.renumber g h).strandFrom (End.leg (g v) 0) =
      some (End.leg (g v) 0, w, End.leg (g v') 0) := by
    have := strandFrom_renumber hf (End.leg v 0) d
    rw [hs] at this
    exact this
  rw [edgeUnzipWith_of hs', edgeUnzipWith_of hs]
  have e1 : (d.renumber g h).setStrands ((End.leg (g v) 1, wi, End.leg (g v') 1) ::
      (End.leg (g v) 2, wo, End.leg (g v') 2) ::
        (d.renumber g h).strands.erase (End.leg (g v) 0, w, End.leg (g v') 0)) =
      (d.setStrands ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).renumber g h := by
    have := List.map_erase (strandMap_injective hf) (a := (End.leg v 0, w, End.leg v' 0))
      d.strands
    change Diagram.mk d.ends (renumberTypes g d.vertices) d.caps
        ((End.leg (g v) 1, wi, End.leg (g v') 1) :: (End.leg (g v) 2, wo, End.leg (g v') 2) ::
          (d.strands.map fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2)).erase
            (End.leg (g v) 0, w, End.leg (g v') 0)) d.loops d.chords =
      Diagram.mk d.ends (renumberTypes g d.vertices) d.caps
        (((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) ::
          d.strands.erase (End.leg v 0, w, End.leg v' 0)).map
            fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2)) d.loops d.chords
    rw [List.map_cons, List.map_cons, this]
    rfl
  have e2 := foldr_fuse_renumber hf [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1]
    (d.setStrands ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) ::
      d.strands.erase (End.leg v 0, w, End.leg v' 0)))
  rw [e1]
  change ((List.foldr fuse _ ([End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1].map
    (End.map id g h))).mapEnds _).setVertices
      (((renumberTypes g d.vertices).eraseIdx (max (g v) (g v'))).eraseIdx (min (g v) (g v'))) = _
  rw [e2, hT]
  refine mapEnds_renumber_eq _ fun s hsX => ⟨?_, ?_⟩
  · have hne := edgeFused_ends_ne hd hvv ho1 ho2 hf1 hf2 hs wi wo
      (Or.inl (List.mem_map.2 ⟨s, hsX, rfl⟩) : s.1 ∈ _ ∨ s.1 ∈ _)
    rcases hx : s.1 with i | ⟨u, l⟩ | c
    · rfl
    · rw [hx] at hne
      exact congrArg (fun x => End.leg x l)
        (hE u (fun hu => (hne l).1 (by rw [hu]; rfl)) (fun hu => (hne l).2 (by rw [hu]; rfl)))
    · rfl
  · have hne := edgeFused_ends_ne hd hvv ho1 ho2 hf1 hf2 hs wi wo
      (Or.inr (List.mem_map.2 ⟨s, hsX, rfl⟩) : s.2.2 ∈ _ ∨ s.2.2 ∈ _)
    rcases hx : s.2.2 with i | ⟨u, l⟩ | c
    · rfl
    · rw [hx] at hne
      exact congrArg (fun x => End.leg x l)
        (hE u (fun hu => (hne l).1 (by rw [hu]; rfl)) (fun hu => (hne l).2 (by rw [hu]; rfl)))
    · rfl

/-- The unzip of a capped edge at the stem of a vertex, on a renumbered diagram in which the
first unused number of a cap is kept: the unzip of the diagram, renumbered by a renumbering
`g'` of the vertices that remain which agrees with `g` on them. -/
theorem discUnzipWith_renumber {σ : Type} {d : Diagram σ} (hd : d.HasSkeleton)
    (hf : Function.Injective (End.map id g h)) (hcap : h d.caps = d.caps) {g' : ℕ → ℕ}
    {v c : ℕ} {w : List Mark} (ho1 : d.isOut (End.leg v 1) = true)
    (ho2 : d.isOut (End.leg v 2) = true)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)) (wi wo : List Mark)
    (hE : ∀ x, x ≠ v → shiftDown [g v] (g x) = g' (shiftDown [v] x))
    (hT : (renumberTypes g d.vertices).eraseIdx (g v) =
      renumberTypes g' (d.vertices.eraseIdx v)) :
    discUnzipWith (g v) (h c) wi wo (d.renumber g h) =
      (discUnzipWith v c wi wo d).renumber g' h := by
  have hs' : (d.renumber g h).strandFrom (End.leg (g v) 0) =
      some (End.leg (g v) 0, w, End.cap (h c)) := by
    have := strandFrom_renumber hf (End.leg v 0) d
    rw [hs] at this
    exact this
  rw [discUnzipWith_of hs', discUnzipWith_of hs]
  have e1 : Diagram.mk (d.renumber g h).ends (d.renumber g h).vertices ((d.renumber g h).caps + 1)
      ((End.leg (g v) 1, wi, End.cap (h c)) ::
        (End.leg (g v) 2, wo, End.cap (d.renumber g h).caps) ::
        (d.renumber g h).strands.erase (End.leg (g v) 0, w, End.cap (h c)))
      (d.renumber g h).loops (d.renumber g h).chords =
      (Diagram.mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).renumber g h := by
    have := List.map_erase (strandMap_injective hf) (a := (End.leg v 0, w, End.cap c)) d.strands
    change Diagram.mk d.ends (renumberTypes g d.vertices) (d.caps + 1)
        ((End.leg (g v) 1, wi, End.cap (h c)) :: (End.leg (g v) 2, wo, End.cap d.caps) ::
          (d.strands.map fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2)).erase
            (End.leg (g v) 0, w, End.cap (h c))) d.loops d.chords =
      Diagram.mk d.ends (renumberTypes g d.vertices) (d.caps + 1)
        (((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) ::
          d.strands.erase (End.leg v 0, w, End.cap c)).map
            fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2)) d.loops d.chords
    rw [List.map_cons, List.map_cons, this]
    change _ = Diagram.mk d.ends (renumberTypes g d.vertices) (d.caps + 1)
      ((End.leg (g v) 1, wi, End.cap (h c)) :: (End.leg (g v) 2, wo, End.cap (h d.caps)) :: _)
      d.loops d.chords
    rw [hcap]
    rfl
  have e2 := foldr_fuse_renumber hf [End.leg v 2, End.leg v 1]
    (Diagram.mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
      d.loops d.chords)
  rw [e1]
  change ((List.foldr fuse _ ([End.leg v 2, End.leg v 1].map (End.map id g h))).mapEnds
    _).setVertices ((renumberTypes g d.vertices).eraseIdx (g v)) = _
  rw [e2, hT]
  refine mapEnds_renumber_eq _ fun s hsX => ⟨?_, ?_⟩
  · have hne := discFused_ends_ne hd ho1 ho2 hs wi wo
      (Or.inl (List.mem_map.2 ⟨s, hsX, rfl⟩) : s.1 ∈ _ ∨ s.1 ∈ _)
    rcases hx : s.1 with i | ⟨u, l⟩ | c
    · rfl
    · rw [hx] at hne
      exact congrArg (fun x => End.leg x l) (hE u (fun hu => hne l (by rw [hu]; rfl)))
    · rfl
  · have hne := discFused_ends_ne hd ho1 ho2 hs wi wo
      (Or.inr (List.mem_map.2 ⟨s, hsX, rfl⟩) : s.2.2 ∈ _ ∨ s.2.2 ∈ _)
    rcases hx : s.2.2 with i | ⟨u, l⟩ | c
    · rfl
    · rw [hx] at hne
      exact congrArg (fun x => End.leg x l) (hE u (fun hu => hne l (by rw [hu]; rfl)))
    · rfl

/-- An edge of a renumbered diagram can be unzipped as an edge between two vertices exactly
when the edge of the diagram can. -/
theorem edgeUnzippable_renumber {d : Diagram Bool} (hf : Function.Injective (End.map id g h))
    (hg : ∀ k, g (g k) = k) (hlt : ∀ k < d.vertices.length, g k < d.vertices.length)
    (v v' : ℕ) : EdgeUnzippable (g v) (g v') (d.renumber g h) ↔ EdgeUnzippable v v' d := by
  have hginj : Function.Injective g := fun a b hab => by rw [← hg a, hab, hg]
  have o1 : (d.renumber g h).isOut (End.leg (g v) 1) = d.isOut (End.leg v 1) :=
    isOut_renumber hf (End.leg v 1) d
  have o2 : (d.renumber g h).isOut (End.leg (g v) 2) = d.isOut (End.leg v 2) :=
    isOut_renumber hf (End.leg v 2) d
  have s1 : ((d.renumber g h).strandFrom (End.leg (g v') 1)).isSome =
      (d.strandFrom (End.leg v' 1)).isSome := by
    rw [show (d.renumber g h).strandFrom (End.leg (g v') 1) = _ from
      strandFrom_renumber hf (End.leg v' 1) d, Option.isSome_map]
  have s2 : ((d.renumber g h).strandFrom (End.leg (g v') 2)).isSome =
      (d.strandFrom (End.leg v' 2)).isSome := by
    rw [show (d.renumber g h).strandFrom (End.leg (g v') 2) = _ from
      strandFrom_renumber hf (End.leg v' 2) d, Option.isSome_map]
  have s0 : ∀ w, (d.renumber g h).strandFrom (End.leg (g v) 0) =
      some (End.leg (g v) 0, w, End.leg (g v') 0) ↔
      d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) := by
    intro w
    rw [show (d.renumber g h).strandFrom (End.leg (g v) 0) = _ from
      strandFrom_renumber hf (End.leg v 0) d]
    exact (Option.map_injective (strandMap_injective hf)).eq_iff
      (b := some (End.leg v 0, w, End.leg v' 0))
  have t : ∀ u, (d.renumber g h).vertices.getD (g u) true = d.vertices.getD u true :=
    getD_renumberTypes hg hlt
  unfold EdgeUnzippable
  rw [o1, o2, s1, s2, t, t, hginj.ne_iff]
  simp only [s0]

/-- An edge of a renumbered diagram can be unzipped as a capped edge exactly when the edge of
the diagram can. -/
theorem discUnzippable_renumber {σ : Type} {d : Diagram σ}
    (hf : Function.Injective (End.map id g h)) (v c : ℕ) :
    DiscUnzippable (g v) (h c) (d.renumber g h) ↔ DiscUnzippable v c d := by
  have o1 : (d.renumber g h).isOut (End.leg (g v) 1) = d.isOut (End.leg v 1) :=
    isOut_renumber hf (End.leg v 1) d
  have o2 : (d.renumber g h).isOut (End.leg (g v) 2) = d.isOut (End.leg v 2) :=
    isOut_renumber hf (End.leg v 2) d
  have s0 : ∀ w, (d.renumber g h).strandFrom (End.leg (g v) 0) =
      some (End.leg (g v) 0, w, End.cap (h c)) ↔
      d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c) := by
    intro w
    rw [show (d.renumber g h).strandFrom (End.leg (g v) 0) = _ from
      strandFrom_renumber hf (End.leg v 0) d]
    exact (Option.map_injective (strandMap_injective hf)).eq_iff
      (b := some (End.leg v 0, w, End.cap c))
  unfold DiscUnzippable
  rw [o1, o2]
  simp only [s0]

/-- Doubling an edge commutes with the renumbering of the vertices and the caps. -/
theorem doubled_renumber {d : Diagram Bool} (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (v : ℕ) (w : List Mark) :
    doubled (g v) w (d.renumber g h) =
      ((doubled v w d).1.renumber g h, (doubled v w d).2.1, (doubled v w d).2.2) := by
  have t : (d.renumber g h).vertices.getD (g v) true = d.vertices.getD v true :=
    getD_renumberTypes hg hlt v
  have hB : ∀ φ : Mark → List Mark,
      (d.renumber g h).bindMarks φ = (d.bindMarks φ).renumber g h := fun φ =>
    congrArg (fun y => y.setVertices (renumberTypes g d.vertices)) (bindMarks_mapEnds _ φ d)
  unfold doubled
  simp only [t, hB]
  rfl

/-- The unzip of an edge that can be unzipped as an edge between two vertices, on a renumbered
diagram. -/
theorem edgeUnzipFrom_renumber {d : Diagram Bool} (hd : d.HasSkeleton)
    (hf : Function.Injective (End.map id g h)) (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) {g' : ℕ → ℕ} {v v' : ℕ}
    (hu : EdgeUnzippable v v' d)
    (hE : ∀ x, x ≠ v → x ≠ v' → shiftDown [g v, g v'] (g x) = g' (shiftDown [v, v'] x))
    (hT : ((renumberTypes g d.vertices).eraseIdx (max (g v) (g v'))).eraseIdx (min (g v) (g v')) =
      renumberTypes g' ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v'))) :
    edgeUnzipFrom (g v) (d.renumber g h) = (edgeUnzipFrom v d).renumber g' h := by
  have hu' := (edgeUnzippable_renumber hf hg hlt v v').2 hu
  obtain ⟨hvv, ho1, ho2, hf1, hf2, w, hs, -⟩ := id hu
  have hs' : (d.renumber g h).strandFrom (End.leg (g v) 0) =
      some (End.leg (g v) 0, w, End.leg (g v') 0) := by
    have := strandFrom_renumber hf (End.leg v 0) d
    rw [hs] at this
    exact this
  rw [edgeUnzipFrom_of hs' hu', edgeUnzipFrom_of hs hu, doubled_renumber hg hlt,
    ← compact_renumber]
  have hD : (doubled v w d).1.HasSkeleton := (hasSkeleton_doubled v w d).2 hd
  have hs₁ : (doubled v w d).1.strandFrom (End.leg v 0) =
      some (End.leg v 0, (doubled v w d).2.1, End.leg v' 0) := by
    rw [strandFrom_doubled, hs]
    rfl
  exact congrArg compact (edgeUnzipWith_renumber hD hf hvv (by rw [isOut_doubled, ho1])
    (by rw [isOut_doubled, ho2]) (by rw [strandFrom_doubled, Option.isSome_map]; exact hf1)
    (by rw [strandFrom_doubled, Option.isSome_map]; exact hf2) hs₁ _ _ hE hT)

/-- The unzip of an edge that can be unzipped as a capped edge, on a renumbered diagram. -/
theorem discUnzipFrom_renumber {d : Diagram Bool} (hd : d.HasSkeleton)
    (hf : Function.Injective (End.map id g h)) (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (hcap : h d.caps = d.caps)
    {g' : ℕ → ℕ} {v c : ℕ} (hu : DiscUnzippable v c d)
    (hE : ∀ x, x ≠ v → shiftDown [g v] (g x) = g' (shiftDown [v] x))
    (hT : (renumberTypes g d.vertices).eraseIdx (g v) =
      renumberTypes g' (d.vertices.eraseIdx v)) :
    discUnzipFrom (g v) (d.renumber g h) = (discUnzipFrom v d).renumber g' h := by
  have hu' := (discUnzippable_renumber hf v c).2 hu
  obtain ⟨ho1, ho2, w, hs⟩ := id hu
  have hs' : (d.renumber g h).strandFrom (End.leg (g v) 0) =
      some (End.leg (g v) 0, w, End.cap (h c)) := by
    have := strandFrom_renumber hf (End.leg v 0) d
    rw [hs] at this
    exact this
  rw [discUnzipFrom_of hs' hu', discUnzipFrom_of hs hu, doubled_renumber hg hlt,
    ← compact_renumber]
  have hD : (doubled v w d).1.HasSkeleton := (hasSkeleton_doubled v w d).2 hd
  have hs₁ : (doubled v w d).1.strandFrom (End.leg v 0) =
      some (End.leg v 0, (doubled v w d).2.1, End.cap c) := by
    rw [strandFrom_doubled, hs]
    rfl
  exact congrArg compact (discUnzipWith_renumber hD hf hcap (by rw [isOut_doubled, ho1])
    (by rw [isOut_doubled, ho2]) hs₁ _ _ hE hT)

end Unzip

/-! ### The unzip of either sort, on a renumbered diagram -/

section Dispatch

variable {g h : ℕ → ℕ} {d : Diagram Bool}

/-- The renaming of the ends by an exchange of two consecutive vertices, or of none, and an
involution of the numbers of the caps is injective. -/
theorem IsAdjacentSwap.map_injective {n : ℕ} (hg : IsAdjacentSwap n g) (hh : ∀ k, h (h k) = k) :
    Function.Injective (End.map id g h) :=
  End.map_injective Function.injective_id hg.injective
    (fun a b hab => by rw [← hh a, hab, hh])

/-- An end that is renamed to a leg of a vertex is the same leg of a vertex. -/
theorem End.eq_leg_of_map_eq_leg {f g h : ℕ → ℕ} {e : End} {u : ℕ} {l : Leg}
    (he : End.map f g h e = End.leg u l) : ∃ v, e = End.leg v l := by
  rcases e with i | ⟨v, l'⟩ | c
  · cases he
  · exact ⟨v, by rw [(leg_inj.1 he).2]; rfl⟩
  · exact absurd he.symm (leg_ne_cap _ _ _)

/-- An end that is renamed to a cap is a cap. -/
theorem End.eq_cap_of_map_eq_cap {f g h : ℕ → ℕ} {e : End} {c : ℕ}
    (he : End.map f g h e = End.cap c) : ∃ c', e = End.cap c' := by
  rcases e with i | ⟨v, l'⟩ | c'
  · cases he
  · exact absurd he (leg_ne_cap _ _ _)
  · exact ⟨c', rfl⟩

/-- The unzip of the edge that starts at the stem of a vertex, as an edge between two
vertices, on a diagram renumbered by a renumbering that exchanges two consecutive vertices or
none: either nothing is unzipped in both diagrams, or the results differ by such a
renumbering. -/
theorem edgeUnzipFrom_renumber_cases (hd : d.Valid) (hg : IsAdjacentSwap d.vertices.length g)
    (hh : ∀ k, h (h k) = k) (v : ℕ) :
    (edgeUnzipFrom v d = d ∧ edgeUnzipFrom (g v) (d.renumber g h) = d.renumber g h) ∨
      ((edgeUnzipFrom v d).vertices.length + 2 = d.vertices.length ∧
        ∃ g', IsAdjacentSwap (edgeUnzipFrom v d).vertices.length g' ∧ (g = id → g' = id) ∧
          edgeUnzipFrom (g v) (d.renumber g h) = (edgeUnzipFrom v d).renumber g' h) := by
  have hf := hg.map_injective hh
  by_cases hu : ∃ v', EdgeUnzippable v v' d
  · obtain ⟨v', hu⟩ := hu
    right
    obtain ⟨-, -, -, -, a5⟩ := edgeUnzipFrom_spec hd.1 hu
    obtain ⟨hvv, -, -, -, -, w, hs, -⟩ := id hu
    have hsm := List.mem_of_find?_eq_some hs
    have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds
      (hd.1.mem_iff.1 (List.mem_flatMap.2 ⟨_, hsm, List.mem_cons_self⟩))
    have hv' : v' < d.vertices.length := lt_of_leg_mem_skeletonEnds
      (hd.1.mem_iff.1 (List.mem_flatMap.2 ⟨_, hsm, List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hlen : (edgeUnzipFrom v d).vertices.length + 2 = d.vertices.length := by
      rw [a5]
      simp only [List.length_eraseIdx]
      rcases Nat.lt_or_gt_of_ne hvv with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]
        split_ifs <;> omega
      · rw [min_eq_right h.le, max_eq_left h.le]
        split_ifs <;> omega
    obtain ⟨g', a, i, hE, hT⟩ := hg.exists_pair hv hv' hvv
    refine ⟨hlen, g', ?_, i,
      edgeUnzipFrom_renumber hd.1 hf hg.involutive (fun k hk => hg.lt hk) hu hE hT⟩
    have e : (edgeUnzipFrom v d).vertices.length = d.vertices.length - 2 := by omega
    rw [e]
    exact a
  · left
    refine ⟨edgeUnzipFrom_of_not fun v' hv' => hu ⟨v', hv'⟩,
      edgeUnzipFrom_of_not fun u' hu' => hu ⟨g u', ?_⟩⟩
    rw [← hg.involutive u'] at hu'
    exact (edgeUnzippable_renumber hf hg.involutive (fun k hk => hg.lt hk) v (g u')).1 hu'

/-- The unzip of a capped edge that can be unzipped, on a diagram renumbered by a renumbering
that exchanges two consecutive vertices or none and keeps the first unused number of a cap:
the results differ by such a renumbering. -/
theorem discUnzipFrom_renumber_of (hd : d.Valid) (hg : IsAdjacentSwap d.vertices.length g)
    (hh : ∀ k, h (h k) = k) (hcap : h d.caps = d.caps) {v c : ℕ} (hu : DiscUnzippable v c d) :
    ∃ g', IsAdjacentSwap (discUnzipFrom v d).vertices.length g' ∧ (g = id → g' = id) ∧
      discUnzipFrom (g v) (d.renumber g h) = (discUnzipFrom v d).renumber g' h := by
  have hf := hg.map_injective hh
  obtain ⟨-, -, -, -, a5⟩ := discUnzipFrom_spec hd.1 hu
  obtain ⟨-, -, w, hs⟩ := id hu
  have hsm := List.mem_of_find?_eq_some hs
  have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds
    (hd.1.mem_iff.1 (List.mem_flatMap.2 ⟨_, hsm, List.mem_cons_self⟩))
  have hlen : (discUnzipFrom v d).vertices.length = d.vertices.length - 1 := by
    rw [a5, List.length_eraseIdx, if_pos hv]
  obtain ⟨g', a, i, hE, hT⟩ := hg.exists_single_types hv
  refine ⟨g', ?_, i,
    discUnzipFrom_renumber hd.1 hf hg.involutive (fun k hk => hg.lt hk) hcap hu hE hT⟩
  rw [hlen]
  exact a

/-- The unzip of the edge that starts at the stem of a vertex, as a capped edge, on a diagram
renumbered by a renumbering that exchanges two consecutive vertices or none and keeps the
first unused number of a cap: the results differ by such a renumbering. -/
theorem discUnzipFrom_renumber_cases (hd : d.Valid) (hg : IsAdjacentSwap d.vertices.length g)
    (hh : ∀ k, h (h k) = k) (hcap : h d.caps = d.caps) (v : ℕ) :
    ∃ g', IsAdjacentSwap (discUnzipFrom v d).vertices.length g' ∧ (g = id → g' = id) ∧
      discUnzipFrom (g v) (d.renumber g h) = (discUnzipFrom v d).renumber g' h := by
  have hf := hg.map_injective hh
  by_cases hu : ∃ c, DiscUnzippable v c d
  · obtain ⟨c, hu⟩ := hu
    exact discUnzipFrom_renumber_of hd hg hh hcap hu
  · have e1 : discUnzipFrom v d = d := discUnzipFrom_of_not fun c hc => hu ⟨c, hc⟩
    have e2 : discUnzipFrom (g v) (d.renumber g h) = d.renumber g h :=
      discUnzipFrom_of_not fun c' hc' => hu ⟨h c', by
        rw [← hh c'] at hc'
        exact (discUnzippable_renumber hf v (h c')).1 hc'⟩
    rw [e1, e2]
    exact ⟨g, hg, fun h => h, rfl⟩

/-- The unzip of an edge between two vertices, on a diagram renumbered by a renumbering that
exchanges two consecutive vertices or none: either nothing is unzipped in both diagrams, or
the results differ by such a renumbering. -/
theorem unzip_renumber_cases (hd : d.Valid) (hg : IsAdjacentSwap d.vertices.length g)
    (hh : ∀ k, h (h k) = k) (ε : End) :
    (unzip ε d = d ∧ unzip (End.map id g h ε) (d.renumber g h) = d.renumber g h) ∨
      ((unzip ε d).vertices.length + 2 = d.vertices.length ∧
        ∃ g', IsAdjacentSwap (unzip ε d).vertices.length g' ∧ (g = id → g' = id) ∧
          unzip (End.map id g h ε) (d.renumber g h) = (unzip ε d).renumber g' h) := by
  have hf := hg.map_injective hh
  by_cases hε : ∃ v, ε = End.leg v 0
  · obtain ⟨v, rfl⟩ := hε
    have hF := strandFrom_renumber hf (End.leg v 0) d
    have hI := strandInto_renumber hf (End.leg v 0) d
    change unzip (End.leg v 0) d = d ∧ unzip (End.leg (g v) 0) (d.renumber g h) = _ ∨
      (unzip (End.leg v 0) d).vertices.length + 2 = d.vertices.length ∧
        ∃ g', IsAdjacentSwap (unzip (End.leg v 0) d).vertices.length g' ∧ (g = id → g' = id) ∧
          unzip (End.leg (g v) 0) (d.renumber g h) = (unzip (End.leg v 0) d).renumber g' h
    rcases hfd : d.strandFrom (End.leg v 0) with _ | s
    · rw [hfd] at hF
      rcases hid : d.strandInto (End.leg v 0) with _ | ⟨x, w, e'⟩
      · rw [hid] at hI
        have hI' : (d.renumber g h).strandInto (End.leg (g v) 0) = none := hI
        exact Or.inl ⟨unzip_of_into_not_leg hfd (fun t ht => by rw [hid] at ht; cases ht),
          unzip_of_into_not_leg hF (fun t ht => by rw [hI'] at ht; cases ht)⟩
      · rw [hid] at hI
        by_cases hx : ∃ v' l', x = End.leg v' l'
        · obtain ⟨v', l', rfl⟩ := hx
          rw [unzip_of_into_leg hfd hid, unzip_of_into_leg hF hI]
          by_cases hl : l' = 0
          · rw [if_pos hl, if_pos hl]
            exact edgeUnzipFrom_renumber_cases hd hg hh v'
          · rw [if_neg hl, if_neg hl]
            exact Or.inl ⟨rfl, rfl⟩
        · have hI' : (d.renumber g h).strandInto (End.leg (g v) 0) =
              some (End.map id g h x, w, End.map id g h e') := hI
          refine Or.inl ⟨unzip_of_into_not_leg hfd (fun t ht v' l' hx' => hx ⟨v', l', ?_⟩),
            unzip_of_into_not_leg hF (fun t ht u l' hx' => hx ?_)⟩
          · rw [hid] at ht
            cases ht
            exact hx'
          · rw [hI'] at ht
            cases ht
            obtain ⟨v', hv'⟩ := End.eq_leg_of_map_eq_leg hx'
            exact ⟨v', l', hv'⟩
    · rw [hfd] at hF
      rw [unzip_of_from hfd, unzip_of_from hF]
      exact edgeUnzipFrom_renumber_cases hd hg hh v
  · left
    refine ⟨unzip_of_ne (fun v hv => hε ⟨v, hv⟩) d, unzip_of_ne (fun u hu => hε ?_) _⟩
    obtain ⟨v, hv⟩ := End.eq_leg_of_map_eq_leg hu
    exact ⟨v, hv⟩

/-- The orientation switch of an edge commutes with the renumbering of the vertices and the
caps. -/
theorem switchEdge_renumber (hf : Function.Injective (End.map id g h)) (ε : End)
    (d : Diagram Bool) :
    switchEdge (End.map id g h ε) (d.renumber g h) = (switchEdge ε d).renumber g h :=
  switch_renumber hf not ε d

/-- The orientation switch of an edge keeps the types of the vertices. -/
theorem vertices_switchEdge (ε : End) (d : Diagram Bool) :
    (switchEdge ε d).vertices = d.vertices :=
  (counts_switch not ε d).2.1

/-- The orientation switch of an edge keeps the number of caps. -/
theorem caps_switchEdge (ε : End) (d : Diagram Bool) : (switchEdge ε d).caps = d.caps :=
  (counts_switch not ε d).2.2

/-- The disc unzip on a diagram renumbered by a renumbering that exchanges two consecutive
vertices or none and keeps the first unused number of a cap: the results differ by such a
renumbering. -/
theorem discUnzip_renumber_cases (hd : d.Valid) (hg : IsAdjacentSwap d.vertices.length g)
    (hh : ∀ k, h (h k) = k) (hcap : h d.caps = d.caps) (ε : End) :
    ∃ g', IsAdjacentSwap (discUnzip ε d).vertices.length g' ∧ (g = id → g' = id) ∧
      discUnzip (End.map id g h ε) (d.renumber g h) = (discUnzip ε d).renumber g' h := by
  have hf := hg.map_injective hh
  have triv : ∀ {x y : Diagram Bool}, x = d → y = d.renumber g h →
      ∃ g', IsAdjacentSwap x.vertices.length g' ∧ (g = id → g' = id) ∧ y = x.renumber g' h := by
    rintro x y rfl rfl
    exact ⟨g, hg, fun h => h, rfl⟩
  by_cases hε : ∃ v, ε = End.leg v 0
  · obtain ⟨v, rfl⟩ := hε
    have hF := strandFrom_renumber hf (End.leg v 0) d
    have hI := strandInto_renumber hf (End.leg v 0) d
    change ∃ g', IsAdjacentSwap (discUnzip (End.leg v 0) d).vertices.length g' ∧
      (g = id → g' = id) ∧
      discUnzip (End.leg (g v) 0) (d.renumber g h) = (discUnzip (End.leg v 0) d).renumber g' h
    rcases hfd : d.strandFrom (End.leg v 0) with _ | s
    · rw [hfd] at hF
      rcases hid : d.strandInto (End.leg v 0) with _ | ⟨x, w, e'⟩
      · rw [hid] at hI
        have hI' : (d.renumber g h).strandInto (End.leg (g v) 0) = none := hI
        exact triv (discUnzip_of_into_not_cap hfd (fun t ht => by rw [hid] at ht; cases ht))
          (discUnzip_of_into_not_cap hF (fun t ht => by rw [hI'] at ht; cases ht))
      · rw [hid] at hI
        have hI' : (d.renumber g h).strandInto (End.leg (g v) 0) =
            some (End.map id g h x, w, End.map id g h e') := hI
        by_cases hx : ∃ c, x = End.cap c
        · obtain ⟨c, rfl⟩ := hx
          have hI'' : (d.renumber g h).strandInto (End.leg (g v) 0) =
              some (End.cap (h c), w, End.map id g h e') := hI'
          rw [discUnzip_of_into_cap hfd hid, discUnzip_of_into_cap hF hI'']
          have e₁ : switchEdge (End.leg (g v) 2) (switchEdge (End.leg (g v) 1)
              (switchEdge (End.leg (g v) 0) (d.renumber g h))) =
              (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
                (switchEdge (End.leg v 0) d))).renumber g h := by
            rw [← switchEdge_renumber hf, ← switchEdge_renumber hf, ← switchEdge_renumber hf]
            rfl
          have vd₁ : (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
              (switchEdge (End.leg v 0) d))).Valid :=
            (valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 hd))
          have hv₁ : (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
              (switchEdge (End.leg v 0) d))).vertices = d.vertices := by
            rw [vertices_switchEdge, vertices_switchEdge, vertices_switchEdge]
          have hc₁ : (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
              (switchEdge (End.leg v 0) d))).caps = d.caps := by
            rw [caps_switchEdge, caps_switchEdge, caps_switchEdge]
          rw [e₁]
          obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
            (switchEdge (End.leg v 0) d)) := ⟨_, rfl⟩
          rw [← hd₁] at vd₁ hv₁ hc₁ ⊢
          by_cases hc : DiscUnzippable v c d₁
          · rw [if_pos hc, if_pos ((discUnzippable_renumber hf v c).2 hc)]
            obtain ⟨g', a, i, e⟩ := discUnzipFrom_renumber_of vd₁ (by rw [hv₁]; exact hg) hh
              (by rw [hc₁]; exact hcap) hc
            have hf' := a.map_injective hh
            refine ⟨g', ?_, i, ?_⟩
            · rw [vertices_switchEdge, vertices_switchEdge]
              exact a
            · rw [e]
              have c1 := switchEdge_renumber hf' (End.cap c) (discUnzipFrom v d₁)
              have c2 := switchEdge_renumber hf' (End.cap d.caps)
                (switchEdge (End.cap c) (discUnzipFrom v d₁))
              rw [← c2, ← c1]
              change _ = switchEdge (End.cap (h d.caps)) _
              rw [hcap]
              rfl
          · rw [if_neg hc, if_neg fun hc' => hc ((discUnzippable_renumber hf v c).1 hc')]
            exact triv rfl rfl
        · exact triv
            (discUnzip_of_into_not_cap hfd (fun t ht c hx' => hx ⟨c, by
              rw [hid] at ht
              cases ht
              exact hx'⟩))
            (discUnzip_of_into_not_cap hF (fun t ht c hx' => hx (by
              rw [hI'] at ht
              cases ht
              exact End.eq_cap_of_map_eq_cap hx')))
    · rw [hfd] at hF
      rw [discUnzip_of_from hfd, discUnzip_of_from hF]
      exact discUnzipFrom_renumber_cases hd hg hh hcap v
  · exact triv (discUnzip_of_ne (fun v hv => hε ⟨v, hv⟩) d)
      (discUnzip_of_ne (fun u hu => hε (End.eq_leg_of_map_eq_leg hu)) _)

/-- The unzip of either sort on a diagram renumbered by a renumbering that exchanges two
consecutive vertices or none, and by an involution of the numbers of the caps that keeps the
first unused number: the result is the unzip of the diagram, with its caps renumbered in the
same way and its vertices by a renumbering that exchanges two consecutive vertices or none;
the vertices keep their numbers if they do in the given diagram. -/
theorem unzipAt_renumber_adjacent (hd : d.Valid) (hg : IsAdjacentSwap d.vertices.length g)
    (hh : ∀ k, h (h k) = k) (hcap : h d.caps = d.caps) (ε : End) :
    ∃ g', IsAdjacentSwap (unzipAt ε d).vertices.length g' ∧ (g = id → g' = id) ∧
      unzipAt (End.map id g h ε) (d.renumber g h) = (unzipAt ε d).renumber g' h := by
  unfold unzipAt
  rcases unzip_renumber_cases hd hg hh ε with ⟨h1, h2⟩ | ⟨hl, g', a, i, h2⟩
  · rw [if_pos h1, if_pos h2]
    exact discUnzip_renumber_cases hd hg hh hcap ε
  · have n1 : unzip ε d ≠ d := fun h => by
      rw [h] at hl
      omega
    have n2 : unzip (End.map id g h ε) (d.renumber g h) ≠ d.renumber g h := fun h' => by
      rw [h2] at h'
      have := congrArg (fun x : Diagram Bool => x.vertices.length) h'
      change (renumberTypes g' (unzip ε d).vertices).length =
        (renumberTypes g d.vertices).length at this
      rw [length_renumberTypes, length_renumberTypes] at this
      omega
    rw [if_neg n1, if_neg n2]
    exact ⟨g', a, i, h2⟩

end Dispatch

/-- The renumbering that keeps every number does nothing. -/
theorem renumber_id {σ : Type} (d : Diagram σ) : d.renumber id id = d := by
  have e : End.map id id id = id := funext fun ε => by
    rcases ε with i | ⟨v, l⟩ | c <;> rfl
  rw [renumber_id_left, e]
  change Diagram.mk d.ends d.vertices d.caps (d.strands.map fun s => (id s.1, s.2.1, id s.2.2))
    d.loops d.chords = d
  have e' : (d.strands.map fun s : Strand => (id s.1, s.2.1, id s.2.2)) = d.strands :=
    List.map_id _
  rw [e']
  rfl

/-- **The numbering of the caps is harmless for the unzips.** Exchanging the numbers of two
caps of a valid diagram and then unzipping the edge at the renamed end gives the unzip of the
diagram with the numbers of the same two caps exchanged. -/
theorem unzipAt_renumber_caps {d : Diagram Bool} (hd : d.Valid) {a b : ℕ} (ha : a < d.caps)
    (hb : b < d.caps) (e : End) :
    unzipAt (End.map id id (Equiv.swap a b) e) (d.renumber id (Equiv.swap a b)) =
      (unzipAt e d).renumber id (Equiv.swap a b) := by
  obtain ⟨g', -, i, h⟩ := unzipAt_renumber_adjacent (g := id) (h := Equiv.swap a b) hd
    (Or.inl rfl) (fun k => Equiv.swap_apply_self a b k)
    (Equiv.swap_apply_of_ne_of_ne (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)) e
  rw [h, i rfl]

/-- **The numbering of the vertices is harmless for the unzips.** Exchanging the numbers of
two consecutive vertices of a valid diagram and then unzipping the edge at the renamed end
gives the unzip of the diagram, or the unzip of the diagram with the numbers of two
consecutive vertices exchanged: the vertices that remain are numbered in the order of their
old numbers, so the exchange disappears when one of the two vertices is removed. -/
theorem unzipAt_renumber_succ {d : Diagram Bool} (hd : d.Valid) {k : ℕ}
    (hk : k + 1 < d.vertices.length) (e : End) :
    unzipAt (End.map id (Equiv.swap k (k + 1)) id e) (d.renumber (Equiv.swap k (k + 1)) id) =
        unzipAt e d ∨
      ∃ j, j + 1 < (unzipAt e d).vertices.length ∧
        unzipAt (End.map id (Equiv.swap k (k + 1)) id e)
            (d.renumber (Equiv.swap k (k + 1)) id) =
          (unzipAt e d).renumber (Equiv.swap j (j + 1)) id := by
  obtain ⟨g', a, -, h⟩ := unzipAt_renumber_adjacent (g := Equiv.swap k (k + 1)) (h := id) hd
    (Or.inr ⟨k, hk, rfl⟩) (fun _ => rfl) rfl e
  rcases a with rfl | ⟨j, hj, rfl⟩
  · left
    rw [h, renumber_id]
  · right
    exact ⟨j, hj, h⟩

end WFoamB
