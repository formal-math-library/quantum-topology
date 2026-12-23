/-
The walks along the rims of a complex of cells and their crossings.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.RegionArcs
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitMap
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkCuts

/-!
# Crossings of the walks along rims

A map of a complex of cells is given by walks.  The walk round the rim of a region is null, so a
chord between two of its crossings has a walk under it in a marked surface.

## Main definitions

* `PatternedComplex.dartWalk`, `PatternedComplex.crossCount`, `PatternedComplex.walkCrossing`.
* `LowDimensionalTopology.Tower.upEdge`, `LowDimensionalTopology.Tower.upTrack`: a crossing directed upwards.

## Main results

* `PatternedComplex.isShortcut_of_chord`: the walk under a chord.
-/

namespace LowDimensionalTopology.Tower

variable {V : Type*} {F : V → V → V → Prop} {X : V → V → Prop}

open Classical in
/-- A crossing, directed upwards. -/
noncomputable def upEdge (pos : V → V → Prop) (x : List V × V) : V × V :=
  let a := x.1.getLastD x.2
  if pos a x.2 then (a, x.2) else (x.2, a)

open Classical in
/-- The way back from the lower end of a crossing to the start of the path. -/
noncomputable def upTrack (pos : V → V → Prop) (x : List V × V) : List V :=
  if pos (x.1.getLastD x.2) x.2 then x.1.reverse else x.2 :: x.1.reverse

variable {pos : V → V → Prop} {pre : List V} {a b : V}

/-- A crossing upwards. -/
theorem upEdge_of_pos (h : pre.getLast? = some a) (hp : pos a b) :
    upEdge pos (pre, b) = (a, b) ∧ upTrack pos (pre, b) = pre.reverse := by
  simp [upEdge, upTrack, List.getLastD_eq_getLast?, h, hp]

/-- A crossing downwards. -/
theorem upEdge_of_not_pos (h : pre.getLast? = some a) (hp : ¬ pos a b) :
    upEdge pos (pre, b) = (b, a) ∧ upTrack pos (pre, b) = b :: pre.reverse := by
  simp [upEdge, upTrack, List.getLastD_eq_getLast?, h, hp]

/-- A marked step and back. -/
theorem moves_back_edge (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b) (hab : X a b) :
    MovesWithin F 2 [a, b, a] [a] :=
  (MovesWithin.of_move (PathMove.face [] [] a b a (hX.rot (hedge a b hab)))).trans
    (MovesWithin.of_move (PathMove.repeated [] [] a))

/-- The way back is a track. -/
theorem isTrack_upTrack (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b) {B : ℕ} {v : V}
    (h₀ : pre.head? = some v) (h₁ : pre.getLast? = some a)
    (hc : pre.IsChain fun x y => F x x y) (hl : pre.length ≤ B) (hab : X a b) :
    IsTrack F (B + 1) (upTrack pos (pre, b)) (upEdge pos (pre, b)).1 v := by
  have hback : IsTrack F B pre.reverse a v :=
    ⟨by rw [List.head?_reverse, h₁], by rw [List.getLast?_reverse, h₀],
      List.isChain_reverse.2 (hc.imp fun x y e => (IsWalkMap.track_step hX.isFaceRel e).symm),
      by rwa [List.length_reverse]⟩
  by_cases hp : pos a b
  · obtain ⟨e₁, e₂⟩ := upEdge_of_pos h₁ hp
    rw [e₁, e₂]
    exact hback.mono (Nat.le_succ B)
  · obtain ⟨e₁, e₂⟩ := upEdge_of_not_pos h₁ hp
    rw [e₁, e₂]
    refine ⟨rfl, by rw [List.getLast?_cons, hback.last]; rfl,
      List.isChain_cons.2 ⟨fun y hy => ?_, hback.chain⟩, by simpa using hl⟩
    rw [hback.head, Option.mem_def, Option.some.injEq] at hy
    exact hy ▸ (IsWalkMap.track_step hX.isFaceRel (hedge a b hab)).symm

end LowDimensionalTopology.Tower

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} {V : Type*} {F : V → V → V → Prop} {X : V → V → Prop}
  {pos : V → V → Prop} {L A : ℕ} {f : C.Vertex → V} {π : C.Vertex → C.Vertex → List V}

/-- The walk of a dart. -/
def dartWalk (π : C.Vertex → C.Vertex → List V) (d : Fin C.size) : List V :=
  π (C.vertexOf d) (C.vertexOf (C.flip d))

/-- The number of crossings of the walk of a dart. -/
noncomputable def crossCount (X : V → V → Prop) (π : C.Vertex → C.Vertex → List V)
    (d : Fin C.size) : ℕ :=
  (cuts X (dartWalk π d)).length

/-- The crossing of a point. -/
noncomputable def walkCrossing (p : Point (crossCount X π)) : List V × V :=
  (cuts X (dartWalk π p.1))[p.2.1]'p.2.2

/-- The vertices on the first `k` darts of a rim. -/
def rimVertices (d : Fin C.size) (k : ℕ) : List C.Vertex :=
  (List.range (k + 1)).map fun j => C.vertexOf (C.next^[j] d)

/-- The rim goes on at the head of a dart. -/
theorem vertexOf_next (d : Fin C.size) : C.vertexOf (C.next d) = C.vertexOf (C.flip d) :=
  (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl) :
    C.vertexSetoid (C.flip d) (C.next d))).symm

/-- The ends of a dart span a face with any vertex of its cell. -/
theorem cellFill_dart (d : Fin C.size) :
    C.CellFill (C.vertexOf d) (C.vertexOf d) (C.vertexOf (C.flip d)) :=
  ⟨d, vertexOf_mem_cellVertices (Setoid.refl' _ _), vertexOf_mem_cellVertices (Setoid.refl' _ _),
    vertexOf_flip_mem_cellVertices (Setoid.refl' _ _)⟩

/-- A rim is short. -/
theorem minimalPeriod_next_le (d : Fin C.size) : minimalPeriod C.next d ≤ C.size := by
  have := Finset.card_le_card_of_injOn (fun k => C.next^[k] d)
    (s := Finset.range (minimalPeriod C.next d)) (t := Finset.univ) (by simp)
    (fun i hi j hj e => iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) e)
  simpa using this

variable (hπ : IsWalkMap C.CellFill F L A f π)
include hπ

/-- The walk of a dart goes along edges between its images. -/
theorem dartWalk_spec (d : Fin C.size) :
    (dartWalk π d).head? = some (f (C.vertexOf d)) ∧
      (dartWalk π d).getLast? = some (f (C.vertexOf (C.flip d))) ∧
      (dartWalk π d).IsChain (fun x y => F x x y) ∧ (dartWalk π d).length ≤ L + 1 :=
  ⟨(hπ.ends _ _).1, (hπ.ends _ _).2, hπ.walk _ _ (cellFill_dart d)⟩

/-- A point is a crossing of the walk of its dart. -/
theorem crossing_spec (p : Point (crossCount X π)) :
    ∃ pre a v, (walkCrossing p).1 = pre ∧ pre.getLast? = some a ∧ X a (walkCrossing p).2 ∧
      dartWalk π p.1 = pre ++ (walkCrossing p).2 :: v ∧ pre.head? = some (f (C.vertexOf p.1)) ∧
      pre.IsChain (fun x y => F x x y) ∧ pre.length ≤ L + 1 ∧ (cuts X pre).length = p.2.1 := by
  obtain ⟨u, a, v, e₁, e₂, e₃, e₄⟩ :=
    exists_split_of_cuts (List.getElem?_eq_getElem (l := cuts X (dartWalk π p.1)) p.2.2)
  obtain ⟨h₀, -, hc, hl⟩ := dartWalk_spec hπ p.1
  have e₂' : dartWalk π p.1 = (u ++ [a]) ++ (walkCrossing p).2 :: v := by
    simpa [walkCrossing] using e₂
  rw [e₂'] at hc hl h₀
  refine ⟨u ++ [a], a, v, e₁, by simp, e₃, e₂', ?_, (List.isChain_append.1 hc).1, ?_, e₄⟩
  · rw [List.head?_append] at h₀
    cases u <;> simpa using h₀
  · simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
    omega

/-- The walk round one more dart. -/
theorem walkImage_rimVertices_succ (d : Fin C.size) (k : ℕ) :
    walkImage f π (rimVertices d (k + 1)) =
      walkImage f π (rimVertices d k) ++ (dartWalk π (C.next^[k] d)).tail := by
  obtain ⟨t, ht⟩ : ∃ t, rimVertices d k = t ++ [C.vertexOf (C.next^[k] d)] :=
    ⟨_, by rw [rimVertices, List.range_succ, List.map_append]; rfl⟩
  have e : rimVertices d (k + 1) = t ++ C.vertexOf (C.next^[k] d) ::
      [C.vertexOf (C.flip (C.next^[k] d))] := by
    rw [rimVertices, List.range_succ, List.map_append, show (List.range (k + 1)).map _ = _ from ht]
    simp [iterate_succ_apply', ← vertexOf_next]
  rw [e, ht, hπ.walkImage_append]
  simp [walkImage, dartWalk]

/-- The walk along a rim ends at the image of the last vertex. -/
theorem exists_walkImage_rimVertices (d : Fin C.size) (k : ℕ) :
    ∃ U, walkImage f π (rimVertices d k) = U ++ [f (C.vertexOf (C.next^[k] d))] := by
  obtain ⟨t, ht⟩ : ∃ t, rimVertices d k = t ++ [C.vertexOf (C.next^[k] d)] :=
    ⟨_, by rw [rimVertices, List.range_succ, List.map_append]; rfl⟩
  exact exists_eq_concat (ht ▸ hπ.getLast?_walkImage t _)

/-- The crossings along a rim, dart by dart. -/
theorem cuts_rimVertices (d : Fin C.size) (k : ℕ) :
    (cuts X (walkImage f π (rimVertices d k))).length =
        ∑ j ∈ Finset.range k, crossCount X π (C.next^[j] d) ∧
      ∀ j < k, ∀ (i : ℕ) (x : List V × V), (cuts X (dartWalk π (C.next^[j] d)))[i]? = some x →
        (cuts X (walkImage f π (rimVertices d k)))[(∑ l ∈ Finset.range j,
            crossCount X π (C.next^[l] d)) + i]? =
          some ((walkImage f π (rimVertices d j)).dropLast ++ x.1, x.2) := by
  induction k with
  | zero => exact ⟨by simp [rimVertices, walkImage, cuts], fun j hj => absurd hj (by omega)⟩
  | succ k ih =>
    obtain ⟨U, hU⟩ := exists_walkImage_rimVertices hπ d k
    obtain ⟨W, hW⟩ := exists_eq_cons (dartWalk_spec hπ (C.next^[k] d)).1
    have hstep : cuts X (walkImage f π (rimVertices d (k + 1))) =
        cuts X (walkImage f π (rimVertices d k)) ++
          (cuts X (dartWalk π (C.next^[k] d))).map fun p => (U ++ p.1, p.2) := by
      rw [walkImage_rimVertices_succ hπ, hU, hW, List.tail_cons, List.append_assoc,
        List.singleton_append, cuts_append]
    refine ⟨by rw [hstep, List.length_append, List.length_map, ih.1, Finset.sum_range_succ]; rfl,
      fun j hj i x hx => ?_⟩
    have hi : i < crossCount X π (C.next^[j] d) := (List.getElem?_eq_some_iff.1 hx).1
    rw [hstep]
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hlt | rfl
    · rw [List.getElem?_append_left]
      · exact ih.2 j hlt i x hx
      · rw [ih.1]
        have := Finset.sum_le_sum_of_subset (f := fun l => crossCount X π (C.next^[l] d))
          (Finset.range_mono (show j + 1 ≤ k by omega))
        rw [Finset.sum_range_succ] at this
        omega
    · rw [List.getElem?_append_right (by rw [ih.1]; omega), ih.1, Nat.add_sub_cancel_left,
        List.getElem?_map, hx, hU, List.dropLast_concat]
      rfl

/-- The part of a rim up to a dart is within few moves of the walk between its ends. -/
theorem moves_rimVertices (d : Fin C.size) (k : ℕ) :
    MovesWithin F ((k + 1) * A) (walkImage f π (rimVertices d k))
      (π (C.vertexOf d) (C.vertexOf (C.next^[k] d))) := by
  have := hπ.movesWithin (MovesWithin.of_filled (cellFill_of_mem d) (l := rimVertices d k)
    (u := C.vertexOf d) (v := C.vertexOf (C.next^[k] d)) (fun x hx => ?_) ?_ ?_)
  · simpa [rimVertices, walkImage] using this
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact vertexOf_mem_cellVertices (cellSetoid_of_sameRegion (sameRegion_iterate_next j d))
  · simp [rimVertices, List.range_succ_eq_map]
  · simp [rimVertices, List.range_succ]

variable (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b)
  (hrev : ∀ a b, π b a = (π a b).reverse)
include hX hedge hrev

/-- The walk in the surface under a chord, from the moves along the rim. -/
theorem isShortcut_of_chord
    (hswap : ∀ a b, X a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p q, IsSlide F X p q → (pos p.1 p.2 ↔ pos q.1 q.2)) {v₀ vp vq : C.Vertex}
    (hcell : C.CellFill vp v₀ vq) {pre pre' Lw Rw : List V} {a b c e : V} {k T : ℕ}
    (h₀ : pre.head? = some (f vp)) (h₁ : pre.getLast? = some a)
    (hc : pre.IsChain fun x y => F x x y) (hl : pre.length ≤ L + 1)
    (h₀' : pre'.head? = some (f vq)) (h₁' : pre'.getLast? = some c)
    (hq : SlideWalk F X (a, b) (e, c) k Lw Rw)
    (hmoves : MovesWithin F T (π v₀ vp ++ pre.tail ++ Lw) (π v₀ vq ++ pre'.tail ++ [e])) :
    (pos a b ↔ ¬ pos c e) ∧
      IsShortcut F (IsSlide F X) Prod.fst (T + A + 3 * k + 4 * L + 14)
        (upTrack pos (pre, b) ++ (π vp vq ++ (upTrack pos (pre', e)).reverse))
        (upEdge pos (pre, b)) (upEdge pos (pre', e)) := by
  obtain ⟨hab, hec⟩ := hq.cross
  have hpos : pos a b ↔ ¬ pos c e := by
    have key : ∀ {p q : V × V} {k : ℕ} {L R : List V}, SlideWalk F X p q k L R →
        (pos p.1 p.2 ↔ pos q.1 q.2) := fun h => by
      induction h with
      | single => exact Iff.rfl
      | cons hs _ ih => exact (hside _ _ hs).trans ih
    exact (key hq).trans (hswap c e (hX.symm hec))
  refine ⟨hpos, ?_⟩
  have hcF : C.CellFill vp vp v₀ ∧ C.CellFill v₀ v₀ vp :=
    ⟨isFaceRel_cellFill.dup hcell, isFaceRel_cellFill.dup (isFaceRel_cellFill.swap hcell)⟩
  obtain ⟨p, hp⟩ := exists_eq_cons (hπ.ends v₀ vq).1
  obtain ⟨t, ht⟩ := exists_eq_cons h₀
  obtain ⟨t', ht'⟩ := exists_eq_cons h₀'
  subst ht ht'
  simp only [List.tail_cons] at hmoves
  -- the track from the base to the crossing
  have hW : IsTrack F (2 * L + 2) (π v₀ vp ++ t) (f v₀) a := by
    obtain ⟨hc₁, hl₁⟩ := hπ.walk v₀ vp hcF.2
    have hchain : (π v₀ vp ++ t).IsChain fun x y => F x x y := by
      obtain ⟨w, hw⟩ := exists_eq_concat (hπ.ends v₀ vp).2
      rw [hw, List.append_assoc, List.singleton_append]
      exact List.isChain_split.2 ⟨hw ▸ hc₁, hc⟩
    refine ⟨?_, ?_, hchain.imp fun x y h => IsWalkMap.track_step hX.isFaceRel h, ?_⟩
    · rw [List.head?_append, (hπ.ends v₀ vp).1]
      rfl
    · rw [List.getLast?_append, (hπ.ends v₀ vp).2]
      rcases t with _ | ⟨y, t⟩
      · simpa using h₁
      · rw [List.getLast?_cons_cons] at h₁
        rw [h₁]
        rfl
    · simp only [List.length_append, List.length_cons] at hl ⊢
      omega
  have hLw : MovesWithin F (T + A + 4 * L + 8) Lw
      ((f vp :: t).reverse ++ (π vp vq ++ ((f vq :: t') ++ [e]))) := by
    obtain ⟨lw, hlw⟩ := exists_eq_cons hq.ends.1
    have e₁ : MovesWithin F 1 Lw ([a] ++ Lw) := by
      rw [hlw]
      exact (MovesWithin.of_move (show PathMove F (a :: a :: lw) (a :: lw) from
        .repeated [] lw a)).symm
    have e₂ := (hW.moves_reverse_append.symm).append_right Lw
    have e₃ := hmoves.append_left (π v₀ vp ++ t).reverse
    have e₄ : MovesWithin F (1 + A)
        (t.reverse ++ (π vp v₀ ++ (π v₀ vq ++ (t' ++ [e]))))
        (t.reverse ++ (π vp vq ++ (t' ++ [e]))) := by
      have h₁ := (MovesWithin.repeat_join (F := F) (hπ.ends vp v₀).2 p).symm
      have h₂ := hπ.face vp v₀ vq hcell
      rw [hp] at h₂ ⊢
      simp only [List.tail_cons] at h₂
      simpa [List.append_assoc] using ((h₁.trans h₂).congr t.reverse (t' ++ [e]))
    have e₅ : MovesWithin F 2 (t.reverse ++ (π vp vq ++ (t' ++ [e])))
        ((f vp :: t).reverse ++ (π vp vq ++ ((f vq :: t') ++ [e]))) := by
      obtain ⟨p', hp'⟩ := exists_eq_cons (hπ.ends vp vq).1
      have h₁ := (MovesWithin.repeat_join (F := F) (hπ.ends vp vq).2 (t' ++ [e])).append_left
        t.reverse
      have h₂ : MovesWithin F 1 (t.reverse ++ (π vp vq ++ (f vq :: (t' ++ [e]))))
          (t.reverse ++ (f vp :: π vp vq ++ (f vq :: (t' ++ [e])))) := by
        rw [hp']
        exact (MovesWithin.of_move (by
          simpa using PathMove.repeated (F := F) t.reverse (p' ++ f vq :: (t' ++ [e])) (f vp))).symm
      simpa [List.append_assoc] using h₁.trans h₂
    rw [List.append_assoc] at e₂
    simp only [List.reverse_append, ← hrev, List.append_assoc] at e₂ e₃
    exact ((((e₁.trans e₂).trans e₃).trans e₄).trans e₅).mono (by omega)
  obtain ⟨l, hl₀, hl₁, hlc, hllen, hlL, hlR⟩ := hq.exists_chain
  by_cases hab' : pos a b
  · obtain ⟨r₁, τ₁⟩ := upEdge_of_pos (b := b) h₁ hab'
    obtain ⟨r₂, τ₂⟩ := upEdge_of_not_pos (b := e) h₁' (hpos.1 hab')
    rw [r₁, τ₁, r₂, τ₂]
    exact ⟨l, hl₀, hl₁, hlc, by omega, hlL ▸ (by simpa using hLw.mono (by omega))⟩
  · obtain ⟨r₁, τ₁⟩ := upEdge_of_not_pos (b := b) h₁ hab'
    obtain ⟨r₂, τ₂⟩ := upEdge_of_pos (b := e) h₁' (not_not.1 fun h => hab' (hpos.2 h))
    rw [r₁, τ₁, r₂, τ₂]
    refine ⟨l.map Prod.swap, by rw [List.head?_map, hl₀]; rfl, by rw [List.getLast?_map, hl₁]; rfl,
      (List.isChain_map _).2 (hlc.imp fun _ _ h => hX.slide_swap h),
      by simp only [List.length_map]; omega, ?_⟩
    rw [List.map_map, show Prod.fst ∘ Prod.swap = (Prod.snd : V × V → V) from rfl, hlR]
    have e₁ := (hq.swap hX).moves_left hX hedge
    have e₂ := hLw.congr [b] [c]
    have e₃ : MovesWithin F 2 ((f vq :: t') ++ [e, c]) (f vq :: t') := by
      obtain ⟨w, hw⟩ := exists_eq_concat h₁'
      rw [hw]
      simpa using (moves_back_edge hX hedge (hX.symm hec)).append_left w
    have e₄ := e₃.append_left (b :: ((f vp :: t).reverse ++ π vp vq))
    simp only [Prod.fst_swap, List.cons_append, List.nil_append, List.append_assoc,
      List.reverse_reverse] at e₁ e₂ e₄ ⊢
    exact ((e₁.trans e₂).trans e₄).mono (by omega)

omit hπ hrev in
/-- The two crossings of one passage, seen from the two ends of the path. -/
theorem isShortcut_of_reversed (hswap : ∀ a b, X a b → (pos b a ↔ ¬ pos a b)) {u v : List V}
    {a b : V} (hab : X a b) (hw : (u ++ a :: b :: v).IsChain fun x y => F x x y)
    (hlen : (u ++ a :: b :: v).length ≤ L + 1) :
    IsShortcut F (IsSlide F X) Prod.fst (4 * L + 12)
      (upTrack pos (u ++ [a], b) ++
        ((u ++ a :: b :: v) ++ (upTrack pos (v.reverse ++ [b], a)).reverse))
      (upEdge pos (u ++ [a], b)) (upEdge pos (v.reverse ++ [b], a)) := by
  have hlast : (u ++ [a]).getLast? = some a ∧ (v.reverse ++ [b]).getLast? = some b := by simp
  have hlen' : u.length + (v.length + 2) ≤ L + 1 := by simpa using hlen
  have hsplit := List.isChain_split.1 hw
  obtain ⟨z, hz⟩ : ∃ z, (b :: v).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
  obtain ⟨z', hz'⟩ : ∃ z, (u ++ [a]).head? = some z := ⟨_, List.head?_eq_some_head (by simp)⟩
  have hu : MovesWithin F (2 * L + 2) ((u ++ [a]).reverse ++ (u ++ [a])) [a] :=
    (IsTrack.mk hz' hlast.1 (hsplit.1.imp fun x y h => IsWalkMap.track_step hX.isFaceRel h)
      le_rfl).moves_reverse_append.mono
      (by simp only [List.length_append, List.length_singleton]; omega)
  have hv : MovesWithin F (2 * L + 2) ((b :: v) ++ (b :: v).reverse) [b] :=
    (IsTrack.mk (a := b) rfl hz ((List.IsChain.of_cons hsplit.2).imp fun x y h =>
      IsWalkMap.track_step hX.isFaceRel h) le_rfl).moves_append_reverse.mono
      (by simp only [List.length_cons]; omega)
  by_cases hp : pos a b
  · obtain ⟨r₁, τ₁⟩ := upEdge_of_pos (b := b) hlast.1 hp
    obtain ⟨r₂, τ₂⟩ := upEdge_of_not_pos (b := a) hlast.2 (fun h => (hswap a b hab).1 h hp)
    rw [r₁, τ₁, r₂, τ₂]
    refine ⟨[(a, b)], rfl, rfl, List.isChain_singleton _, by simp, ?_⟩
    have e₁ := hu.append_right ((b :: v) ++ (b :: v).reverse ++ [a])
    have e₂ := hv.congr [a] [a]
    have e₃ := moves_back_edge hX hedge hab
    simp only [List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_reverse, List.reverse_nil, List.nil_append, List.cons_append,
      List.append_assoc] at e₁ e₂ e₃ ⊢
    exact (((e₁.trans e₂).trans e₃).symm).mono (by omega)
  · obtain ⟨r₁, τ₁⟩ := upEdge_of_not_pos (b := b) hlast.1 hp
    obtain ⟨r₂, τ₂⟩ := upEdge_of_pos (b := a) hlast.2 ((hswap a b hab).2 hp)
    rw [r₁, τ₁, r₂, τ₂]
    refine ⟨[(b, a)], rfl, rfl, List.isChain_singleton _, by simp, ?_⟩
    have e₁ := (hu.append_right ((b :: v) ++ (b :: v).reverse)).append_left [b]
    have e₂ := hv.append_left [b, a]
    have e₃ := moves_back_edge hX hedge (hX.symm hab)
    simp only [List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_reverse, List.reverse_nil, List.nil_append, List.cons_append,
      List.append_assoc] at e₁ e₂ e₃ ⊢
    exact (((e₁.trans e₂).trans e₃).symm).mono (by omega)

omit hX hedge hrev in
/-- Shortcuts in one cell follow one another. -/
theorem isShortcut_join {α : Type*} {R : α → α → Prop} {p : α → V} {u v w : α}
    {t₁ t₂ t₃ : List V} {v₁ v₂ v₃ : C.Vertex} {B₁ B₂ Bt : ℕ}
    (h₁ : IsShortcut F R p B₁ (t₁ ++ (π v₁ v₂ ++ t₂.reverse)) u v)
    (h₂ : IsShortcut F R p B₂ (t₂ ++ (π v₂ v₃ ++ t₃.reverse)) v w)
    (ht : IsTrack F Bt t₂ (p v) (f v₂)) (hcell : C.CellFill v₁ v₂ v₃) :
    IsShortcut F R p (B₁ + B₂ + 2 * Bt + A + 3) (t₁ ++ (π v₁ v₃ ++ t₃.reverse)) u w := by
  obtain ⟨l₁, hu, hv, hl₁, hlen₁, hm₁⟩ := h₁
  obtain ⟨l₂, hv', hw, hl₂, hlen₂, hm₂⟩ := h₂
  obtain ⟨r, rfl⟩ := exists_eq_cons hv'
  refine ⟨l₁ ++ r, by rw [List.head?_append, hu]; rfl, ?_, ?_, ?_, ?_⟩
  · rcases r with _ | ⟨y, r⟩
    · simpa using hv.trans (by simpa using hw)
    · rw [List.getLast?_cons_cons] at hw
      rw [List.getLast?_append, hw]
      rfl
  · obtain ⟨x, rfl⟩ := exists_eq_concat hv
    rw [List.append_assoc, List.singleton_append]
    exact List.isChain_split.2 ⟨hl₁, hl₂⟩
  · simp only [List.length_append, List.length_cons] at hlen₂ ⊢
    omega
  · obtain ⟨P, hP⟩ := exists_eq_cons (hπ.ends v₂ v₃).1
    have e₀ : MovesWithin F 1 ((l₁ ++ r).map p) (l₁.map p ++ (v :: r).map p) := by
      simpa using MovesWithin.repeat_join (F := F) (w := l₁.map p) (b := p v)
        (by rw [List.getLast?_map, hv]; rfl) (r.map p)
    have e₁ := (hm₁.append_right ((v :: r).map p)).trans
      (hm₂.append_left (t₁ ++ (π v₁ v₂ ++ t₂.reverse)))
    have e₂ := ht.moves_reverse_append.congr (t₁ ++ π v₁ v₂) (π v₂ v₃ ++ t₃.reverse)
    have e₃ : MovesWithin F 2 (π v₁ v₂ ++ f v₂ :: π v₂ v₃) (π v₁ v₂ ++ P) := by
      rw [hP]
      exact (MovesWithin.of_move (PathMove.repeated (F := F) (π v₁ v₂) P (f v₂))).trans
        (MovesWithin.repeat_join (hπ.ends v₁ v₂).2 P).symm
    have e₄ := hπ.face v₁ v₂ v₃ hcell
    rw [hP, List.tail_cons] at e₄
    have e₅ := (e₃.trans e₄).congr t₁ t₃.reverse
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂ e₅ ⊢
    exact (((e₀.trans e₁).trans e₂).trans e₅).mono (by omega)

omit hX hedge hrev in
/-- The crossing of a passage from the two darts of opposite walks. -/
theorem crossing_reversed (hsymm : ∀ a b, X a b → X b a) {p q : Point (crossCount X π)}
    (hw : dartWalk π q.1 = (dartWalk π p.1).reverse)
    (hi : q.2.1 = crossCount X π p.1 - 1 - p.2.1) :
    ∃ u a b v, walkCrossing p = (u ++ [a], b) ∧ walkCrossing q = (v.reverse ++ [b], a) ∧ X a b ∧
      dartWalk π p.1 = u ++ a :: b :: v := by
  obtain ⟨pre, a, v, e₁, e₂, e₃, e₄, -, -, -, e₅⟩ := crossing_spec hπ p
  obtain ⟨u, rfl⟩ := exists_eq_concat e₂
  refine ⟨u, a, (walkCrossing p).2, v, Prod.ext e₁ rfl, ?_, e₃, by simpa using e₄⟩
  have h := getElem?_cuts_reverse hsymm (u := u) (v := v) e₃
  rw [e₅, show u ++ a :: (walkCrossing p).2 :: v = dartWalk π p.1 by simpa using e₄.symm, ← hw] at h
  obtain ⟨_, h'⟩ := List.getElem?_eq_some_iff.1 h
  show (cuts X (dartWalk π q.1))[q.2.1]'q.2.2 = _
  simp only [hi]
  exact h'

omit hX hedge hrev in
/-- A point of a rim has its number among the crossings along the rim. -/
theorem cuts_rimVertices_point {d : Fin C.size} {p : Point (crossCount X π)}
    (h : C.SameRegion d p.1) :
    (cuts X (walkImage f π (rimVertices d (minimalPeriod C.next d))))[(∑ l ∈
        Finset.range (dartDist d p.1), crossCount X π (C.next^[l] d)) + p.2.1]? =
      some ((walkImage f π (rimVertices d (dartDist d p.1))).dropLast ++ (walkCrossing p).1,
        (walkCrossing p).2) := by
  obtain ⟨e, i⟩ := p
  obtain ⟨hk, he⟩ := dartDist_spec h
  generalize dartDist d e = k at hk he ⊢
  subst he
  exact (cuts_rimVertices hπ d (minimalPeriod C.next d)).2 k hk i _
    (List.getElem?_eq_getElem (l := cuts X (dartWalk π (C.next^[k] d))) i.2)

end NormalSurfaces.Knottedness.PatternedComplex
