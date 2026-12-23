/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.BandModelGeometry
import Canon.Lemmas.Surface.BandModelType
import Canon.Lemmas.Surface.TypeUnion
import Canon.Lemmas.Surface.UnionBand

/-!
# The unit disc with crossed bands and lone bands

A model of the compact orientable surface of genus `g` with `n + 1` boundary circles, inside the
model `Surface.BandModel.carrier (g + n)` of `Canon/Lemmas/Surface/BandModel.lean`: the unit disc
with both bands of the first `g` handles and only the band `H` of the last `n` handles.  A handle
with a single band is called *lone*.

A lone band cuts a small circle off the boundary: the inner side of the band and the arcs `1`,
`2`, `3` of its handle (`Surface.BandModel.holeChain`).  The remaining boundary circle runs
through the eight arcs `Surface.BandModel.handleChain` of each full handle and through the outer
side of the band and the arcs `5`, `6`, `7` of each lone handle
(`Surface.BandModel.outerChain`).

The bands are added one at a time, first the full handles
(`Surface.BandModel.isMarked_union_handle`), then the lone bands
(`Surface.IsMarked.union_band`); a boundary circle that is cut off stays a boundary circle when
further bands are attached away from it.

## Main definitions

* `Surface.BandModel.loneBand g n`: the `2 g + n` bands.
* `Surface.BandModel.loneCarrier g n`: the model.
* `Surface.BandModel.holeChain`, `Surface.BandModel.outerChain g n`: its `n + 1` boundary
  circles, as chains of arcs.

## Main statements

* `Surface.BandModel.isMarked_loneCarrier_outerChain`,
  `Surface.BandModel.isMarked_loneCarrier_holeChain`: the model has type `(g, n + 1, 0)` and each
  of the `n + 1` chains is a closed chain of points at which it is not planar.
* `Surface.BandModel.disjoint_holeChain_outerChain`,
  `Surface.BandModel.disjoint_holeChain_holeChain`: the `n + 1` circles are pairwise disjoint.
* `Surface.BandModel.injective_loneBand`, `Surface.BandModel.range_loneBand_inter_range_disc`,
  `Surface.BandModel.disjoint_range_loneBand`, `Surface.BandModel.isPathConnected_loneCarrier`:
  the model is a disc with pairwise disjoint embedded bands, each meeting the disc in two sides.
-/

open Set Function Metric

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A marked circle of a piece `A` is a marked circle of `A ∪ B`, for `B` closed and disjoint from
the circle, once the type of the union is known. -/
theorem IsMarked.union_of_disjoint {A B : Set X} {l : List C(unitInterval, X)} {g n g' n' : ℕ}
    (hA : IsMarked A l g n) (hB : IsClosed B) (hT : IsOfType ↥(A ∪ B) g' (n' + 1) 0)
    (hd : Disjoint (⋃ d ∈ l, range d) B) : IsMarked (A ∪ B) l g' n' where
  isOfType := hT
  isClosedChain := hA.isClosedChain
  subset c hc := (hA.subset c hc).trans subset_union_left
  not_isPlanarAt a ha := by
    have haA : (a : X) ∈ A := by
      have ha' := ha
      simp only [mem_iUnion, exists_prop] at ha'
      obtain ⟨d, hd', hx⟩ := ha'
      exact hA.subset d hd' hx
    have haB : (a : X) ∉ B := fun h => disjoint_left.1 hd ha h
    exact fun h => hA.not_isPlanarAt ⟨a, haA⟩ ha ((isPlanarAt_union_iff hB haA haB).1 h)

namespace BandModel

/-! ### Definitions -/

/-- The bands of the disc with `g` full handles and `n` lone bands: the bands `V` and `H` of the
first `g` handles and the band `H` of the last `n` handles of the model of genus `g + n`. -/
def loneBand (g n : ℕ) :
    (Fin g ⊕ Fin g) ⊕ Fin n → C(unitInterval × unitInterval, ℂ × ℝ) :=
  Sum.elim
    (Sum.elim (fun j => bandV (g + n) (Fin.castAdd n j))
      fun j => bandH (g + n) (Fin.castAdd n j))
    fun j => bandH (g + n) (Fin.natAdd g j)

/-- The model: the unit disc with `2 g` crossed bands and `n` lone bands. -/
def loneCarrier (g n : ℕ) : Set (ℂ × ℝ) := range disc ∪ ⋃ x, range (loneBand g n x)

/-- The small boundary circle cut off by the band `H` of the handle `i`, when the handle has no
band `V`: the arcs `1`, `2`, `3` and the inner side of the band. -/
def holeChain (G : ℕ) (i : Fin G) : List C(unitInterval, ℂ × ℝ) :=
  [arc G i 1, arc G i 2, arc G i 3, (bandH G i).comp squareLeft]

/-- The part of the large boundary circle in a handle with the band `H` only: the outer side of
the band and the arcs `5`, `6`, `7`. -/
def loneChain (G : ℕ) (i : Fin G) : List C(unitInterval, ℂ × ℝ) :=
  [(bandH G i).comp squareRight, arc G i 5, arc G i 6, arc G i 7]

/-- The large boundary circle of the model, as a chain of `8 g + 4 n` arcs. -/
def outerChain (g n : ℕ) : List C(unitInterval, ℂ × ℝ) :=
  ((List.finRange g).flatMap fun j => handleChain (g + n) (Fin.castAdd n j)) ++
    (List.finRange n).flatMap fun j => loneChain (g + n) (Fin.natAdd g j)

/-! ### Adding the bands one at a time -/

/-- The disc with both bands of the handles of the list `lf` and the band `H` of the handles of
the list `ll`. -/
def mixedCarrier (G : ℕ) (lf ll : List (Fin G)) : Set (ℂ × ℝ) :=
  partialCarrier G lf ∪ ⋃ i ∈ ll, range (bandH G i)

variable {G : ℕ}

/-- With no band `H` added, the carrier is the disc with both bands of the handles of `lf`. -/
theorem mixedCarrier_nil (lf : List (Fin G)) : mixedCarrier G lf [] = partialCarrier G lf := by
  simp [mixedCarrier]

/-- Adding the handle `j` at the end of the list `ll` adds its band `H` to the carrier. -/
theorem mixedCarrier_concat (lf ll : List (Fin G)) (j : Fin G) :
    mixedCarrier G lf (ll ++ [j]) = mixedCarrier G lf ll ∪ range (bandH G j) := by
  ext x
  simp only [mixedCarrier, mem_union, mem_iUnion, List.mem_append, List.mem_singleton,
    exists_prop]
  constructor
  · rintro (h | ⟨i, hi | rfl, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨i, hi, h⟩)
    · exact Or.inr h
  · rintro ((h | ⟨i, hi, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨i, Or.inl hi, h⟩
    · exact Or.inr ⟨j, Or.inr rfl, h⟩

/-- The band `H j` meets the disc with the bands of other handles in its two sides. -/
theorem mixedCarrier_inter_range_bandH {lf ll : List (Fin G)} {j : Fin G} (hjf : j ∉ lf)
    (hjl : j ∉ ll) :
    mixedCarrier G lf ll ∩ range (bandH G j) = range (arc G j 0) ∪ range (arc G j 4) := by
  rw [mixedCarrier, union_inter_distrib_right,
    partialCarrier_inter_range_bandH (range_bandH_inter_range_disc G)
      (disjoint_range_bandH_bandV G) (fun i j h => disjoint_range_bandH G h) hjf]
  refine union_eq_left.2 ?_
  rintro x ⟨hx, hxj⟩
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  exact (disjoint_left.1 (disjoint_range_bandH G fun e : i = j => hjl (e ▸ hi)) hxi hxj).elim

/-- The full handles of a list are added one at a time, in front of further arcs `rest` of the
chain. -/
theorem isMarked_partialCarrier_append_rest (todo done : List (Fin G))
    (rest : List C(unitInterval, ℂ × ℝ)) (hnd : (done ++ todo).Nodup)
    (h : IsMarked (partialCarrier G done)
      (todo.flatMap (rawArcs G) ++ (rest ++ done.flatMap (handleChain G))) done.length 0) :
    IsMarked (partialCarrier G (done ++ todo)) (rest ++ (done ++ todo).flatMap (handleChain G))
      (done ++ todo).length 0 := by
  induction todo generalizing done with
  | nil => simpa using h
  | cons j todo ih =>
    have hj : j ∉ done := fun hj =>
      (List.nodup_append.1 hnd).2.2 j hj j List.mem_cons_self rfl
    have hstep := isMarked_union_handle j (rest := todo.flatMap (rawArcs G) ++
        (rest ++ done.flatMap (handleChain G))) (n := done.length)
      (by simpa [List.flatMap_cons, List.append_assoc] using h) (injective_bandH G j)
      (injective_bandV G j) (disjoint_range_bandH_bandV G j j)
      (partialCarrier_inter_range_bandH (range_bandH_inter_range_disc G)
        (disjoint_range_bandH_bandV G) (fun i j h => disjoint_range_bandH G h) hj)
      (partialCarrier_inter_range_bandV (range_bandV_inter_range_disc G)
        (disjoint_range_bandH_bandV G) (fun i j h => disjoint_range_bandV G h) hj)
    have key := ih (done ++ [j]) (by simpa using hnd) (by
      rw [partialCarrier_concat]
      simpa [List.flatMap_append, List.append_assoc] using hstep)
    simpa using key

/-- A lone band is attached to a piece `A` whose chain begins with the eight arcs of the handle
`j`: the band `H j` meets `A` in the arcs `0` and `4`.  The union has one more boundary circle:
the small circle `Surface.BandModel.holeChain` is cut off, and in the large circle the eight arcs
are replaced by the four arcs of `Surface.BandModel.loneChain`, at the end. -/
theorem isMarked_union_loneBand (j : Fin G) {A : Set (ℂ × ℝ)}
    {rest : List C(unitInterval, ℂ × ℝ)} {g n : ℕ}
    (hA : IsMarked A (rawArcs G j ++ rest) g n)
    (hAH : A ∩ range (bandH G j) = range (arc G j 0) ∪ range (arc G j 4)) :
    IsMarked (A ∪ range (bandH G j)) (rest ++ loneChain G j) g (n + 1) ∧
      IsMarked (A ∪ range (bandH G j)) (holeChain G j) g (n + 1) ∧
      Disjoint (⋃ d ∈ holeChain G j, range d) (⋃ d ∈ rest ++ loneChain G j, range d) := by
  have hB := isMarked_range_square (bandH G j) (injective_bandH G j)
  rw [bandH_comp_squareBottom, bandH_comp_squareTop] at hB
  have hA' : IsMarked A (arc G j 0 :: [arc G j 1, arc G j 2, arc G j 3] ++
      arc G j 4 :: (arc G j 5 :: arc G j 6 :: arc G j 7 :: rest)) g n := hA
  obtain ⟨h₁, h₂, h₃⟩ := hA'.union_band hB hAH
  have hl : ((arc G j 5 :: arc G j 6 :: arc G j 7 :: rest) ++
      [(bandH G j).comp squareRight]).rotate 3 = rest ++ loneChain G j := by
    simp [List.rotate_cons_succ, loneChain]
  have hU : (⋃ d ∈ rest ++ loneChain G j, range d) =
      ⋃ d ∈ (arc G j 5 :: arc G j 6 :: arc G j 7 :: rest) ++ [(bandH G j).comp squareRight],
        range d := by
    rw [← hl]
    simp only [List.mem_rotate]
  refine ⟨hl ▸ h₂.rotate 3, h₁, ?_⟩
  rw [hU]
  exact h₃

/-- The state of the model while the lone bands are attached: a piece `A` of type
`(g, n + 1, 0)` with the marked circle `l` and the small circles of the lone handles of the
list `holes`, all pairwise disjoint. -/
structure LoneState (A : Set (ℂ × ℝ)) (l : List C(unitInterval, ℂ × ℝ))
    (holes : List (Fin G)) (g n : ℕ) : Prop where
  outer : IsMarked A l g n
  hole : ∀ i ∈ holes, IsMarked A (holeChain G i) g n
  disjoint_outer : ∀ i ∈ holes,
    Disjoint (⋃ d ∈ holeChain G i, range d) (⋃ d ∈ l, range d)
  disjoint_hole : ∀ i ∈ holes, ∀ i' ∈ holes, i ≠ i' →
    Disjoint (⋃ d ∈ holeChain G i, range d) (⋃ d ∈ holeChain G i', range d)

/-- One more lone band: the small circles cut off before stay boundary circles, disjoint from
the new ones. -/
theorem LoneState.union_loneBand {A : Set (ℂ × ℝ)} {rest : List C(unitInterval, ℂ × ℝ)}
    {holes : List (Fin G)} {g n : ℕ} (j : Fin G)
    (h : LoneState A (rawArcs G j ++ rest) holes g n)
    (hAH : A ∩ range (bandH G j) = range (arc G j 0) ∪ range (arc G j 4)) :
    LoneState (A ∪ range (bandH G j)) (rest ++ loneChain G j) (holes ++ [j]) g (n + 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := isMarked_union_loneBand j h.outer hAH
  have hBc : IsClosed (range (bandH G j)) := (isCompact_range (bandH G j).continuous).isClosed
  -- the arcs `0` and `4` of the handle belong to the old chain
  have hsides :
      range (arc G j 0) ∪ range (arc G j 4) ⊆ ⋃ d ∈ rawArcs G j ++ rest, range d := by
    refine union_subset ?_ ?_
    · exact subset_iUnion₂ (s := fun d (_ : d ∈ rawArcs G j ++ rest) => range d) (arc G j 0)
        (by simp [rawArcs])
    · exact subset_iUnion₂ (s := fun d (_ : d ∈ rawArcs G j ++ rest) => range d) (arc G j 4)
        (by simp [rawArcs])
  -- an old small circle does not meet the new band
  have hB : ∀ i ∈ holes, Disjoint (⋃ d ∈ holeChain G i, range d) (range (bandH G j)) := by
    intro i hi
    rw [disjoint_left]
    intro x hx hxB
    have hxA : x ∈ A := by
      have hx' := hx
      simp only [mem_iUnion, exists_prop] at hx'
      obtain ⟨d, hd, hxd⟩ := hx'
      exact (h.hole i hi).subset d hd hxd
    exact disjoint_left.1 (h.disjoint_outer i hi) hx (hsides (hAH ▸ ⟨hxA, hxB⟩))
  -- the new circles lie in the old chain and the new band
  have hnew : ∀ d ∈ holeChain G j ++ (rest ++ loneChain G j),
      range d ⊆ (⋃ d ∈ rawArcs G j ++ rest, range d) ∪ range (bandH G j) := by
    intro d hd
    have hold : ∀ d' ∈ rawArcs G j ++ rest, range d' ⊆
        (⋃ d ∈ rawArcs G j ++ rest, range d) ∪ range (bandH G j) := fun d' hd' =>
      (subset_iUnion₂ (s := fun d (_ : d ∈ rawArcs G j ++ rest) => range d) d' hd').trans
        subset_union_left
    have hband : ∀ q : C(unitInterval, unitInterval × unitInterval),
        range ((bandH G j).comp q) ⊆
          (⋃ d ∈ rawArcs G j ++ rest, range d) ∪ range (bandH G j) := fun q => by
      rw [ContinuousMap.coe_comp]
      exact (range_comp_subset_range _ _).trans subset_union_right
    simp only [holeChain, loneChain, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hd
    rcases hd with (rfl | rfl | rfl | rfl) | hd | rfl | rfl | rfl | rfl
    · exact hold _ (by simp [rawArcs])
    · exact hold _ (by simp [rawArcs])
    · exact hold _ (by simp [rawArcs])
    · exact hband _
    · exact hold _ (List.mem_append_right _ hd)
    · exact hband _
    · exact hold _ (by simp [rawArcs])
    · exact hold _ (by simp [rawArcs])
    · exact hold _ (by simp [rawArcs])
  have hdisj : ∀ i ∈ holes, ∀ l : List C(unitInterval, ℂ × ℝ),
      (∀ d ∈ l, d ∈ holeChain G j ++ (rest ++ loneChain G j)) →
        Disjoint (⋃ d ∈ holeChain G i, range d) (⋃ d ∈ l, range d) := fun i hi l hl =>
    ((h.disjoint_outer i hi).union_right (hB i hi)).mono_right
      (iUnion₂_subset fun d hd => hnew d (hl d hd))
  refine ⟨h₁, ?_, ?_, ?_⟩
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact (h.hole i hi).union_of_disjoint hBc h₁.isOfType (hB i hi)
    · rw [List.mem_singleton.1 hi]
      exact h₂
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact hdisj i hi _ fun d hd => List.mem_append_right _ hd
    · rw [List.mem_singleton.1 hi]
      exact h₃
  · intro i hi i' hi' hne
    rcases List.mem_append.1 hi with hi | hi <;> rcases List.mem_append.1 hi' with hi' | hi'
    · exact h.disjoint_hole i hi i' hi' hne
    · rw [List.mem_singleton.1 hi']
      exact hdisj i hi _ fun d hd => List.mem_append_left _ hd
    · rw [List.mem_singleton.1 hi]
      exact (hdisj i' hi' _ fun d hd => List.mem_append_left _ hd).symm
    · exact absurd ((List.mem_singleton.1 hi).trans (List.mem_singleton.1 hi').symm) hne

/-- The lone bands of a list are added one at a time. -/
theorem LoneState.append (lf todo done : List (Fin G)) (rest : List C(unitInterval, ℂ × ℝ))
    (g : ℕ) (hnd : (done ++ todo).Nodup) (hlf : ∀ i ∈ done ++ todo, i ∉ lf)
    (h : LoneState (mixedCarrier G lf done)
      (todo.flatMap (rawArcs G) ++ (rest ++ done.flatMap (loneChain G))) done g done.length) :
    LoneState (mixedCarrier G lf (done ++ todo)) (rest ++ (done ++ todo).flatMap (loneChain G))
      (done ++ todo) g (done ++ todo).length := by
  induction todo generalizing done with
  | nil => simpa using h
  | cons j todo ih =>
    have hj : j ∉ done := fun hj =>
      (List.nodup_append.1 hnd).2.2 j hj j List.mem_cons_self rfl
    have hstep := LoneState.union_loneBand j (rest := todo.flatMap (rawArcs G) ++
        (rest ++ done.flatMap (loneChain G))) (n := done.length)
      (by simpa [List.flatMap_cons, List.append_assoc] using h)
      (mixedCarrier_inter_range_bandH (hlf j (by simp)) hj)
    have key := ih (done ++ [j]) (by simpa using hnd) (by simpa using hlf) (by
      rw [mixedCarrier_concat]
      simpa [List.flatMap_append, List.append_assoc] using hstep)
    simpa using key

/-! ### The type of the model -/

/-- The handles of the model of genus `g + n`: the first `g` and the last `n`. -/
theorem finRange_add (g n : ℕ) : List.finRange (g + n) =
    (List.finRange g).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd g) := by
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_id, List.ofFn_add]
  rfl

/-- The model is the disc with both bands of the first `g` handles and the band `H` of the last
`n` handles. -/
theorem mixedCarrier_eq_loneCarrier (g n : ℕ) :
    mixedCarrier (g + n) ((List.finRange g).map (Fin.castAdd n))
      ((List.finRange n).map (Fin.natAdd g)) = loneCarrier g n := by
  ext x
  simp only [mixedCarrier, partialCarrier, loneCarrier, mem_union, mem_iUnion, List.mem_map,
    List.mem_finRange, true_and, exists_prop]
  constructor
  · rintro ((h | ⟨_, ⟨j, rfl⟩, h | h⟩) | ⟨_, ⟨j, rfl⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Sum.inl (Sum.inr j), h⟩
    · exact Or.inr ⟨Sum.inl (Sum.inl j), h⟩
    · exact Or.inr ⟨Sum.inr j, h⟩
  · rintro (h | ⟨(j | j) | j, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨_, ⟨j, rfl⟩, Or.inr h⟩)
    · exact Or.inl (Or.inr ⟨_, ⟨j, rfl⟩, Or.inl h⟩)
    · exact Or.inr ⟨_, ⟨j, rfl⟩, h⟩

/-- The model with its `n + 1` boundary circles. -/
theorem loneState_loneCarrier {g n : ℕ} (hG : 0 < g + n) :
    LoneState (loneCarrier g n) (outerChain g n) ((List.finRange n).map (Fin.natAdd g)) g n := by
  set lf : List (Fin (g + n)) := (List.finRange g).map (Fin.castAdd n) with hlf
  set ll : List (Fin (g + n)) := (List.finRange n).map (Fin.natAdd g) with hll
  have hnd : (lf ++ ll).Nodup := by
    rw [← finRange_add]
    exact List.nodup_finRange _
  have hdisc : IsMarked (partialCarrier (g + n) [])
      (lf.flatMap (rawArcs (g + n)) ++ (ll.flatMap (rawArcs (g + n)) ++
        ([] : List (Fin (g + n))).flatMap (handleChain (g + n)))) 0 0 := by
    have h := isMarked_range_disc hG
    rw [finRange_add, List.flatMap_append] at h
    simpa [partialCarrier_nil] using h
  have h₁ := isMarked_partialCarrier_append_rest lf [] (ll.flatMap (rawArcs (g + n)))
    (by simpa using (List.nodup_append.1 hnd).1) hdisc
  have h₂ := LoneState.append lf ll [] (lf.flatMap (handleChain (g + n))) lf.length
    (by simpa using (List.nodup_append.1 hnd).2.1)
    (fun i hi hi' => (List.nodup_append.1 hnd).2.2 i hi' i (by simpa using hi) rfl)
    ⟨by simpa [mixedCarrier_nil] using h₁, by simp, by simp, by simp⟩
  have hlen : lf.length = g := by simp [hlf]
  have hlen' : ll.length = n := by simp [hll]
  have hchain : lf.flatMap (handleChain (g + n)) ++ ll.flatMap (loneChain (g + n)) =
      outerChain g n := by
    simp [hlf, hll, outerChain, List.flatMap_map]
  rw [List.nil_append, hlen, hlen', hchain, mixedCarrier_eq_loneCarrier] at h₂
  exact h₂

/-- **The type of the model.**  The unit disc with `2 g` crossed bands and `n` lone bands is a
marked piece of type `(g, n + 1, 0)` whose marked circle is the large boundary circle
`Surface.BandModel.outerChain g n`. -/
theorem isMarked_loneCarrier_outerChain {g n : ℕ} (hG : 0 < g + n) :
    IsMarked (loneCarrier g n) (outerChain g n) g n :=
  (loneState_loneCarrier hG).outer

/-- The small circle of each lone band is a boundary circle of the model. -/
theorem isMarked_loneCarrier_holeChain {g n : ℕ} (j : Fin n) :
    IsMarked (loneCarrier g n) (holeChain (g + n) (Fin.natAdd g j)) g n :=
  (loneState_loneCarrier (Nat.add_pos_right g j.pos)).hole _
    (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)

/-- The small circles of the model do not meet the large one. -/
theorem disjoint_holeChain_outerChain {g n : ℕ} (j : Fin n) :
    Disjoint (⋃ d ∈ holeChain (g + n) (Fin.natAdd g j), range d)
      (⋃ d ∈ outerChain g n, range d) :=
  (loneState_loneCarrier (Nat.add_pos_right g j.pos)).disjoint_outer _
    (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)

/-- The small circles of different lone bands do not meet. -/
theorem disjoint_holeChain_holeChain {g n : ℕ} {j j' : Fin n} (h : j ≠ j') :
    Disjoint (⋃ d ∈ holeChain (g + n) (Fin.natAdd g j), range d)
      (⋃ d ∈ holeChain (g + n) (Fin.natAdd g j'), range d) :=
  (loneState_loneCarrier (Nat.add_pos_right g j.pos)).disjoint_hole _
    (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩) _
    (List.mem_map.2 ⟨j', List.mem_finRange j', rfl⟩)
    fun e => h (Fin.natAdd_injective n g e)

/-! ### The bands of the model -/

/-- The bands of the model are embedded squares. -/
theorem injective_loneBand (g n : ℕ) (x : (Fin g ⊕ Fin g) ⊕ Fin n) :
    Injective (loneBand g n x) := by
  rcases x with (j | j) | j
  exacts [injective_bandV _ _, injective_bandH _ _, injective_bandH _ _]

/-- A band of the model meets the disc in its bottom and top sides. -/
theorem range_loneBand_inter_range_disc (g n : ℕ) (x : (Fin g ⊕ Fin g) ⊕ Fin n) :
    range (loneBand g n x) ∩ range disc = loneBand g n x '' {p | p.2 = 0 ∨ p.2 = 1} := by
  rcases x with (j | j) | j
  exacts [range_bandV_inter_range_disc _ _, range_bandH_inter_range_disc _ _,
    range_bandH_inter_range_disc _ _]

/-- Different bands of the model are disjoint. -/
theorem disjoint_range_loneBand (g n : ℕ) {x y : (Fin g ⊕ Fin g) ⊕ Fin n} (h : x ≠ y) :
    Disjoint (range (loneBand g n x)) (range (loneBand g n y)) := by
  have hne : ∀ (j : Fin g) (j' : Fin n), Fin.castAdd n j ≠ Fin.natAdd g j' := fun j j' e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    exact j.2.not_ge ((Nat.le_add_right _ _).trans_eq this.symm)
  rcases x with (j | j) | j <;> rcases y with (j' | j') | j'
  · exact disjoint_range_bandV _ fun e => h (by rw [Fin.castAdd_injective g n e])
  · exact (disjoint_range_bandH_bandV _ _ _).symm
  · exact (disjoint_range_bandH_bandV _ _ _).symm
  · exact disjoint_range_bandH_bandV _ _ _
  · exact disjoint_range_bandH _ fun e => h (by rw [Fin.castAdd_injective g n e])
  · exact disjoint_range_bandH _ (hne j j')
  · exact disjoint_range_bandH_bandV _ _ _
  · exact disjoint_range_bandH _ (hne j' j).symm
  · exact disjoint_range_bandH _ fun e => h (by rw [Fin.natAdd_injective n g e])

/-- The model is path connected. -/
theorem isPathConnected_loneCarrier (g n : ℕ) : IsPathConnected (loneCarrier g n) := by
  have hdisc : IsPathConnected (range disc) :=
    convex_range_disc.isPathConnected ⟨disc ⟨0, by simp⟩, mem_range_self _⟩
  have hI : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hband : ∀ x, IsPathConnected (range disc ∪ range (loneBand g n x)) := by
    intro x
    refine hdisc.union (isPathConnected_range (loneBand g n x).continuous) ?_
    have hmem : loneBand g n x (0, 0) ∈ range (loneBand g n x) ∩ range disc := by
      rw [range_loneBand_inter_range_disc]
      exact mem_image_of_mem _ (Or.inl rfl)
    exact ⟨_, hmem.2, hmem.1⟩
  refine ⟨disc ⟨0, by simp⟩, Or.inl (mem_range_self _), ?_⟩
  rintro y (hy | hy)
  · exact (hdisc.joinedIn _ (mem_range_self _) _ hy).mono subset_union_left
  · obtain ⟨x, hx⟩ := mem_iUnion.mp hy
    exact ((hband x).joinedIn _ (Or.inl (mem_range_self _)) _ (Or.inr hx)).mono
      (union_subset_union_right _ (subset_iUnion (fun x => range (loneBand g n x)) x))

end BandModel

end Surface
