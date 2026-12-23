import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationBranches

/-!
# The layers of the realisation of a closed diagram

A slice draws in its layer the vertical strands on both sides and the branches of its elementary
tangle; on the two lines bounding the layer it draws exactly the points of its ends. As the ends
of consecutive slices agree, what a closed diagram draws in a layer is drawn by the slice there.

## Main results

* `Canon.SlicedTangle.Slice.drawn_cases`, `Canon.SlicedTangle.Slice.exists_drawn_bottom`
* `Canon.SlicedTangle.exists_point_of_mem_layer`
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.SlicedTangle

open RibbonGraphExamples

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The point of the end with index `j` on the line at height `z`. -/
def endPoint (j : ℕ) (z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[(j : ℝ) + 1, 0, z]

namespace Generator

/-- The bottom points of the branches of an elementary tangle, with their colours. -/
theorem branches_bottom (l : ℝ) (g : Generator κ Coupon) :
    (∀ i, 0 ∈ Icc (g.branches l i).lo (g.branches l i).hi → ∃ j < g.src.length,
      (g.branches l i).pos 0 = l + ((j : ℝ) + 1) ∧ (g.branches l i).depth 0 = 0 ∧
      g.src[j]?.map Prod.fst = some (g.branches l i).orientedEnd.1) ∧
    ∀ j < g.src.length, ∃ i, 0 ∈ Icc (g.branches l i).lo (g.branches l i).hi ∧
      (g.branches l i).pos 0 = l + ((j : ℝ) + 1) ∧ (g.branches l i).depth 0 = 0 ∧
      g.src[j]?.map Prod.fst = some (g.branches l i).orientedEnd.1 := by
  cases g with
  | crossing a b o =>
    refine ⟨Fin.forall_fin_two.2 ⟨fun _ => ⟨0, ?_⟩, fun _ => ⟨1, ?_⟩⟩, fun j hj => ?_⟩
    · cases o <;> simp [-Option.map_eq_some_iff, Generator.branches, src,
          risingBranch, src, overDepth, swell]
    · cases o <;> simp [-Option.map_eq_some_iff, Generator.branches, src,
          risingBranch, src, overDepth, swell] <;> ring
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by simp [src] at hj; omega
      · exact ⟨(0 : Fin 2), by cases o <;>
          simp [-Option.map_eq_some_iff, Generator.branches, src, risingBranch,
            overDepth, swell]⟩
      · exact ⟨(1 : Fin 2), by cases o <;>
          simp [-Option.map_eq_some_iff, Generator.branches, src, risingBranch,
            overDepth, swell] <;> ring⟩
  | cup a =>
    refine ⟨Fin.forall_fin_two.2 ⟨fun h => ?_, fun h => ?_⟩, fun j hj => by simp [src] at hj⟩ <;>
      norm_num [Generator.branches] at h
  | cap a =>
    refine ⟨Fin.forall_fin_two.2 ⟨fun _ => ⟨0, ?_⟩, fun _ => ⟨1, ?_⟩⟩, fun j hj => ?_⟩
    · simp [-Option.map_eq_some_iff, Generator.branches, src, TangleEnd.flip, src, extremumParam,
          swell]
    · simp [-Option.map_eq_some_iff, Generator.branches, src, TangleEnd.flip, src, extremumParam,
          swell]; ring
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by simp [src] at hj; omega
      · exact ⟨(0 : Fin 2), by simp [-Option.map_eq_some_iff, Generator.branches, src,
            TangleEnd.flip, extremumParam, swell]⟩
      · exact ⟨(1 : Fin 2), by simp [-Option.map_eq_some_iff, Generator.branches, src,
            TangleEnd.flip, extremumParam, swell]; ring⟩
  | @coupon s t box =>
    refine ⟨Fin.addCases (fun j _ => ⟨j, j.isLt, ?_⟩) (fun j h => ?_),
      fun j hj => ⟨Fin.castAdd t.length (⟨j, hj⟩ : Fin s.length), ?_⟩⟩
    all_goals try replace hj : j < s.length := hj
    all_goals first
      | (simp [-Option.map_eq_some_iff, Generator.branches, src, lowerLeg, swell,
        *]; done)
      | norm_num [-Option.map_eq_some_iff, Generator.branches, src, TangleEnd.flip, upperLeg] at h

/-- The top points of the branches of an elementary tangle, with their colours. -/
theorem branches_top (l : ℝ) (g : Generator κ Coupon) :
    (∀ i, 1 ∈ Icc (g.branches l i).lo (g.branches l i).hi → ∃ j < g.tgt.length,
      (g.branches l i).pos 1 = l + ((j : ℝ) + 1) ∧ (g.branches l i).depth 1 = 0 ∧
      g.tgt[j]?.map Prod.fst = some (g.branches l i).orientedEnd.1) ∧
    ∀ j < g.tgt.length, ∃ i, 1 ∈ Icc (g.branches l i).lo (g.branches l i).hi ∧
      (g.branches l i).pos 1 = l + ((j : ℝ) + 1) ∧ (g.branches l i).depth 1 = 0 ∧
      g.tgt[j]?.map Prod.fst = some (g.branches l i).orientedEnd.1 := by
  have hd : overDepth 1 = 0 := by simp [overDepth, swell, mul_comm π 2]
  have hs : swell 1 = 1 := by norm_num [swell]
  cases g with
  | crossing a b o =>
    refine ⟨Fin.forall_fin_two.2 ⟨fun _ => ⟨1, ?_⟩, fun _ => ⟨0, ?_⟩⟩, fun j hj => ?_⟩
    · cases o <;> simp [-Option.map_eq_some_iff, Generator.branches, tgt,
          risingBranch, tgt, hd, hs] <;> ring
    · cases o <;> simp [-Option.map_eq_some_iff, Generator.branches, tgt,
          risingBranch, tgt, hd, hs]
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by simp [tgt] at hj; omega
      · exact ⟨(1 : Fin 2), by cases o <;> simp [-Option.map_eq_some_iff, Generator.branches, tgt,
            risingBranch, hd, hs]⟩
      · exact ⟨(0 : Fin 2), by cases o <;>
          simp [-Option.map_eq_some_iff, Generator.branches, tgt, risingBranch,
            hd, hs] <;> ring⟩
  | cup a =>
    refine ⟨Fin.forall_fin_two.2 ⟨fun _ => ⟨0, ?_⟩, fun _ => ⟨1, ?_⟩⟩, fun j hj => ?_⟩
    · simp [-Option.map_eq_some_iff, Generator.branches, tgt, TangleEnd.flip, tgt, extremumParam,
          swell]
    · simp [-Option.map_eq_some_iff, Generator.branches, tgt, TangleEnd.flip, tgt, extremumParam,
          swell]; ring
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by simp [tgt] at hj; omega
      · exact ⟨(0 : Fin 2), by norm_num [-Option.map_eq_some_iff, Generator.branches, tgt,
            TangleEnd.flip, extremumParam, swell]⟩
      · exact ⟨(1 : Fin 2), by norm_num [-Option.map_eq_some_iff, Generator.branches, tgt,
            TangleEnd.flip, extremumParam, swell]⟩
  | cap a =>
    refine ⟨Fin.forall_fin_two.2 ⟨fun h => ?_, fun h => ?_⟩, fun j hj => by simp [tgt] at hj⟩ <;>
      norm_num [Generator.branches] at h
  | @coupon s t box =>
    refine ⟨Fin.addCases (fun j h => ?_) (fun j _ => ⟨j, j.isLt, ?_⟩),
      fun j hj => ⟨Fin.natAdd s.length (⟨j, hj⟩ : Fin t.length), ?_⟩⟩
    all_goals try replace hj : j < t.length := hj
    all_goals first
      | (norm_num [-Option.map_eq_some_iff, Generator.branches, tgt, TangleEnd.flip, upperLeg, hs,
        *]; done)
      | norm_num [-Option.map_eq_some_iff, Generator.branches, tgt, TangleEnd.flip, lowerLeg] at h

end Generator

namespace Slice

variable (x : Slice κ Coupon)

/-- The branch of a strand to the left of the elementary tangle. -/
def leftBranch (j : Fin x.left.length) : Branch κ :=
  risingBranch x.left[j] ((j : ℕ) + 1) ((j : ℕ) + 1) 0

/-- The branch of a strand to the right of the elementary tangle. -/
def rightBranch (j : Fin x.right.length) : Branch κ :=
  risingBranch x.right[j] (x.left.length + x.gen.src.length + ((j : ℕ) + 1))
    (x.left.length + x.gen.tgt.length + ((j : ℕ) + 1)) 0

lemma leftBranch_pos (j : Fin x.left.length) (t : ℝ) :
    (x.leftBranch j).pos t = (j : ℕ) + 1 := by
  simp [leftBranch, risingBranch]

lemma rightBranch_pos (j : Fin x.right.length) (t : ℝ) :
    (x.rightBranch j).pos t =
      x.gen.rightWall x.left.length t + ((j : ℕ) + 1 / 8) := by
  simp [rightBranch, risingBranch, Generator.rightWall]
  ring

/-- A drawn point of a slice is on one of its branches. -/
theorem drawn_cases (k : ℕ) {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ drawnBy (x.pieces k)) :
    (∃ j, (x.leftBranch j).Shows k q) ∨
      (∃ i, (x.gen.branches x.left.length i).Shows k q) ∨ ∃ j, (x.rightBranch j).Shows k q := by
  rw [Slice.pieces, drawnBy_append, drawnBy_append] at hq
  rcases hq with (h | h) | h
  · obtain ⟨j, hj⟩ := mem_drawnBy_mapIdx.1 h
    exact .inl ⟨j, (shows_risingCurve _ k _ _ (differentiable_const (0 : ℝ)) q).1 hj⟩
  · exact .inr (.inl ((x.gen.shows_branches k x.left.length).1 q h))
  · obtain ⟨j, hj⟩ := mem_drawnBy_mapIdx.1 h
    exact .inr (.inr ⟨j, (shows_risingCurve _ k _ _ (differentiable_const (0 : ℝ)) q).1 hj⟩)

/-- Each point of a branch of a slice is drawn by it. -/
theorem exists_drawn_point (k : ℕ) :
    (∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ q ∈ drawnBy (x.pieces k), q.2.1 = (x.leftBranch j).point k t) ∧
    (∀ i, ∀ t ∈ Icc (x.gen.branches x.left.length i).lo (x.gen.branches x.left.length i).hi,
      ∃ q ∈ drawnBy (x.pieces k), q.2.1 = (x.gen.branches x.left.length i).point k t) ∧
    ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ q ∈ drawnBy (x.pieces k), q.2.1 = (x.rightBranch j).point k t := by
  simp only [Slice.pieces, drawnBy_append]
  refine ⟨fun j t ht => ?_, fun i t ht => ?_, fun j t ht => ?_⟩
  · obtain ⟨q, hq, e⟩ := (shows_risingCurve x.left[j] (k : ℝ) ((j : ℕ) + 1) ((j : ℕ) + 1)
      (differentiable_const (0 : ℝ)) ⟨(x.left[j]).1, 0, 0⟩).2 t ht
    exact ⟨q, .inl (.inl (mem_drawnBy_mapIdx.2 ⟨j, hq⟩)), e⟩
  · obtain ⟨q, hq, e⟩ := (x.gen.shows_branches k x.left.length).2 i t ht
    exact ⟨q, .inl (.inr hq), e⟩
  · obtain ⟨q, hq, e⟩ := (shows_risingCurve x.right[j] (k : ℝ)
      (x.left.length + x.gen.src.length + ((j : ℕ) + 1))
      (x.left.length + x.gen.tgt.length + ((j : ℕ) + 1))
      (differentiable_const (0 : ℝ)) ⟨(x.right[j]).1, 0, 0⟩).2 t ht
    exact ⟨q, .inr (mem_drawnBy_mapIdx.2 ⟨j, hq⟩), e⟩

/-- The height of a point drawn by a slice is in its layer. -/
theorem drawn_height (k : ℕ) {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ drawnBy (x.pieces k)) : q.2.1 2 ∈ Icc (k : ℝ) (k + 1) := by
  have key : ∀ b : Branch κ, Icc b.lo b.hi ⊆ Icc 0 1 → b.Shows k q →
      q.2.1 2 ∈ Icc (k : ℝ) (k + 1) := by
    rintro b hb ⟨t, ht, e, -⟩
    rw [e]
    simpa [Branch.point] using hb ht
  rcases x.drawn_cases k hq with ⟨j, h⟩ | ⟨i, h⟩ | ⟨j, h⟩
  exacts [key _ subset_rfl h, key _ (fun t ht => (x.gen.branches_mem _ i ht).1) h,
    key _ subset_rfl h]

/-- On the bottom line a slice draws exactly its ends, in their colours. -/
theorem exists_drawn_bottom (k : ℕ) :
    (∀ q ∈ drawnBy (x.pieces k), q.2.1 2 = k →
      ∃ j < x.src.length, q.2.1 = endPoint j k ∧ x.src[j]?.map Prod.fst = some q.1) ∧
      ∀ j < x.src.length, ∃ q ∈ drawnBy (x.pieces k),
        q.2.1 = endPoint j k ∧ x.src[j]?.map Prod.fst = some q.1 := by
  obtain ⟨hb, hb'⟩ := x.gen.branches_bottom x.left.length
  obtain ⟨hl, hg, hr⟩ := x.exists_drawn_point k
  have hlen : x.src.length = x.left.length + (x.gen.src.length + x.right.length) := by
    simp [Slice.src]
  have key : ∀ j < x.src.length, ∀ q ∈ drawnBy (x.pieces k), q.2.1 = endPoint j (k) →
      x.src[j]?.map Prod.fst = some q.1 := fun j hj q hq e => by
    rcases x.drawn_cases k hq with ⟨i, t, hti, e', hc, -⟩ | ⟨i, t, hti, e', hc, -⟩ |
        ⟨i, t, hti, e', hc, -⟩ <;>
      obtain ⟨hx', -, hz'⟩ : _ ∧ _ ∧ t = 0 := by
        simpa [Branch.point, endPoint] using e'.symm.trans e
    · simp [Slice.leftBranch, risingBranch] at hx'
      obtain rfl : (i : ℕ) = j := by exact_mod_cast hx'
      simp [hc, Slice.src, Slice.leftBranch, risingBranch, List.getElem?_append_left i.isLt,
        -Option.map_eq_some_iff]
    · subst hz'
      obtain ⟨j', hj', ex, -, hcol⟩ := hb i hti
      rw [ex] at hx'
      obtain rfl : j = x.left.length + j' := by
        have : ((x.left.length + j' : ℕ) : ℝ) = j := by push_cast; linarith
        exact_mod_cast this.symm
      rw [hc, ← hcol]
      simp [Slice.src, List.getElem?_append_right, List.getElem?_append_left hj']
    · subst hz'
      simp [Slice.rightBranch, risingBranch, swell] at hx'
      obtain rfl : j = x.left.length + x.gen.src.length + i := by
        have : ((x.left.length + x.gen.src.length + i : ℕ) : ℝ) = j := by push_cast; linarith
        exact_mod_cast this.symm
      simp [hc, Slice.src, Slice.rightBranch, risingBranch,
        Nat.add_assoc, -Option.map_eq_some_iff]
  suffices hp : (∀ q ∈ drawnBy (x.pieces k), q.2.1 2 = k →
      ∃ j < x.src.length, q.2.1 = endPoint j (k)) ∧
      ∀ j < x.src.length, ∃ q ∈ drawnBy (x.pieces k), q.2.1 = endPoint j (k) from
    ⟨fun q hq hz => (hp.1 q hq hz).imp fun j ⟨hj, e⟩ => ⟨hj, e, key j hj q hq e⟩,
      fun j hj => (hp.2 j hj).imp fun q ⟨hq, e⟩ => ⟨hq, e, key j hj q hq e⟩⟩
  refine ⟨fun q hq hz => ?_, fun j hj => ?_⟩
  · have ht : ∀ b : Branch κ, ∀ t, q.2.1 = b.point k t → t = 0 := fun b t e => by
      rw [e] at hz
      simpa [Branch.point] using hz
    rcases x.drawn_cases k hq with ⟨j, t, -, e, -⟩ | ⟨i, t, hti, e, -, -⟩ | ⟨j, t, -, e, -⟩ <;>
      obtain rfl := ht _ t e
    · exact ⟨j, by omega, by rw [e]; simp [Branch.point, endPoint, leftBranch, risingBranch]⟩
    · obtain ⟨j, hj, ex, ey, -⟩ := hb i hti
      refine ⟨x.left.length + j, by omega, ?_⟩
      rw [e]
      simp [Branch.point, endPoint, ex, ey, add_assoc]
    · refine ⟨x.left.length + x.gen.src.length + j, by omega, ?_⟩
      rw [e]
      simp [Branch.point, endPoint, rightBranch, risingBranch, swell, add_assoc]
  · rcases lt_or_ge j x.left.length with h | h
    · obtain ⟨q, hq, e⟩ := hl ⟨j, h⟩ 0 ⟨le_rfl, zero_le_one⟩
      exact ⟨q, hq, by rw [e]; simp [Branch.point, endPoint, leftBranch, risingBranch]⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases lt_or_ge i x.gen.src.length with h' | h'
    · obtain ⟨i', hi', ex, ey, -⟩ := hb' i h'
      obtain ⟨q, hq, e⟩ := hg i' 0 hi'
      exact ⟨q, hq, by rw [e]; simp [Branch.point, endPoint, ex, ey, add_assoc]⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h'
    obtain ⟨q, hq, e⟩ := hr ⟨m, by omega⟩ 0 ⟨le_rfl, zero_le_one⟩
    exact ⟨q, hq, by
      rw [e]; simp [Branch.point, endPoint, rightBranch, risingBranch, swell, add_assoc]⟩

/-- On the top line a slice draws exactly its ends, in their colours. -/
theorem exists_drawn_top (k : ℕ) :
    (∀ q ∈ drawnBy (x.pieces k), q.2.1 2 = k + 1 →
      ∃ j < x.tgt.length, q.2.1 = endPoint j (k + 1) ∧ x.tgt[j]?.map Prod.fst = some q.1) ∧
      ∀ j < x.tgt.length, ∃ q ∈ drawnBy (x.pieces k),
        q.2.1 = endPoint j (k + 1) ∧ x.tgt[j]?.map Prod.fst = some q.1 := by
  obtain ⟨hb, hb'⟩ := x.gen.branches_top x.left.length
  obtain ⟨hl, hg, hr⟩ := x.exists_drawn_point k
  have hs : swell 1 = 1 := by norm_num [swell]
  have hlen : x.tgt.length = x.left.length + (x.gen.tgt.length + x.right.length) := by
    simp [Slice.tgt]
  have key : ∀ j < x.tgt.length, ∀ q ∈ drawnBy (x.pieces k), q.2.1 = endPoint j (k + 1) →
      x.tgt[j]?.map Prod.fst = some q.1 := fun j hj q hq e => by
    rcases x.drawn_cases k hq with ⟨i, t, hti, e', hc, -⟩ | ⟨i, t, hti, e', hc, -⟩ |
        ⟨i, t, hti, e', hc, -⟩ <;>
      obtain ⟨hx', -, hz'⟩ : _ ∧ _ ∧ t = 1 := by
        simpa [Branch.point, endPoint] using e'.symm.trans e
    · simp [Slice.leftBranch, risingBranch] at hx'
      obtain rfl : (i : ℕ) = j := by exact_mod_cast hx'
      simp [hc, Slice.tgt, Slice.leftBranch, risingBranch, List.getElem?_append_left i.isLt,
        -Option.map_eq_some_iff]
    · subst hz'
      obtain ⟨j', hj', ex, -, hcol⟩ := hb i hti
      rw [ex] at hx'
      obtain rfl : j = x.left.length + j' := by
        have : ((x.left.length + j' : ℕ) : ℝ) = j := by push_cast; linarith
        exact_mod_cast this.symm
      rw [hc, ← hcol]
      simp [Slice.tgt, List.getElem?_append_right, List.getElem?_append_left hj']
    · subst hz'
      simp [Slice.rightBranch, risingBranch, swell] at hx'
      obtain rfl : j = x.left.length + x.gen.tgt.length + i := by
        have : ((x.left.length + x.gen.tgt.length + i : ℕ) : ℝ) = j := by push_cast; linarith
        exact_mod_cast this.symm
      simp [hc, Slice.tgt, Slice.rightBranch, risingBranch,
        Nat.add_assoc, -Option.map_eq_some_iff]
  suffices hp : (∀ q ∈ drawnBy (x.pieces k), q.2.1 2 = k + 1 →
      ∃ j < x.tgt.length, q.2.1 = endPoint j (k + 1)) ∧
      ∀ j < x.tgt.length, ∃ q ∈ drawnBy (x.pieces k), q.2.1 = endPoint j (k + 1) from
    ⟨fun q hq hz => (hp.1 q hq hz).imp fun j ⟨hj, e⟩ => ⟨hj, e, key j hj q hq e⟩,
      fun j hj => (hp.2 j hj).imp fun q ⟨hq, e⟩ => ⟨hq, e, key j hj q hq e⟩⟩
  refine ⟨fun q hq hz => ?_, fun j hj => ?_⟩
  · have ht : ∀ b : Branch κ, ∀ t, q.2.1 = b.point k t → t = 1 := fun b t e => by
      rw [e] at hz
      simpa [Branch.point] using hz
    rcases x.drawn_cases k hq with ⟨j, t, -, e, -⟩ | ⟨i, t, hti, e, -, -⟩ | ⟨j, t, -, e, -⟩ <;>
      obtain rfl := ht _ t e
    · exact ⟨j, by omega, by rw [e]; simp [Branch.point, endPoint, leftBranch, risingBranch]⟩
    · obtain ⟨j, hj, ex, ey, -⟩ := hb i hti
      refine ⟨x.left.length + j, by omega, ?_⟩
      rw [e]
      simp [Branch.point, endPoint, ex, ey, add_assoc]
    · refine ⟨x.left.length + x.gen.tgt.length + j, by omega, ?_⟩
      rw [e]
      simp [Branch.point, endPoint, rightBranch, risingBranch, hs, add_assoc]
      ring
  · rcases lt_or_ge j x.left.length with h | h
    · obtain ⟨q, hq, e⟩ := hl ⟨j, h⟩ 1 ⟨zero_le_one, le_rfl⟩
      exact ⟨q, hq, by rw [e]; simp [Branch.point, endPoint, leftBranch, risingBranch]⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases lt_or_ge i x.gen.tgt.length with h' | h'
    · obtain ⟨i', hi', ex, ey, -⟩ := hb' i h'
      obtain ⟨q, hq, e⟩ := hg i' 1 hi'
      exact ⟨q, hq, by rw [e]; simp [Branch.point, endPoint, ex, ey, add_assoc]⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h'
    obtain ⟨q, hq, e⟩ := hr ⟨m, by omega⟩ 1 ⟨zero_le_one, le_rfl⟩
    exact ⟨q, hq, by
      rw [e]; simp [Branch.point, endPoint, rightBranch, risingBranch, hs, add_assoc]; ring⟩

/-- A bound for the positions in a slice. -/
def width : ℕ := x.src.length + x.tgt.length + 2

/-- What a slice draws lies between the positions `1 / 8` and its width, at a depth between `-1`
and `0`. -/
theorem drawn_mem (k : ℕ) {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ drawnBy (x.pieces k)) :
    q.2.1 0 ∈ Ioo (0 : ℝ) x.width ∧ q.2.1 1 ∈ Icc (-1 : ℝ) 0 := by
  have h0 := swell_nonneg
  have h1 := swell_le_one
  have hw : (x.width : ℝ) = x.left.length + (x.gen.src.length + x.right.length) +
      (x.left.length + (x.gen.tgt.length + x.right.length)) + 2 := by
    simp [width, Slice.src, Slice.tgt]
  have hl0 : (0 : ℝ) ≤ x.left.length := Nat.cast_nonneg _
  have hR : ∀ t, x.gen.rightWall x.left.length t ≤
      x.left.length + 7 / 8 + (x.gen.src.length + x.gen.tgt.length) := fun t => by
    have := mul_nonneg (x.gen.src.length : ℕ).cast_nonneg (α := ℝ) (h0 t)
    have := mul_nonneg (x.gen.tgt.length : ℕ).cast_nonneg (α := ℝ) (sub_nonneg.2 (h1 t))
    rw [Generator.rightWall]
    linarith
  rcases x.drawn_cases k hq with ⟨j, t, -, e, -⟩ | ⟨i, t, ht, e, -⟩ | ⟨j, t, -, e, -⟩
  · have hj : ((j : ℕ) : ℝ) + 1 ≤ x.left.length := by exact_mod_cast j.isLt
    have := (x.gen.src.length + x.right.length : ℕ).cast_nonneg (α := ℝ)
    have := (x.gen.tgt.length : ℕ).cast_nonneg (α := ℝ)
    refine ⟨?_, by simp [e, Branch.point, leftBranch, risingBranch]⟩
    simp only [e, Branch.point, x.leftBranch_pos, hw, mem_Ioo]
    push_cast at *
    constructor <;> linarith [(j : ℕ).cast_nonneg (α := ℝ)]
  · obtain ⟨-, hlo, hhi, hd⟩ := x.gen.branches_mem _ i ht
    refine ⟨?_, by simpa [e, Branch.point] using hd⟩
    simp only [e, Branch.point, hw, mem_Ioo]
    constructor <;> simp <;> linarith [hR t, (x.right.length : ℕ).cast_nonneg (α := ℝ)]
  · have hj : ((j : ℕ) : ℝ) + 1 ≤ x.right.length := by exact_mod_cast j.isLt
    refine ⟨?_, by simp [e, Branch.point, rightBranch, risingBranch]⟩
    simp only [e, Branch.point, x.rightBranch_pos, hw, mem_Ioo]
    constructor <;> simp <;>
      linarith [hR t, x.gen.lt_rightWall x.left.length t, (j : ℕ).cast_nonneg (α := ℝ)]

end Slice

/-- In a path consecutive slices share their line, and it starts and ends at the given ends. -/
theorem IsPath.src_eq {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)} (h : IsPath s w t) :
    (∀ x, w[0]? = some x → x.src = s) ∧
      ∀ k x, w[k]? = some x → (w[k + 1]?.map Slice.src).getD t = x.tgt := by
  induction w generalizing s with
  | nil => simp
  | cons y w ih =>
    obtain ⟨h0, hk⟩ := ih h.2
    refine ⟨fun x hx => by cases hx; exact h.1, fun k x hx => ?_⟩
    cases k with
    | zero =>
      cases hx
      cases w with
      | nil => exact h.2.symm
      | cons z w => simpa using h0 z rfl
    | succ k => simpa using hk k x (by simpa using hx)

variable (d : SlicedTangle κ Coupon [] [])

/-- A closed diagram draws what its slices draw. -/
theorem mem_drawnStrands_iff_slice
    {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ d.drawnStrands ↔
      ∃ (k : ℕ) (x : Slice κ Coupon), d.slices[k]? = some x ∧ q ∈ drawnBy (x.pieces k) := by
  simp only [drawnStrands, drawnBy, pieces_of_closed, List.mem_flatten, List.mem_mapIdx,
    mem_ofPred_eq]
  constructor
  · rintro ⟨γ, ⟨_, ⟨k, hk, rfl⟩, hγ⟩, h⟩
    exact ⟨k, d.slices[k], List.getElem?_eq_getElem hk, γ, hγ, h⟩
  · rintro ⟨k, x, hx, γ, hγ, h⟩
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    exact ⟨γ, ⟨_, ⟨k, hk, rfl⟩, hγ⟩, h⟩

/-- A point that a closed diagram draws in the layer of a slice is drawn by the slice, with the
same colour and direction off the lines. -/
theorem exists_point_of_mem_layer {k : ℕ} {x : Slice κ Coupon} (hx : d.slices[k]? = some x)
    {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ d.drawnStrands)
    (hz : q.2.1 2 ∈ Icc (k : ℝ) (k + 1)) :
    ∃ q' ∈ drawnBy (x.pieces k), q'.2.1 = q.2.1 ∧ q'.1 = q.1 ∧
      (q.2.1 2 ∈ Ioo (k : ℝ) (k + 1) → q' = q) := by
  obtain ⟨m, y, hy, hq⟩ := d.mem_drawnStrands_iff_slice.1 hq
  obtain ⟨h0, h1⟩ := y.drawn_height m hq
  rcases lt_trichotomy m k with hmk | rfl | hmk
  · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
    have hzk : q.2.1 2 = (k : ℝ) := le_antisymm (by linarith) hz.1
    obtain rfl : k = m + 1 := le_antisymm (Nat.le_of_not_gt fun h => by
      have : (m : ℝ) + 1 + 1 ≤ k := by exact_mod_cast h
      linarith) hmk
    have hsrc := d.isPath.src_eq.2 m y hy
    rw [hx, Option.map_some, Option.getD_some] at hsrc
    push_cast at hzk
    obtain ⟨j, hj, e, hc⟩ := (y.exists_drawn_top m).1 q hq hzk
    obtain ⟨q', hq', e', hc'⟩ := (x.exists_drawn_bottom (m + 1)).2 j (hsrc ▸ hj)
    exact ⟨q', hq', by rw [e', e]; push_cast; rfl,
      Option.some_injective _ (hc'.symm.trans (by rw [hsrc]; exact hc)),
        fun hi => absurd hi.1 (by push_cast; linarith)⟩
  · obtain rfl : x = y := Option.some_injective _ (hx.symm.trans hy)
    exact ⟨q, hq, rfl, rfl, fun _ => rfl⟩
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hmk
    have hzm : q.2.1 2 = (m : ℝ) := le_antisymm (by linarith [hz.2]) h0
    obtain rfl : m = k + 1 := le_antisymm (Nat.le_of_not_gt fun h => by
      have : (k : ℝ) + 1 + 1 ≤ m := by exact_mod_cast h
      linarith [hz.2]) hmk
    have hsrc := d.isPath.src_eq.2 k x hx
    rw [hy, Option.map_some, Option.getD_some] at hsrc
    obtain ⟨j, hj, e, hc⟩ := (y.exists_drawn_bottom (k + 1)).1 q hq hzm
    obtain ⟨q', hq', e', hc'⟩ := (x.exists_drawn_top k).2 j (hsrc ▸ hj)
    push_cast at hzm
    exact ⟨q', hq', by rw [e', e]; push_cast; rfl,
      Option.some_injective _ (hc'.symm.trans (by rw [← hsrc]; exact hc)),
        fun hi => absurd hi.2 (by linarith)⟩

/-- Nothing is drawn above the last line of a closed diagram. -/
theorem height_lt_length {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ d.drawnStrands) : q.2.1 2 < d.slices.length := by
  obtain ⟨k, x, hx, hq⟩ := d.mem_drawnStrands_iff_slice.1 hq
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨-, h1⟩ := x.drawn_height k hq
  have : (k : ℝ) + 1 ≤ d.slices.length := by exact_mod_cast hk
  refine lt_of_le_of_ne (h1.trans this) fun e => ?_
  have hlast : k + 1 = d.slices.length := le_antisymm hk (by
    have : (d.slices.length : ℝ) ≤ k + 1 := e ▸ h1
    exact_mod_cast this)
  have hsrc := d.isPath.src_eq.2 k x hx
  rw [List.getElem?_eq_none hlast.ge, Option.map_none, Option.getD_none] at hsrc
  obtain ⟨j, hj, -⟩ := (x.exists_drawn_top k).1 q hq (by
    rw [e, ← hlast]
    push_cast
    rfl)
  simp [← hsrc] at hj

end Canon.SlicedTangle

end
