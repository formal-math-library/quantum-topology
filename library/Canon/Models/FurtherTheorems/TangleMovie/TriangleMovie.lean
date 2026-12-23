/-
The movie of a third Reidemeister move of three strands.
-/
import Canon.Lemmas.Tangle.FlowPlanar
import Canon.Lemmas.Tangle.SmallCodes
import Canon.Models.FurtherTheorems.TangleMovie.TriangleTangle

/-!
# A third Reidemeister move

Of three upward strands that cross pairwise, the second one is moved across the crossing of the two
others.  The diagram after the move is the diagram before it after a half turn; the frames are
`triangleFrame false` and `triangleFrame true`.
-/

open Set Filter KhovanovRozansky
open scoped Topology

namespace FurtherTheorems.TangleMovie

section Code

/-- The darts of a diagram of three strands with three crossings. -/
abbrev TriangleDart : Type := (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3)

/-- The place of a dart after a half turn of the diagram. -/
def turnDart : TriangleDart → TriangleDart :=
  Sum.map (fun x => (x.1, x.2 + 2)) fun p => (p.map Fin.rev Fin.rev).swap

theorem turnDart_turnDart : ∀ d, turnDart (turnDart d) = d := by decide

/-- The arcs of the diagram before the move, and those after it: the same ones after a half turn. -/
def triangleEdge (b : Bool) (d : TriangleDart) : TriangleDart :=
  cond b (turnDart (TangleB.ExampleData.braidEdge (turnDart d))) (TangleB.ExampleData.braidEdge d)

theorem triangleEdge_triangleEdge : ∀ b d, triangleEdge b (triangleEdge b d) = d := by decide

theorem triangleEdge_ne : ∀ b d, triangleEdge b d ≠ d := by decide

theorem isPlanar_triangleEdge (b : Bool) : TangleB.PD.IsPlanar (triangleEdge b) := by
  have h := TangleB.PD.Example.braid.planar
  cases b
  · exact h
  · let R (b : Bool) : TangleB.RawPD 3 3 :=
      ⟨3, triangleEdge b, triangleEdge_triangleEdge b, triangleEdge_ne b, fun _ => true, 0⟩
    have h1 : (R false).IsPlanar := (R false).isPlanar_iff.2 h
    refine (R true).isPlanar_iff.1 ((R true).isPlanar_iff_hasPotentials.2
      (h1.hasPotentials.of_injective turnDart
        (Function.LeftInverse.injective turnDart_turnDart) ?_ ?_))
    · show ∀ d, turnDart (TangleB.PD.rotPerm 3 3 3 d) = TangleB.PD.rotPerm 3 3 3 (turnDart d)
      decide
    · exact fun d => turnDart_turnDart _

/-- The direction of the strands: upwards. -/
def triangleOut : TriangleDart → Bool :=
  Sum.elim (fun x => decide (x.2 = 1 ∨ x.2 = 2)) Sum.isLeft

/-- The diagram of the three strands before the move, for `b = false`, or after it, with one mark
on every segment. -/
abbrev triangleCode (b : Bool) : MarkedCode (Sum.isLeft : Fin 3 ⊕ Fin 3 → Bool) where
  code :=
    { numCrossings := 3
      edge := triangleEdge b
      edge_edge := triangleEdge_triangleEdge b
      edge_ne := triangleEdge_ne b
      oddOver := fun _ => true
      loops := 0
      planar := isPlanar_triangleEdge b }
  orientation :=
    { out := triangleOut
      out_edge := by revert b; decide
      out_opp := show ∀ x : Fin 3 × ZMod 4, triangleOut (Sum.inl (x.1, x.2 + 2)) =
        !triangleOut (Sum.inl x) by decide
      loopDir := fun i => i.elim0 }
  marking := ⟨fun _ => 1, fun _ => rfl, fun _ _ _ => one_pos, fun j => j.elim0⟩
  out_eq _ := rfl

/-- The strand of a dart. -/
def triangleStrand : TriangleDart → Fin 3 :=
  Sum.elim (fun x => if x.2 = 1 ∨ x.2 = 3 then ![0, 0, 1] x.1 else ![1, 2, 2] x.1)
    (Sum.elim id Fin.rev)

/-- The number of the crossing of two strands, from the bottom to the top. -/
def crossRank (b : Bool) (i j : Fin 3) : Fin 5 := .ofNat 5 (cond b (4 - (i + j)) (i + j : ℕ))

/-- The number of a dart, from the bottom to the top. -/
def triangleRank (b : Bool) : TriangleDart → Fin 5 :=
  Sum.elim (fun x => crossRank b (![0, 0, 1] x.1) (![1, 2, 2] x.1))
    (Sum.elim (fun _ => 0) fun _ => 4)

/-- The heights of the darts. -/
noncomputable def triangleHeight : Fin 5 → ℝ := ![0, 3 / 8, 1 / 2, 5 / 8, 1]

theorem triangleRank_edge : ∀ b d, triangleOut d = true →
    triangleStrand (triangleEdge b d) = triangleStrand d ∧
      triangleRank b d < triangleRank b (triangleEdge b d) ∧ ∀ j, triangleStrand d ≠ j →
        crossRank b (triangleStrand d) j ≤ triangleRank b d ∨
          triangleRank b (triangleEdge b d) ≤ crossRank b (triangleStrand d) j := by
  decide

/-- The times at which the movie begins and ends. -/
def moment (b : Bool) : ℝ := cond b 1 0

theorem slide_moment (b : Bool) : slide (moment b) = cond b (1 / 8) (-(1 / 8)) := by
  cases b
  · exact slide_of_le (by norm_num [moment])
  · exact slide_of_ge (by norm_num [moment])

theorem meet_moment (b : Bool) {i j : Fin 3} (hij : i ≠ j) :
    meet (moment b) i j = triangleHeight (crossRank b i j) := by
  rw [meet, slide_moment]
  cases b <;> fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | exact show _ = (3 / 8 : ℝ) by norm_num [heading]
      | exact show _ = (1 / 2 : ℝ) by norm_num [heading]
      | exact show _ = (5 / 8 : ℝ) by norm_num [heading]

end Code

section Frames

theorem triangleHeight_strictMono : StrictMono triangleHeight := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | norm_num [triangleHeight]

/-- The place of a dart on its strand. -/
noncomputable def trianglePar (b : Bool) (d : TriangleDart) : ℝ := triangleHeight (triangleRank b d)

/-- The strands that meet in a crossing. -/
theorem triangleStrand_lt : ∀ c : Fin 3,
    triangleStrand (Sum.inl (c, 1)) < triangleStrand (Sum.inl (c, 0)) := by
  decide

theorem trianglePar_crossing (b : Bool) (c : Fin 3) (r : ZMod 4) : trianglePar b (Sum.inl (c, r)) =
    meet (moment b) (triangleStrand (Sum.inl (c, 1))) (triangleStrand (Sum.inl (c, 0))) :=
  (meet_moment b (triangleStrand_lt c).ne).symm

/-- Between two darts that follow each other on a strand there is no crossing. -/
theorem proj_triangle_notMem_crossings {b : Bool} {d : TriangleDart} (hd : triangleOut d = true)
    {s : ℝ} (hs : s ∈ Ioo (trianglePar b d) (trianglePar b (triangleEdge b d))) :
    TangleB.proj ((triangleTangle (moment b)).arc (triangleStrand d) s) ∉
      (triangleTangle (moment b)).crossings := by
  intro h
  obtain ⟨j, hj, rfl⟩ := exists_eq_meet h
  rw [meet_moment b hj] at hs
  rcases (triangleRank_edge b d hd).2.2 j hj with h | h
  · exact hs.1.not_ge (triangleHeight_strictMono.monotone h)
  · exact hs.2.not_ge (triangleHeight_strictMono.monotone h)

theorem triangle_endPoint (t : ℝ) (e : Fin 3 × Bool) : (triangleTangle t).endPoint e =
    (1 + 3 / 8 * cond e.2 (heading e.1) (-heading e.1), 0, if e.2 then 1 else 0) := by
  obtain ⟨i, _ | _⟩ := e
  · refine (triangleTangle_arc_of_le t i (by norm_num)).trans ?_
    simp [sub_eq_add_neg]
  · exact triangleTangle_arc_of_ge' t i (by norm_num)

/-- The codes are the codes of the tangles at the beginning and at the end. -/
theorem isMarking_triangleCode (b : Bool) : (triangleCode b).code.IsMarking
    (triangleCode b).orientation (triangleTangle (moment b)) (fun d => Sum.inl (triangleStrand d))
    (trianglePar b) := by
  have hx := fun c : Fin 3 => inFront_arc_meet (moment b) (triangleStrand_lt c)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ c r, triangleStrand (Sum.inl (c, r + 2)) = triangleStrand (Sum.inl (c, r)) := by
      decide
    exact fun x => ⟨congrArg Sum.inl (h x.1 x.2), rfl⟩
  · intro d
    show triangleHeight _ ∈ Icc (triangleHeight 0) (triangleHeight 4)
    exact ⟨triangleHeight_strictMono.monotone (Fin.zero_le _),
      triangleHeight_strictMono.monotone (Fin.le_last _)⟩
  · intro c
    rw [trianglePar_crossing, trianglePar_crossing]
    exact ⟨fun h => (hx c).2.ne' (congrArg (fun p => p.2.1) h), (hx c).1.symm⟩
  · intro c
    rw [trianglePar_crossing, trianglePar_crossing]
    exact iff_of_true rfl (hx c)
  · intro c
    rw [trianglePar_crossing, trianglePar_crossing]
    have h := heading_strictAnti (triangleStrand_lt c)
    have hd := (isGraphOf_triangleTangle (moment b)).deriv_arc
    have hl := meet_mem (moment b) (triangleStrand_lt c).ne
    refine iff_of_false (by decide : ¬ false = true) ?_
    show ¬ 0 < TangleB.det2 (TangleB.proj (deriv ((triangleTangle (moment b)).arc _) _))
      (TangleB.proj (deriv ((triangleTangle (moment b)).arc _) _))
    rw [hd, hd, deriv_triangleX _ _ hl, deriv_triangleX _ _ hl, not_lt]
    show 3 / 4 * heading _ * 1 - 1 * (3 / 4 * heading _) ≤ 0
    linarith
  · refine ⟨fun c _ => ?_, fun c _ c' _ h => ?_, fun q hq => ?_⟩
    · show TangleB.proj ((triangleTangle (moment b)).arc _ _) ∈ _
      rw [trianglePar_crossing]
      exact (isGraphOf_triangleTangle _).mem_crossings.2 ⟨_, _, (triangleStrand_lt c).ne,
        Icc_subset_Icc (by norm_num) (by norm_num) (meet_mem _ (triangleStrand_lt c).ne),
        congrArg Prod.fst (hx c).1, rfl⟩
    · have key : ∀ b (c c' : Fin 3),
          triangleRank b (Sum.inl (c, 0)) = triangleRank b (Sum.inl (c', 0)) → c = c' := by decide
      exact key b c c' (triangleHeight_strictMono.injective (congrArg Prod.snd h))
    · obtain ⟨i, j, hij, hz, h1, h2⟩ := (isGraphOf_triangleTangle _).mem_crossings.1 hq
      have key : ∀ b (i j : Fin 3), i ≠ j → ∃ c : Fin 3,
          triangleRank b (Sum.inl (c, 0)) = crossRank b i j ∧
            (triangleStrand (Sum.inl (c, 0)) = i ∨ triangleStrand (Sum.inl (c, 0)) = j) := by
        decide
      obtain ⟨c, hc, hc'⟩ := key b i j hij
      have h3 : trianglePar b (Sum.inl (c, 0)) = q.2 := by
        rw [(triangleX_eq_iff hij hz).1 (h1.trans h2.symm), meet_moment b hij, ← hc]
        rfl
      refine ⟨c, mem_univ _, ?_⟩
      show TangleB.proj ((triangleTangle (moment b)).arc _ (trianglePar b (Sum.inl (c, 0)))) = q
      rw [h3]
      refine Prod.ext ?_ rfl
      rcases hc' with hc' | hc'
      · exact hc' ▸ h1
      · exact hc' ▸ h2
  · exact fun i => ⟨(i, false), rfl, rfl, rfl, by rw [triangle_endPoint]; rfl⟩
  · intro i j hij
    show ((triangleTangle (moment b)).endPoint (i, false)).1 <
      ((triangleTangle (moment b)).endPoint (j, false)).1
    rw [triangle_endPoint, triangle_endPoint]
    show 1 + 3 / 8 * -heading i < 1 + 3 / 8 * -heading j
    linarith [heading_strictAnti hij]
  · rintro ⟨i, b⟩ he
    rw [triangle_endPoint] at he
    cases b
    · exact ⟨i, rfl⟩
    · exact absurd he one_ne_zero
  · exact fun i => ⟨(i.rev, true), rfl, rfl, rfl, by rw [triangle_endPoint]; rfl⟩
  · intro i j hij
    show ((triangleTangle (moment b)).endPoint (i.rev, true)).1 <
      ((triangleTangle (moment b)).endPoint (j.rev, true)).1
    rw [triangle_endPoint, triangle_endPoint]
    show 1 + 3 / 8 * heading i.rev < 1 + 3 / 8 * heading j.rev
    linarith [heading_strictAnti (Fin.rev_lt_rev.2 hij)]
  · rintro ⟨i, b⟩ he
    rw [triangle_endPoint] at he
    cases b
    · exact absurd he zero_ne_one
    · exact ⟨i.rev, congrArg (fun i => (triangleTangle _).endPoint (i, true)) (Fin.rev_rev i)⟩
  · intro d hd
    obtain ⟨h1, h2, -⟩ := triangleRank_edge b d hd
    refine ⟨trianglePar b (triangleEdge b d) - trianglePar b d,
      sub_pos.2 (triangleHeight_strictMono h2), congrArg Sum.inl h1,
      (add_sub_cancel _ _).symm, fun θ hθ => ?_⟩
    exact proj_triangle_notMem_crossings hd ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · exact (Nat.card_of_isEmpty).symm

/-- The height of the mark on the segment that starts at a dart. -/
noncomputable def triangleMark (b : Bool) (d : TriangleDart) : ℝ :=
  if triangleRank b d = 0 then entry (triangleStrand d)
  else if triangleRank b (triangleEdge b d) = 4 then 1 - entry (triangleStrand d) else
    (trianglePar b d + trianglePar b (triangleEdge b d)) / 2

theorem triangleMark_mem {b : Bool} {d : TriangleDart} (hd : triangleOut d = true) :
    triangleMark b d ∈ Ioo (trianglePar b d) (trianglePar b (triangleEdge b d)) := by
  have he := entry_mem (triangleStrand d)
  have h := (triangleRank_edge b d hd).2.1
  have hm := triangleHeight_strictMono.monotone
  rw [triangleMark]
  split_ifs with h0 h4
  · have h1 : triangleHeight 1 ≤ trianglePar b (triangleEdge b d) := hm (by omega)
    have h2 : trianglePar b d = 0 := congrArg triangleHeight h0
    change (3 / 8 : ℝ) ≤ _ at h1
    constructor <;> linarith [he.1, he.2]
  · have h1 : trianglePar b d ≤ triangleHeight 3 := hm (by omega)
    have h2 : trianglePar b (triangleEdge b d) = 1 := congrArg triangleHeight h4
    change _ ≤ (5 / 8 : ℝ) at h1
    constructor <;> linarith [he.1, he.2]
  · have h1 : trianglePar b d < trianglePar b (triangleEdge b d) := triangleHeight_strictMono h
    constructor <;> linarith

/-- The points of the marks: the end points and the points at the heights of the marks. -/
noncomputable def trianglePlace (b : Bool) : (triangleCode b).Mark → ℝ × ℝ × ℝ :=
  Sum.elim (fun p => (triangleTangle (moment b)).arc (triangleStrand (Sum.inr p))
      (trianglePar b (Sum.inr p)))
    (Sum.elim (fun x => (triangleTangle (moment b)).arc (triangleStrand x.1.1)
      (triangleMark b x.1.1)) fun x => x.1.elim0)

/-- The frame of the three strands before the move, for `b = false`, or after it, with one mark on
every segment. -/
noncomputable def triangleFrame (b : Bool) : Frame (Sum.isLeft : Fin 3 ⊕ Fin 3 → Bool) where
  numArcs := 3
  numCircles := 0
  tangle := triangleTangle (moment b)
  diagram := triangleCode b
  place := trianglePlace b
  isPlaced := by
    refine ⟨hasStraightEnds_triangleTangle _, hasGenericProjection_triangleTangle.2 (by
        cases b <;> norm_num [moment]), fun j => j.elim0, _, _, ⟨fun j => j.elim0,
        fun j => j.1.elim0, fun j => j.elim0, fun j => j.1.elim0⟩, isMarking_triangleCode b,
        fun p => rfl, ?_, fun j => j.elim0⟩
    rintro ⟨d, hd⟩
    have h := triangleMark_mem (b := b) hd
    have h1 : trianglePar b d + (triangleMark b d - trianglePar b d) = triangleMark b d := by ring
    refine ⟨fun _ => triangleMark b d - trianglePar b d,
      Subsingleton.strictMono (α := Fin 1) _, fun r => ⟨sub_pos.2 h.1, ?_, ?_, fun s hs => ?_⟩⟩
    · rw [h1]
      rfl
    · rw [h1]
      have h0 := (isMarking_triangleCode b).2.1
      exact (triangleTangle (moment b)).arc_mem_openBox _ _
        ⟨(h0 d).1.trans_lt h.1, h.2.trans_le (h0 _).2⟩
    · exact proj_triangle_notMem_crossings hd ⟨by linarith [hs.1], by linarith [hs.2, h.2]⟩
  loopDir_iff j := j.elim0

end Frames

section Step

/-- The parts of the three strands in the disc. -/
noncomputable def triangleArcs (j : Fin 3) : SubArc 3 0 := (Sum.inl j, entry j, 1 - entry j)

theorem meetsDisc_triangleTangle (t : ℝ) :
    MeetsDisc (triangleTangle t) (1, 1 / 2) (5 / 16) triangleArcs := by
  rintro (i | i) s
  · refine ⟨proj_triangle_mem_disc_iff.1.trans ⟨fun h => ⟨i, rfl, s, h, rfl⟩, ?_⟩,
      proj_triangle_mem_disc_iff.2.trans ⟨fun h => ⟨i, rfl, s, h, rfl⟩, ?_⟩⟩ <;>
    · rintro ⟨j, hj, u, hu, hs⟩
      obtain rfl : i = j := Sum.inl_injective hj
      exact (show s = u from hs) ▸ hu
  · exact i.elim0

/-- Each strand meets each other one once. -/
theorem doublePoints_triangleTangle (t : ℝ) (i j : Fin 3) :
    doublePoints (triangleTangle t) triangleArcs i j =
      {p | i ≠ j ∧ p = (meet t i j, meet t j i)} := by
  ext ⟨s, s'⟩
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    obtain rfl : s = s' := congrArg Prod.snd h4
    have hij : i ≠ j := fun h => (h3 h).ne rfl
    have he := (entry_mem i).1
    have hs : s = meet t i j := (triangleX_eq_iff hij ⟨by linarith [show entry i ≤ s from h1.1],
      by linarith [show s ≤ 1 - entry i from h1.2]⟩).1 (congrArg Prod.fst h4)
    exact ⟨hij, Prod.ext hs (hs.trans (meet_comm t i j))⟩
  · rintro ⟨hij, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    have h1 := meet_mem t hij
    have h2 : ∀ k, meet t i j ∈ Icc (entry k) (1 - entry k) := fun k => by
      have h3 := (entry_mem k).2
      constructor <;> linarith [h1.1, h1.2]
    refine ⟨h2 i, meet_comm t i j ▸ h2 j, fun h => absurd h hij, ?_⟩
    show TangleB.proj ((triangleTangle t).arc i (meet t i j)) =
      TangleB.proj ((triangleTangle t).arc j (meet t j i))
    rw [meet_comm t j i]
    exact Prod.ext ((triangleX_eq_iff hij ⟨by linarith [h1.1], by linarith [h1.2]⟩).2 rfl) rfl

/-- In the disc the second strand is moved across the crossing of the two others. -/
theorem slidesTriangle_triangleTangle :
    SlidesTriangle (triangleTangle 0) (triangleTangle 1) (1, 1 / 2) (5 / 16) := by
  have h : ∀ t i j, i < j →
      doublePoints (triangleTangle t) triangleArcs i j = {(meet t i j, meet t j i)} ∧
        IsOver (triangleTangle t) triangleArcs i j (meet t i j, meet t j i) := by
    intro t i j hij
    refine ⟨?_, ?_⟩
    · rw [doublePoints_triangleTangle]
      exact ext fun p => and_iff_right hij.ne
    · rw [meet_comm t j i]
      exact inFront_arc_meet t hij
  refine ⟨triangleArcs, meetsDisc_triangleTangle 0, meetsDisc_triangleTangle 1, fun i => ?_,
    meet 0, meet 1, fun i j hij => ⟨(h 0 i j hij).1, (h 0 i j hij).2, h 1 i j hij⟩,
    fun i j m _ _ _ => ?_⟩
  · rw [doublePoints_triangleTangle, doublePoints_triangleTangle]
    simp
  · rw [meet, meet, meet, meet, slide_of_le (by norm_num), slide_of_ge (by norm_num)]
    constructor <;> intro h <;> linarith

/-- The heights at which a strand carries a mark outside the disc. -/
def outerHeights (i : Fin 3) : Set ℝ := {0, entry i, 1 - entry i, 1}

/-- The points of both frames outside the disc that carry marks. -/
def outerMarks : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ i, ∃ s ∈ outerHeights i, (triangleTangle 0).arc i s = p}

/-- Outside the disc the strands do not move. -/
theorem triangle_arc_eq (t : ℝ) (i : Fin 3) {s : ℝ} (h : s ∉ Ioo (entry i) (1 - entry i)) :
    (triangleTangle t).arc i s = (triangleTangle 0).arc i s := by
  have he := (entry_mem i).2
  have hs : s ≤ 1 / 4 ∨ 3 / 4 ≤ s := by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    exact h ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
  rw [triangleTangle_arc_of_ge t i hs, triangleTangle_arc_of_ge 0 i hs]

theorem notMem_of_mem_outerHeights {i : Fin 3} {s : ℝ} (h : s ∈ outerHeights i) :
    s ∉ Ioo (entry i) (1 - entry i) := by
  have he := entry_mem i
  rintro ⟨h1, h2⟩
  rcases h with rfl | rfl | rfl | rfl <;> linarith [he.1, he.2]

theorem proj_notMem_of_mem_outerMarks {p : ℝ × ℝ × ℝ} (hp : p ∈ outerMarks) :
    TangleB.proj p ∉ openDisc (1, 1 / 2) (5 / 16) := by
  obtain ⟨i, s, hs, rfl⟩ := hp
  exact fun h => notMem_of_mem_outerHeights hs (proj_triangle_mem_disc_iff.2.1 h)

/-- Whether a mark does not lie between two crossings. -/
def isEndMark (b : Bool) : (triangleCode b).Mark → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun x => decide (triangleRank b x.1.1 = 0 ∨
    triangleRank b (triangleEdge b x.1.1) = 4)) fun _ => true)

theorem trianglePlace_mem {b : Bool} {y : (triangleCode b).Mark} (h : isEndMark b y = true) :
    trianglePlace b y ∈ outerMarks := by
  have key : ∀ i {s : ℝ}, s ∈ outerHeights i →
      (triangleTangle (moment b)).arc i s ∈ outerMarks := fun i s hs =>
    ⟨i, s, hs, (triangle_arc_eq _ i (notMem_of_mem_outerHeights hs)).symm⟩
  rcases y with (i | i) | ⟨⟨d, hd⟩, r⟩ | ⟨j, -⟩
  · exact key i (Or.inl rfl)
  · exact key i.rev (Or.inr (Or.inr (Or.inr rfl)))
  · refine key _ ?_
    have h1 := of_decide_eq_true h
    show triangleMark b d ∈ _
    rw [triangleMark]
    split_ifs with h0 h4
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd h1 (not_or.2 ⟨h0, h4⟩)
  · exact j.elim0

theorem proj_trianglePlace_mem {b : Bool} {y : (triangleCode b).Mark} (h : isEndMark b y = false) :
    TangleB.proj (trianglePlace b y) ∈ openDisc (1, 1 / 2) (5 / 16) := by
  rcases y with i | ⟨⟨d, hd⟩, r⟩ | ⟨j, -⟩
  · exact absurd (show true = false from h) (by decide)
  · have h1 : triangleRank b d ≠ 0 ∧ triangleRank b (triangleEdge b d) ≠ 4 :=
      not_or.1 (of_decide_eq_false h)
    have h2 := triangleMark_mem (b := b) hd
    have h3 : triangleHeight 1 ≤ trianglePar b d := triangleHeight_strictMono.monotone (by omega)
    have h4 : trianglePar b (triangleEdge b d) ≤ triangleHeight 3 :=
      triangleHeight_strictMono.monotone (by omega)
    change (3 / 8 : ℝ) ≤ _ at h3
    change _ ≤ (5 / 8 : ℝ) at h4
    have he := (entry_mem (triangleStrand d)).2
    refine proj_triangle_mem_disc_iff.2.2 ?_
    show triangleMark b d ∈ _
    constructor <;> linarith [h2.1, h2.2]
  · exact j.elim0

theorem outerMarks_subset (b : Bool) : outerMarks ⊆ range (trianglePlace b) := by
  rintro _ ⟨i, s, hs, rfl⟩
  rw [← triangle_arc_eq (moment b) i (notMem_of_mem_outerHeights hs)]
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨Sum.inl (Sum.inl i), rfl⟩
  · exact ⟨(Sum.inr (Sum.inl ⟨⟨Sum.inr (Sum.inl i), rfl⟩, 0⟩) : (triangleCode b).Mark), rfl⟩
  · have key : ∀ b (i : Fin 3), ∃ d, triangleOut d = true ∧ triangleStrand d = i ∧
        triangleRank b d ≠ 0 ∧ triangleRank b (triangleEdge b d) = 4 := by decide
    obtain ⟨d, hd, rfl, h0, h4⟩ := key b i
    refine ⟨(Sum.inr (Sum.inl ⟨⟨d, hd⟩, 0⟩) : (triangleCode b).Mark), ?_⟩
    show (triangleTangle (moment b)).arc _ (triangleMark b d) = _
    rw [triangleMark, if_neg h0, if_pos h4]
  · refine ⟨Sum.inl (Sum.inr i.rev), ?_⟩
    exact congrArg (fun i => (triangleTangle (moment b)).arc i 1) (Fin.rev_rev i)

/-- The arcs between consecutive marks have marks outside the disc as their ends. -/
theorem isEndMark_of_mem_arcs : ∀ b, ∀ e ∈ (triangleCode b).arcs,
    isEndMark b e.1 = true ∧ isEndMark b e.2 = true := by
  decide

/-- A mark before the move and the same mark after it. -/
def triangleRel (x : (triangleFrame false).diagram.Mark) (y : (triangleFrame true).diagram.Mark) :
    Prop :=
  (triangleFrame false).place x = (triangleFrame true).place y ∧
    TangleB.proj ((triangleFrame false).place x) ∉ openDisc (1, 1 / 2) (5 / 16)

/-- The marks of the two frames agree outside the disc. -/
theorem agreeOff_triangle : AgreeOff (triangleFrame false) (triangleFrame true) triangleRel
    (disc (1, 1 / 2) (5 / 16)) (openDisc (1, 1 / 2) (5 / 16)) := by
  have h : ∀ b (x : (triangleCode b).Mark),
      TangleB.proj (trianglePlace b x) ∉ openDisc (1, 1 / 2) (5 / 16) →
        trianglePlace b x ∈ outerMarks := fun b x hx =>
    trianglePlace_mem (by
      by_contra hcon
      exact hx (proj_trianglePlace_mem (Bool.eq_false_iff.2 hcon)))
  refine ⟨fun x y => Iff.rfl, fun x hx => ?_, fun y hy => ?_, fun p hp hU => ?_⟩
  · obtain ⟨y, hy⟩ := outerMarks_subset true (h false x hx)
    exact ⟨y, hy.symm, hx⟩
  · obtain ⟨x, hx⟩ := outerMarks_subset false (h true y hy)
    refine ⟨x, hx, ?_⟩
    show TangleB.proj (trianglePlace false x) ∉ _
    rwa [hx]
  · obtain ⟨i, s, -, rfl⟩ := (isGraphOf_triangleTangle 0).mem_carrier.1 hp
    have h1 := (proj_triangle_mem_disc_iff (t := 0) (i := i)).1.1 hU.1
    refine outerMarks_subset false ⟨i, s, ?_, rfl⟩
    rcases h1.1.eq_or_lt with h2 | h2
    · exact Or.inr (Or.inl h2.symm)
    · rcases h1.2.eq_or_lt with h3 | h3
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact absurd ((proj_triangle_mem_disc_iff (t := 0)).2.2 ⟨h2, h3⟩) hU.2

/-- The cobordism swept out by the three strands. -/
noncomputable def triangleCobordism : TangleCobordism (triangleTangle 0) (triangleTangle 1) :=
  .ofMotion isMotion_triangleTangle

/-- The second strand is moved across the crossing of the two others by one Reidemeister move. -/
theorem isReidemeisterStep_triangle : IsReidemeisterStep triangleCobordism.carrier
    (triangleFrame false) (triangleFrame true) 0 1 triangleRel := by
  have hm : ∀ b, ∀ e ∈ (triangleCode b).arcs,
      TangleB.proj (trianglePlace b e.1) ∉ openDisc (1, 1 / 2) (5 / 16) ∧
        TangleB.proj (trianglePlace b e.2) ∉ openDisc (1, 1 / 2) (5 / 16) := fun b e he =>
    (isEndMark_of_mem_arcs b e he).imp
      (fun h => proj_notMem_of_mem_outerMarks (trianglePlace_mem h))
      fun h => proj_notMem_of_mem_outerMarks (trianglePlace_mem h)
  refine ⟨triangleTangle, (1, 1 / 2), 5 / 16, 1 / 2, ⟨isMotion_triangleTangle.2, rfl,
    ⟨Equiv.refl _, fun i => rfl⟩, fun τ _ => ⟨hasStraightEnds_triangleTangle τ, fun x => Iff.rfl⟩⟩,
    by norm_num, fun x hx => ?_, fun τ _ => hasGenericProjection_triangleTangle,
    fun τ _ i s => ?_, Or.inr (Or.inr (Or.inr (Or.inr slidesTriangle_triangleTangle))),
    agreeOff_triangle, hm false, hm true⟩
  · have h : (x.1 - 1) ^ 2 + (x.2 - 1 / 2) ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := hx
    exact ⟨⟨by nlinarith, show _ < (2 : ℝ) by nlinarith⟩, by nlinarith,
      show _ < (1 : ℝ) by nlinarith⟩
  · rcases i with i | i
    · exact ⟨fun h => triangle_arc_eq τ i fun h1 =>
        h (proj_triangle_mem_disc_iff.1.2 (Ioo_subset_Icc_self h1)),
        fun h => proj_triangle_mem_disc_iff.1.2 (proj_triangle_mem_disc_iff.1.1 h)⟩
    · exact i.elim0

/-- Between the times `0` and `1` the cobordism shows that the second strand is moved across the
crossing of the two others. -/
theorem shows_triangle : triangleCobordism.Shows (triangleFrame false) (triangleFrame true)
    (some .reidemeister) triangleRel 0 1 := by
  have h {T : TangleB 3 0} {τ : ℝ} (hT : triangleTangle τ = T) : triangleCobordism.HasLevel T τ :=
    hT ▸ TangleCobordism.hasLevel_ofMotion isMotion_triangleTangle τ
  refine ⟨one_pos, ?_, ?_, isReidemeisterStep_triangle⟩
  · filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with τ hτ
    exact h (isMotion_triangleTangle.before τ hτ)
  · filter_upwards [isOpen_Ioi.mem_nhds (show (1 - 1 / 4 : ℝ) < 1 by norm_num)] with τ hτ
    exact h (isMotion_triangleTangle.after τ hτ)

end Step

end FurtherTheorems.TangleMovie
