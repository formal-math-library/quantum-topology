import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleSeams

/-!
# The seams of the allowed surfaces of a third move keep the colours

The seams of a local surface at two states of triangles pair the marks at the corners along local
strands. A finite check shows that, if the Euler characteristic is zero, the two ends of each
seam have their fringes on faces of one colour of a shading. So these seams may differ from the
standard ones, but only within what a comparison by coloured surfaces identifies.

## Main results

* `ClarkMorrisonWalker.IsFramedPair.exists_mate_of_isMinimalSeamSurface`.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.Triangle

/-- All marks. -/
def allMarks : List Mark :=
  [false, true].flatMap fun h => (List.finRange 3).flatMap fun k => [(h, k, false), (h, k, true)]

theorem mem_allMarks : ∀ m, m ∈ allMarks := by decide

namespace Frame

variable (F : Frame) (π : Pair)

/-- The fringed sides at the ends of a possible seam have one colour. -/
def IsColourKept (μ : Mark → Mark) (m : Mark) : Prop :=
  F.colour π (F.markSide π m true) = F.colour π (F.markSide π (μ m) true)

/-- The pairings of a list of marks of at most the given length, entries with exits on one local
strand. -/
def markPairings : ℕ → List Mark → List (List (Mark × Mark))
  | n + 1, m :: rest =>
    (rest.filter fun m' => (isEntry m' == !isEntry m) &&
      decide (π.strand (F.markSide π m true) = π.strand (F.markSide π m' true))).flatMap fun m' =>
      (markPairings n (rest.filter (· != m'))).map ((m, m') :: ·)
  | _, _ => [[]]

/-- The other mark of a pair. -/
def pairMate (l : List (Mark × Mark)) (m : Mark) : Mark :=
  ((l ++ l.map Prod.swap).find? fun p => p.1 == m).elim m Prod.snd

/-- A pairing of marks along local strands is among those of the list. -/
theorem exists_mem_markPairings {μ : Mark → Mark} :
    ∀ (n : ℕ) (ms : List Mark), ms.Nodup → ms.length ≤ n →
      (∀ m ∈ ms, μ m ∈ ms ∧ isEntry (μ m) = !isEntry m ∧ μ (μ m) = m ∧
        π.strand (F.markSide π m true) = π.strand (F.markSide π (μ m) true)) →
      ∃ l ∈ F.markPairings π n ms,
        (∀ p ∈ l, μ p.1 = p.2) ∧ ∀ m ∈ ms, ∃ p ∈ l, m = p.1 ∨ m = p.2
  | 0, ms, _, hlen, _ => ⟨[], by simp [markPairings],
      by simp, by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)]; simp⟩
  | n + 1, [], _, _, _ => ⟨[], by simp [markPairings], by simp, by simp⟩
  | n + 1, m :: rest, hnd, hlen, h => by
    obtain ⟨hmem, hflip, hinv, hstrand⟩ := h m (List.mem_cons_self ..)
    have hne : μ m ≠ m := fun e => by rw [e] at hflip; simp at hflip
    have hrest : μ m ∈ rest := (List.mem_cons.1 hmem).resolve_left hne
    obtain ⟨l, hl, hμ, hcov⟩ := exists_mem_markPairings n (rest.filter (· != μ m))
      (hnd.of_cons.filter _) ((List.length_filter_le _ _).trans (Nat.le_of_succ_le_succ hlen))
      fun x hx => by
        obtain ⟨hx, hxm⟩ := List.mem_filter.1 hx
        obtain ⟨h₁, h₂, h₃, h₄⟩ := h x (List.mem_cons_of_mem _ hx)
        have hxm' : x ≠ m := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hx)
        refine ⟨List.mem_filter.2 ⟨(List.mem_cons.1 h₁).resolve_left fun e => ?_, ?_⟩, h₂, h₃, h₄⟩
        · rw [← h₃, e] at hxm
          simp at hxm
        · simp only [bne_iff_ne, ne_eq]
          exact fun e => hxm' (by rw [← h₃, e, hinv])
    refine ⟨(m, μ m) :: l, ?_, ?_, ?_⟩
    · exact List.mem_flatMap.2 ⟨μ m, List.mem_filter.2 ⟨hrest, by simp [hflip, hstrand]⟩,
        List.mem_map_of_mem hl⟩
    · exact List.forall_mem_cons.2 ⟨rfl, hμ⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, List.mem_cons_self .., .inl rfl⟩
      · by_cases hxm : x = μ m
        · exact ⟨_, List.mem_cons_self .., .inr hxm⟩
        · obtain ⟨p, hp, hp'⟩ := hcov x (List.mem_filter.2 ⟨hx, by simpa using hxm⟩)
          exact ⟨p, List.mem_cons_of_mem _ hp, hp'⟩

/-- The pairs of a pairing start in the list. -/
theorem fst_mem_of_mem_markPairings :
    ∀ (n : ℕ) (ms : List Mark) (l), l ∈ F.markPairings π n ms → ∀ p ∈ l, p.1 ∈ ms
  | 0, _, l, hl, p, hp => by simp_all [markPairings]
  | n + 1, [], l, hl, p, hp => by simp_all [markPairings]
  | n + 1, m :: rest, l, hl, p, hp => by
    obtain ⟨m', -, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    rcases List.mem_cons.1 hp with rfl | hp
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _
        (List.mem_filter.1 (fst_mem_of_mem_markPairings n _ l' hl' p hp)).1

/-- The pairings found by the check agree on the marks. -/
theorem pairMate_eq {μ : Mark → Mark} {l : List (Mark × Mark)}
    (hinv : ∀ p ∈ l, μ p.2 = p.1) (hμ : ∀ p ∈ l, μ p.1 = p.2) {m : Mark}
    (hm : ∃ p ∈ l, m = p.1 ∨ m = p.2) : pairMate l m = μ m := by
  have hall : ∀ p ∈ l ++ l.map Prod.swap, μ p.1 = p.2 := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact hμ p hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hinv q hq
  rw [pairMate]
  rcases hf : (l ++ l.map Prod.swap).find? fun p => p.1 == m with _ | p
  · obtain ⟨p, hp, rfl | rfl⟩ := hm
    · exact absurd (List.find?_eq_none.1 hf p (List.mem_append_left _ hp)) (by simp)
    · exact absurd (List.find?_eq_none.1 hf p.swap
        (List.mem_append_right _ (List.mem_map_of_mem hp))) (by simp)
  · obtain rfl : p.1 = m := by simpa using List.find?_some hf
    rw [hf]
    exact (hall p (List.mem_of_find?_eq_some hf)).symm

/-- Counts see a pairing only at marks. -/
theorem bracket_congr {μ ν : Mark → Mark} (h : ∀ m, F.IsMark π m → μ m = ν m) (all : Bool)
    (E : Way → Way) : F.bracket π μ all E = F.bracket π ν all E := by
  have harc : F.arc π μ = F.arc π ν := funext fun x => by
    unfold arc
    split_ifs with hd
    · rcases hs : F.sideMark π x with _ | ⟨m, b⟩
      · rfl
      · have hx : F.markSide π m b = x := by simpa using List.find?_some hs
        subst hx
        simp only [Option.elim_some]
        rw [h m hd]
    · rfl
  simp only [bracket, curvePairs, harc]

/-- The marks of a pair of states. -/
def markList : List Mark := allMarks.filter fun m => decide (F.IsMark π m)

/-- The table behind `isColourKept_of_bracket_eq` for one pair of states. -/
private def PairingsKeepColours (i : Fin 7) : Prop :=
  ∀ F : Frame, ∀ l ∈ F.markPairings (Pair.ofMove i) 12 (F.markList (Pair.ofMove i)),
    (∀ m ∈ F.markList (Pair.ofMove i), F.colour (Pair.ofMove i)
        (F.markSide (Pair.ofMove i) m true) =
      F.colour (Pair.ofMove i) (F.markSide (Pair.ofMove i) (pairMate l m) true)) ∨
    ((F.brackets (Pair.ofMove i) (pairMate l) false (matchings.map ofMatching)).zipWith
      (fun a b => a != b)
      (F.brackets (Pair.ofMove i) (F.mate (Pair.ofMove i)) false
        (matchings.map ofMatching))).all id = true

private theorem pairingsKeepColours_zero : PairingsKeepColours 0 := by
  unfold PairingsKeepColours
  decide +kernel

private theorem pairingsKeepColours_one : PairingsKeepColours 1 := by
  unfold PairingsKeepColours
  decide +kernel

private theorem pairingsKeepColours_two : PairingsKeepColours 2 := by
  unfold PairingsKeepColours
  decide +kernel

private theorem pairingsKeepColours_three : PairingsKeepColours 3 := by
  unfold PairingsKeepColours
  decide +kernel

private theorem pairingsKeepColours_four : PairingsKeepColours 4 := by
  unfold PairingsKeepColours
  decide +kernel

private theorem pairingsKeepColours_five : PairingsKeepColours 5 := by
  unfold PairingsKeepColours
  decide +kernel

private theorem pairingsKeepColours_six : PairingsKeepColours 6 := by
  unfold PairingsKeepColours
  decide +kernel

private theorem pairingsKeepColours : ∀ i, PairingsKeepColours i
  | 0 => pairingsKeepColours_zero
  | 1 => pairingsKeepColours_one
  | 2 => pairingsKeepColours_two
  | 3 => pairingsKeepColours_three
  | 4 => pairingsKeepColours_four
  | 5 => pairingsKeepColours_five
  | 6 => pairingsKeepColours_six

/-- A pairing along local strands that counts like the standard seams keeps the colours. -/
theorem isColourKept_of_bracket_eq (i : Fin 7) {μ : Mark → Mark}
    (hμ : ∀ m, F.IsMark (Pair.ofMove i) m → F.IsMark (Pair.ofMove i) (μ m) ∧
      isEntry (μ m) = !isEntry m ∧ μ (μ m) = m)
    (hstrand : ∀ m, F.IsMark (Pair.ofMove i) m →
      (Pair.ofMove i).strand (F.markSide (Pair.ofMove i) m true) =
        (Pair.ofMove i).strand (F.markSide (Pair.ofMove i) (μ m) true))
    {E : Way → Way} (hE : Function.Involutive E) (hflip : ∀ y, E y ≠ y → (E y).2 = !y.2)
    (h : F.bracket (Pair.ofMove i) μ false E =
      F.bracket (Pair.ofMove i) (F.mate (Pair.ofMove i)) false E)
    (m : Mark) (hm : F.IsMark (Pair.ofMove i) m) : F.IsColourKept (Pair.ofMove i) μ m := by
  have hms : ∀ x, x ∈ F.markList (Pair.ofMove i) ↔ F.IsMark (Pair.ofMove i) x := fun x => by
    simp [markList, mem_allMarks]
  have hlen : (F.markList (Pair.ofMove i)).length ≤ 12 :=
    (List.length_filter_le _ _).trans (by decide)
  obtain ⟨l, hl, hμl, hcov⟩ := F.exists_mem_markPairings (Pair.ofMove i) (μ := μ) 12
    (F.markList (Pair.ofMove i)) ((show allMarks.Nodup by decide).filter _) hlen fun x hx =>
      ⟨(hms _).2 (hμ x ((hms x).1 hx)).1, (hμ x ((hms x).1 hx)).2.1, (hμ x ((hms x).1 hx)).2.2,
        hstrand x ((hms x).1 hx)⟩
  have hmem : ∀ p ∈ l, p.1 ∈ F.markList (Pair.ofMove i) := fun p hp =>
    fst_mem_of_mem_markPairings F _ _ _ l hl p hp
  have heq : ∀ x, F.IsMark (Pair.ofMove i) x → pairMate l x = μ x := fun x hx =>
    pairMate_eq (fun p hp => by rw [← hμl p hp]; exact (hμ _ ((hms _).1 (hmem p hp))).2.2) hμl
      (hcov x ((hms x).2 hx))
  rcases pairingsKeepColours i F l hl with hc | hne
  · rw [IsColourKept, ← heq m hm]
    exact hc m ((hms m).2 hm)
  · obtain ⟨g, hg, rfl⟩ := exists_ofMatching_eq hE hflip
    rw [F.brackets_eq_map, F.brackets_eq_map, List.zipWith_map, List.zipWith_self,
      List.all_map, List.all_eq_true] at hne
    have := hne _ (List.mem_map_of_mem hg)
    simp only [Function.comp_apply, id_eq, bne_iff_ne, ne_eq] at this
    exact absurd ((F.bracket_congr _ heq false _).trans h) this

end Frame

/-- The arcs, the sides and the slide keep the local strand. -/
theorem Frame.strand_steps : ∀ (i : Fin 7) (h : Bool) (x : Slot),
    (Pair.ofMove i).strand (h, partner ((Pair.ofMove i).state h) x) =
      (Pair.ofMove i).strand (h, x) ∧
    (Pair.ofMove i).strand (h, side x) = (Pair.ofMove i).strand (h, x) ∧
    (IsOut x → (Pair.ofMove i).strand (true, (Pair.ofMove i).across x) =
      (Pair.ofMove i).strand (false, x)) := by
  decide +kernel

/-- The sides without fringe have the other colour, so keep it as well. -/
theorem Frame.IsColourKept.colour_eq {F : Frame} {π : Pair} {μ : Mark → Mark} {m : Mark}
    (h : F.IsColourKept π μ m) (b : Bool) :
    F.colour π (F.markSide π (μ m) b) = F.colour π (F.markSide π m b) := by
  have hnot : ∀ (F : Frame) (s : Bool) (m : Mark),
      F.colour ⟨s, fun _ => false, fun _ => false⟩
          (F.markSide ⟨s, fun _ => false, fun _ => false⟩ m false) =
        !F.colour ⟨s, fun _ => false, fun _ => false⟩
          (F.markSide ⟨s, fun _ => false, fun _ => false⟩ m true) := by
    decide +kernel
  cases b
  · exact (hnot F π.slid (μ m)).trans ((congrArg (!·) h.symm).trans (hnot F π.slid m).symm)
  · exact h.symm

end Canon.UnorientedVirtualTangleDiagram.Triangle

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Sum Relation

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {F : Frame} {π : Pair}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}

namespace IsFramedPair

theorem placeSlot_injective (hP : IsFramedPair D D' B B' F π v base v' base' e G) :
    Injective hP.placeSlot := by
  rintro ⟨_ | _, x⟩ ⟨_ | _, y⟩ h <;> simp only [placeSlot, inl.injEq, inr.injEq, reduceCtorEq] at h
  · exact congrArg _ (cornerSlot_injective h)
  · exact congrArg _ (cornerSlot_injective h)

variable {i : Fin 7} (hP : IsFramedPair D D' B B' F (Pair.ofMove i) v base v' base' e G)
  (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  {join : EndPoint D D' → EndPoint D D' → Prop}
  (hjoin : ∀ z z', join z z' ↔ hP.joinedPoints φ false z z')
  {K : Set (Fin D.numCrossings)} (hK : ∀ c, c ∈ K ↔ ∃ k, v k = c)
include hjoin hK

/-- A local step between slots keeps to the corners and to one local strand. -/
private theorem localStrand_eq {a b} (h : EqvGen (LocalStep K (e '' K) join B B') a b) :
    Function.extend hP.placeSlot (fun x => some ((Pair.ofMove i).strand x)) (fun _ => none) a =
      Function.extend hP.placeSlot (fun x => some ((Pair.ofMove i).strand x))
        (fun _ => none) b := by
  set Ψ := Function.extend hP.placeSlot (fun x => some ((Pair.ofMove i).strand x))
    (fun _ => none)
  have hΨ : ∀ x, Ψ (hP.placeSlot x) = some ((Pair.ofMove i).strand x) :=
    hP.placeSlot_injective.extend_apply _ _
  refine Setoid.eqvGen_le (s := Setoid.ker Ψ) ?_ h
  rintro (z | z) (w | w) hzw
  · obtain ⟨hz, hw⟩ := hzw
    obtain ⟨k, hk⟩ := (hK _).1 hz
    obtain ⟨x, rfl⟩ := exists_cornerSlot_eq F.clockwise v base hk
    rcases hw with rfl | ⟨hs, rfl⟩
    · rw [hP.lower.smoothPartner_eq]
      exact (hΨ (false, x)).trans ((congrArg some (Frame.strand_steps i false x).1.symm).trans
        (hΨ (false, _)).symm)
    · rw [hP.lower.edge_eq x ((hP.forall_not_joinedPoints_left_iff φ x).1 fun q hq =>
        hs q ((hjoin _ _).2 hq))]
      exact (hΨ (false, x)).trans ((congrArg some (Frame.strand_steps i false x).2.1.symm).trans
        (hΨ (false, _)).symm)
  · obtain ⟨hz, hw⟩ := hzw
    obtain ⟨k, hk⟩ := (hK _).1 hz
    obtain ⟨x, rfl⟩ := exists_cornerSlot_eq F.clockwise v base hk
    obtain ⟨P, hout, h₁, h₂⟩ := (hjoin _ _).1 hw
    obtain rfl := inl_injective h₁
    obtain rfl : w = cornerSlot F.clockwise v' base' ((Pair.ofMove i).across x) := by
      simpa [hP.map_corner] using h₂
    have hx : IsOut x := by
      by_contra hx
      exact hout.resolve_left Bool.false_ne_true x hx rfl
    exact (hΨ (false, x)).trans ((congrArg some ((Frame.strand_steps i false x).2.2 hx).symm).trans
      (hΨ (true, _)).symm)
  · exact hzw.elim
  · obtain ⟨hz, hw⟩ := hzw
    obtain ⟨c, hc, hcz⟩ := hz
    obtain ⟨k, hk⟩ := (hP.corner_iff c).2 ((hK c).1 hc)
    obtain ⟨x, rfl⟩ := exists_cornerSlot_eq F.clockwise v' base' (hk.trans hcz)
    rcases hw with rfl | ⟨hs, rfl⟩
    · rw [hP.upper.smoothPartner_eq]
      exact (hΨ (true, x)).trans ((congrArg some (Frame.strand_steps i true x).1.symm).trans
        (hΨ (true, _)).symm)
    · rw [hP.upper.edge_eq x ((hP.forall_not_joinedPoints_right_iff φ x).1 fun p hp =>
        hs p ((hjoin _ _).2 hp))]
      exact (hΨ (true, x)).trans ((congrArg some (Frame.strand_steps i true x).2.1.symm).trans
        (hΨ (true, _)).symm)

/-- An allowed local surface has the seams of a pairing at the corners, which keeps to local strands
and keeps the colours, and vertical seams elsewhere. -/
theorem exists_mate_of_isMinimalSeamSurface
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    (hf : IsMinimalSeamSurface e K join B B' f) :
    ∃ μ, ∃ hμ : F.IsMarkPairing (Pair.ofMove i) μ,
      f = stateSurface (hP.isSeamPairing_liftMate hμ) join ∧ f.eulerChar = 0 ∧
        (∀ m, F.IsMark (Pair.ofMove i) m →
          (Pair.ofMove i).strand (F.markSide (Pair.ofMove i) m true) =
            (Pair.ofMove i).strand (F.markSide (Pair.ofMove i) (μ m) true)) ∧
        ∀ m, F.IsMark (Pair.ofMove i) m → F.IsColourKept (Pair.ofMove i) μ m := by
  obtain ⟨mate, hm, hvert, -, hlocal, rfl, hchi⟩ := hf
  have hK' : ∀ c, c ∈ e '' K ↔ ∃ k, v' k = c := fun c => by
    obtain ⟨c, rfl⟩ := e.surjective c
    rw [e.injective.mem_set_image, hP.corner_iff, hK]
  set slot := Sum.map (fun n => markSlot D B n true) (fun n => markSlot D' B' n true)
  -- the pairing at the corners
  have hcorner : ∀ m, ∃ m', hP.liftedMark m' = mate (hP.liftedMark m) ∧
      (Pair.ofMove i).strand (F.markSide (Pair.ofMove i) m.1 true) =
        (Pair.ofMove i).strand (F.markSide (Pair.ofMove i) m'.1 true) := by
    intro m
    have hmem : Sum.elim (fun n => n.1.1 ∈ K) (fun n => n.1.1 ∈ e '' K) (hP.liftedMark m) := by
      obtain ⟨⟨_ | _, k, t⟩, hk⟩ := m
      exacts [(hK _).2 ⟨k, rfl⟩, (hK' _).2 ⟨k, rfl⟩]
    have h := hP.localStrand_eq φ hjoin hK (hlocal _ hmem)
    simp only [slot, hP.map_markSlot_liftedMark m true, hP.placeSlot_injective.extend_apply] at h
    rcases hP.mark_cases (mate (hP.liftedMark m)) with ⟨m', hm'⟩ | ⟨n, hn, hne⟩ | ⟨n, hn, hne⟩
    · refine ⟨m', hm', ?_⟩
      simp only [← hm', hP.map_markSlot_liftedMark m' true,
        hP.placeSlot_injective.extend_apply] at h
      exact Option.some.inj h
    all_goals
      rw [hn, Function.extend_apply'] at h
      · exact absurd h (Option.some_ne_none _)
      rintro ⟨⟨_ | _, x⟩, hx⟩ <;> simp only [placeSlot, map_inl, map_inr, inl.injEq, inr.injEq,
        reduceCtorEq] at hx
      exact hne x.1 (congrArg Prod.fst hx)
  choose ν hν hstrand using hcorner
  let μ : Mark → Mark := fun m =>
    if hm : F.IsMark (Pair.ofMove i) m then (ν ⟨m, hm⟩).1 else m
  have hμv : ∀ m, μ m.1 = (ν m).1 := fun m => dif_pos m.2
  have hνν : ∀ m, ν (ν m) = m := fun m => hP.liftedMark_injective <| by
    rw [hν, hν]
    exact hm.1 _
  have hpair : F.IsMarkPairing (Pair.ofMove i) μ := fun m hmk => by
    have e₀ : μ m = (ν ⟨m, hmk⟩).1 := dif_pos hmk
    refine ⟨e₀ ▸ (ν ⟨m, hmk⟩).2, ?_, ?_⟩
    · rw [e₀, ← hP.isEntry_liftedMark, hν]
      exact (hm.2 _).trans (congrArg (! ·) (hP.isEntry_liftedMark _))
    · rw [e₀, hμv, hνν]
  have hmate : mate = hP.liftMate hpair := funext fun z => by
    have hvert' : ∀ m : StateMark D B, (∀ k, v k ≠ m.1.1) →
        mate (inl m) = hP.liftMate hpair (inl m) := fun m hne => by
      obtain ⟨⟨⟨c', hc'⟩, t'⟩, h₁, h₂, h₃⟩ := hvert m fun hc => ((hK _).1 hc).elim hne
      dsimp only at h₂ h₃
      subst h₂ h₃
      exact h₁.trans (hP.liftMate_inl hpair hne).symm
    rcases hP.mark_cases z with ⟨m, rfl⟩ | ⟨m, rfl, hne⟩ | ⟨m, rfl, hne⟩
    · rw [hP.liftMate_liftedMark, ← hν]
      exact congrArg hP.liftedMark (Subtype.ext (hμv m).symm)
    · exact hvert' m hne
    · set n : StateMark D B := (⟨e.symm m.1.1, (hP.isDisorientedAt_iff _
        (hP.forall_ne_symm hne)).1 (by simpa using m.1.2)⟩, m.2)
      have hn : hP.liftMate hpair (inl n) = inr m := by
        rw [hP.liftMate_inl hpair (hP.forall_ne_symm hne)]
        exact congrArg inr (Prod.ext (Subtype.ext (e.apply_symm_apply _)) rfl)
      have hn' : mate (inl n) = inr m := (hvert' n (hP.forall_ne_symm hne)).trans hn
      exact ((congrArg mate hn'.symm).trans (hm.1 _)).trans
        ((congrArg (hP.liftMate hpair) hn.symm).trans
          ((hP.isSeamPairing_liftMate hpair).1 _)).symm
  subst hmate
  have hμstrand : ∀ m, F.IsMark (Pair.ofMove i) m →
      (Pair.ofMove i).strand (F.markSide (Pair.ofMove i) m true) =
        (Pair.ofMove i).strand (F.markSide (Pair.ofMove i) (μ m) true) := fun m hmk =>
    (hstrand ⟨m, hmk⟩).trans (congrArg (fun x => (Pair.ofMove i).strand
      (F.markSide (Pair.ofMove i) x true)) (hμv ⟨m, hmk⟩).symm)
  refine ⟨μ, hpair, rfl, hchi, hμstrand, ?_⟩
  obtain ⟨E, hinv, hflip, hclass, hstop⟩ := hP.lower.exists_wayPairing
  refine F.isColourKept_of_bracket_eq i hpair hμstrand hinv hflip ?_
  · have h₁ := hP.four_mul_eulerChar φ hpair hclass hstop false hjoin
    have h₂ := hP.four_mul_eulerChar φ (F.isMarkPairing_mate i) hclass hstop false hjoin
    rw [hP.eulerChar_eq_zero φ hjoin] at h₂
    rw [hchi] at h₁
    omega

end IsFramedPair

end Canon.ClarkMorrisonWalker
