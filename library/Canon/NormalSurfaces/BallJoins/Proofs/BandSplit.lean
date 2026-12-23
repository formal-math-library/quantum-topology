/-
A strip with both ends at one part of the other side.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.BandSplitCut

/-!
# A strip with both ends at one part

A strip on the side `false` of a filling has both ends in one part of the side `true`.  The ball at
the strip is cut in three: the middle ball joins the ball beyond the cap, and meets what is left of
the side `false` in two discs, one at each long side of the strip.

## Main results

* `NormalSurfaces.BallFilling.exists_band_split`: the new filling and the ball at the strip.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces.BallFilling

variable {X : Type*} [TopologicalSpace X] {R : Set X} {side side' : Bool → Set X}
  {F : BallFilling R side} {δ G G' H H' : Set X} {a c : F.index}

/-- The colours of the new filling. -/
private def splitColour (F : BallFilling R side) (i : Option F.index) : Bool :=
  i.elim false F.colour

/-- The four kinds of new balls. -/
private theorem split_cases (a c : F.index) (i : Option F.index) :
    i = none ∨ i = some a ∨ i = some c ∨ ∃ j, i = some j ∧ j ≠ a ∧ j ≠ c := by
  rcases i with - | j
  · exact .inl rfl
  by_cases h1 : j = a
  · exact .inr (.inl (congrArg some h1))
  by_cases h2 : j = c
  · exact .inr (.inr (.inl (congrArg some h2)))
  exact .inr (.inr (.inr ⟨j, rfl, h1, h2⟩))

namespace SplitCut

variable (P : SplitCut F side' δ G G' H H' a c)

/-- The middle piece has the ends of the band in the sphere. -/
private theorem middle_inter : P.M ∩ R = G ∪ G' := by
  rw [← P.n_inter_end, inter_assoc, P.n_inter, inter_comm, P.site.inter_end]

/-- The ball at the band is in the old one. -/
private theorem n_subset : P.n ⊆ F.block a :=
  P.union_eq ▸ subset_union_left.trans subset_union_left

/-- The ball over the part at the ends and the band. -/
private def joined : Set X :=
  F.block c ∪ P.n

open Classical in
/-- The balls of the new filling, with one more beside the second long side. -/
private noncomputable def balls (i : Option F.index) : Set X :=
  i.elim P.second.B fun j => if j = a then P.first.B else if j = c then P.joined else F.block j

/-- Over the part of the band is the ball beside the first long side. -/
private theorem balls_band : P.balls (some a) = P.first.B :=
  if_pos rfl

/-- Over the part at the ends is the joined ball. -/
private theorem balls_joined : P.balls (some c) = P.joined :=
  (if_neg P.site.ne.symm).trans (if_pos rfl)

/-- Over the remaining parts the balls are unchanged. -/
private theorem balls_of_ne {j : F.index} (h₁ : j ≠ a) (h₂ : j ≠ c) :
    P.balls (some j) = F.block j :=
  (if_neg h₁).trans (if_neg h₂)

/-- A point of another old ball is in another new one. -/
private theorem exists_mem_balls {j : F.index} {x : X} (hja : j ≠ a) (hx : x ∈ F.block j) :
    ∃ k : Option F.index, k ≠ none ∧ k ≠ some a ∧ x ∈ P.balls k := by
  by_cases hjc : j = c
  · exact ⟨some c, Option.some_ne_none c, fun e => P.site.ne (Option.some_inj.1 e).symm,
      P.balls_joined.symm ▸ .inl (hjc ▸ hx)⟩
  · exact ⟨some j, Option.some_ne_none j, fun e => hja (Option.some_inj.1 e),
      (P.balls_of_ne hja hjc).symm ▸ hx⟩

/-- A point of the old ball at the band is in one of its three pieces. -/
private theorem mem_or_mem {x : X} (hx : x ∈ F.block a) :
    x ∈ P.first.B ∨ x ∈ P.second.B ∨ x ∈ P.n := by
  rcases P.union_eq.superset hx with (h | h) | h
  exacts [.inr (.inr h), .inl h, .inr (.inl h)]

/-- The new balls cover. -/
private theorem iUnion_balls : ⋃ i, P.balls i = univ := eq_univ_of_forall fun x => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (F.iUnion_block.superset (mem_univ x))
  by_cases hja : j = a
  · rcases P.mem_or_mem (x := x) (hja ▸ hj) with hx | hx | hx
    exacts [mem_iUnion.2 ⟨some a, P.balls_band.symm ▸ hx⟩, mem_iUnion.2 ⟨none, hx⟩,
      mem_iUnion.2 ⟨some c, P.balls_joined.symm ▸ .inr hx⟩]
  · obtain ⟨k, -, -, hk⟩ := P.exists_mem_balls hja hj
    exact mem_iUnion.2 ⟨k, hk⟩

/-- New balls of one side are disjoint. -/
private theorem disjoint_balls {i j : Option F.index} (hij : i ≠ j)
    (hcol : F.splitColour i = F.splitColour j) : Disjoint (P.balls i) (P.balls j) := by
  have hs := P.site
  have hTo : ∀ {T : Set X} {k}, T ⊆ F.block a → k ≠ a → false = F.colour k →
      Disjoint T (F.block k) := fun hT hk hck =>
    (F.disjoint_block_of_colour (Ne.symm hk) (hs.colour_band.trans hck)).mono_left hT
  have hNo : ∀ {k}, k ≠ a → k ≠ c → F.colour c = F.colour k → Disjoint P.joined (F.block k) :=
    fun hka hk hck =>
      (F.disjoint_block_of_colour (Ne.symm hk) hck).union_left (P.disjoint _ hka hk)
  rcases split_cases a c i with rfl | rfl | rfl | ⟨i, rfl, hia, hic⟩ <;>
    rcases split_cases a c j with rfl | rfl | rfl | ⟨j, rfl, hja, hjc⟩ <;>
    simp only [splitColour, Option.elim_none, Option.elim_some, hs.colour_band,
      hs.colour_end] at hcol <;>
    first
      | exact absurd rfl hij
      | exact Bool.noConfusion hcol
      | skip
  · exact P.balls_band.symm ▸ P.disjoint_sides.symm
  · exact (P.balls_of_ne hja hjc).symm ▸ hTo P.second.subset hja hcol
  · exact P.balls_band.symm ▸ P.disjoint_sides
  · rw [P.balls_band, P.balls_of_ne hja hjc]
    exact hTo P.first.subset hja hcol
  · rw [P.balls_joined, P.balls_of_ne hja hjc]
    exact hNo hja hjc (hs.colour_end.trans hcol)
  · exact (P.balls_of_ne hia hic).symm ▸ (hTo P.second.subset hia hcol.symm).symm
  · rw [P.balls_band, P.balls_of_ne hia hic]
    exact (hTo P.first.subset hia hcol.symm).symm
  · rw [P.balls_joined, P.balls_of_ne hia hic]
    exact (hNo hia hic (hs.colour_end.trans hcol.symm)).symm
  · rw [P.balls_of_ne hia hic, P.balls_of_ne hja hjc]
    exact F.disjoint_block_of_colour (fun e => hij (congrArg some e)) hcol

variable [T2Space X]

omit [T2Space X] in
/-- The bounding set of a ball beside a long side. -/
private theorem isBallPair_balls_side {K : Set X} (s : SideCut F a c δ (G ∪ G') K P.M P.n)
    {i : Option F.index} (hi : i = none ∨ i = some a) (hB : P.balls i = s.B) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (P.balls i)
      (P.balls i ∩ R ∪ ⋃ j : {j // j ≠ i}, P.balls i ∩ P.balls j) := by
  rw [hB]
  refine isBallPair_congr_rim s.isBallPair_ball ?_
  ext x
  refine and_congr_right fun hxB => ⟨fun hx => ?_, fun hx => ?_⟩
  · rcases hx with (hx | hx) | hx
    · exact .inl hx
    · obtain ⟨⟨j, hj⟩, -, hxj⟩ := mem_iUnion.1 hx
      obtain ⟨k, hk1, hk2, hk⟩ := P.exists_mem_balls hj hxj
      exact .inr (mem_iUnion.2 ⟨⟨k, fun e => hi.elim (fun e' => hk1 (e.trans e'))
        fun e' => hk2 (e.trans e')⟩, hxB, hk⟩)
    · refine .inr (mem_iUnion.2 ⟨⟨some c, fun e => hi.elim
        (fun e' => Option.some_ne_none c (e.trans e'))
        fun e' => P.site.ne (Option.some_inj.1 (e.trans e')).symm⟩, hxB, ?_⟩)
      exact P.balls_joined.symm ▸ .inr (s.inter_eq.superset hx).1
  · rcases hx with hx | hx
    · exact .inl (.inl hx)
    obtain ⟨⟨k, hki⟩, -, hxk⟩ := mem_iUnion.1 hx
    have hblock : ∀ {j}, j ≠ a → x ∈ F.block j →
        x ∈ s.B ∩ R ∪ (⋃ j : {j // j ≠ a}, s.B ∩ F.block j) ∪ s.Δ := fun {j} hj hxj =>
      .inl (.inr (mem_iUnion.2 ⟨⟨j, hj⟩, hxB, hxj⟩))
    rcases split_cases a c k with rfl | rfl | rfl | ⟨k, rfl, hka, hkc⟩
    · rw [hi.resolve_left (Ne.symm hki), P.balls_band] at hB
      exact absurd hxk (disjoint_left.1 P.disjoint_sides (hB.superset hxB))
    · rw [hi.resolve_right (Ne.symm hki)] at hB
      exact absurd (hB.superset hxB) (disjoint_left.1 P.disjoint_sides (P.balls_band.subset hxk))
    · rcases P.balls_joined.subset hxk with hx' | hx'
      exacts [hblock P.site.ne.symm hx', .inr (s.inter_eq.subset ⟨hx', hxB⟩)]
    · exact hblock hka ((P.balls_of_ne hka hkc).subset hxk)

/-- The joined ball is a ball. -/
private theorem isBallPair_balls_joined :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (P.balls (some c))
      (P.balls (some c) ∩ R ∪ ⋃ j : {j // j ≠ some c}, P.balls (some c) ∩ P.balls j) := by
  have hs := P.site
  have hMK : P.M ⊆ F.block a ∩ F.block c := fun x hx =>
    ⟨P.n_subset (P.n_inter_end.superset hx).2, (P.n_inter_end.superset hx).1⟩
  have hN := isBallPair_union (F.isBallPair_block c) P.isBallPair_n P.isBallPair_middle
    P.n_inter_end (fun x hx => .inr (mem_iUnion.2 ⟨⟨a, hs.ne⟩, (hMK hx).2, (hMK hx).1⟩))
    (fun x hx => .inl (.inr hx))
  have hne : ∀ {k : Option F.index}, k = none ∨ k = some a → k ≠ some c := fun hk e => by
    subst e
    exact hk.elim (Option.some_ne_none c) fun e' => hs.ne (Option.some_inj.1 e').symm
  rw [P.balls_joined]
  refine isBallPair_congr_rim hN ?_
  ext x
  refine and_congr_right fun hxN => ?_
  have hside : x ∈ P.first.B ∨ x ∈ P.second.B →
      x ∈ P.joined ∩ R ∪ ⋃ j : {j // j ≠ some c}, P.joined ∩ P.balls j := fun hx => hx.elim
    (fun hx => .inr (mem_iUnion.2 ⟨⟨some a, hne (.inr rfl)⟩, hxN, P.balls_band.symm ▸ hx⟩))
    fun hx => .inr (mem_iUnion.2 ⟨⟨none, hne (.inl rfl)⟩, hxN, hx⟩)
  constructor
  · rintro ⟨hxC, hout⟩
    have hMcase : x ∈ P.M → x ∈ P.joined ∩ R ∪ ⋃ j : {j // j ≠ some c}, P.joined ∩ P.balls j :=
        fun hxM => by
      rcases by_contra fun hn' => hout ⟨hxM, hn'⟩ with (hh | hh) | hh
      · exact .inl ⟨hxN, hs.subset_sphere (hs.arcs_subset.1 hh)⟩
      · exact hside (.inl (P.first.inter_end.superset (P.first.piece_inter.superset hh).1).1)
      · exact hside (.inr (P.second.inter_end.superset (P.second.piece_inter.superset hh).1).1)
    rcases hxC with ⟨hxc, hxR⟩ | ⟨-, (hh | hh) | hh | hh⟩
    · rcases hxR with hxR | hxR
      · exact .inl ⟨hxN, F.part_subset c hxR⟩
      obtain ⟨⟨j, hjc⟩, -, hxj⟩ := mem_iUnion.1 hxR
      by_cases hja : j = a
      · rcases P.mem_or_mem (x := x) (hja ▸ hxj) with hh | hh | hh
        exacts [hside (.inl hh), hside (.inr hh), hMcase (P.n_inter_end.subset ⟨hxc, hh⟩)]
      · exact .inr (mem_iUnion.2 ⟨⟨some j, fun e => hjc (Option.some_inj.1 e)⟩, hxN,
          (P.balls_of_ne hja hjc).symm ▸ hxj⟩)
    · exact .inl ⟨hxN, hs.subset_sphere hh⟩
    · exact hMcase hh
    · exact hside (.inl (P.first.inter_eq.superset hh).2)
    · exact hside (.inr (P.second.inter_eq.superset hh).2)
  · intro hx
    obtain hxR | ⟨k, hk, hxk⟩ : x ∈ R ∨ ∃ k, k ≠ some c ∧ x ∈ P.balls k :=
      hx.imp And.right fun h => by
        obtain ⟨k, -, hk⟩ := mem_iUnion.1 h
        exact ⟨k.1, k.2, hk⟩
    · refine ⟨?_, fun h' => h'.2 (.inl (.inl (P.middle_inter.subset ⟨h'.1, hxR⟩)))⟩
      rcases hxN with hxc | hxn
      exacts [.inl ⟨hxc, .inl ((F.block_inter c).subset ⟨hxc, hxR⟩)⟩,
        .inr ⟨hxn, .inl (.inl (P.n_inter.subset ⟨hxn, hxR⟩))⟩]
    -- a point of another ball is not inside the middle piece
    obtain ⟨j, hjc, hxj, hout, hΔ⟩ : ∃ j, j ≠ c ∧ x ∈ F.block j ∧
        (x ∈ P.M → x ∈ G ∪ G' ∪ P.first.m ∪ P.second.m) ∧
        (x ∈ P.n → x ∈ P.first.Δ ∪ P.second.Δ) := by
      rcases split_cases a c k with rfl | rfl | rfl | ⟨j, rfl, hja, hjc⟩
      · exact ⟨a, hs.ne, P.second.subset hxk, fun hM => .inr (P.second.piece_inter.subset
          ⟨P.second.inter_end.subset ⟨hxk, (hMK hM).2⟩, hM⟩),
          fun hn => .inr (P.second.inter_eq.subset ⟨hn, hxk⟩)⟩
      · rw [P.balls_band] at hxk
        exact ⟨a, hs.ne, P.first.subset hxk, fun hM => .inl (.inr (P.first.piece_inter.subset
          ⟨P.first.inter_end.subset ⟨hxk, (hMK hM).2⟩, hM⟩)),
          fun hn => .inl (P.first.inter_eq.subset ⟨hn, hxk⟩)⟩
      · exact absurd rfl hk
      · rw [P.balls_of_ne hja hjc] at hxk
        exact ⟨j, hjc, hxk,
          fun hM => absurd hxk (disjoint_left.1 (P.disjoint j hja hjc)
            (P.n_inter_end.superset hM).2),
          fun hn => absurd hxk (disjoint_left.1 (P.disjoint j hja hjc) hn)⟩
    refine ⟨?_, fun h' => h'.2 (hout h'.1)⟩
    rcases hxN with hxc | hxn
    exacts [.inl ⟨hxc, .inr (mem_iUnion.2 ⟨⟨j, hjc⟩, hxc, hxj⟩)⟩, .inr ⟨hxn, .inr (hΔ hxn)⟩]

/-- The bounding sets of the new balls. -/
private theorem isBallPair_balls (i : Option F.index) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (P.balls i)
      (P.balls i ∩ R ∪ ⋃ j : {j // j ≠ i}, P.balls i ∩ P.balls j) := by
  rcases split_cases a c i with rfl | rfl | rfl | ⟨i, rfl, hia, hic⟩
  · exact P.isBallPair_balls_side P.second (.inl rfl) rfl
  · exact P.isBallPair_balls_side P.first (.inr rfl) P.balls_band
  · exact P.isBallPair_balls_joined
  rw [P.balls_of_ne hia hic]
  refine isBallPair_congr_rim (F.isBallPair_block i) ?_
  ext x
  refine and_congr_right fun hxi => ⟨fun hx => ?_, fun hx => ?_⟩
  · rcases hx with hx | hx
    · exact .inl ⟨hxi, F.part_subset i hx⟩
    obtain ⟨⟨j, hj⟩, -, hxj⟩ := mem_iUnion.1 hx
    have hother : ∀ k : Option F.index, k ≠ some i → x ∈ P.balls k →
        x ∈ F.block i ∩ R ∪ ⋃ j : {j // j ≠ some i}, F.block i ∩ P.balls j :=
      fun k hk hxk => .inr (mem_iUnion.2 ⟨⟨k, hk⟩, hxi, hxk⟩)
    by_cases hja : j = a
    · rcases P.mem_or_mem (x := x) (hja ▸ hxj) with hx' | hx' | hx'
      exacts [hother (some a) (fun e => hia (Option.some_inj.1 e).symm) (P.balls_band.symm ▸ hx'),
        hother none (Option.some_ne_none i).symm hx',
        absurd hxi (disjoint_left.1 (P.disjoint i hia hic) hx')]
    by_cases hjc : j = c
    · exact hother (some c) (fun e => hic (Option.some_inj.1 e).symm)
        (P.balls_joined.symm ▸ .inl (hjc ▸ hxj))
    · exact hother (some j) (fun e => hj (Option.some_inj.1 e))
        ((P.balls_of_ne hja hjc).symm ▸ hxj)
  · rcases hx with hx | hx
    · exact .inl ((F.block_inter i).subset hx)
    obtain ⟨⟨k, hk⟩, -, hxk⟩ := mem_iUnion.1 hx
    have hin : ∀ j, j ≠ i → x ∈ F.block j →
        x ∈ F.part i ∪ ⋃ j : {j // j ≠ i}, F.block i ∩ F.block j :=
      fun j hj hxj => .inr (mem_iUnion.2 ⟨⟨j, hj⟩, hxi, hxj⟩)
    rcases split_cases a c k with rfl | rfl | rfl | ⟨k, rfl, hka, hkc⟩
    · exact hin a (Ne.symm hia) (P.second.subset hxk)
    · exact hin a (Ne.symm hia) (P.first.subset (P.balls_band.subset hxk))
    · exact hin c (Ne.symm hic) ((P.balls_joined.subset hxk).resolve_right fun hx' =>
        disjoint_left.1 (P.disjoint i hia hic) hx' hxi)
    · exact hin k (fun e => hk (congrArg some e)) ((P.balls_of_ne hka hkc).subset hxk)

/-- A ball beside a long side meets the joined one in a disc with rim on the sphere. -/
private theorem isBallPair_side_inter_joined {K : Set X}
    (s : SideCut F a c δ (G ∪ G') K P.M P.n) :
    IsBallPair (EuclideanSpace ℝ (Fin 2)) (s.B ∩ P.joined) R := by
  have hint : s.S ∩ s.Δ = s.m := by
    ext x
    simp only [← s.piece_inter, ← s.inter_eq, ← s.inter_end, mem_inter_iff,
      ← Set.ext_iff.1 P.n_inter_end x]
    tauto
  rw [joined, inter_union_distrib_left, s.inter_end, inter_comm s.B P.n, s.inter_eq]
  refine isBallPair_congr_rim (isBallPair_disc_union s.isBallPair_piece s.isBallPair_disc
    s.isBallPair_chord hint subset_union_right subset_union_right) ?_
  ext x
  constructor
  · rintro ⟨hx, hxC, hnm⟩
    refine ⟨hx, ?_⟩
    have hm0 : x ∈ s.m → x ∈ R := fun hh =>
      (s.chord_inter.superset (by_contra fun hn' => hnm ⟨hh, hn'⟩)).2
    rcases hxC with ⟨-, hh | hh⟩ | ⟨-, hh | hh⟩
    exacts [hh, hm0 hh, P.site.subset_sphere (s.inter_band.superset hh).2, hm0 hh]
  · rintro ⟨hx, hxR⟩
    refine ⟨hx, ?_, fun h' => h'.2 (s.chord_inter.subset ⟨h'.1, hxR⟩)⟩
    rcases hx with hx | hx
    · exact .inl ⟨hx, .inl hxR⟩
    · exact .inr ⟨hx, .inl (s.inter_band.subset ⟨(s.inter_eq.superset hx).2,
        P.n_inter.subset ⟨(s.inter_eq.superset hx).1, hxR⟩⟩)⟩

/-- A further cap of the old ball is on one side of the band. -/
private theorem side_inter_block {j : F.index} (hja : j ≠ a) (hjc : j ≠ c) :
    (P.first.B ∩ F.block j = F.block a ∩ F.block j ∧ Disjoint P.second.B (F.block j)) ∨
      (P.second.B ∩ F.block j = F.block a ∩ F.block j ∧ Disjoint P.first.B (F.block j)) := by
  have hsub : F.block a ∩ F.block j ⊆ P.first.B ∪ P.second.B := fun x hx =>
    (P.mem_or_mem hx.1).imp id fun h => h.resolve_right fun hn =>
      disjoint_left.1 (P.disjoint j hja hjc) hn hx.2
  have hpre : IsPreconnected (F.block a ∩ F.block j) := by
    rcases F.disjoint_or_cap hja.symm with hd | hK
    · exact hd.inter_eq ▸ isPreconnected_empty
    · exact hK.isConnected.isPreconnected
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ P.first.isBallPair_ball.isClosed
    P.second.isBallPair_ball.isClosed hsub (by rw [P.disjoint_sides.inter_eq, inter_empty])
    with h | h
  · exact .inl ⟨subset_antisymm (inter_subset_inter_left _ P.first.subset) fun x hx => ⟨h hx, hx.2⟩,
      disjoint_left.2 fun x hx hxj =>
        disjoint_left.1 P.disjoint_sides (h ⟨P.second.subset hx, hxj⟩) hx⟩
  · exact .inr ⟨subset_antisymm (inter_subset_inter_left _ P.second.subset)
      fun x hx => ⟨h hx, hx.2⟩, disjoint_left.2 fun x hx hxj =>
        disjoint_left.1 P.disjoint_sides hx (h ⟨P.first.subset hx, hxj⟩)⟩

/-- New balls of the two sides are disjoint or meet in caps. -/
private theorem disjoint_or_cap_balls {i j : Option F.index} (hi : F.splitColour i = false)
    (hj : F.splitColour j = true) : Disjoint (P.balls i) (P.balls j) ∨
      IsBallPair (EuclideanSpace ℝ (Fin 2)) (P.balls i ∩ P.balls j) R := by
  have hs := P.site
  rcases split_cases a c j with rfl | rfl | rfl | ⟨j, rfl, hja, hjc⟩
  · exact Bool.noConfusion hj
  · exact Bool.noConfusion (hs.colour_band.symm.trans hj)
  · rw [P.balls_joined]
    rcases split_cases a c i with rfl | rfl | rfl | ⟨i, rfl, hia, hic⟩
    · exact .inr (P.isBallPair_side_inter_joined P.second)
    · rw [P.balls_band]
      exact .inr (P.isBallPair_side_inter_joined P.first)
    · exact Bool.noConfusion (hi.symm.trans hs.colour_end)
    · rw [P.balls_of_ne hia hic, joined, disjoint_iff_inter_eq_empty, inter_union_distrib_left,
        (P.disjoint i hia hic).symm.inter_eq, union_empty, ← disjoint_iff_inter_eq_empty]
      exact F.disjoint_or_cap hic
  · rw [P.balls_of_ne hja hjc]
    have hcap := F.disjoint_or_cap hja.symm
    rw [disjoint_iff_inter_eq_empty] at hcap ⊢
    rcases split_cases a c i with rfl | rfl | rfl | ⟨i, rfl, hia, hic⟩
    · rcases P.side_inter_block hja hjc with ⟨-, hd⟩ | ⟨he, -⟩
      exacts [.inl hd.inter_eq, show P.second.B ∩ F.block j = ∅ ∨ _ from he.symm ▸ hcap]
    · rw [P.balls_band]
      rcases P.side_inter_block hja hjc with ⟨he, -⟩ | ⟨-, hd⟩
      exacts [he.symm ▸ hcap, .inl hd.inter_eq]
    · exact Bool.noConfusion (hi.symm.trans hs.colour_end)
    · rw [P.balls_of_ne hia hic, ← disjoint_iff_inter_eq_empty]
      refine F.disjoint_or_cap fun e => ?_
      exact Bool.noConfusion (hi.symm.trans ((congrArg F.colour e).trans hj))

omit [T2Space X] in
/-- The sides of the new filling. -/
private theorem side_eq (b : Bool) : side' b =
    ⋃ i : {i : Option F.index // F.splitColour i = b}, P.balls i.1 ∩ R := by
  have hs := P.site
  have hmem : ∀ {x} {b : Bool} (j : F.index), x ∈ F.part j → F.colour j = b → x ∈ side b :=
    fun j hx hj => hj ▸ F.part_subset_side j hx
  cases b with
  | false =>
    refine subset_antisymm (fun x hx => ?_) (iUnion_subset ?_)
    · have hxs : x ∈ side false := hs.strip.false_eq.subset (.inl hx)
      obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 ((F.iUnion_part false).superset hxs)
      have hxR := F.part_subset j hxj
      by_cases hja : j = a
      · have hB : x ∈ P.first.B ∨ x ∈ P.second.B := by
          rcases P.mem_or_mem (x := x) (hja ▸ F.part_subset_block j hxj) with hh | hh | hh
          · exact .inl hh
          · exact .inr hh
          · rcases hs.strip.inter_false.subset ⟨P.n_inter.subset ⟨hh, hxR⟩, hx⟩ with h' | h'
            exacts [.inl (P.first.inter_band.superset h').1,
              .inr (P.second.inter_band.superset h').1]
        exact hB.elim (fun hh => mem_iUnion.2
            ⟨⟨some a, hs.colour_band⟩, P.balls_band.symm ▸ hh, hxR⟩)
          fun hh => mem_iUnion.2 ⟨⟨none, rfl⟩, hh, hxR⟩
      have hjc : j ≠ c := fun e => by rw [e, hs.colour_end] at hj; exact Bool.noConfusion hj
      exact mem_iUnion.2 ⟨⟨some j, hj⟩,
        (P.balls_of_ne hja hjc).symm ▸ F.part_subset_block j hxj, hxR⟩
    · rintro ⟨i, hi⟩ x hx
      have hT : ∀ {T K : Set X}, T ⊆ F.block a → T ∩ δ = K → K ⊆ H ∪ H' → x ∈ T →
          x ∈ side' false := fun hTB hTδ hK hxT => by
        have hxa : x ∈ F.part a := (F.block_inter a).subset ⟨hTB hxT, hx.2⟩
        exact (hs.strip.false_eq.superset (hmem a hxa hs.colour_band)).elim id fun hd =>
          (hs.strip.inter_false.superset (hK (hTδ.subset ⟨hxT, hd⟩))).2
      rcases split_cases a c i with rfl | rfl | rfl | ⟨i, rfl, hia, hic⟩
      · exact hT P.second.subset P.second.inter_band subset_union_right hx.1
      · exact hT P.first.subset P.first.inter_band subset_union_left (P.balls_band.subset hx.1)
      · exact Bool.noConfusion (hs.colour_end.symm.trans hi)
      · have hxi := (P.balls_of_ne hia hic).subset hx.1
        exact (hs.strip.false_eq.superset (hmem i ((F.block_inter i).subset ⟨hxi, hx.2⟩) hi))
          |>.resolve_right fun hd => disjoint_left.1 (hs.disjoint i hia hic) hd hxi
  | true =>
    rw [hs.strip.true_eq]
    refine subset_antisymm (fun x hx => ?_) (iUnion_subset ?_)
    · rcases hx with hx | hx
      · obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 ((F.iUnion_part true).superset hx)
        by_cases hjc : j = c
        · exact mem_iUnion.2 ⟨⟨some c, hs.colour_end⟩,
            P.balls_joined.symm ▸ .inl (hjc ▸ F.part_subset_block j hxj), F.part_subset j hxj⟩
        · have hja : j ≠ a := fun e => by rw [e, hs.colour_band] at hj; exact Bool.noConfusion hj
          exact mem_iUnion.2 ⟨⟨some j, hj⟩,
            (P.balls_of_ne hja hjc).symm ▸ F.part_subset_block j hxj, F.part_subset j hxj⟩
      · exact mem_iUnion.2 ⟨⟨some c, hs.colour_end⟩,
          P.balls_joined.symm ▸ .inr (P.n_inter.superset hx).1, hs.subset_sphere hx⟩
    · rintro ⟨i, hi⟩ x hx
      rcases split_cases a c i with rfl | rfl | rfl | ⟨i, rfl, hia, hic⟩
      · exact Bool.noConfusion hi
      · exact Bool.noConfusion (hs.colour_band.symm.trans hi)
      · rcases P.balls_joined.subset hx.1 with hx' | hx'
        exacts [.inl (hmem c ((F.block_inter c).subset ⟨hx', hx.2⟩) hs.colour_end),
          .inr (P.n_inter.subset ⟨hx', hx.2⟩)]
      · exact .inl (hmem i
          ((F.block_inter i).subset ⟨(P.balls_of_ne hia hic).subset hx.1, hx.2⟩) hi)

omit [T2Space X] in
/-- The old side `false` is the new one and the ball at the band. -/
private theorem solid_false_eq : F.solid false =
    (⋃ i : {i : Option F.index // F.splitColour i = false}, P.balls i.1) ∪ P.n := by
  have hs := P.site
  ext x
  simp only [solid, mem_iUnion, mem_union]
  constructor
  · rintro ⟨⟨j, hj⟩, hx⟩
    by_cases hja : j = a
    · rcases P.mem_or_mem (x := x) (hja ▸ hx) with hx' | hx' | hx'
      exacts [.inl ⟨⟨some a, hs.colour_band⟩, P.balls_band.symm ▸ hx'⟩, .inl ⟨⟨none, rfl⟩, hx'⟩,
        .inr hx']
    have hjc : j ≠ c := fun e => by rw [e, hs.colour_end] at hj; exact Bool.noConfusion hj
    exact .inl ⟨⟨some j, hj⟩, (P.balls_of_ne hja hjc).symm ▸ hx⟩
  · rintro (⟨⟨i, hi⟩, hx⟩ | hx)
    · rcases split_cases a c i with rfl | rfl | rfl | ⟨i, rfl, hia, hic⟩
      exacts [⟨⟨a, hs.colour_band⟩, P.second.subset hx⟩,
        ⟨⟨a, hs.colour_band⟩, P.first.subset (P.balls_band.subset hx)⟩,
        Bool.noConfusion (hs.colour_end.symm.trans hi),
        ⟨⟨i, hi⟩, (P.balls_of_ne hia hic).subset hx⟩]
    · exact ⟨⟨a, hs.colour_band⟩, P.n_subset hx⟩

omit [T2Space X] in
/-- The ball at the band meets the new side `false` in the two discs. -/
private theorem solid_inter :
    (⋃ i : {i : Option F.index // F.splitColour i = false}, P.balls i.1) ∩ P.n =
      P.first.Δ ∪ P.second.Δ := by
  have hs := P.site
  refine subset_antisymm ?_ fun x hx => hx.elim
    (fun h' => ⟨mem_iUnion.2 ⟨⟨some a, hs.colour_band⟩,
      P.balls_band.symm ▸ (P.first.inter_eq.superset h').2⟩, (P.first.inter_eq.superset h').1⟩)
    fun h' => ⟨mem_iUnion.2 ⟨⟨none, rfl⟩, (P.second.inter_eq.superset h').2⟩,
      (P.second.inter_eq.superset h').1⟩
  rintro x ⟨hx, hxn⟩
  obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.1 hx
  rcases split_cases a c i with rfl | rfl | rfl | ⟨i, rfl, hia, hic⟩
  exacts [.inr (P.second.inter_eq.subset ⟨hxn, hxi⟩),
    .inl (P.first.inter_eq.subset ⟨hxn, P.balls_band.subset hxi⟩),
    Bool.noConfusion (hs.colour_end.symm.trans hi),
    absurd ((P.balls_of_ne hia hic).subset hxi) (disjoint_left.1 (P.disjoint i hia hic) hxn)]

end SplitCut
variable [T2Space X]

variable (F)

/-- **A strip with both ends at one part of the side `true`**: the ball at the strip joins its ball
and meets the new side `false` in two discs, one at each long side. -/
theorem exists_band_split {δ G G' H H' : Set X} (h : IsStrip side side' δ G G' H H')
    (hsame : ∃ i, F.colour i = true ∧ (F.part i ∩ G).Nonempty ∧ (F.part i ∩ G').Nonempty) :
    ∃ (F' : BallFilling R side') (n Rn D C D' C' : Set X),
      IsBallPair (EuclideanSpace ℝ (Fin 3)) n Rn ∧ n ∩ R = δ ∧ δ ⊆ Rn ∧
      F.solid false = F'.solid false ∪ n ∧ IsBallPair (EuclideanSpace ℝ (Fin 2)) D C ∧
      IsBallPair (EuclideanSpace ℝ (Fin 2)) D' C' ∧ Disjoint D D' ∧ D ⊆ Rn ∧ D' ⊆ Rn ∧
      D ∩ δ = H ∧ H ⊆ C ∧ D' ∩ δ = H' ∧ H' ⊆ C' ∧ F'.solid false ∩ n = D ∪ D' := by
  classical
  have := F.finite
  have hG := h.isBallPair_end G (mem_insert _ _)
  have hG' := h.isBallPair_end G' (mem_insert_of_mem _ (mem_singleton _))
  obtain ⟨a, c, c', ha, hc, hc', hδa, hGc, hGc', hδG, hδdisj⟩ :=
    F.exists_band_parts (b := false) h.isBallPair h.subset h.inter_true hG hG'
  rw [Bool.not_false] at hc hc'
  obtain rfl : c = c' := by
    obtain ⟨i, hi, ⟨x, hxi, hxG⟩, y, hyi, hyG⟩ := hsame
    have h1 : i = c := by_contra fun e =>
      disjoint_left.1 (F.disjoint_part i c e (hi.trans hc.symm)) hxi (hGc hxG)
    have h2 : i = c' := by_contra fun e =>
      disjoint_left.1 (F.disjoint_part i c' e (hi.trans hc'.symm)) hyi (hGc' hyG)
    exact h1.symm.trans h2
  have hca : c ≠ a := fun e => by rw [← e, hc] at ha; exact Bool.noConfusion ha
  have hGGδ : G ∪ G' ⊆ δ := fun x hx => h.rim_subset (.inl (.inl hx))
  obtain ⟨P⟩ := nonempty_splitCut (side' := side') ⟨h, ha, hc, hδa, union_subset hGc hGc',
    subset_antisymm (hδG c hca)
      fun x hx => ⟨hGGδ hx, F.part_subset_block c (union_subset hGc hGc' hx)⟩,
    fun j hja hjc => hδdisj j hja hjc hjc⟩
  obtain ⟨F', e, he⟩ := exists_ballFilling_of_blocks F.isClosed_sphere F.splitColour P.balls
    P.iUnion_balls (fun i j => P.disjoint_balls) P.isBallPair_balls
    (fun i j => P.disjoint_or_cap_balls) P.side_eq
  have hsolid := F'.solid_eq_of_equiv e _ P.balls he false
  have hsub : ∀ {K : Set X} (s : SideCut F a c δ (G ∪ G') K P.M P.n), s.Δ ∩ δ = K := fun {K} s => by
    rw [← s.inter_eq, inter_assoc, s.inter_band, inter_eq_right]
    exact fun x hx => (P.n_inter.superset (s.inter_band.superset hx).2).1
  exact ⟨F', P.n, _, P.first.Δ, _, P.second.Δ, _, P.isBallPair_n, P.n_inter,
    subset_union_left.trans subset_union_left, hsolid ▸ P.solid_false_eq,
    P.first.isBallPair_disc, P.second.isBallPair_disc,
    P.disjoint_sides.mono (fun x hx => (P.first.inter_eq.superset hx).2)
      fun x hx => (P.second.inter_eq.superset hx).2,
    subset_union_left.trans subset_union_right, subset_union_right.trans subset_union_right,
    hsub P.first, subset_union_left, hsub P.second, subset_union_left, hsolid ▸ P.solid_inter⟩

end NormalSurfaces.BallFilling
