/-
A strip between two parts of the other side.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.BandMergeCut
import Canon.NormalSurfaces.BallJoins.Proofs.CapSides
import Canon.NormalSurfaces.BallJoins.Proofs.Joins

/-!
# A strip between two parts

A strip on the side `false` of a filling has its ends in two parts of the side `true`.  The strip
with two narrow strips in the caps at its ends is a disc, along which a ball is cut off.  This
ball joins the balls over the two parts, and meets what is left of the side `false` in one disc.

## Main results

* `NormalSurfaces.BallFilling.exists_band_merge`: the new filling and the ball at the strip.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces.BallFilling

variable {X : Type*} [TopologicalSpace X] {R : Set X} {side side' : Bool → Set X}
  {F : BallFilling R side} {δ G G' H H' : Set X} {a c₁ c₂ : F.index} [T2Space X]

namespace MergeCut

variable (P : MergeCut F side' δ G G' H H' a c₁ c₂)

omit [T2Space X] in
/-- The ball at the band is in the old one. -/
private theorem n_subset : P.n ⊆ F.block a :=
  P.union_eq ▸ subset_union_left

omit [T2Space X] in
/-- The rest is in the old ball. -/
private theorem rest_subset : P.W ⊆ F.block a :=
  P.union_eq ▸ subset_union_right

/-- The ball over the two parts joined by the band. -/
private def joined : Set X :=
  F.block c₁ ∪ P.n ∪ F.block c₂

open Classical in
/-- The balls of the new filling, with that over `c₂` in the joined one. -/
private noncomputable def balls (i : {i : F.index // i ≠ c₂}) : Set X :=
  if i.1 = a then P.W else if i.1 = c₁ then P.joined else F.block i.1

omit [T2Space X] in
/-- Over the part of the band is the rest of its ball. -/
private theorem balls_band {i : {i : F.index // i ≠ c₂}} (hi : i.1 = a) : P.balls i = P.W :=
  if_pos hi

omit [T2Space X] in
/-- Over the first end is the joined ball. -/
private theorem balls_joined {i : {i : F.index // i ≠ c₂}} (hi : i.1 = c₁) :
    P.balls i = P.joined :=
  (if_neg fun e => P.site.ne₁ (e.symm.trans hi)).trans (if_pos hi)

omit [T2Space X] in
/-- Over the remaining parts the balls are unchanged. -/
private theorem balls_of_ne {i : {i : F.index // i ≠ c₂}} (h₁ : i.1 ≠ a) (h₂ : i.1 ≠ c₁) :
    P.balls i = F.block i.1 :=
  (if_neg h₁).trans (if_neg h₂)

omit [T2Space X] in
/-- A point of an old ball is in a new one. -/
private theorem exists_mem_balls {j : F.index} {x : X} (hja : j ≠ a) (hx : x ∈ F.block j) :
    ∃ k : {i : F.index // i ≠ c₂}, k.1 ≠ a ∧ x ∈ P.balls k ∧
      (k.1 = j ∨ k.1 = c₁ ∧ j = c₂) := by
  by_cases h2 : j = c₂
  · exact ⟨⟨c₁, P.site.ne⟩, P.site.ne₁.symm,
      (P.balls_joined (i := ⟨c₁, P.site.ne⟩) rfl).symm ▸ .inr (h2 ▸ hx), .inr ⟨rfl, h2⟩⟩
  by_cases h1 : j = c₁
  · exact ⟨⟨j, h2⟩, hja, (P.balls_joined (i := ⟨j, h2⟩) h1).symm ▸ .inl (.inl (h1 ▸ hx)),
      .inl rfl⟩
  · exact ⟨⟨j, h2⟩, hja, (P.balls_of_ne (i := ⟨j, h2⟩) hja h1).symm ▸ hx, .inl rfl⟩

omit [T2Space X] in
/-- The new balls cover. -/
private theorem iUnion_balls : ⋃ i, P.balls i = univ := eq_univ_of_forall fun x => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (F.iUnion_block.superset (mem_univ x))
  by_cases hja : j = a
  · rcases P.union_eq.superset (hja ▸ hj) with hx | hx
    · exact mem_iUnion.2 ⟨⟨c₁, P.site.ne⟩, (P.balls_joined (i := ⟨c₁, P.site.ne⟩) rfl).symm ▸
        .inl (.inr hx)⟩
    · exact mem_iUnion.2 ⟨⟨a, P.site.ne₂⟩, (P.balls_band (i := ⟨a, P.site.ne₂⟩) rfl).symm ▸ hx⟩
  · obtain ⟨k, -, hk, -⟩ := P.exists_mem_balls hja hj
    exact mem_iUnion.2 ⟨k, hk⟩

omit [T2Space X] in
/-- New balls of one side are disjoint. -/
private theorem disjoint_balls {i j : {i : F.index // i ≠ c₂}} (hij : i ≠ j)
    (hc : F.colour i.1 = F.colour j.1) : Disjoint (P.balls i) (P.balls j) := by
  have hs := P.site
  have hne : i.1 ≠ j.1 := fun e => hij (Subtype.ext e)
  have hWo : ∀ k : {i : F.index // i ≠ c₂}, k.1 ≠ a → F.colour a = F.colour k.1 →
      Disjoint P.W (P.balls k) := fun k hk hck => by
    have hk1 : k.1 ≠ c₁ := fun e => by
      rw [e, hs.colour_band, hs.colour₁] at hck; exact Bool.noConfusion hck
    rw [P.balls_of_ne hk hk1]
    exact (F.disjoint_block_of_colour (Ne.symm hk) hck).mono_left P.rest_subset
  have hNo : ∀ k : {i : F.index // i ≠ c₂}, k.1 ≠ c₁ → F.colour c₁ = F.colour k.1 →
      Disjoint P.joined (P.balls k) := fun k hk hck => by
    have hka : k.1 ≠ a := fun e => by
      rw [e, hs.colour_band, hs.colour₁] at hck; exact Bool.noConfusion hck
    rw [P.balls_of_ne hka hk]
    exact ((F.disjoint_block_of_colour (Ne.symm hk) hck).union_left
      (P.disjoint _ hka hk k.2)).union_left (F.disjoint_block_of_colour (Ne.symm k.2)
        ((hs.colour₂.trans hs.colour₁.symm).trans hck))
  by_cases hia : i.1 = a
  · rw [P.balls_band hia]
    exact hWo j (fun e => hne (hia.trans e.symm)) (hia ▸ hc)
  by_cases hic : i.1 = c₁
  · rw [P.balls_joined hic]
    exact hNo j (fun e => hne (hic.trans e.symm)) (hic ▸ hc)
  by_cases hja : j.1 = a
  · rw [P.balls_band hja]
    exact (hWo i hia (hja ▸ hc.symm)).symm
  by_cases hjc : j.1 = c₁
  · rw [P.balls_joined hjc]
    exact (hNo i hic (hjc ▸ hc.symm)).symm
  · rw [P.balls_of_ne hia hic, P.balls_of_ne hja hjc]
    exact F.disjoint_block_of_colour hne hc

omit [T2Space X] in
/-- The bounding set of the rest of the old ball. -/
private theorem isBallPair_balls_band {i : {i : F.index // i ≠ c₂}} (hi : i.1 = a) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (P.balls i)
      (P.balls i ∩ R ∪ ⋃ j : {j // j ≠ i}, P.balls i ∩ P.balls j) := by
  rw [P.balls_band hi]
  refine isBallPair_congr_rim P.isBallPair_rest ?_
  ext x
  refine and_congr_right fun hxW => ⟨fun hx => ?_, fun hx => ?_⟩
  · rcases hx with (hx | hx) | hx
    · exact .inl hx
    · obtain ⟨⟨j, hj⟩, -, hxj⟩ := mem_iUnion.1 hx
      obtain ⟨k, hka, hk, -⟩ := P.exists_mem_balls hj hxj
      exact .inr (mem_iUnion.2 ⟨⟨k, fun e => hka (e ▸ hi)⟩, hxW, hk⟩)
    · refine .inr (mem_iUnion.2 ⟨⟨⟨c₁, P.site.ne⟩, fun e =>
        P.site.ne₁ (hi.symm.trans (congrArg Subtype.val e).symm)⟩, hxW, ?_⟩)
      exact (P.balls_joined (i := ⟨c₁, P.site.ne⟩) rfl).symm ▸
        .inl (.inr (P.inter_eq.superset hx).1)
  · rcases hx with hx | hx
    · exact .inl (.inl hx)
    obtain ⟨⟨k, hk⟩, -, hxk⟩ := mem_iUnion.1 hx
    have hka : k.1 ≠ a := fun e => hk (Subtype.ext (e.trans hi.symm))
    have hblock : ∀ {j}, j ≠ a → x ∈ F.block j →
        x ∈ P.W ∩ R ∪ (⋃ j : {j // j ≠ a}, P.W ∩ F.block j) ∪ P.Δ := fun {j} hj hxj =>
      .inl (.inr (mem_iUnion.2 ⟨⟨j, hj⟩, hxW, hxj⟩))
    by_cases hkc : k.1 = c₁
    · rw [P.balls_joined hkc] at hxk
      rcases hxk with (hx' | hx') | hx'
      exacts [hblock P.site.ne₁.symm hx', .inr (P.inter_eq.subset ⟨hx', hxW⟩),
        hblock P.site.ne₂.symm hx']
    · exact hblock hka ((P.balls_of_ne hka hkc).subset hxk)

/-- The joined ball is a ball. -/
private theorem isBallPair_balls_joined {i : {i : F.index // i ≠ c₂}} (hi : i.1 = c₁) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (P.balls i)
      (P.balls i ∩ R ∪ ⋃ j : {j // j ≠ i}, P.balls i ∩ P.balls j) := by
  have hs := P.site
  have hTT' : Disjoint P.first.T P.second.T := hs.disjoint_blocks.mono
    (P.first.strip_subset.trans inter_subset_right) (P.second.strip_subset.trans inter_subset_right)
  have hN := isBallPair_union (isBallPair_union (F.isBallPair_block c₁) P.isBallPair_n
      P.first.isBallPair_strip P.n_inter₁ (fun x hx => .inr (mem_iUnion.2 ⟨⟨a, hs.ne₁⟩,
        (P.first.strip_subset hx).2, (P.first.strip_subset hx).1⟩))
      fun x hx => .inl (.inl (.inl hx)))
    (F.isBallPair_block c₂) P.second.isBallPair_strip
    (by rw [union_inter_distrib_right, hs.disjoint_blocks.inter_eq, empty_union, inter_comm,
      P.n_inter₂])
    (fun x hx => ⟨.inr ⟨(P.n_inter₂.superset hx).2, .inl (.inr hx)⟩,
      fun hx' => disjoint_left.1 hTT' hx'.1 hx⟩)
    (fun x hx => .inr (mem_iUnion.2 ⟨⟨a, hs.ne₂⟩, (P.second.strip_subset hx).2,
      (P.second.strip_subset hx).1⟩))
  rw [P.balls_joined hi]
  refine isBallPair_congr_rim hN ?_
  ext x
  refine and_congr_right fun hxN => ?_
  have hW : x ∈ P.W → x ∈ P.joined ∩ R ∪ ⋃ j : {j // j ≠ i}, P.joined ∩ P.balls j := fun hx =>
    .inr (mem_iUnion.2 ⟨⟨⟨a, hs.ne₂⟩, fun e => hs.ne₁ ((congrArg Subtype.val e).trans hi)⟩, hxN,
      (P.balls_band (i := ⟨a, hs.ne₂⟩) rfl).symm ▸ hx⟩)
  have hR : x ∈ R → x ∈ P.joined ∩ R ∪ ⋃ j : {j // j ≠ i}, P.joined ∩ P.balls j := fun hx =>
    .inl ⟨hxN, hx⟩
  constructor
  · rintro ⟨hxC, hn2⟩
    have hold : ∀ {c : F.index}, F.colour c = true →
        (x ∈ F.block a ∩ F.block c → x ∈ P.W ∨ x ∈ R) → x ∈ F.block c →
        x ∈ F.part c ∪ (⋃ j : {j // j ≠ c}, F.block c ∩ F.block j) →
        x ∈ P.joined ∩ R ∪ ⋃ j : {j // j ≠ i}, P.joined ∩ P.balls j := by
      intro c hc hcapc hxc hx
      rcases hx with hx | hx
      · exact hR (F.part_subset c hx)
      obtain ⟨⟨j, hjc⟩, -, hxj⟩ := mem_iUnion.1 hx
      by_cases hja : j = a
      · exact (hcapc ⟨hja ▸ hxj, hxc⟩).elim hW hR
      obtain ⟨k, -, hk, hkj⟩ := P.exists_mem_balls hja hxj
      have hjb : F.colour j ≠ true := fun e =>
        disjoint_left.1 (F.disjoint_block_of_colour hjc (e.trans hc.symm)) hxj hxc
      refine .inr (mem_iUnion.2 ⟨⟨k, fun e => ?_⟩, hxN, hk⟩)
      rcases hkj with hkj | ⟨-, hkj⟩
      · exact hjb (hkj ▸ (congrArg F.colour ((congrArg Subtype.val e).trans hi)).trans hs.colour₁)
      · exact hjb (hkj ▸ hs.colour₂)
    have hopen : x ∈ P.first.T → x ∉ P.first.T \ (G ∪ P.first.χ) → x ∈ P.W ∨ x ∈ R :=
        fun hxT hn1 => by
      rcases not_not.1 (fun hh : x ∉ G ∪ P.first.χ => hn1 ⟨hxT, hh⟩) with hx' | hx'
      exacts [.inr (hs.subset_sphere (hs.arcs_subset.1 hx')),
        .inl (P.rest_inter₁.superset (P.first.arc_subset_rest hx')).1]
    have hopen' : x ∈ P.second.T → x ∈ P.W ∨ x ∈ R := fun hxT => by
      rcases not_not.1 (fun hh : x ∉ G' ∪ P.second.χ => hn2 ⟨hxT, hh⟩) with hx' | hx'
      exacts [.inr (hs.subset_sphere (hs.arcs_subset.2.1 hx')),
        .inl (P.rest_inter₂.superset (P.second.arc_subset_rest hx')).1]
    rcases hxC with ⟨-, ⟨hx1, hx1'⟩ | ⟨-, hxM⟩, hn1⟩ | ⟨hx2, hx2'⟩
    · exact hold hs.colour₁ (fun hh => (P.first.union_eq.superset hh).elim
        (fun hT => hopen hT hn1) fun hL => .inl (P.rest_inter₁.superset hL).1) hx1 hx1'
    · rcases hxM with ((hx' | hx') | hx') | hx'
      exacts [(hopen hx' hn1).elim hW hR, hR (hs.subset_sphere hx'), (hopen' hx').elim hW hR,
        hW (P.inter_eq.superset hx').2]
    · exact hold hs.colour₂ (fun hh => (P.second.union_eq.superset hh).elim hopen'
        fun hL => .inl (P.rest_inter₂.superset hL).1) hx2 hx2'
  · intro hx
    obtain hxR | ⟨k, hk, hxk⟩ : x ∈ R ∨ ∃ k, k ≠ i ∧ x ∈ P.balls k := hx.imp And.right fun h => by
      obtain ⟨k, -, hk⟩ := mem_iUnion.1 h
      exact ⟨k.1, k.2, hk⟩
    · have hsph : ∀ c, x ∈ F.block c →
          x ∈ F.part c ∪ ⋃ j : {j // j ≠ c}, F.block c ∩ F.block j := fun c hxc =>
        .inl ((F.block_inter c).subset ⟨hxc, hxR⟩)
      have hn1 : x ∉ P.first.T \ (G ∪ P.first.χ) := fun h' =>
        h'.2 (.inl (P.first.strip_inter.subset ⟨h'.1, hxR⟩))
      refine ⟨?_, fun h' => h'.2 (.inl (P.second.strip_inter.subset ⟨h'.1, hxR⟩))⟩
      rcases hxN with (hxc | hxn) | hxc
      exacts [.inl ⟨.inl hxc, .inl ⟨hxc, hsph _ hxc⟩, hn1⟩,
        .inl ⟨.inr hxn, .inr ⟨hxn, .inl (.inl (.inr (P.n_inter.subset ⟨hxn, hxR⟩)))⟩, hn1⟩,
        .inr ⟨hxc, hsph _ hxc⟩]
    -- a point of another ball is not inside the glued strips
    have hkc : k.1 ≠ c₁ := fun e => hk (Subtype.ext (e.trans hi.symm))
    obtain ⟨j, hj1, hj2, hxj, hout, hΔ⟩ : ∃ j, j ≠ c₁ ∧ j ≠ c₂ ∧ x ∈ F.block j ∧
        (x ∉ P.first.T \ (G ∪ P.first.χ) ∧ x ∉ P.second.T \ (G' ∪ P.second.χ)) ∧
        (x ∈ P.n → x ∈ P.Δ) := by
      by_cases hka : k.1 = a
      · rw [P.balls_band hka] at hxk
        exact ⟨a, hs.ne₁, hs.ne₂, P.rest_subset hxk,
          ⟨fun h' => h'.2 (.inr (P.first.inter_eq.subset
              ⟨h'.1, P.rest_inter₁.subset ⟨hxk, (P.first.strip_subset h'.1).2⟩⟩)),
            fun h' => h'.2 (.inr (P.second.inter_eq.subset
              ⟨h'.1, P.rest_inter₂.subset ⟨hxk, (P.second.strip_subset h'.1).2⟩⟩))⟩,
          fun hxn => P.inter_eq.subset ⟨hxn, hxk⟩⟩
      · rw [P.balls_of_ne hka hkc] at hxk
        exact ⟨k.1, hkc, k.2, hxk,
          ⟨fun h' => disjoint_left.1
              (P.first.disjoint_block hs.colour_band hs.colour₁ hka hkc) h'.1 hxk,
            fun h' => disjoint_left.1
              (P.second.disjoint_block hs.colour_band hs.colour₂ hka k.2) h'.1 hxk⟩,
          fun hxn => absurd hxk (disjoint_left.1 (P.disjoint k.1 hka hkc k.2) hxn)⟩
    refine ⟨?_, hout.2⟩
    rcases hxN with (hxc | hxn) | hxc
    exacts [.inl ⟨.inl hxc, .inl ⟨hxc, .inr (mem_iUnion.2 ⟨⟨j, hj1⟩, hxc, hxj⟩)⟩, hout.1⟩,
      .inl ⟨.inr hxn, .inr ⟨hxn, .inr (hΔ hxn)⟩, hout.1⟩,
      .inr ⟨hxc, .inr (mem_iUnion.2 ⟨⟨j, hj2⟩, hxc, hxj⟩)⟩]

/-- The bounding sets of the new balls. -/
private theorem isBallPair_balls (i : {i : F.index // i ≠ c₂}) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (P.balls i)
      (P.balls i ∩ R ∪ ⋃ j : {j // j ≠ i}, P.balls i ∩ P.balls j) := by
  by_cases hia : i.1 = a
  · exact P.isBallPair_balls_band hia
  by_cases hic : i.1 = c₁
  · exact P.isBallPair_balls_joined hic
  rw [P.balls_of_ne hia hic]
  refine isBallPair_congr_rim (F.isBallPair_block i.1) ?_
  ext x
  refine and_congr_right fun hxi => ⟨fun hx => ?_, fun hx => ?_⟩
  · rcases hx with hx | hx
    · exact .inl ⟨hxi, F.part_subset i.1 hx⟩
    obtain ⟨⟨j, hj⟩, -, hxj⟩ := mem_iUnion.1 hx
    by_cases hja : j = a
    · exact .inr (mem_iUnion.2 ⟨⟨⟨a, P.site.ne₂⟩, fun e => hia (congrArg Subtype.val e).symm⟩,
        hxi, (P.balls_band (i := ⟨a, P.site.ne₂⟩) rfl).symm ▸ (P.union_eq.superset
          (hja ▸ hxj)).resolve_left (disjoint_right.1 (P.disjoint i.1 hia hic i.2) hxi)⟩)
    obtain ⟨k, -, hk, hkj⟩ := P.exists_mem_balls hja hxj
    refine .inr (mem_iUnion.2 ⟨⟨k, fun e => ?_⟩, hxi, hk⟩)
    rcases hkj with hkj | ⟨hkj, -⟩
    exacts [hj (hkj.symm.trans (congrArg Subtype.val e)),
      hic ((congrArg Subtype.val e).symm.trans hkj)]
  · rcases hx with hx | hx
    · exact .inl ((F.block_inter i.1).subset hx)
    obtain ⟨⟨k, hk⟩, -, hxk⟩ := mem_iUnion.1 hx
    have hin : ∀ j, j ≠ i.1 → x ∈ F.block j →
        x ∈ F.part i.1 ∪ ⋃ j : {j // j ≠ i.1}, F.block i.1 ∩ F.block j :=
      fun j hj hxj => .inr (mem_iUnion.2 ⟨⟨j, hj⟩, hxi, hxj⟩)
    by_cases hka : k.1 = a
    · exact hin a (Ne.symm hia) (P.rest_subset ((P.balls_band hka).subset hxk))
    by_cases hkc : k.1 = c₁
    · rcases (P.balls_joined hkc).subset hxk with (hx' | hx') | hx'
      exacts [hin c₁ (Ne.symm hic) hx',
        absurd hxi (disjoint_left.1 (P.disjoint i.1 hia hic i.2) hx'), hin c₂ (Ne.symm i.2) hx']
    · exact hin k.1 (fun e => hk (Subtype.ext e)) ((P.balls_of_ne hka hkc).subset hxk)

/-- The rest meets the joined ball in a disc with rim on the sphere. -/
private theorem isBallPair_rest_inter_joined :
    IsBallPair (EuclideanSpace ℝ (Fin 2)) (P.W ∩ P.joined) R := by
  have hs := P.site
  obtain ⟨hGδ, hG'δ, hEδ⟩ := hs.arcs_subset
  have hδR := hs.subset_sphere
  have hΔR : P.Δ ∩ R ⊆ H ∪ H' := fun x hx => by
    have hn : x ∈ δ := P.n_inter.subset ⟨(P.inter_eq.superset hx.1).1, hx.2⟩
    exact (P.rest_inter.subset ⟨(P.inter_eq.superset hx.1).2, hx.2⟩).resolve_left fun h => h.2 hn
  have hEΔ : H ∪ H' ⊆ P.Δ := fun x hx => P.inter_eq.subset
    ⟨(P.n_inter.superset (hEδ hx)).1, (P.rest_inter.superset (.inr hx)).1⟩
  have hΔχ : P.Δ ∩ P.first.L = P.first.χ := by
    rw [← P.inter_eq, ← P.rest_inter₁, inter_assoc, ← inter_assoc P.W P.W, inter_self,
      inter_comm P.W, ← inter_assoc, inter_comm P.n, P.n_inter₁, ← P.first.inter_eq,
      ← P.rest_inter₁]
    exact subset_antisymm (fun x hx => ⟨hx.1, hx.2, (P.first.strip_subset hx.1).2⟩)
      fun x hx => ⟨hx.1, hx.2.1⟩
  have hint : (P.Δ ∪ P.first.L) ∩ P.second.L = P.second.χ := by
    refine subset_antisymm ?_ fun x hx => ⟨.inl (P.inter_eq.subset
      ⟨(P.n_inter₂.superset (P.second.arc_subset_strip hx)).2,
        (P.rest_inter₂.superset (P.second.arc_subset_rest hx)).1⟩), P.second.arc_subset_rest hx⟩
    rintro x ⟨hx | hx, hx'⟩
    · exact P.second.inter_eq.subset ⟨P.n_inter₂.subset
        ⟨(P.second.rest_subset hx').2, (P.inter_eq.superset hx).1⟩, hx'⟩
    · exact absurd (P.second.rest_subset hx').2
        (disjoint_left.1 hs.disjoint_blocks (P.first.rest_subset hx).2)
  have hχΔ' : P.second.χ ⊆ P.Δ := fun x hx => P.inter_eq.subset
    ⟨(P.n_inter₂.superset (P.second.arc_subset_strip hx)).2,
      (P.rest_inter₂.superset (P.second.arc_subset_rest hx)).1⟩
  rw [show P.W ∩ P.joined = P.Δ ∪ P.first.L ∪ P.second.L by
    rw [joined, inter_union_distrib_left, inter_union_distrib_left, P.rest_inter₁, P.rest_inter₂,
      inter_comm P.W P.n, P.inter_eq, union_comm P.first.L]]
  refine isBallPair_congr_rim (isBallPair_disc_union
    (isBallPair_disc_union P.isBallPair_disc P.first.isBallPair_rest P.first.isBallPair_arc hΔχ
      (fun x hx => .inl (.inr hx)) subset_union_right)
    P.second.isBallPair_rest P.second.isBallPair_arc hint
    (fun x hx => ⟨.inl ⟨hχΔ' hx, .inr hx⟩, fun h' => disjoint_left.1 hs.disjoint_blocks
      (P.first.strip_subset (P.first.arc_subset_strip h'.1)).2
      (P.second.strip_subset (P.second.arc_subset_strip hx)).2⟩) subset_union_right) ?_
  ext x
  constructor
  · rintro ⟨hx, hxC, hn2⟩
    refine ⟨hx, ?_⟩
    have hA₁ : x ∉ P.first.χ \ (G ∩ (H ∪ H')) → x ∈ P.first.χ → x ∈ R := fun hn hC =>
      hδR (hGδ (by_contra fun hh => hn ⟨hC, fun hh' => hh hh'.1⟩))
    have hA₂ : x ∈ P.second.χ → x ∈ R := fun hC =>
      hδR (hG'δ (by_contra fun hh => hn2 ⟨hC, fun hh' => hh hh'.1⟩))
    rcases hxC with ⟨-, hxC', hn1⟩ | ⟨-, hxC'⟩
    · rcases hxC' with ⟨-, (hC | hC) | hC⟩ | ⟨-, hC | hC⟩
      exacts [hδR (hEδ hC), hA₁ hn1 hC, hA₂ hC, F.part_subset a hC.1.1, hA₁ hn1 hC]
    · exact hxC'.elim (fun hC => F.part_subset a hC.1.1) hA₂
  · rintro ⟨hx, hxR⟩
    have hn1 : x ∉ P.first.χ \ (G ∩ (H ∪ H')) := fun h' =>
      h'.2 (P.first.arc_inter.subset ⟨h'.1, hxR⟩)
    refine ⟨hx, ?_, fun h' => h'.2 (P.second.arc_inter.subset ⟨h'.1, hxR⟩)⟩
    rcases hx with (hx | hx) | hx
    · exact .inl ⟨.inl hx, .inl ⟨hx, .inl (.inl (hΔR ⟨hx, hxR⟩))⟩, hn1⟩
    · exact .inl ⟨.inr hx, .inr ⟨hx, .inl (P.first.rest_inter.subset ⟨hx, hxR⟩)⟩, hn1⟩
    · exact .inr ⟨hx, .inl (P.second.rest_inter.subset ⟨hx, hxR⟩)⟩

/-- New balls of the two sides are disjoint or meet in caps. -/
private theorem disjoint_or_cap_balls (hW : IsBallPair (EuclideanSpace ℝ (Fin 3)) univ R)
    {i j : {i : F.index // i ≠ c₂}} (hi : F.colour i.1 = false) (hj : F.colour j.1 = true) :
    Disjoint (P.balls i) (P.balls j) ∨
      IsBallPair (EuclideanSpace ℝ (Fin 2)) (P.balls i ∩ P.balls j) R := by
  have hs := P.site
  have hic : i.1 ≠ c₁ := fun e => by rw [e, hs.colour₁] at hi; exact Bool.noConfusion hi
  have hja : j.1 ≠ a := fun e => by rw [e, hs.colour_band] at hj; exact Bool.noConfusion hj
  by_cases hia : i.1 = a <;> by_cases hjc : j.1 = c₁
  · rw [P.balls_band hia, P.balls_joined hjc]
    exact .inr P.isBallPair_rest_inter_joined
  · rw [P.balls_band hia, P.balls_of_ne hja hjc]
    have he : P.W ∩ F.block j.1 = F.block a ∩ F.block j.1 :=
      subset_antisymm (inter_subset_inter_left _ P.rest_subset) fun x hx =>
        ⟨(P.union_eq.superset hx.1).resolve_left
          (disjoint_right.1 (P.disjoint j.1 hja hjc j.2) hx.2), hx.2⟩
    rw [disjoint_iff_inter_eq_empty, he, ← disjoint_iff_inter_eq_empty]
    exact F.disjoint_or_cap hja.symm
  · rw [P.balls_of_ne hia hic, P.balls_joined hjc, joined, inter_comm, disjoint_comm,
      disjoint_iff_inter_eq_empty, union_inter_distrib_right, union_inter_distrib_right,
      (P.disjoint i.1 hia hic i.2).inter_eq, union_empty]
    rcases eq_empty_or_nonempty (F.block c₁ ∩ F.block i.1) with he | he
    · rw [he, empty_union, ← disjoint_iff_inter_eq_empty]
      exact F.disjoint_or_cap (Ne.symm i.2)
    rcases eq_empty_or_nonempty (F.block c₂ ∩ F.block i.1) with he' | he'
    · rw [he', union_empty, ← disjoint_iff_inter_eq_empty]
      exact F.disjoint_or_cap (Ne.symm hic)
    -- both parts would touch this part and the part of the band
    have htouch : ∀ {c : F.index}, c ≠ i.1 → (F.block c ∩ F.block i.1).Nonempty →
        (F.part i.1 ∩ F.part c).Nonempty := fun hne h' =>
      F.part_inter_nonempty hne.symm (inter_comm (F.block _) (F.block i.1) ▸ h')
    exact absurd (F.eq_of_touch hW (hs.colour_band.trans hi.symm)
      (hs.colour₁.trans hs.colour₂.symm) (Ne.symm hia)
      ((hs.strip.isBallPair_end G (mem_insert _ _)).isConnected.nonempty.mono
        (subset_inter (hs.arcs_subset.1.trans hs.subset) hs.subset₁))
      ((hs.strip.isBallPair_end G' (mem_insert_of_mem _ (mem_singleton _))).isConnected.nonempty
        |>.mono (subset_inter (hs.arcs_subset.2.1.trans hs.subset) hs.subset₂))
      (htouch (Ne.symm hic) he) (htouch (Ne.symm i.2) he')
      (by rw [hs.colour_band, hs.colour₁]; exact Bool.noConfusion)) hs.ne
  · rw [P.balls_of_ne hia hic, P.balls_of_ne hja hjc]
    exact F.disjoint_or_cap fun e => by rw [e, hj] at hi; exact Bool.noConfusion hi

omit [T2Space X] in
/-- The sides of the new filling. -/
private theorem side_eq (b : Bool) : side' b =
    ⋃ i : {i : {i : F.index // i ≠ c₂} // F.colour i.1 = b}, P.balls i.1 ∩ R := by
  have hs := P.site
  have hmem : ∀ {x} {c : Bool} (j : F.index), x ∈ F.part j → F.colour j = c → x ∈ side c :=
    fun j hx hj => hj ▸ F.part_subset_side j hx
  cases b with
  | false =>
    refine subset_antisymm (fun x hx => ?_) (iUnion_subset ?_)
    · have hxs : x ∈ side false := hs.strip.false_eq.subset (.inl hx)
      obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 ((F.iUnion_part false).superset hxs)
      by_cases hja : j = a
      · refine mem_iUnion.2 ⟨⟨⟨a, hs.ne₂⟩, hs.colour_band⟩, ?_⟩
        rw [P.balls_band (i := ⟨a, hs.ne₂⟩) rfl, P.rest_inter]
        exact (em (x ∈ δ)).symm.imp (fun hn' => ⟨hja ▸ hxj, hn'⟩)
          fun hd => hs.strip.inter_false.subset ⟨hd, hx⟩
      have h1 : j ≠ c₁ := fun e => by rw [e, hs.colour₁] at hj; exact Bool.noConfusion hj
      have h2 : j ≠ c₂ := fun e => by rw [e, hs.colour₂] at hj; exact Bool.noConfusion hj
      refine mem_iUnion.2 ⟨⟨⟨j, h2⟩, hj⟩, ?_⟩
      rw [P.balls_of_ne (i := ⟨j, h2⟩) hja h1, F.block_inter]
      exact hxj
    · rintro ⟨i, hi⟩ x hx
      have h1 : i.1 ≠ c₁ := fun e => by rw [e, hs.colour₁] at hi; exact Bool.noConfusion hi
      by_cases hia : i.1 = a
      · rw [P.balls_band hia, P.rest_inter] at hx
        rcases hx with hx | hx
        · exact (hs.strip.false_eq.superset (hmem a hx.1 hs.colour_band)).resolve_right hx.2
        · exact (hs.strip.inter_false.superset hx).2
      · rw [P.balls_of_ne hia h1, F.block_inter] at hx
        exact (hs.strip.false_eq.superset (hmem i.1 hx hi)).resolve_right fun hd =>
          disjoint_left.1 (hs.disjoint i.1 hia h1 i.2) hd (F.part_subset_block i.1 hx)
  | true =>
    rw [hs.strip.true_eq]
    refine subset_antisymm (fun x hx => ?_) (iUnion_subset ?_)
    · rcases hx with hx | hx
      · obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 ((F.iUnion_part true).superset hx)
        have hja : j ≠ a := fun e => by rw [e, hs.colour_band] at hj; exact Bool.noConfusion hj
        obtain ⟨k, -, hk, hkj⟩ := P.exists_mem_balls hja (F.part_subset_block j hxj)
        refine mem_iUnion.2 ⟨⟨k, ?_⟩, hk, F.part_subset j hxj⟩
        exact hkj.elim (fun e => e ▸ hj) fun e => e.1 ▸ hs.colour₁
      · exact mem_iUnion.2 ⟨⟨⟨c₁, hs.ne⟩, hs.colour₁⟩,
          (P.balls_joined (i := ⟨c₁, hs.ne⟩) rfl).symm ▸ .inl (.inr (P.n_inter.superset hx).1),
          hs.subset_sphere hx⟩
    · rintro ⟨i, hi⟩ x hx
      have hia : i.1 ≠ a := fun e => by rw [e, hs.colour_band] at hi; exact Bool.noConfusion hi
      by_cases h1 : i.1 = c₁
      · rw [P.balls_joined h1] at hx
        rcases hx.1 with (hx' | hx') | hx'
        exacts [.inl (hmem c₁ ((F.block_inter c₁).subset ⟨hx', hx.2⟩) hs.colour₁),
          .inr (P.n_inter.subset ⟨hx', hx.2⟩),
          .inl (hmem c₂ ((F.block_inter c₂).subset ⟨hx', hx.2⟩) hs.colour₂)]
      · rw [P.balls_of_ne hia h1, F.block_inter] at hx
        exact .inl (hmem i.1 hx hi)

omit [T2Space X] in
/-- The old side `false` is the new one and the ball at the band. -/
private theorem solid_false_eq : F.solid false =
    (⋃ i : {i : {i : F.index // i ≠ c₂} // F.colour i.1 = false}, P.balls i.1) ∪ P.n := by
  have hs := P.site
  ext x
  simp only [solid, mem_iUnion, mem_union]
  constructor
  · rintro ⟨⟨j, hj⟩, hx⟩
    have h1 : j ≠ c₁ := fun e => by rw [e, hs.colour₁] at hj; exact Bool.noConfusion hj
    have h2 : j ≠ c₂ := fun e => by rw [e, hs.colour₂] at hj; exact Bool.noConfusion hj
    by_cases hja : j = a
    · exact (P.union_eq.superset (hja ▸ hx)).symm.imp
        (fun hW => ⟨⟨⟨a, hs.ne₂⟩, hs.colour_band⟩,
          (P.balls_band (i := ⟨a, hs.ne₂⟩) rfl).symm ▸ hW⟩) id
    · exact .inl ⟨⟨⟨j, h2⟩, hj⟩, (P.balls_of_ne (i := ⟨j, h2⟩) hja h1).symm ▸ hx⟩
  · rintro (⟨⟨i, hi⟩, hx⟩ | hx)
    · have h1 : i.1 ≠ c₁ := fun e => by rw [e, hs.colour₁] at hi; exact Bool.noConfusion hi
      refine ⟨⟨i.1, hi⟩, ?_⟩
      by_cases hia : i.1 = a
      · rw [P.balls_band hia] at hx
        exact hia.symm ▸ P.rest_subset hx
      · rwa [P.balls_of_ne hia h1] at hx
    · exact ⟨⟨a, hs.colour_band⟩, P.n_subset hx⟩

omit [T2Space X] in
/-- The ball at the band meets the new side `false` in the cutting disc. -/
private theorem solid_inter :
    (⋃ i : {i : {i : F.index // i ≠ c₂} // F.colour i.1 = false}, P.balls i.1) ∩ P.n = P.Δ := by
  have hs := P.site
  refine subset_antisymm ?_ fun x hx => ⟨mem_iUnion.2 ⟨⟨⟨a, hs.ne₂⟩, hs.colour_band⟩,
    (P.balls_band (i := ⟨a, hs.ne₂⟩) rfl).symm ▸ (P.inter_eq.superset hx).2⟩,
    (P.inter_eq.superset hx).1⟩
  rintro x ⟨hx, hxn⟩
  obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.1 hx
  have h1 : i.1 ≠ c₁ := fun e => by rw [e, hs.colour₁] at hi; exact Bool.noConfusion hi
  by_cases hia : i.1 = a
  · rw [P.balls_band hia] at hxi
    exact P.inter_eq.subset ⟨hxn, hxi⟩
  · rw [P.balls_of_ne hia h1] at hxi
    exact absurd hxi (disjoint_left.1 (P.disjoint i.1 hia h1 i.2) hxn)

end MergeCut

variable (F)

/-- **A strip between two parts of the side `true`**: the ball at the strip joins their balls and
meets the new side `false` in one disc. -/
theorem exists_band_merge (hW : IsBallPair (EuclideanSpace ℝ (Fin 3)) univ R) {δ G G' H H' : Set X}
    (h : IsStrip side side' δ G G' H H')
    (hdiff : ¬∃ i, F.colour i = true ∧ (F.part i ∩ G).Nonempty ∧ (F.part i ∩ G').Nonempty) :
    ∃ (F' : BallFilling R side') (n Rn D C : Set X),
      IsBallPair (EuclideanSpace ℝ (Fin 3)) n Rn ∧ n ∩ R = δ ∧ δ ⊆ Rn ∧
      F.solid false = F'.solid false ∪ n ∧ IsBallPair (EuclideanSpace ℝ (Fin 2)) D C ∧ D ⊆ Rn ∧
      F'.solid false ∩ n = D := by
  classical
  have := F.finite
  have hG := h.isBallPair_end G (mem_insert _ _)
  have hG' := h.isBallPair_end G' (mem_insert_of_mem _ (mem_singleton _))
  obtain ⟨a, c₁, c₂, ha, hc₁, hc₂, hδa, hGc₁, hGc₂, hδG, hδdisj⟩ :=
    F.exists_band_parts (b := false) h.isBallPair h.subset h.inter_true hG hG'
  rw [Bool.not_false] at hc₁ hc₂
  have hne : c₁ ≠ c₂ := fun e => hdiff ⟨c₁, hc₁,
    hG.isConnected.nonempty.mono (subset_inter hGc₁ subset_rfl),
    hG'.isConnected.nonempty.mono (subset_inter (e ▸ hGc₂) subset_rfl)⟩
  obtain ⟨P⟩ := nonempty_mergeCut (side' := side')
    ⟨h, ha, hc₁, hc₂, hne, hδa, hGc₁, hGc₂, hδG, hδdisj⟩
  obtain ⟨F', e, he⟩ := exists_ballFilling_of_blocks F.isClosed_sphere
    (fun i : {i : F.index // i ≠ c₂} => F.colour i.1) P.balls P.iUnion_balls
    (fun i j => P.disjoint_balls) P.isBallPair_balls
    (fun i j => P.disjoint_or_cap_balls hW) P.side_eq
  have hsolid := F'.solid_eq_of_equiv e _ P.balls he false
  exact ⟨F', P.n, _, P.Δ, _, P.isBallPair_n, P.n_inter,
    subset_union_right.trans (subset_union_left.trans subset_union_left),
    hsolid ▸ P.solid_false_eq, P.isBallPair_disc, subset_union_right, hsolid ▸ P.solid_inter⟩

end NormalSurfaces.BallFilling
