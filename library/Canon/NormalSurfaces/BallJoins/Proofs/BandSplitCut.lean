/-
The ball at a strip with both ends at one part.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.BandEnds
import Canon.NormalSurfaces.BallJoins.Proofs.BandSides
import Canon.NormalSurfaces.BallJoins.Proofs.Cut

/-!
# The ball cut at a strip with both ends at one part

A strip on the side `false` of a filling has both ends in one part of the side `true`.  With a
middle piece of the cap it makes an annulus in the sphere of its ball.  The ball is cut along discs
on the two circles of the annulus into the ball at the strip and one beside each long side.

## Main definitions

* `NormalSurfaces.BallFilling.IsSplitSite`, `SideCut`, `SplitCut`: the strip, a ball beside one of
  its long sides, the old ball cut in three.

## Main results

* `NormalSurfaces.BallFilling.nonempty_splitCut`: the old ball can be cut so.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces.BallFilling

variable {X : Type*} [TopologicalSpace X] {R : Set X} {side side' : Bool → Set X}
  {F : BallFilling R side} {δ G G' H H' M n : Set X} {a c : F.index}

/-- A band on the side `false` with both ends in the part `c`. -/
structure IsSplitSite (F : BallFilling R side) (side' : Bool → Set X)
    (δ G G' H H' : Set X) (a c : F.index) : Prop where
  /-- The band is a strip that changes sides. -/
  strip : IsStrip side side' δ G G' H H'
  /-- Its part is on the side `false`. -/
  colour_band : F.colour a = false
  /-- The part at the ends is on the side `true`. -/
  colour_end : F.colour c = true
  /-- The band lies in its part. -/
  subset : δ ⊆ F.part a
  /-- The ends lie in one part. -/
  subset_end : G ∪ G' ⊆ F.part c
  /-- The ball over that part meets the band in the ends. -/
  inter_end : δ ∩ F.block c = G ∪ G'
  /-- The remaining balls do not meet the band. -/
  disjoint : ∀ j, j ≠ a → j ≠ c → Disjoint δ (F.block j)

/-- The ball beside the long side `H` of the band with ends `A`: it is parted from the ball `n` at
the band by the disc `Δ` and has the piece `S` of the cap at `a` and `c`, bounded by the chord
`m`. -/
structure SideCut (F : BallFilling R side) (a c : F.index) (δ A H M n : Set X) where
  /-- The ball. -/
  B : Set X
  /-- The disc towards the band. -/
  Δ : Set X
  /-- The piece of the cap. -/
  S : Set X
  /-- The chord. -/
  m : Set X
  /-- The ball lies in the old one. -/
  subset : B ⊆ F.block a
  /-- It is bounded by what it has in the sphere, its caps and the disc. -/
  isBallPair_ball : IsBallPair (EuclideanSpace ℝ (Fin 3)) B
    (B ∩ R ∪ (⋃ j : {j // j ≠ a}, B ∩ F.block j) ∪ Δ)
  /-- The disc is bounded by the long side and the chord. -/
  isBallPair_disc : IsBallPair (EuclideanSpace ℝ (Fin 2)) Δ (H ∪ m)
  /-- The piece of the cap is a disc. -/
  isBallPair_piece : IsBallPair (EuclideanSpace ℝ (Fin 2)) S (R ∪ m)
  /-- The chord has the end points of the long side. -/
  isBallPair_chord : IsBallPair ℝ m (H ∩ A)
  /-- The chord has its end points in the sphere. -/
  chord_inter : m ∩ R = H ∩ A
  /-- The ball meets that at the band in the disc. -/
  inter_eq : n ∩ B = Δ
  /-- The ball meets the one beyond the cap in the piece. -/
  inter_end : B ∩ F.block c = S
  /-- The piece meets the middle one in the chord. -/
  piece_inter : S ∩ M = m
  /-- The ball meets the band in the long side. -/
  inter_band : B ∩ δ = H

/-- The old ball at the band cut into the ball at the band and one beside each long side. -/
structure SplitCut (F : BallFilling R side) (side' : Bool → Set X) (δ G G' H H' : Set X)
    (a c : F.index) where
  /-- The band and its parts. -/
  site : IsSplitSite F side' δ G G' H H' a c
  /-- The middle piece of the cap. -/
  M : Set X
  /-- The ball at the band. -/
  n : Set X
  /-- The ball beside the first long side. -/
  first : SideCut F a c δ (G ∪ G') H M n
  /-- The ball beside the second long side. -/
  second : SideCut F a c δ (G ∪ G') H' M n
  /-- The middle piece is a disc. -/
  isBallPair_middle :
    IsBallPair (EuclideanSpace ℝ (Fin 2)) M (G ∪ G' ∪ first.m ∪ second.m)
  /-- The ball at the band is bounded by the band, the middle piece and the two discs. -/
  isBallPair_n : IsBallPair (EuclideanSpace ℝ (Fin 3)) n (δ ∪ M ∪ (first.Δ ∪ second.Δ))
  /-- The three make the old ball. -/
  union_eq : n ∪ first.B ∪ second.B = F.block a
  /-- The balls beside the long sides are disjoint. -/
  disjoint_sides : Disjoint first.B second.B
  /-- The ball at the band has the band in the sphere. -/
  n_inter : n ∩ R = δ
  /-- The ball at the band meets the one beyond the cap in the middle piece. -/
  n_inter_end : F.block c ∩ n = M
  /-- The ball at the band is away from the remaining balls. -/
  disjoint : ∀ j, j ≠ a → j ≠ c → Disjoint n (F.block j)

namespace IsSplitSite

variable (hs : IsSplitSite F side' δ G G' H H' a c)
include hs

/-- The band lies in the sphere. -/
theorem subset_sphere : δ ⊆ R :=
  hs.subset.trans (F.part_subset a)

/-- The part of the band differs from that at the ends. -/
theorem ne : a ≠ c := fun e => by
  have := hs.colour_band
  rw [e, hs.colour_end] at this
  exact Bool.noConfusion this

/-- The arcs of the rim lie on the band. -/
theorem arcs_subset : G ∪ G' ⊆ δ ∧ H ⊆ δ ∧ H' ⊆ δ :=
  ⟨fun _ hx => hs.strip.rim_subset (.inl (.inl hx)),
    fun _ hx => hs.strip.rim_subset (.inl (.inr hx)), fun _ hx => hs.strip.rim_subset (.inr hx)⟩

end IsSplitSite

variable [T2Space X]

omit [T2Space X] in
/-- An outer piece of the cap is on its own side of the annulus. -/
private theorem subset_side_of_piece {T m₀ A A' D : Set X} {RB : Set X}
    (hT : IsBallPair (EuclideanSpace ℝ (Fin 2)) T (R ∪ m₀)) (hTRB : T ⊆ RB)
    (hTD : T ∩ D ⊆ m₀) (hmA : m₀ ⊆ A) (hA : IsClosed A) (hA' : IsClosed A')
    (hcov : A ∪ A' ∪ D = RB) (hAA : Disjoint A A') {x : X} (hx : x ∈ m₀) (hxT : x ∈ T) :
    T ⊆ A := by
  have hTA : T ⊆ A ∪ A' := fun y hy =>
    (hcov.superset (hTRB hy)).elim id fun h' => .inl (hmA (hTD ⟨hy, h'⟩))
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hT.isConnected.isPreconnected A A' hA
    hA' hTA (by rw [hAA.inter_eq, inter_empty])).resolve_right fun h' => ?_
  exact disjoint_left.1 hAA (hmA hx) (h' hxT)

/-- A ball cut off beside a long side. -/
private def sideCut (hs : IsSplitSite F side' δ G G' H H' a c) {K B D Δ S m : Set X}
    {RB : Set X} (hRB : RB = F.part a ∪ ⋃ j : {j // j ≠ a}, F.block a ∩ F.block j)
    (hB : IsBallPair (EuclideanSpace ℝ (Fin 3)) B (D ∪ Δ))
    (hΔ : IsBallPair (EuclideanSpace ℝ (Fin 2)) Δ (K ∪ m))
    (hS : IsBallPair (EuclideanSpace ℝ (Fin 2)) S (R ∪ m)) (hm : IsBallPair ℝ m (K ∩ (G ∪ G')))
    (hmR : m ∩ R = K ∩ (G ∪ G')) (hBn : n ∩ B = Δ) (hBB : B ⊆ F.block a) (hBRB : B ∩ RB = D)
    (hDN : D ∩ (δ ∪ M) = K ∪ m) (hSD : S ⊆ D) (hDS : D ∩ (F.block a ∩ F.block c) ⊆ S)
    (hSK : S ⊆ F.block a ∩ F.block c) (hSM : S ∩ M = m) (hKδ : K ⊆ δ) :
    SideCut F a c δ (G ∪ G') K M n := by
  refine ⟨B, Δ, S, m, hBB, ?_, hΔ, hS, hm, hmR, hBn, ?_, hSM, ?_⟩
  all_goals subst hRB
  all_goals
    have hcap : ∀ {j x}, j ≠ a → x ∈ B → x ∈ F.block j → x ∈ D := fun {j x} hj hxB hxj =>
      hBRB.subset ⟨hxB, .inr (mem_iUnion.2 ⟨⟨j, hj⟩, hBB hxB, hxj⟩)⟩
    have hsph : ∀ {x}, x ∈ B → x ∈ R → x ∈ D := fun hxB hxR =>
      hBRB.subset ⟨hxB, .inl ((F.block_inter a).subset ⟨hBB hxB, hxR⟩)⟩
  · refine isBallPair_congr_rim hB ?_
    ext x
    refine and_congr_right fun hxB => or_congr_left ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases (hBRB.superset hx).2 with hx' | hx'
      · exact .inl ⟨hxB, F.part_subset a hx'⟩
      · obtain ⟨j, hxj⟩ := mem_iUnion.1 hx'
        exact .inr (mem_iUnion.2 ⟨j, hxB, hxj.2⟩)
    · rcases hx with hx | hx
      · exact hsph hxB hx.2
      · obtain ⟨⟨j, hj⟩, -, hxj⟩ := mem_iUnion.1 hx
        exact hcap hj hxB hxj
  · exact subset_antisymm
      (fun x hx => hDS ⟨hcap hs.ne.symm hx.1 hx.2, hBB hx.1, hx.2⟩)
      fun x hx => ⟨(hBRB.superset (hSD hx)).1, (hSK hx).2⟩
  · refine subset_antisymm (fun x hx => ?_)
      fun x hx => ⟨(hBRB.superset (hDN.superset (.inl hx)).1).1, hKδ hx⟩
    have hxR := hs.subset_sphere hx.2
    exact (hDN.subset ⟨hsph hx.1 hxR, .inl hx.2⟩).elim id fun h' => (hmR.subset ⟨h', hxR⟩).1

omit [T2Space X] in
/-- The circles at the two long sides are disjoint. -/
private theorem disjoint_circles (hs : IsSplitSite F side' δ G G' H H' a c) {m m' S S' : Set X}
    (hmR : m ∩ R = H ∩ (G ∪ G')) (hm'R : m' ∩ R = H' ∩ (G ∪ G')) (hmS : m ⊆ S) (hmS' : m' ⊆ S')
    (hSS : Disjoint S S') : Disjoint (H ∪ m) (H' ∪ m') := disjoint_left.2 fun x hx hx' => by
  obtain ⟨-, hHδ, hH'δ⟩ := hs.arcs_subset
  have hd := disjoint_left.1 hs.strip.disjoint_sides
  have hδR := hs.subset_sphere
  rcases hx with hx | hx <;> rcases hx' with hx' | hx'
  · exact hd hx hx'
  · exact hd hx (hm'R.subset ⟨hx', hδR (hHδ hx)⟩).1
  · exact hd (hmR.subset ⟨hx, hδR (hH'δ hx')⟩).1 hx'
  · exact disjoint_left.1 hSS (hmS hx) (hmS' hx')

omit [T2Space X] in
/-- The first end has a point off both circles. -/
private theorem exists_free_point (h : IsStrip side side' δ G G' H H') {m m' : Set X}
    (hmG : m ∩ (G ∪ G') ⊆ H) (hm'G : m' ∩ (G ∪ G') ⊆ H') :
    ∃ x ∈ G, x ∉ H ∪ m ∧ x ∉ H' ∪ m' := by
  obtain ⟨f, hf, hfG, hfE⟩ := exists_param_of_isBallPair (h.isBallPair_end G (mem_insert _ _))
  have hx : f ⟨0, by simp⟩ ∉ H ∪ H' := fun hx => by
    rcases hfE.subset ⟨hfG.subset (mem_range_self _), hx⟩ with e | e <;>
    · have := congrArg Subtype.val (hf.injective e)
      norm_num at this
  have hxG : f ⟨0, by simp⟩ ∈ G := hfG.subset (mem_range_self _)
  exact ⟨_, hxG, fun h' => hx (.inl (h'.elim id fun hh => hmG ⟨hh, .inl hxG⟩)),
    fun h' => hx (.inr (h'.elim id fun hh => hm'G ⟨hh, .inl hxG⟩))⟩

omit [T2Space X] in
/-- Of the sphere `RB` made of two discs `D`, `E` and a middle `P`, the ball left between cuts
along `D` and `E` has the middle and the two cuts. -/
private theorem middle_ball_of_cuts {RB D E P J J' Δ₁ Δ₂ W B₁ B₂ n : Set X}
    (hun : D ∪ E ∪ P = RB) (hDE : Disjoint D E) (hJD : J ⊆ D) (hDP : D ∩ P = J)
    (hEP : E ∩ P = J') (hB₁WI : B₁ ∩ W = Δ₁) (hΔ₁RB : Δ₁ ∩ RB = J)
    (hWRB : W ∩ RB = RB \ (D \ J)) (hB₂n : B₂ ∪ n = W)
    (hB₂RW : B₂ ∩ (RB \ (D \ J) ∪ Δ₁) = E)
    (hnRW : n ∩ (RB \ (D \ J) ∪ Δ₁) = (W ∩ (RB \ (D \ J) ∪ Δ₁)) \ (E \ J'))
    (hn : IsBallPair (EuclideanSpace ℝ (Fin 3)) n
      ((W ∩ (RB \ (D \ J) ∪ Δ₁)) \ (E \ J') ∪ Δ₂)) :
    B₂ ∩ RB = E ∧ n ∩ RB = P ∧ Disjoint Δ₁ B₂ ∧ n ∩ B₁ = Δ₁ ∧
      IsBallPair (EuclideanSpace ℝ (Fin 3)) n (P ∪ (Δ₁ ∪ Δ₂)) := by
  have hERB : E ⊆ RB := hun ▸ subset_union_right.trans subset_union_left
  have hPRB : P ⊆ RB := hun ▸ subset_union_right
  have hB₂W : B₂ ⊆ W := hB₂n ▸ subset_union_left
  have hnW : n ⊆ W := hB₂n ▸ subset_union_right
  have hPW : ∀ {x}, x ∈ P → x ∈ RB \ (D \ J) := fun {x} hx =>
    ⟨hPRB hx, fun h' => h'.2 (hDP.subset ⟨h'.1, hx⟩)⟩
  have hB₂RB : B₂ ∩ RB = E := subset_antisymm
    (fun x hx => hB₂RW.subset ⟨hx.1, .inl (hWRB.subset ⟨hB₂W hx.1, hx.2⟩)⟩)
    fun x hx => ⟨(hB₂RW.superset hx).1, hERB hx⟩
  have hnRB : n ∩ RB = P := by
    refine subset_antisymm (fun x hx => ?_) fun x hx => ?_
    · have hxW := hWRB.subset ⟨hnW hx.1, hx.2⟩
      have hxn := (hnRW.subset ⟨hx.1, .inl hxW⟩).2
      rcases hun.superset hx.2 with (hh | hh) | hh
      · exact (hDP.superset (by_contra fun hn' => hxW.2 ⟨hh, hn'⟩)).2
      · exact (hEP.superset (by_contra fun hn' => hxn ⟨hh, hn'⟩)).2
      · exact hh
    · exact ⟨(hnRW.superset ⟨⟨(hWRB.superset (hPW hx)).1, .inl (hPW hx)⟩,
        fun h' => h'.2 (hEP.subset ⟨h'.1, hx⟩)⟩).1, hPRB hx⟩
  have hΔB₂ : Disjoint Δ₁ B₂ := disjoint_left.2 fun x hx hx' => by
    have hxE : x ∈ E := hB₂RW.subset ⟨hx', .inr hx⟩
    exact disjoint_left.1 hDE (hJD (hΔ₁RB.subset ⟨hx, hERB hxE⟩)) hxE
  refine ⟨hB₂RB, hnRB, hΔB₂, subset_antisymm (fun x hx => hB₁WI.subset ⟨hx.2, hnW hx.1⟩)
    fun x hx => ⟨(hB₂n.superset (hB₁WI.superset hx).2).resolve_left (disjoint_left.1 hΔB₂ hx),
      (hB₁WI.superset hx).1⟩, isBallPair_congr_rim hn ?_⟩
  ext x
  constructor
  · rintro ⟨hx, ⟨⟨-, hh | hh⟩, -⟩ | hh⟩
    exacts [⟨hx, .inl (hnRB.subset ⟨hx, hh.1⟩)⟩, ⟨hx, .inr (.inl hh)⟩, ⟨hx, .inr (.inr hh)⟩]
  · rintro ⟨hx, hh | hh | hh⟩
    · exact ⟨hx, .inl ⟨⟨hnW hx, .inl (hPW hh)⟩, fun h' => h'.2 (hEP.subset ⟨h'.1, hh⟩)⟩⟩
    · exact ⟨hx, .inl ⟨⟨hnW hx, .inr hh⟩, fun h' => disjoint_left.1 hΔB₂ hh
        (hB₂RB.superset h'.1).1⟩⟩
    · exact ⟨hx, .inr hh⟩

omit [T2Space X] [TopologicalSpace X] in
/-- A side of the annulus meets the cap at the ends in its outer piece. -/
private theorem side_inter_cap {P M S T D K m A Q : Set X} (hDN : D ∩ (P ∪ M) = K ∪ m)
    (hKP : K ⊆ P) (hPM : P ∩ M = A) (hKA : K ∩ A ⊆ m) (hmS : m ⊆ S) (hQ : Q ⊆ S ∪ M ∪ T)
    (hDT : Disjoint D T) : D ∩ Q ⊆ S := fun x hx => by
  rcases hQ hx.2 with (hh | hh) | hh
  · exact hh
  · exact hmS ((hDN.subset ⟨hx.1, .inr hh⟩).elim
      (fun h' => hKA ⟨h', hPM.subset ⟨hKP h', hh⟩⟩) id)
  · exact absurd hh (disjoint_left.1 hDT hx.1)

/-- The old ball at a band with both ends in one part, cut in three. -/
theorem nonempty_splitCut (hs : IsSplitSite F side' δ G G' H H' a c) :
    Nonempty (SplitCut F side' δ G G' H H' a c) := by
  have h := hs.strip
  obtain ⟨hGGδ, hHδ, hH'δ⟩ := hs.arcs_subset
  have hδR := hs.subset_sphere
  have hH := h.isBallPair_side H (mem_insert _ _)
  have hH' := h.isBallPair_side H' (mem_insert_of_mem _ (mem_singleton _))
  obtain ⟨m, m', S, M, S', hSMS, hSM, hS'M, hSS, hm, hm', hmR, hm'R, hHm, hH'm', hSG, hS'G, hMR,
    hS, hM, hS'⟩ := F.exists_band_chords h hs.ne hs.subset hs.subset_end hs.inter_end
  have hSK : S ⊆ F.block a ∩ F.block c := hSMS ▸ subset_union_left.trans subset_union_left
  have hMK : M ⊆ F.block a ∩ F.block c := hSMS ▸ subset_union_right.trans subset_union_left
  have hS'K : S' ⊆ F.block a ∩ F.block c := hSMS ▸ subset_union_right
  have hmS : m ⊆ S := hSM ▸ inter_subset_left
  have hmS' : m' ⊆ S' := hS'M ▸ inter_subset_left
  have hMrim : G ∪ G' ∪ m ∪ m' ⊆ M := union_subset
    (union_subset (hMR ▸ inter_subset_left) (hSM ▸ inter_subset_right))
    (hS'M ▸ inter_subset_right)
  -- the sphere of the ball at the band
  obtain ⟨RB, hRBdef⟩ : ∃ RB,
      RB = F.part a ∪ ⋃ j : {j // j ≠ a}, F.block a ∩ F.block j := ⟨_, rfl⟩
  have hRB : RB ⊆ F.block a := hRBdef ▸
    union_subset (F.part_subset_block a) (iUnion_subset fun j => inter_subset_left)
  have hcapRB : ∀ j, j ≠ a → F.block a ∩ F.block j ⊆ RB := fun j hj x hx =>
    hRBdef ▸ .inr (mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩)
  have hδRB : δ ⊆ RB := fun x hx => hRBdef ▸ .inl (hs.subset hx)
  have hMRB : M ⊆ RB := hMK.trans (hcapRB c hs.ne.symm)
  have hBpair : IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.block a) RB :=
    hRBdef ▸ F.isBallPair_block a
  obtain ⟨e₀⟩ := nonempty_rim_homeomorph hBpair
  rw [inter_eq_right.2 hRB] at e₀
  have hPM : δ ∩ M = G ∪ G' := subset_antisymm
    (fun x hx => hs.inter_end.subset ⟨hx.1, (hMK hx.2).2⟩)
    fun x hx => ⟨hGGδ hx, hMrim (.inl (.inl hx))⟩
  have hmG : m ∩ (G ∪ G') ⊆ H := fun x hx => (hmR.subset ⟨hx.1, hδR (hGGδ hx.2)⟩).1
  have hm'G : m' ∩ (G ∪ G') ⊆ H' := fun x hx => (hm'R.subset ⟨hx.1, hδR (hGGδ hx.2)⟩).1
  obtain ⟨D, E, hD, hE, hJD, hJE, hun, hDE, hDN, hEN⟩ := exists_annulus_sides e₀ h.isBallPair
    h.rim_subset hδRB hM hMrim hMRB hPM hH hH' hm hm' hHm hH'm' hmG hm'G
    (disjoint_circles hs hmR hm'R hmS hmS' hSS) (exists_free_point h hmG hm'G)
  have hERB : E ⊆ RB := hun ▸ subset_union_right.trans subset_union_left
  have hDRB : D ⊆ RB := hun ▸ subset_union_left.trans subset_union_left
  -- the cuts
  obtain ⟨Δ₁, B₁, W, hB₁W, hB₁WI, hΔ₁RB, hB₁RB, hWRB, hΔ₁, hB₁, hW⟩ :=
    exists_cut_of_disc hBpair hD fun x hx => ⟨hRB (hDRB hx), hDRB hx⟩
  rw [inter_eq_right.2 hJD] at hΔ₁RB hΔ₁
  rw [inter_eq_right.2 hRB] at hWRB hW
  obtain ⟨Δ₂, B₂, n, hB₂n, hB₂nI, -, hB₂RW, hnRW, hΔ₂, hB₂, hn⟩ :=
    exists_cut_of_disc hW hE fun x hx =>
      ⟨(hWRB.superset ⟨hERB hx, fun h' => disjoint_left.1 hDE h'.1 hx⟩).1,
        .inl ⟨hERB hx, fun h' => disjoint_left.1 hDE h'.1 hx⟩⟩
  rw [inter_eq_right.2 hJE] at hΔ₂
  have hB₁B : B₁ ⊆ F.block a := hB₁W ▸ subset_union_left
  have hB₂W : B₂ ⊆ W := hB₂n ▸ subset_union_left
  have hnW : n ⊆ W := hB₂n ▸ subset_union_right
  have hWB : W ⊆ F.block a := hB₁W ▸ subset_union_right
  obtain ⟨hB₂RB, hnRB, hΔB₂, hnB₁, hnP⟩ :=
    middle_ball_of_cuts hun hDE hJD hDN hEN hB₁WI hΔ₁RB hWRB hB₂n hB₂RW hnRW hn
  -- the outer pieces of the cap are on their own sides
  have hpiece : ∀ {T m₀}, T ⊆ F.block a ∩ F.block c → T ∩ M = m₀ → T ∩ (G ∪ G') ⊆ m₀ →
      T ∩ (δ ∪ M) ⊆ m₀ := fun hTK hTM hTG x hx => hx.2.elim
    (fun h' => hTG ⟨hx.1, hs.inter_end.subset ⟨h', (hTK hx.1).2⟩⟩) fun h' => hTM.subset ⟨hx.1, h'⟩
  obtain ⟨x₀, hx₀⟩ := hm.isConnected.nonempty
  have hSD : S ⊆ D := subset_side_of_piece hS (hSK.trans (hcapRB c hs.ne.symm))
    (hpiece hSK hSM hSG) (subset_union_right.trans hJD) hD.isClosed hE.isClosed hun hDE hx₀
    (hmS hx₀)
  obtain ⟨x₁, hx₁⟩ := hm'.isConnected.nonempty
  have hS'E : S' ⊆ E := subset_side_of_piece hS' (hS'K.trans (hcapRB c hs.ne.symm))
    (hpiece hS'K hS'M hS'G) (subset_union_right.trans hJE) hE.isClosed hD.isClosed
    (by rw [union_comm E D, hun]) hDE.symm hx₁ (hmS' hx₁)
  have hDS : D ∩ (F.block a ∩ F.block c) ⊆ S :=
    side_inter_cap hDN hHδ hPM hHm hmS hSMS.superset (hDE.mono_right hS'E)
  have hES : E ∩ (F.block a ∩ F.block c) ⊆ S' := side_inter_cap hEN hH'δ hPM hH'm' hmS'
    (by rw [← hSMS, union_comm S M, union_comm S' M, union_right_comm]) (hDE.symm.mono_right hSD)
  refine ⟨⟨hs, M, n,
    sideCut hs hRBdef hB₁ hΔ₁ hS hm hmR hnB₁ hB₁B hB₁RB hDN hSD hDS hSK hSM hHδ,
    sideCut hs hRBdef hB₂ hΔ₂ hS' hm' hm'R (inter_comm n B₂ ▸ hB₂nI) (hB₂W.trans hWB) hB₂RB hEN
      hS'E hES hS'K hS'M hH'δ, hM, hnP, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show n ∪ B₁ ∪ B₂ = F.block a
    rw [union_assoc, union_comm n, union_assoc, hB₂n, hB₁W]
  · exact disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 hΔB₂ (hB₁WI.subset ⟨hx, hB₂W hx'⟩) hx'
  · refine subset_antisymm (fun x hx => ?_)
      fun x hx => ⟨(hnRB.superset (.inl hx)).1, hδR hx⟩
    have hxa : x ∈ F.block a := hWB (hnW hx.1)
    rcases hnRB.subset ⟨hx.1, hRBdef ▸ .inl ((F.block_inter a).subset ⟨hxa, hx.2⟩)⟩ with h' | h'
    exacts [h', hGGδ (hMR.subset ⟨h', hx.2⟩)]
  · refine subset_antisymm (fun x hx => ?_)
      fun x hx => ⟨(hMK hx).2, (hnRB.superset (.inr hx)).1⟩
    rcases hnRB.subset ⟨hx.2, hcapRB c hs.ne.symm ⟨hWB (hnW hx.2), hx.1⟩⟩ with h' | h'
    exacts [hMrim (.inl (.inl (hs.inter_end.subset ⟨h', hx.1⟩))), h']
  · refine fun j hja hjc => disjoint_left.2 fun x hx hxj => ?_
    rcases hnRB.subset ⟨hx, hcapRB j hja ⟨hWB (hnW hx), hxj⟩⟩ with h' | h'
    · exact disjoint_left.1 (hs.disjoint j hja hjc) h' hxj
    · by_cases hjb : F.colour j = false
      · exact disjoint_left.1 (F.disjoint_block_of_colour hja (hjb.trans hs.colour_band.symm)) hxj
          (hMK h').1
      · exact disjoint_left.1 (F.disjoint_block_of_colour hjc
          ((eq_true_of_ne_false hjb).trans hs.colour_end.symm)) hxj (hMK h').2

end NormalSurfaces.BallFilling
