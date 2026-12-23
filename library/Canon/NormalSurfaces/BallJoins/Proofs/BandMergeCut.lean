/-
The ball at a strip between two parts of the other side.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.BandParts
import Canon.NormalSurfaces.BallJoins.Proofs.Cut
import Canon.NormalSurfaces.BallJoins.Proofs.Joins
import Canon.NormalSurfaces.BallJoins.Proofs.Strip

/-!
# The ball cut off at a strip

A strip on the side `false` of a filling has its ends in two parts of the side `true`.  The strip
with two narrow strips in the caps at its ends is a disc, along which a ball is cut off.

## Main definitions

* `NormalSurfaces.BallFilling.IsMergeSite`, `EndStrip`, `MergeCut`: the strip between two parts,
  a cap cut at one of its ends, the ball cut off.

## Main results

* `NormalSurfaces.BallFilling.nonempty_mergeCut`: there is such a ball.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces.BallFilling

variable {X : Type*} [TopologicalSpace X] {R : Set X} {side side' : Bool → Set X}
  {F : BallFilling R side} {δ G G' H H' E : Set X} {a c c₁ c₂ : F.index}

/-- A band on the side `false` with its ends in the parts `c₁` and `c₂`. -/
structure IsMergeSite (F : BallFilling R side) (side' : Bool → Set X)
    (δ G G' H H' : Set X) (a c₁ c₂ : F.index) : Prop where
  /-- The band is a strip that changes sides. -/
  strip : IsStrip side side' δ G G' H H'
  /-- Its part is on the side `false`. -/
  colour_band : F.colour a = false
  /-- The first end is at a part of the side `true`. -/
  colour₁ : F.colour c₁ = true
  /-- The second end is at a part of the side `true`. -/
  colour₂ : F.colour c₂ = true
  /-- The ends are at two parts. -/
  ne : c₁ ≠ c₂
  /-- The band lies in its part. -/
  subset : δ ⊆ F.part a
  /-- The first end lies in its part. -/
  subset₁ : G ⊆ F.part c₁
  /-- The second end lies in its part. -/
  subset₂ : G' ⊆ F.part c₂
  /-- Other balls meet the band in the ends only. -/
  inter_block_subset : ∀ j, j ≠ a → δ ∩ F.block j ⊆ G ∪ G'
  /-- The remaining balls do not meet the band. -/
  disjoint : ∀ j, j ≠ a → j ≠ c₁ → j ≠ c₂ → Disjoint δ (F.block j)

/-- The cap at two parts, cut by an arc `χ` into a strip `T` at the arc `G` and the rest `L`. -/
structure EndStrip (F : BallFilling R side) (a c : F.index) (G E : Set X) where
  /-- The cutting arc. -/
  χ : Set X
  /-- The strip. -/
  T : Set X
  /-- The rest of the cap. -/
  L : Set X
  /-- The two make the cap. -/
  union_eq : T ∪ L = F.block a ∩ F.block c
  /-- They meet in the arc. -/
  inter_eq : T ∩ L = χ
  /-- The arc has the end points of `G`. -/
  isBallPair_arc : IsBallPair ℝ χ (G ∩ E)
  /-- The strip has `G` in the sphere. -/
  strip_inter : T ∩ R = G
  /-- The arc has its end points in the sphere. -/
  arc_inter : χ ∩ R = G ∩ E
  /-- The end points are on the arc. -/
  subset_arc : G ∩ E ⊆ χ
  /-- The rest has the remaining rim in the sphere. -/
  rest_inter : L ∩ R = (F.part a ∩ F.part c) \ (G \ E)
  /-- The strip is a disc. -/
  isBallPair_strip : IsBallPair (EuclideanSpace ℝ (Fin 2)) T (G ∪ χ)
  /-- The rest is a disc. -/
  isBallPair_rest :
    IsBallPair (EuclideanSpace ℝ (Fin 2)) L ((F.part a ∩ F.part c) \ (G \ E) ∪ χ)

namespace IsMergeSite

variable (hs : IsMergeSite F side' δ G G' H H' a c₁ c₂)
include hs

/-- The band lies in the sphere. -/
theorem subset_sphere : δ ⊆ R :=
  hs.subset.trans (F.part_subset a)

/-- The arcs of the rim lie on the band. -/
theorem arcs_subset : G ⊆ δ ∧ G' ⊆ δ ∧ H ∪ H' ⊆ δ :=
  ⟨fun _ hx => hs.strip.rim_subset (.inl (.inl (.inl hx))),
    fun _ hx => hs.strip.rim_subset (.inl (.inl (.inr hx))),
    union_subset (fun _ hx => hs.strip.rim_subset (.inl (.inr hx)))
      fun _ hx => hs.strip.rim_subset (.inr hx)⟩

/-- The part of the band differs from the one at the first end. -/
theorem ne₁ : a ≠ c₁ := fun e => by
  have := hs.colour_band
  rw [e, hs.colour₁] at this
  exact Bool.noConfusion this

/-- The part of the band differs from the one at the second end. -/
theorem ne₂ : a ≠ c₂ := fun e => by
  have := hs.colour_band
  rw [e, hs.colour₂] at this
  exact Bool.noConfusion this

/-- The balls at the two ends are disjoint. -/
theorem disjoint_blocks : Disjoint (F.block c₁) (F.block c₂) :=
  F.disjoint_block_of_colour hs.ne (hs.colour₁.trans hs.colour₂.symm)

/-- The ball at the first end meets the band in that end. -/
theorem inter₁ : δ ∩ F.block c₁ = G :=
  subset_antisymm (fun _ hx => (hs.inter_block_subset c₁ hs.ne₁.symm hx).elim id fun hx' =>
      absurd (F.part_subset_block c₂ (hs.subset₂ hx')) (disjoint_left.1 hs.disjoint_blocks hx.2))
    fun _ hx => ⟨hs.arcs_subset.1 hx, F.part_subset_block c₁ (hs.subset₁ hx)⟩

/-- The ball at the second end meets the band in that end. -/
theorem inter₂ : δ ∩ F.block c₂ = G' :=
  subset_antisymm (fun _ hx => (hs.inter_block_subset c₂ hs.ne₂.symm hx).elim
      (fun hx' =>
        absurd (F.part_subset_block c₁ (hs.subset₁ hx')) (disjoint_right.1 hs.disjoint_blocks hx.2))
      id)
    fun _ hx => ⟨hs.arcs_subset.2.1 hx, F.part_subset_block c₂ (hs.subset₂ hx)⟩

end IsMergeSite

namespace EndStrip

variable (S : EndStrip F a c G E)

/-- The strip lies in the cap. -/
theorem strip_subset : S.T ⊆ F.block a ∩ F.block c :=
  S.union_eq ▸ subset_union_left

/-- The rest lies in the cap. -/
theorem rest_subset : S.L ⊆ F.block a ∩ F.block c :=
  S.union_eq ▸ subset_union_right

/-- The arc lies in the strip. -/
theorem arc_subset_strip : S.χ ⊆ S.T :=
  S.inter_eq ▸ inter_subset_left

/-- The arc lies in the rest. -/
theorem arc_subset_rest : S.χ ⊆ S.L :=
  S.inter_eq ▸ inter_subset_right

/-- The end is in the strip. -/
theorem end_subset : G ⊆ S.T :=
  fun _ hx => (S.strip_inter.superset hx).1

/-- The strip is away from the third balls. -/
theorem disjoint_block (ha : F.colour a = false) (hc : F.colour c = true) {j : F.index}
    (hja : j ≠ a) (hjc : j ≠ c) : Disjoint S.T (F.block j) :=
  disjoint_left.2 fun _ hx hxj => by
    by_cases hjb : F.colour j = false
    · exact disjoint_left.1 (F.disjoint_block_of_colour hja (hjb.trans ha.symm)) hxj
        (S.strip_subset hx).1
    · exact disjoint_left.1 (F.disjoint_block_of_colour hjc
        ((eq_true_of_ne_false hjb).trans hc.symm)) hxj (S.strip_subset hx).2

end EndStrip

/-- The ball at the band, cut off along a disc on the long sides and the two cutting arcs. -/
structure MergeCut (F : BallFilling R side) (side' : Bool → Set X) (δ G G' H H' : Set X)
    (a c₁ c₂ : F.index) where
  /-- The band and its parts. -/
  site : IsMergeSite F side' δ G G' H H' a c₁ c₂
  /-- The strip in the cap at the first end. -/
  first : EndStrip F a c₁ G (H ∪ H')
  /-- The strip in the cap at the second end. -/
  second : EndStrip F a c₂ G' (H ∪ H')
  /-- The ball at the band. -/
  n : Set X
  /-- The rest of the old ball. -/
  W : Set X
  /-- The disc between them. -/
  Δ : Set X
  /-- The two make the old ball. -/
  union_eq : n ∪ W = F.block a
  /-- They meet in the disc. -/
  inter_eq : n ∩ W = Δ
  /-- The ball at the band is bounded by the band, the two strips and the disc. -/
  isBallPair_n :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) n (first.T ∪ δ ∪ second.T ∪ Δ)
  /-- The rest is bounded by what it has in the sphere, its caps and the disc. -/
  isBallPair_rest : IsBallPair (EuclideanSpace ℝ (Fin 3)) W
    (W ∩ R ∪ (⋃ j : {j // j ≠ a}, W ∩ F.block j) ∪ Δ)
  /-- The disc is bounded by the long sides and the two arcs. -/
  isBallPair_disc : IsBallPair (EuclideanSpace ℝ (Fin 2)) Δ (H ∪ H' ∪ first.χ ∪ second.χ)
  /-- The ball at the band has the band in the sphere. -/
  n_inter : n ∩ R = δ
  /-- The rest has the part without the band in the sphere. -/
  rest_inter : W ∩ R = F.part a \ δ ∪ (H ∪ H')
  /-- The ball at the band meets the ball at the first end in the strip there. -/
  n_inter₁ : F.block c₁ ∩ n = first.T
  /-- The ball at the band meets the ball at the second end in the strip there. -/
  n_inter₂ : F.block c₂ ∩ n = second.T
  /-- The rest meets the ball at the first end in the rest of the cap. -/
  rest_inter₁ : W ∩ F.block c₁ = first.L
  /-- The rest meets the ball at the second end in the rest of the cap. -/
  rest_inter₂ : W ∩ F.block c₂ = second.L
  /-- The ball at the band is away from the remaining balls. -/
  disjoint : ∀ j, j ≠ a → j ≠ c₁ → j ≠ c₂ → Disjoint n (F.block j)

variable [T2Space X]

/-- An arc of a cap gives a strip. -/
theorem nonempty_endStrip (hac : a ≠ c) (hG : IsBallPair ℝ G E) (hGa : G ⊆ F.part a)
    (hGc : G ⊆ F.part c) : Nonempty (EndStrip F a c G E) := by
  obtain ⟨χ, T, L, hTL, hTLχ, hχ, hTR, hχR, hχG, hLR, hT, hL⟩ := F.exists_strip hac hG hGa hGc
  exact ⟨⟨χ, T, L, hTL, hTLχ, hχ, hTR, hχR, hχG, hLR, hT, hL⟩⟩

/-- The band with the strips at its ends is a disc. -/
theorem isBallPair_band_strips (hs : IsMergeSite F side' δ G G' H H' a c₁ c₂)
    (S : EndStrip F a c₁ G (H ∪ H')) (S' : EndStrip F a c₂ G' (H ∪ H')) :
    IsBallPair (EuclideanSpace ℝ (Fin 2)) (S.T ∪ δ ∪ S'.T) (H ∪ H' ∪ S.χ ∪ S'.χ) := by
  obtain ⟨hGδ, hG'δ, hEδ⟩ := hs.arcs_subset
  have hδR := hs.subset_sphere
  have hTT' : Disjoint S.T S'.T := hs.disjoint_blocks.mono
    (S.strip_subset.trans inter_subset_right) (S'.strip_subset.trans inter_subset_right)
  have hG := hs.strip.isBallPair_end G (mem_insert _ _)
  have hG' := hs.strip.isBallPair_end G' (mem_insert_of_mem _ (mem_singleton _))
  have hM₁ : IsBallPair (EuclideanSpace ℝ (Fin 2)) (S.T ∪ δ) (S.χ ∪ (G' ∪ (H ∪ H'))) := by
    refine isBallPair_congr_rim (isBallPair_disc_union S.isBallPair_strip hs.strip.isBallPair hG
      (subset_antisymm (fun x hx => S.strip_inter.subset ⟨hx.1, hδR hx.2⟩)
        (subset_inter S.end_subset hGδ))
      subset_union_left (fun x hx => .inl (.inl (.inl hx)))) ?_
    ext x
    constructor
    · rintro ⟨hx, hxC, hxn⟩
      refine ⟨hx, ?_⟩
      have hG0 : x ∈ G → x ∈ S.χ ∪ (G' ∪ (H ∪ H')) := fun hxG =>
        .inr (.inr (by_contra fun hn => hxn ⟨hxG, hn⟩))
      rcases hxC with ⟨-, hx' | hx'⟩ | ⟨-, ((hx' | hx') | hx') | hx'⟩
      exacts [hG0 hx', .inl hx', hG0 hx', .inr (.inl hx'), .inr (.inr (.inl hx')),
        .inr (.inr (.inr hx'))]
    · rintro ⟨hx, hx'⟩
      refine ⟨hx, ?_, fun hn => ?_⟩
      · rcases hx' with hx' | hx' | hx'
        exacts [.inl ⟨S.arc_subset_strip hx', .inr hx'⟩,
          .inr ⟨hG'δ hx', .inl (.inl (.inr hx'))⟩,
          .inr ⟨hEδ hx', hx'.elim (fun hh => .inl (.inr hh)) .inr⟩]
      · rcases hx' with hx' | hx' | hx'
        · exact hn.2 (S.arc_inter.subset ⟨hx', hδR (hGδ hn.1)⟩).2
        · exact disjoint_left.1 hs.strip.disjoint_ends hn.1 hx'
        · exact hn.2 hx'
  have hint₂ : (S.T ∪ δ) ∩ S'.T = G' := by
    refine subset_antisymm ?_ (subset_inter (hG'δ.trans subset_union_right) S'.end_subset)
    rintro x ⟨hx | hx, hx'⟩
    exacts [absurd hx' (disjoint_left.1 hTT' hx), S'.strip_inter.subset ⟨hx', hδR hx⟩]
  refine isBallPair_congr_rim (isBallPair_disc_union hM₁ S'.isBallPair_strip hG' hint₂
    (fun x hx => .inr (.inl hx)) subset_union_left) ?_
  ext x
  constructor
  · rintro ⟨hx, hxC, hxn⟩
    refine ⟨hx, ?_⟩
    have hG0 : x ∈ G' → x ∈ H ∪ H' := fun hxG => by_contra fun hn => hxn ⟨hxG, hn⟩
    rcases hxC with ⟨-, hx' | hx' | hx'⟩ | ⟨-, hx' | hx'⟩
    exacts [.inl (.inr hx'), .inl (.inl (hG0 hx')), .inl (.inl hx'), .inl (.inl (hG0 hx')),
      .inr hx']
  · rintro ⟨hx, (hx' | hx') | hx'⟩
    · exact ⟨hx, .inl ⟨.inr (hEδ hx'), .inr (.inr hx')⟩, fun hn => hn.2 hx'⟩
    · exact ⟨hx, .inl ⟨.inl (S.arc_subset_strip hx'), .inl hx'⟩,
        fun hn => disjoint_left.1 hTT' (S.arc_subset_strip hx') (S'.end_subset hn.1)⟩
    · exact ⟨hx, .inr ⟨S'.arc_subset_strip hx', .inr hx'⟩,
        fun hn => hn.2 (S'.arc_inter.subset ⟨hx', hδR (hG'δ hn.1)⟩).2⟩

omit [T2Space X] in
/-- What is on the far side of the cut meets a ball at an end in the rest of the cap. -/
theorem inter_block_eq_rest (S : EndStrip F a c G E) {W M CM RB Δ : Set X}
    (hWB : W ⊆ F.block a) (hWRB : W ∩ RB = RB \ (M \ CM)) (hcap : F.block a ∩ F.block c ⊆ RB)
    (hTM : S.T ⊆ M) (hCM : CM ⊆ Δ) (hΔW : Δ ⊆ W) (hTCM : S.T ∩ CM ⊆ S.χ)
    (hLM : S.L ∩ M ⊆ CM) : W ∩ F.block c = S.L := by
  refine subset_antisymm (fun x hx => ?_) fun x hx => ⟨?_, (S.rest_subset hx).2⟩
  · rcases S.union_eq.superset ⟨hWB hx.1, hx.2⟩ with hx' | hx'
    · refine S.arc_subset_rest (hTCM ⟨hx', by_contra fun hn => ?_⟩)
      exact (hWRB.subset ⟨hx.1, hcap ⟨hWB hx.1, hx.2⟩⟩).2 ⟨hTM hx', hn⟩
    · exact hx'
  · by_cases hxM : x ∈ M
    · exact hΔW (hCM (hLM ⟨hx, hxM⟩))
    · exact (hWRB.superset ⟨hcap (S.rest_subset hx), fun h => hxM h.1⟩).1

omit [T2Space X] in
/-- What is on the far side of a cut is bounded by what it has in the sphere, its caps and the
cutting disc. -/
theorem isBallPair_rest_of_cut {W A Δ : Set X} (hWB : W ⊆ F.block a)
    (hA : W ∩ (F.part a ∪ ⋃ j : {j // j ≠ a}, F.block a ∩ F.block j) = A)
    (hWp : IsBallPair (EuclideanSpace ℝ (Fin 3)) W (A ∪ Δ)) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) W
      (W ∩ R ∪ (⋃ j : {j // j ≠ a}, W ∩ F.block j) ∪ Δ) := by
  refine isBallPair_congr_rim hWp (Set.ext fun x => and_congr_right fun hxW => or_congr_left
    ⟨fun hx => ?_, fun hx => hA.subset ⟨hxW, ?_⟩⟩)
  · rcases (hA.superset hx).2 with hx' | hx'
    · exact .inl ⟨hxW, F.part_subset a hx'⟩
    · obtain ⟨j, hxj⟩ := mem_iUnion.1 hx'
      exact .inr (mem_iUnion.2 ⟨j, hxW, hxj.2⟩)
  · rcases hx with hx | hx
    · exact .inl ((F.block_inter a).subset ⟨hWB hxW, hx.2⟩)
    · obtain ⟨j, -, hxj⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨j, hWB hxW, hxj⟩)

/-- The ball at a band between two parts. -/
theorem nonempty_mergeCut (hs : IsMergeSite F side' δ G G' H H' a c₁ c₂) :
    Nonempty (MergeCut F side' δ G G' H H' a c₁ c₂) := by
  obtain ⟨hGδ, hG'δ, hEδ⟩ := hs.arcs_subset
  have hδR := hs.subset_sphere
  have ⟨S⟩ := nonempty_endStrip hs.ne₁ (hs.strip.isBallPair_end G (mem_insert _ _))
    (hGδ.trans hs.subset) hs.subset₁
  have ⟨S'⟩ := nonempty_endStrip hs.ne₂
    (hs.strip.isBallPair_end G' (mem_insert_of_mem _ (mem_singleton _)))
    (hG'δ.trans hs.subset) hs.subset₂
  have hTT' : Disjoint S.T S'.T := hs.disjoint_blocks.mono
    (S.strip_subset.trans inter_subset_right) (S'.strip_subset.trans inter_subset_right)
  have hM := isBallPair_band_strips hs S S'
  set M := S.T ∪ δ ∪ S'.T
  set CM := H ∪ H' ∪ S.χ ∪ S'.χ
  have hTM : S.T ⊆ M := subset_union_left.trans subset_union_left
  have hδM : δ ⊆ M := subset_union_right.trans subset_union_left
  have hTM' : S'.T ⊆ M := subset_union_right
  have hCM : CM ⊆ M := union_subset (union_subset (hEδ.trans hδM)
    (S.arc_subset_strip.trans hTM)) (S'.arc_subset_strip.trans hTM')
  -- the sphere of the old ball
  set RB := F.part a ∪ ⋃ j : {j // j ≠ a}, F.block a ∩ F.block j
  have hRB : RB ⊆ F.block a :=
    union_subset (F.part_subset_block a) (iUnion_subset fun j => inter_subset_left)
  have hcapRB : ∀ j, j ≠ a → F.block a ∩ F.block j ⊆ RB := fun j hj x hx =>
    .inr (mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩)
  have hpartRB : ∀ x ∈ F.block a, x ∈ R → x ∈ RB := fun x hx hxR =>
    .inl ((F.block_inter a).subset ⟨hx, hxR⟩)
  have hMRB : M ⊆ RB := union_subset (union_subset (S.strip_subset.trans (hcapRB c₁ hs.ne₁.symm))
    (hs.subset.trans subset_union_left)) (S'.strip_subset.trans (hcapRB c₂ hs.ne₂.symm))
  obtain ⟨Δ, n, W, hnW, hnWI, hΔRB, hnRB, hWRB, hΔ, hn, hWp⟩ :=
    exists_cut_of_disc (F.isBallPair_block a) hM fun x hx => ⟨hRB (hMRB hx), hMRB hx⟩
  rw [inter_eq_right.2 hCM] at hΔRB hΔ
  rw [inter_eq_right.2 hRB] at hWRB hWp
  have hnB : n ⊆ F.block a := hnW ▸ subset_union_left
  have hWB : W ⊆ F.block a := hnW ▸ subset_union_right
  have hMn : M ⊆ n := hnRB ▸ inter_subset_left
  have hCMΔ : CM ⊆ Δ := hΔRB ▸ inter_subset_left
  have hΔW : Δ ⊆ W := hnWI ▸ inter_subset_right
  have hMR : M ∩ R = δ := by
    refine subset_antisymm ?_ fun x hx => ⟨hδM hx, hδR hx⟩
    rintro x ⟨(hx | hx) | hx, hxR⟩
    exacts [hGδ (S.strip_inter.subset ⟨hx, hxR⟩), hx, hG'δ (S'.strip_inter.subset ⟨hx, hxR⟩)]
  have hCMR : ∀ x ∈ CM, x ∈ R → x ∈ H ∪ H' := by
    rintro x ((hx | hx) | hx) hxR
    exacts [hx, (S.arc_inter.subset ⟨hx, hxR⟩).2, (S'.arc_inter.subset ⟨hx, hxR⟩).2]
  -- what the ball at the band has in common with the others
  have hnblock : ∀ {j x}, j ≠ a → x ∈ F.block j → x ∈ n → x ∈ M := fun {j x} hja hxj hx =>
    hnRB.subset ⟨hx, hcapRB j hja ⟨hnB hx, hxj⟩⟩
  refine ⟨⟨hs, S, S', n, W, Δ, hnW, hnWI, hn, ?_, hΔ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact isBallPair_rest_of_cut hWB hWRB hWp
  · exact subset_antisymm
      (fun x hx => hMR.subset ⟨hnRB.subset ⟨hx.1, hpartRB x (hnB hx.1) hx.2⟩, hx.2⟩)
      fun x hx => ⟨hMn (hδM hx), hδR hx⟩
  · refine subset_antisymm (fun x hx => ?_) fun x hx => ?_
    · by_cases hxδ : x ∈ δ
      · refine .inr (hCMR x (by_contra fun hn' => ?_) hx.2)
        exact (hWRB.subset ⟨hx.1, hpartRB x (hWB hx.1) hx.2⟩).2 ⟨hδM hxδ, hn'⟩
      · exact .inl ⟨(F.block_inter a).subset ⟨hWB hx.1, hx.2⟩, hxδ⟩
    · rcases hx with hx | hx
      · exact ⟨(hWRB.superset ⟨.inl hx.1, fun hxM =>
          hx.2 (hMR.subset ⟨hxM.1, F.part_subset a hx.1⟩)⟩).1, F.part_subset a hx.1⟩
      · exact ⟨hΔW (hCMΔ (.inl (.inl hx))), hδR (hEδ hx)⟩
  · refine subset_antisymm (fun x hx => ?_) fun x hx => ⟨(S.strip_subset hx).2, hMn (hTM hx)⟩
    rcases hnblock hs.ne₁.symm hx.1 hx.2 with (hx' | hx') | hx'
    exacts [hx', S.end_subset (hs.inter₁.subset ⟨hx', hx.1⟩),
      absurd hx.1 (disjoint_right.1 hs.disjoint_blocks (S'.strip_subset hx').2)]
  · refine subset_antisymm (fun x hx => ?_) fun x hx => ⟨(S'.strip_subset hx).2, hMn (hTM' hx)⟩
    rcases hnblock hs.ne₂.symm hx.1 hx.2 with (hx' | hx') | hx'
    exacts [absurd hx.1 (disjoint_left.1 hs.disjoint_blocks (S.strip_subset hx').2),
      S'.end_subset (hs.inter₂.subset ⟨hx', hx.1⟩), hx']
  · refine inter_block_eq_rest S hWB hWRB (hcapRB c₁ hs.ne₁.symm) hTM hCMΔ hΔW ?_ ?_
    · rintro x ⟨hx, (hC | hC) | hC⟩
      exacts [S.subset_arc ⟨S.strip_inter.subset ⟨hx, hδR (hEδ hC)⟩, hC⟩, hC,
        absurd (S'.arc_subset_strip hC) (disjoint_left.1 hTT' hx)]
    · rintro x ⟨hx, (hx' | hx') | hx'⟩
      · exact .inl (.inr (S.inter_eq.subset ⟨hx', hx⟩))
      · refine .inl (.inl (by_contra fun hn' => ?_))
        exact (S.rest_inter.subset ⟨hx, hδR hx'⟩).2
          ⟨hs.inter₁.subset ⟨hx', (S.rest_subset hx).2⟩, hn'⟩
      · exact absurd (S'.strip_subset hx').2
          (disjoint_left.1 hs.disjoint_blocks (S.rest_subset hx).2)
  · refine inter_block_eq_rest S' hWB hWRB (hcapRB c₂ hs.ne₂.symm) hTM' hCMΔ hΔW ?_ ?_
    · rintro x ⟨hx, (hC | hC) | hC⟩
      exacts [S'.subset_arc ⟨S'.strip_inter.subset ⟨hx, hδR (hEδ hC)⟩, hC⟩,
        absurd hx (disjoint_left.1 hTT' (S.arc_subset_strip hC)), hC]
    · rintro x ⟨hx, (hx' | hx') | hx'⟩
      · exact absurd (S.strip_subset hx').2
          (disjoint_right.1 hs.disjoint_blocks (S'.rest_subset hx).2)
      · refine .inl (.inl (by_contra fun hn' => ?_))
        exact (S'.rest_inter.subset ⟨hx, hδR hx'⟩).2
          ⟨hs.inter₂.subset ⟨hx', (S'.rest_subset hx).2⟩, hn'⟩
      · exact .inr (S'.inter_eq.subset ⟨hx', hx⟩)
  · refine fun j hja h1 h2 => disjoint_left.2 fun x hx hxj => ?_
    rcases hnblock hja hxj hx with (hx' | hx') | hx'
    exacts [disjoint_left.1 (S.disjoint_block hs.colour_band hs.colour₁ hja h1) hx' hxj,
      disjoint_left.1 (hs.disjoint j hja h1 h2) hx' hxj,
      disjoint_left.1 (S'.disjoint_block hs.colour_band hs.colour₂ hja h2) hx' hxj]

end NormalSurfaces.BallFilling
