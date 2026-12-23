/-
The old lakes of the part of an end ball are joined off the band.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.PartAgree
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Curves
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.FaceCount
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# The old lakes of a part are joined

Each old lake of the part of an end ball has an edge off the band, unless all sides of the ball
are at exits, and this edge has one gap inside the pushed end ball. The inside is connected, so the
old lakes are joined across edges off the band.

## Main results

* `PatternedComplex.Pattern.IsEndBall.exists_not_capBand`: an edge off the band on each lake.
* `PatternedComplex.Pattern.IsEndColour.inner_connected`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- **An old lake has an edge off the band**, unless all sides of the ball are at exits. -/
theorem IsEndBall.exists_not_capBand (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges)
    (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s) (hnd : ∃ p, U p ∧ U (P.gluePoint p))
    {d : Fin (C.cut P).size} (hd : P.IsOldLakeDart d) :
    ∃ n, ¬ P.capBand s b K U ((C.cut P).next^[n] d) := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  -- a rim does not go on past the top of a segment at a foot
  have htop : ∀ v, P.IsExitVertical K U v → C.kind (C.rot v) = .lake →
      ¬ P.IsEndBand s b K U (.seg ⟨C.rot v, 0⟩) := fun v hv hk hb => by
    rw [h.isEndBand_seg_zero_iff hs, h.isExitEnd_rot_iff hS hcap hs hv] at hb
    obtain ⟨-, hk', -⟩ := hb
    rw [C.flip_flip, hk] at hk'
    cases hk'
  -- nor past the side at a point
  have halong : ∀ p : Point P.count, C.kind p.1 = .lake →
      ∃ n, ¬ P.capBand s b K U ((C.cut P).next^[n] (cutEquiv P (.along p))) := fun p hp => by
    by_contra hb
    simp only [not_exists, not_not] at hb
    have h1 := hb 1
    rw [Function.iterate_one, cut_next, capBand_cutEquiv] at h1
    change P.IsEndBand s b K U (.seg (P.arc p).place) at h1
    obtain ⟨hlast, hv⟩ := (h.isEndBand_seg_place_iff _).1 h1
    have hk : C.kind (P.arc p).1 = .lake :=
      (C.kind_eq_of_sameRegion (P.sameRegion_arc p)).trans hp
    have h2 := hb 2
    rw [Function.iterate_succ_apply', Function.iterate_one, cut_next] at h2
    change P.capBand s b K U ((C.cut P).next (cutEquiv P (.seg (P.arc p).place))) at h2
    rw [cut_next, capBand_cutEquiv,
      P.cutNext_seg_eq_seg (y := ⟨C.next (P.arc p).1, 0⟩) hlast rfl rfl, next_apply] at h2
    exact htop _ hv (by rw [C.kind_next, hk]) h2
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  have hk := hd.1
  rw [cut_kind] at hk
  rcases u with x | p | p
  rotate_left
  · obtain ⟨n, hn⟩ := halong p hk
    exact hn (hall n)
  · exact hd.2 p rfl
  have h0 := hall 0
  rw [Function.iterate_zero_apply, capBand_cutEquiv] at h0
  have hexit : P.IsExit K U x.1 → x.2.1 = 0 → False := fun he hx0 => by
    obtain ⟨-, -, a, -⟩ := id he
    have hp : P.IsLowerPoint s b U ⟨C.rot x.1, ⟨0, a⟩⟩ := h.isLowerPoint_endPoint he.1 a
    obtain ⟨t, ⟨hn, -⟩ | ⟨-, -, n, rfl, -, hnb⟩⟩ := h.exists_isLeadMark hS hcap hs hnd hp
    · exact hn ⟨rfl, (isExitVertical_rot he).1⟩
    · refine hnb ?_
      have e : (⟨C.rot (C.rot (C.rot x.1)), 0⟩ : Place P.count) = x :=
        Place.ext_val (C.rot_rot_rot _) hx0.symm
      show P.capBand s b K U ((C.cut P).next^[n] (cutEquiv P
        (.seg (⟨C.rot (C.rot (C.rot x.1)), 0⟩ : Place P.count))))
      rw [e]
      exact hall n
  rcases h0 with ⟨hx0, hb⟩ | ⟨hl, hb⟩
  · rcases hb with hb | hb | hb
    · have hpos := h.count_pos_of_exitVertical hs hb
      obtain ⟨n, hn⟩ := halong ⟨x.1, ⟨0, hpos⟩⟩ hk
      refine hn ?_
      have := hall (n + 1)
      rwa [Function.iterate_succ_apply, cut_next,
        P.cutNext_seg_eq_along (q := ⟨x.1, ⟨0, hpos⟩⟩) rfl hx0.symm] at this
    · exact hexit hb hx0
    · obtain ⟨-, hk', -⟩ := hb
      rw [C.flip_flip] at hk'
      exact RegionKind.noConfusion (hk.symm.trans hk')
  · rcases hb with hb | hb | hb
    · have h1 := hall 1
      rw [Function.iterate_one, cut_next, capBand_cutEquiv,
        P.cutNext_seg_eq_seg (y := ⟨C.next x.1, 0⟩) hl rfl rfl, next_apply] at h1
      exact htop _ hb (by rw [C.kind_next]; exact hk) h1
    · obtain ⟨-, hk', -⟩ := hb
      rw [C.flip_flip] at hk'
      exact RegionKind.noConfusion (hk.symm.trans hk')
    · rw [C.flip_flip] at hb
      exact hexit hb (by rw [hl]; exact h.count_eq_zero hb.1)

variable {h : P.IsEndBall s K b U} {hS : C.HasSteadyBridges} {hcap : C.HasSeparateCaps}
  {hs : P.IsCoorientation s} {N : Finset (Fin (C.cut P).size)}
  {col : Place (h.pushed hS hcap hs).count → Bool}

/-- **The old lakes of the part are joined off the band.** -/
theorem IsEndColour.inner_connected (hN : P.IsEndPart h N)
    (hcol : P.IsEndColour h hS hcap hs N col) (hnd : ∃ p, U p ∧ U (P.gluePoint p))
    {d e : Fin (C.cut P).size} (hd : d ∈ N) (he : e ∈ N) (hdo : P.IsOldLakeDart d)
    (heo : P.IsOldLakeDart e) :
    Relation.EqvGen (fun x y => x ∈ N ∧ P.IsOldLakeDart x ∧
      (y = (C.cut P).next x ∨ (x ∈ P.innerLakeDarts s b K U N ∧
        y = ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate x))) d e := by
  classical
  -- along the rim
  have hnext : ∀ {z}, z ∈ N → P.IsOldLakeDart z → ∀ n,
      (C.cut P).next^[n] z ∈ N ∧ P.IsOldLakeDart ((C.cut P).next^[n] z) ∧
      Relation.EqvGen (fun x y => x ∈ N ∧ P.IsOldLakeDart x ∧
        (y = (C.cut P).next x ∨ (x ∈ P.innerLakeDarts s b K U N ∧
          y = ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate x)))
        z ((C.cut P).next^[n] z) := fun {z} hz hzo n => by
    induction n with
    | zero => exact ⟨hz, hzo, .refl _⟩
    | succ n ih =>
      obtain ⟨h₁, h₂, h₃⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨?_, h₂.next, h₃.trans _ _ _ (.rel _ _ ⟨h₁, h₂, .inl rfl⟩)⟩
      rw [next_apply, hN.rot_mem, hN.flip_mem]
      exact h₁
  -- the side at a gap
  have hside : ∀ x : (h.pushed hS hcap hs).sideGaps col, x.1.1 ∈ N ∧ P.IsOldLakeDart x.1.1 ∧
      x.1.1 ∈ P.innerLakeDarts s b K U N := fun ⟨x, hk, hx⟩ => by
    have hxN := hcol.mem x hk hx
    have hxo : P.IsOldLakeDart x.1 := ⟨hk, fun p hp => by
      obtain ⟨x, i⟩ := x
      obtain rfl : x = cutEquiv P (.beside p) := hp
      exact Bool.false_ne_true ((hcol.beside p i).symm.trans hx)⟩
    exact ⟨hxN, hxo, Finset.mem_filter.2 ⟨hxN, hxo, ((hcol.middle x hxN hxo).1 hx).1⟩⟩
  have hlift : ∀ {z}, z ∈ N → P.IsOldLakeDart z → ∃ x : (h.pushed hS hcap hs).sideGaps col,
      Relation.EqvGen (fun x y => x ∈ N ∧ P.IsOldLakeDart x ∧
        (y = (C.cut P).next x ∨ (x ∈ P.innerLakeDarts s b K U N ∧
          y = ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate x))) z x.1.1 := by
    intro z hz hzo
    obtain ⟨n, hn⟩ := h.exists_not_capBand hS hcap hs hnd hzo
    obtain ⟨h₁, h₂, h₃⟩ := hnext hz hzo n
    have hlt : (if bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) ((C.cut P).next^[n] z) then 1 else 0) <
        (h.pushed hS hcap hs).count ((C.cut P).next^[n] z) + 1 := by
      split_ifs with ht
      · rw [h.count_pushed]
        unfold markCount
        rw [if_pos ht]
        omega
      · omega
    exact ⟨⟨⟨_, ⟨_, hlt⟩⟩, h₂.1, (hcol.middle ⟨_, ⟨_, hlt⟩⟩ h₁ h₂).2 ⟨hn, rfl⟩⟩, h₃⟩
  obtain ⟨x, hx⟩ := hlift hd hdo
  obtain ⟨y, hy⟩ := hlift he heo
  refine hx.trans _ _ _ (Relation.EqvGen.trans _ _ _ ?_ hy.symm)
  refine Setoid.eqvGen_le (s := (Relation.EqvGen.setoid _).comap
    fun x : (h.pushed hS hcap hs).sideGaps col => x.1.1)
    (fun u v huv => ?_) (hcol.isTrivialSide.isDiscSide.1 x y)
  obtain ⟨huN, huo, hui⟩ := hside u
  rcases huv with huv | huv
  · rcases ((h.pushed hS hcap hs).gapSetoid_iff_mateGap (by rw [u.2.1]; decide)
      (by rw [v.2.1]; decide)).1 huv with e | e
    · rw [Setoid.comap_rel, e]
    · exact .rel _ _ ⟨huN, huo, .inr ⟨hui,
        (congrArg Sigma.fst e).trans ((fst_mateGap _ _).trans
          (hN.boundaryMate_eq hS hcap hs huN huo (Finset.mem_filter.1 hui).2.2).1.symm)⟩⟩
  · obtain ⟨n, hn⟩ := (IsHeight.sameRegion_of_faceSetoid huv).exists_nat_pow_eq
    rw [Perm.coe_pow] at hn
    rw [Setoid.comap_rel, ← hn]
    exact (hnext huN huo n).2.2

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
