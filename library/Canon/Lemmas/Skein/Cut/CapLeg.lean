/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CapExchange
import Canon.Lemmas.Skein.TangleRemove
import Canon.Lemmas.Skein.Wall.ArcOff

/-!
# The leg tangle of a lifted cup move

In the configuration `Skein.IsCapMoveLift` of the lifts of a cup move in normal form, a lift
`Y μ ν` of the cap pushed through the wall contains a returning arc in the half-box of the first
chart, which is a closed and open part of it.  Removing the arc leaves a stated tangle, the *leg
tangle*: it has two strands ending on the boundary in the half-box of the second chart, and
`Y μ ν` is the leg tangle together with the returning arc.

## Main results

* `Skein.turnBackArc_subset_standardHalfBall`, `Skein.turnEndUpper_subset_turnBackArc`,
  `Skein.turnEndLower_subset_turnBackArc`: the returning arc lies in the standard half-ball and
  contains its two ends.
* `Skein.IsCapMoveLift.exists_isTurnArcUnion`: the leg tangle, its bands and its states.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-! ### The returning arc and its ends -/

/-- The returning arc of the normal form lies in the standard half-ball. -/
theorem turnBackArc_subset_standardHalfBall (ε : ℝ) : turnBackArc ε ⊆ standardHalfBall := by
  rintro p ⟨h1, h2⟩
  have h0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  have hst := Real.smoothTransition.nonneg (p.1.1 0)
  have hst' := Real.smoothTransition.nonneg (1 / 2 + ε * p.1.1 1)
  have hst'' := Real.smoothTransition.le_one (1 / 2 + ε * p.1.1 1)
  have hx0 : p.1.1 0 < 1 := by
    by_contra hcon
    rw [Real.smoothTransition.one_of_one_le (not_lt.1 hcon)] at h1
    nlinarith [mul_self_nonneg (p.1.1 1)]
  rw [abs_le] at h2
  refine ⟨Fin.forall_fin_two.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩, by linarith, by linarith⟩

/-- The higher end of the returning arc is a part of it. -/
theorem turnEndUpper_subset_turnBackArc {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    turnEndUpper ε ⊆ turnBackArc ε := by
  rintro p ⟨h0, h1, h2⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [h0, h1, Real.smoothTransition.zero, hεε]
    norm_num
  · rw [h1, hεε, Real.smoothTransition.one_of_one_le (by norm_num)]
    exact h2

/-- The lower end of the returning arc is a part of it. -/
theorem turnEndLower_subset_turnBackArc {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    turnEndLower ε ⊆ turnBackArc ε := by
  rintro p ⟨h0, h1, h2⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [h0, h1, Real.smoothTransition.zero, neg_mul_neg, hεε]
    norm_num
  · rw [h1, mul_neg, hεε, Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero]
    exact h2

/-! ### Adding ends in two steps -/

/-- Removing from a state with two added pairs of ends a set which contains the first end of
each pair and does not meet the rest. -/
private theorem addEnds_union_diff {M L : Type*} {e : L → Set M} {A B A' B' C : Set M}
    {μ ν : L} (he : ∀ l, Disjoint (e l) C) (hA : A ⊆ C) (hA' : A' ⊆ C) (hB : Disjoint B C)
    (hB' : Disjoint B' C) (l : L) :
    addEnds e (A ∪ B) (A' ∪ B') μ ν l \ C = addEnds e B B' μ ν l := by
  ext p
  have h1 : p ∈ e l → p ∉ C := fun hp => disjoint_left.1 (he l) hp
  have h2 := @hA p
  have h3 := @hA' p
  have h4 : p ∈ B → p ∉ C := fun hp => disjoint_left.1 hB hp
  have h5 : p ∈ B' → p ∉ C := fun hp => disjoint_left.1 hB' hp
  simp only [addEnds, mem_union, mem_ofPred_eq, mem_sdiff]
  tauto

/-- Adding two pairs of ends at once, or one pair after the other. -/
private theorem addEnds_union {M L : Type*} (e : L → Set M) (A B A' B' : Set M) (μ ν : L) :
    addEnds e (A ∪ B) (A' ∪ B') μ ν = addEnds (addEnds e B B' μ ν) A A' μ ν := by
  funext l
  ext p
  simp only [addEnds, mem_union, mem_ofPred_eq]
  tauto

/-! ### The leg tangle -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψp ψm : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {ε : ℝ} {X : StatedSurfaceTangle (𝓡∂ 2) S}
  {Y : ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S}

/-- **The leg tangle.**  A lift `Y μ ν` of the cap pushed through the wall, without its returning
arc, is a stated tangle `L`; the tangle `Y μ ν` is `L` together with the returning arc, and the
state of `L` is that of the lift `X` of the cap with the states `μ`, `ν` on the two new ends in
the half-box of the second chart. -/
theorem IsCapMoveLift.exists_isTurnArcUnion [T2Space S] (h : IsCapMoveLift o ψp ψm f ε X Y)
    (hε : ε = 1 ∨ ε = -1) (μ ν : ℤˣ) :
    ∃ L : StatedSurfaceTangle (𝓡∂ 2) S, StatedTangle.IsTurnArcUnion o ε μ ν L (Y μ ν) ∧
      L.1.1 = (Y μ ν).1.1 \ Prod.map ψp f '' standardHalfBall ∧
      L.1.2 = addEnds X.1.2 (Prod.map ψm f '' turnEndUpper (-ε))
        (Prod.map ψm f '' turnEndLower (-ε)) μ ν := by
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> simp
  have hfc : Continuous f := h.isHeightChange.1.continuous
  have hCc : IsClosed (Prod.map ψp f '' standardHalfBall) :=
    ((TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).image
      (h.isOrientedHalfDisc_pos.1.continuous.prodMap hfc)).isClosed
  obtain ⟨L, hL1, hL2⟩ := (Y μ ν).exists_diff hCc (h.isClosed_diff μ ν)
  have hdis := h.disjoint_halfBalls
  -- the four new ends
  have hUp : Prod.map ψp f '' turnEndUpper ε ⊆ Prod.map ψp f '' standardHalfBall :=
    image_mono ((turnEndUpper_subset_turnBackArc hε).trans (turnBackArc_subset_standardHalfBall ε))
  have hLp : Prod.map ψp f '' turnEndLower ε ⊆ Prod.map ψp f '' standardHalfBall :=
    image_mono ((turnEndLower_subset_turnBackArc hε).trans (turnBackArc_subset_standardHalfBall ε))
  have hUm : Prod.map ψm f '' turnEndUpper (-ε) ⊆ Prod.map ψm f '' standardHalfBall :=
    image_mono ((turnEndUpper_subset_turnBackArc hε').trans
      (turnBackArc_subset_standardHalfBall _))
  have hLm : Prod.map ψm f '' turnEndLower (-ε) ⊆ Prod.map ψm f '' standardHalfBall :=
    image_mono ((turnEndLower_subset_turnBackArc hε').trans
      (turnBackArc_subset_standardHalfBall _))
  have hXC : ∀ l, ∀ p ∈ X.1.2 l, p ∉ Prod.map ψp f '' standardHalfBall := fun l p hp hpC =>
    disjoint_left.1 h.disjoint_pos hpC (X.snd_subset_fst l hp)
  -- the states of the leg tangle
  have hLs : L.1.2 = addEnds X.1.2 (Prod.map ψm f '' turnEndUpper (-ε))
      (Prod.map ψm f '' turnEndLower (-ε)) μ ν := by
    funext l
    rw [hL2 l, h.snd_eq μ ν]
    exact addEnds_union_diff (fun l => disjoint_left.2 (hXC l)) hUp hLp
      (hdis.symm.mono_left hUm) (hdis.symm.mono_left hLm) l
  refine ⟨L, ⟨ψp, f, h.isOrientedHalfDisc_pos, h.isHeightChange, ?_, ?_, ?_, ?_⟩, hL1, hLs⟩
  · rw [hL1]
    exact disjoint_sdiff_right
  · -- no end of the leg tangle between the two ends of the arc
    intro p hp hpb hpc q hq q' hq' hmem
    obtain ⟨⟨y, t⟩, ⟨-, -, ht⟩, rfl⟩ := hq
    obtain ⟨⟨y', t'⟩, ⟨-, -, ht'⟩, rfl⟩ := hq'
    rw [abs_le] at ht ht'
    simp only [Prod.map_apply] at hmem ht ht'
    -- the height of `p` is `f s` with `s ∈ [-1/4, 5/4]`
    obtain ⟨s, hs, hsp⟩ : ∃ s ∈ Icc t t', f s = p.2 :=
      intermediate_value_Icc (by linarith) hfc.continuousOn hmem
    rw [hL1] at hp
    by_cases hpm : p ∈ Prod.map ψm f '' standardHalfBall
    · -- a boundary point in the half-box of the second chart is a point of a new end
      have hp' : p ∈ Prod.map ψm f '' ({p | ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈
          wallCapFinger ε} ∩ standardHalfBall) := by
        rw [← h.inter_neg' μ ν]
        exact ⟨hp.1, hpm⟩
      obtain ⟨⟨x, u⟩, ⟨hxu, hxd⟩, rfl⟩ := hp'
      have hx0 : x.1 0 = 0 := (h.isOrientedHalfDisc_neg.2.2.2 x).1 hpb
      -- a point of the returning arc at the same height, over the same boundary component
      have harc : ∀ q ∈ turnBackArc ε, Prod.map ψp f q ∈ (Y μ ν).1.1 := fun q hq =>
        (h.inter_pos' μ ν ▸ mem_image_of_mem _ ⟨hq, turnBackArc_subset_standardHalfBall ε hq⟩ :
          Prod.map ψp f q ∈ (Y μ ν).1.1 ∩ Prod.map ψp f '' standardHalfBall).1
      obtain ⟨y, hy0, hyd, hyY⟩ : ∃ y : EuclideanHalfSpace 2, y.1 0 = 0 ∧ y ∈ standardHalfDisc ∧
          Prod.map ψp f (y, u) ∈ (Y μ ν).1.1 := by
        have hw := (mem_wallCapFinger_wall_iff hε
          ((-x.1, u) : EuclideanSpace ℝ (Fin 2) × ℝ)).1 ⟨hxu, by simp [hx0]⟩
        rcases hw with ⟨-, -, hu⟩ | ⟨-, -, hu⟩
        · have hq : ((⟨!₂[0, ε], by simp⟩, u) : EuclideanHalfSpace 2 × ℝ) ∈ turnBackArc ε :=
            turnEndUpper_subset_turnBackArc hε ⟨by simp, by simp, hu⟩
          exact ⟨⟨!₂[0, ε], by simp⟩, by simp, (turnBackArc_subset_standardHalfBall ε hq).1,
            harc _ hq⟩
        · have hq : ((⟨!₂[0, -ε], by simp⟩, u) : EuclideanHalfSpace 2 × ℝ) ∈ turnBackArc ε :=
            turnEndLower_subset_turnBackArc hε ⟨by simp, by simp, hu⟩
          exact ⟨⟨!₂[0, -ε], by simp⟩, by simp, (turnBackArc_subset_standardHalfBall ε hq).1,
            harc _ hq⟩
      obtain ⟨n, m, c, a, σ, hpar, hB, -⟩ := (Y μ ν).2
      have hbd : ∀ z : S × ℝ, z.1 ∈ (𝓡∂ 2).boundary S →
          z ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
        intro z hz
        rw [ModelWithCorners.boundary_of_boundaryless_right]
        exact ⟨hz, mem_univ _⟩
      have hyb : ψp y ∈ (𝓡∂ 2).boundary S := (h.isOrientedHalfDisc_pos.2.2.2 y).2 hy0
      have hcomp : connectedComponentIn ((𝓡∂ 2).boundary S) (ψm x) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (ψp y) :=
        hpc.trans (connectedComponentIn_eq
          (h.isOrientedHalfDisc_pos.mem_connectedComponentIn_boundary hy0))
      have hp1 : Prod.map ψm f (x, u) ∈ bandSystemSet c a := by
        rw [← hB]
        exact hp.1
      have hy1 : Prod.map ψp f (y, u) ∈ bandSystemSet c a := by
        rw [← hB]
        exact hyY
      have heq : Prod.map ψm f (x, u) = Prod.map ψp f (y, u) :=
        hpar.2.2.2 (Prod.map ψm f (x, u)) hp1 (Prod.map ψp f (y, u)) hy1 (hbd _ hpb)
          (hbd _ hyb) hcomp rfl
      exact h.ne y hyd x hxd.1 (congrArg Prod.fst heq).symm
    · -- the other boundary points are points of the lift of the cap
      have hpX : p ∈ X.1.1 \ (Prod.map ψp f '' standardHalfBall ∪
          Prod.map ψm f '' standardHalfBall) := by
        rw [h.diff_eq μ ν]
        exact ⟨hp.1, fun hh => hh.elim hp.2 hpm⟩
      exact h.notMem_heights p hpX.1 hpb (Or.inl hpc)
        ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hsp⟩
  · rw [hL1]
    have harc : Prod.map ψp f '' turnBackArc ε =
        (Y μ ν).1.1 ∩ Prod.map ψp f '' standardHalfBall := by
      rw [h.inter_pos' μ ν, inter_eq_left.2 (turnBackArc_subset_standardHalfBall ε)]
    rw [harc, sdiff_union_inter]
  · rw [hLs, h.snd_eq μ ν, addEnds_union]

end Skein
