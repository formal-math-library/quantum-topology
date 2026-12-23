/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonStrip.HalfBallNhds
import Canon.Lemmas.Skein.BigonWallExchange.CollarEnd
import Canon.Lemmas.Skein.BigonWallExchange.Form
import Canon.Lemmas.Skein.BigonWallArc.Basic
import Canon.Lemmas.Skein.BigonRules.CollarPt
import Canon.Lemmas.Skein.Wall.StandardPicture

/-!
# The free regions of the collars of an exchange of states

The collar of width `δ` at the time `1` of a germ of a tangle of the thickened strip
(`Skein.Bigon.collarArc`, `Skein.Bigon.collarClosed`) is the squeeze of the germ onto the middle
third, with the end zones of the arcs replaced by junctions and straight legs to the walls.  For
small widths the junctions stay near the segments orthogonal to the walls through the ends, so
that the core points of the collar in a region made of the squeeze of a closed set and of a box
at a wall are known: `Skein.Bigon.exists_forall_collar_core_mem`.  This gives the regions of the
collars of the two germs of an exchange of states which are free of other cores.

## Main definitions

* `Skein.Bigon.collarWallBox r K`: the open box at the wall `r` over the set `K` of the wall,
  between the middle third and the wall.
* `Skein.Bigon.exchangeFree r ψ f K`: the squeeze of the part `x₀ ≤ 231/100` of the half-ball of
  the picture `(ψ, f)` and the open box at the wall over `K`.

## Main statements

* `Skein.Bigon.exists_forall_collar_core_mem`: the core points of a thin collar in the squeeze
  of a closed set or in a box at a wall.
* `Skein.Bigon.exists_forall_collarArc_mem_collarPt_image`,
  `Skein.Bigon.exists_forall_collar_core_notMem_collarWallBox`: the two cases without
  exceptional ends.
* `Skein.KRel.IsStrandParam.exists_fromEnd_of_core_mem`: the core points of a parametrisation
  with standard strands in the half-ball of the picture are points of the two strands.
* `Skein.Bigon.exists_wallBox_subset_image_standardHalfBall`: a box at the wall over a compact
  set of the trace of the half-ball lies in the half-ball, as near the wall as one likes.
* `Skein.Bigon.exists_gapRect`: a rectangle of the wall around the two ends of the picture over
  which no other end lies; `Skein.Bigon.exists_depth_forall_mem_rect`: the picture near the wall
  lies over it.
* `Skein.Bigon.exists_forall_collar_core_mem_exchangeFree₁`: the core points of the thin collars
  of a parametrisation with standard strands in the free region are points of the two strands.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- The open box at the wall `r` of the thickened strip over the set `K` of points `(y, h)` of
the wall: the points over `K` whose level is strictly between the wall of the middle third
(`2/3` for the right wall, `1/3` for the left wall) and the wall. -/
def collarWallBox (r : Bool) (K : Set (ℝ × ℝ)) : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  {p | cond r (2 / 3 < (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) < 1) (0 < (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) < 1 / 3) ∧
    (p.1.2, p.2) ∈ K}

section Collar

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- Near an end an arc which is continuous on the strip over `[0, 1]` is close to its end
point. -/
theorem exists_pos_forall_dist_fromEnd_lt {X : Type*} [PseudoMetricSpace X] {a : ℝ × ℝ → X}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1 ×ˢ univ)) (e : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ σ ∈ Icc (0 : ℝ) δ, dist (a (fromEnd e σ, 0)) (a (endParam e, 0)) < ε := by
  have hc : ContinuousOn (fun σ : ℝ => a (fromEnd e σ, 0)) (Icc (0 : ℝ) 1) := by
    refine ha.comp (Continuous.continuousOn ?_) fun σ hσ => ⟨fromEnd_mem_Icc e hσ, mem_univ _⟩
    cases e
    · exact (continuous_id.prodMk continuous_const : Continuous fun σ : ℝ => (σ, (0 : ℝ)))
    · exact ((continuous_const.sub continuous_id).prodMk continuous_const :
        Continuous fun σ : ℝ => (1 - σ, (0 : ℝ)))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 (hc 0 h0) ε hε
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, min_le_right _ _, fun σ hσ => ?_⟩
  have h1 : σ ≤ δ / 2 := hσ.2.trans (min_le_left _ _)
  have h2 : σ ≤ 1 := hσ.2.trans (min_le_right _ _)
  have h3 := hd (x := σ) ⟨hσ.1, h2⟩ (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
    linarith)
  simpa only [fromEnd_zero] using h3

/-- **The core points of a thin collar in a region at a wall.**  Let `P` be a closed set
of the thickened strip and `K` a closed set of points `(y, h)`; let no end of the germ `(c, a)`
outside the set `Ex` be a point of `P`, and let no end outside `Ex` on the wall `r` lie over
`K`.  Then for all small widths `δ` a core point of the collar of width `δ` which lies in the
squeeze of `P` or in the open box at the wall `r` over `K` is: the squeeze of a core point of a
closed component in `P`; or the squeeze of the core point of an arc in `P`, at a parameter of
`[1/4, 3/4]`; or a point at the distance at most `1/4` from an end of `Ex`. -/
theorem exists_forall_collar_core_mem
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {P : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} (hP : IsClosed P) {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    (r : Bool) {Ex : Set (Fin m × Bool)}
    (hend : ∀ j e, (j, e) ∉ Ex → a j (endParam e, 0) ∉ P)
    (hwall : ∀ j e, (j, e) ∉ Ex → ((a j (endParam e, 0)).1.1 : ℝ) = wallX r →
      endPt a (j, e) ∉ K) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) k s ∈
        collarPt '' P ∪ collarWallBox r K →
      (∃ i, k = Sum.inl i ∧ c i (s, 0) ∈ P) ∨
      (∃ j, k = Sum.inr j ∧ s ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ a j (collarParam δ 1 s, 0) ∈ P) ∨
      ∃ j e τ, k = Sum.inr j ∧ (j, e) ∈ Ex ∧ τ ∈ Icc (0 : ℝ) (1 / 4) ∧ s = fromEnd e τ := by
  -- the ends lie on the walls
  have hx01 : ∀ j e, ((a j (endParam e, 0)).1.1 : ℝ) = 0 ∨ ((a j (endParam e, 0)).1.1 : ℝ) = 1 := by
    intro j e
    have ht : endParam e = 0 ∨ endParam e = 1 := endParam_mem e
    have hmem : endParam e ∈ Icc (0 : ℝ) 1 := by
      rcases ht with h | h <;> rw [h] <;> norm_num
    exact (mem_boundary_iff_coords_fst _).1 ((hg.mem_boundary_iff j (endParam e) hmem 0).2 ht)
  -- a width for every end
  have key : ∀ q : Fin m × Bool, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (q ∉ Ex → ∀ σ ∈ Icc (0 : ℝ) δ,
      (∀ z : (Icc (0 : ℝ) 1 × ℝ) × ℝ,
        |(z.1.1 : ℝ) - ((a q.1 (endParam q.2, 0)).1.1 : ℝ)| ≤
          |((a q.1 (fromEnd q.2 σ, 0)).1.1 : ℝ) - ((a q.1 (endParam q.2, 0)).1.1 : ℝ)| →
        z.1.2 = (a q.1 (fromEnd q.2 σ, 0)).1.2 → z.2 = (a q.1 (fromEnd q.2 σ, 0)).2 → z ∉ P) ∧
      (((a q.1 (endParam q.2, 0)).1.1 : ℝ) = wallX r →
        ((a q.1 (fromEnd q.2 σ, 0)).1.2, (a q.1 (fromEnd q.2 σ, 0)).2) ∉ K)) := by
    rintro ⟨j, e⟩
    by_cases hq : (j, e) ∈ Ex
    · exact ⟨1, one_pos, le_rfl, fun h => absurd hq h⟩
    have hcont : ContinuousOn (a j) (Icc (0 : ℝ) 1 ×ˢ univ) := (hg.contMDiffOn j).continuousOn
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 (hP.isOpen_compl.mem_nhds (hend j e hq))
    obtain ⟨ε₂, hε₂, hball₂⟩ : ∃ ε₂ : ℝ, 0 < ε₂ ∧ (((a j (endParam e, 0)).1.1 : ℝ) = wallX r →
        Metric.ball (endPt a (j, e)) ε₂ ⊆ Kᶜ) := by
      by_cases hw : ((a j (endParam e, 0)).1.1 : ℝ) = wallX r
      · obtain ⟨ε₂, hε₂, hb⟩ := Metric.mem_nhds_iff.1 (hK.isOpen_compl.mem_nhds (hwall j e hq hw))
        exact ⟨ε₂, hε₂, fun _ => hb⟩
      · exact ⟨1, one_pos, fun h => absurd h hw⟩
    obtain ⟨δ, hδ, hδ1, hd⟩ := exists_pos_forall_dist_fromEnd_lt hcont e (lt_min hε₁ hε₂)
    refine ⟨δ, hδ, hδ1, fun _ σ hσ => ?_⟩
    have hdist := hd σ hσ
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Subtype.dist_eq, Real.dist_eq,
      Real.dist_eq, Real.dist_eq] at hdist
    obtain ⟨⟨hd1, hd2⟩, hd3⟩ := hdist
    refine ⟨fun z hz1 hz2 hz3 hzP => ?_, fun hw hmemK => ?_⟩
    · have hzb : z ∈ Metric.ball (a j (endParam e, 0)) ε₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Subtype.dist_eq,
          Real.dist_eq, Real.dist_eq, Real.dist_eq, hz2, hz3]
        exact ⟨⟨lt_of_le_of_lt hz1 (lt_of_lt_of_le hd1 (min_le_left _ _)),
          lt_of_lt_of_le hd2 (min_le_left _ _)⟩, lt_of_lt_of_le hd3 (min_le_left _ _)⟩
      exact hball₁ hzb hzP
    · have hzb : ((a j (fromEnd e σ, 0)).1.2, (a j (fromEnd e σ, 0)).2) ∈
          Metric.ball (endPt a (j, e)) ε₂ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨lt_of_lt_of_le hd2 (min_le_right _ _), lt_of_lt_of_le hd3 (min_le_right _ _)⟩
      exact hball₂ hw hzb hmemK
  choose δf hδf0 hδf1 hδf using key
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q, δ₀ ≤ δf q := by
    cases isEmpty_or_nonempty (Fin m × Bool)
    · exact ⟨1, one_pos, fun q => isEmptyElim q⟩
    · obtain ⟨q₀, hq₀⟩ := Finite.exists_min δf
      exact ⟨δf q₀, hδf0 q₀, hq₀⟩
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, fun δ hδ k s hs hmem => ?_⟩
  have hδle : δ ≤ 1 := hδ.2.trans (min_le_right _ _)
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδle⟩
  -- the squeezed points are not in the box at the wall
  have hnobox : ∀ z : (Icc (0 : ℝ) 1 × ℝ) × ℝ, collarPt z ∉ collarWallBox r K := by
    intro z hz
    have h1 := coords_collarPt_fst_mem z
    have h2 : (coords (collarPt z)).1 = ((collarPt z).1.1 : ℝ) := rfl
    rw [h2] at h1
    obtain ⟨hz1, -⟩ := hz
    cases r
    · exact absurd hz1.2 (not_lt.2 h1.1)
    · exact absurd hz1.1 (not_lt.2 h1.2)
  -- the points of the two end zones of an arc
  have hzone : ∀ (j : Fin m) (e : Bool) (τ : ℝ), τ ∈ Icc (0 : ℝ) (1 / 4) → (j, e) ∉ Ex →
      collarArc δ 1 (a j) (fromEnd e τ, 0) ∉ collarPt '' P ∪ collarWallBox r K := by
    intro j e τ hτ hq hin
    have hco := coords_collarArc_one_fromEnd δ (a j) e (τ := τ) ⟨hτ.1, by linarith [hτ.2]⟩ 0
    set σ : ℝ := collarParam δ 1 τ with hσ_def
    have hσ : σ ∈ Icc (0 : ℝ) (δf (j, e)) :=
      ⟨(collarParam_mem hδI 1 ⟨hτ.1, by linarith [hτ.2]⟩).1,
        (collarParam_le_of_le hδI (by norm_num) hτ.1 hτ.2).trans
          ((hδ.2.trans (min_le_left _ _)).trans (hδ₀le (j, e)))⟩
    obtain ⟨hP', hK'⟩ := hδf (j, e) hq σ hσ
    have hsh := collarShift_mem hτ.1
    set pt := a j (fromEnd e σ, 0) with hpt
    have hptx : ((pt.1.1 : Icc (0 : ℝ) 1) : ℝ) ∈ Icc (0 : ℝ) 1 := pt.1.1.2
    have hc1 : ((collarArc δ 1 (a j) (fromEnd e τ, 0)).1.1 : ℝ) =
        ((pt.1.1 : ℝ) - collarShift τ * (1 - 2 * ((a j (endParam e, 0)).1.1 : ℝ)) + 1) / 3 :=
      congrArg Prod.fst hco
    have hc2 : (collarArc δ 1 (a j) (fromEnd e τ, 0)).1.2 = pt.1.2 :=
      congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hco
    have hc3 : (collarArc δ 1 (a j) (fromEnd e τ, 0)).2 = pt.2 :=
      congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hco
    rcases hin with ⟨z, hzP, hz⟩ | ⟨hlev, hKin⟩
    · -- a point of the squeeze of `P`
      have hzc := coords_collarPt_fst z
      have hz1 : ((z.1.1 : ℝ) + 1) / 3 =
          ((pt.1.1 : ℝ) - collarShift τ * (1 - 2 * ((a j (endParam e, 0)).1.1 : ℝ)) + 1) / 3 := by
        rw [← hc1, ← hz]
        exact hzc.symm
      have hz2 : z.1.2 = pt.1.2 := by
        rw [← hc2, ← hz]
        rfl
      have hz3 : z.2 = pt.2 := by
        rw [← hc3, ← hz]
        rfl
      have hzx : ((z.1.1 : Icc (0 : ℝ) 1) : ℝ) ∈ Icc (0 : ℝ) 1 := z.1.1.2
      refine hP' z ?_ hz2 hz3 hzP
      rcases hx01 j e with h0 | h1
      · rw [h0] at hz1 ⊢
        rw [sub_zero, sub_zero, abs_of_nonneg hzx.1, abs_of_nonneg hptx.1]
        linarith [hsh.1]
      · rw [h1] at hz1 ⊢
        rw [abs_sub_comm, abs_sub_comm (pt.1.1 : ℝ), abs_of_nonneg (sub_nonneg.2 hzx.2),
          abs_of_nonneg (sub_nonneg.2 hptx.2)]
        linarith [hsh.1]
    · -- a point of the box at the wall
      rw [hc2, hc3] at hKin
      rw [hc1] at hlev
      rcases hx01 j e with h0 | h1
      · rw [h0] at hlev
        cases r
        · exact hK' (by rw [h0]; rfl) hKin
        · have hl : 2 / 3 < ((pt.1.1 : ℝ) - collarShift τ * (1 - 2 * 0) + 1) / 3 := hlev.1
          linarith [hsh.1, hptx.2]
      · rw [h1] at hlev
        cases r
        · have hl : ((pt.1.1 : ℝ) - collarShift τ * (1 - 2 * 1) + 1) / 3 < 1 / 3 := hlev.2
          linarith [hsh.1, hptx.1]
        · exact hK' (by rw [h1]; rfl) hKin
  rcases k with i | j
  · -- a closed component
    left
    refine ⟨i, rfl, ?_⟩
    have hcore : core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j))
        (Sum.inl i) s = collarPt (c i (s, 0)) := collarClosed_one (c i) (s, 0)
    rw [hcore] at hmem
    rcases hmem with ⟨z, hzP, hz⟩ | hbox
    · rwa [← collarPt_injective hz]
    · exact absurd hbox (hnobox _)
  · -- an arc
    have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    have hcore : core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j))
        (Sum.inr j) s = collarArc δ 1 (a j) (s, 0) := rfl
    rw [hcore] at hmem
    rcases lt_or_ge s (1 / 4) with hlt | hge
    · -- near the end `t = 0`
      right; right
      by_contra hcon
      refine hzone j false s ⟨hs'.1, hlt.le⟩ (fun hq => hcon ⟨j, false, s, rfl, hq,
        ⟨hs'.1, hlt.le⟩, rfl⟩) ?_
      simpa using hmem
    rcases le_or_gt s (3 / 4) with hle | hgt
    · -- the middle
      right; left
      refine ⟨j, rfl, ⟨hge, hle⟩, ?_⟩
      rw [collarArc_one_of_mem δ (a j) ⟨hge, hle⟩ 0] at hmem
      rcases hmem with ⟨z, hzP, hz⟩ | hbox
      · rwa [← collarPt_injective hz]
      · exact absurd hbox (hnobox _)
    · -- near the end `t = 1`
      right; right
      by_contra hcon
      have hτ : 1 - s ∈ Icc (0 : ℝ) (1 / 4) := ⟨by linarith [hs'.2], by linarith⟩
      refine hzone j true (1 - s) hτ (fun hq => hcon ⟨j, true, 1 - s, rfl, hq, hτ, by simp⟩) ?_
      simpa using hmem

/-- **The cores of a thin collar in the squeeze of a closed set.**  Let the closed set `P`
contain no end of the germ `(c, a)`.  Then for all small widths a point of the core of the
collar of an arc which lies in the squeeze of `P` is at a parameter of `[1/4, 3/4]`: it is the
squeeze of a point of the core of the arc, which lies in `P`. -/
theorem exists_forall_collarArc_mem_collarPt_image
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {P : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} (hP : IsClosed P)
    (hend : ∀ (j : Fin m) (e : Bool), a j (endParam e, 0) ∉ P) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ (j : Fin m), ∀ t ∈ Icc (0 : ℝ) 1,
      collarArc δ 1 (a j) (t, 0) ∈ collarPt '' P →
        t ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ a j (collarParam δ 1 t, 0) ∈ P := by
  obtain ⟨δ₀, h0, h1, h⟩ := exists_forall_collar_core_mem hg hP isClosed_empty true (Ex := ∅)
    (fun j e _ => hend j e) (fun _ _ _ _ => id)
  refine ⟨δ₀, h0, h1, fun δ hδ j t ht hmem => ?_⟩
  rcases h δ hδ (Sum.inr j) t ht (Or.inl hmem) with
    ⟨i, hi, -⟩ | ⟨j', hj', ht', hP'⟩ | ⟨j', e, τ, -, hEx, -⟩
  · cases hi
  · cases hj'
    exact ⟨ht', hP'⟩
  · exact absurd hEx (Set.notMem_empty _)

/-- **The box at a wall over a closed set without ends is free of a thin collar.**  Let no end
of the germ `(c, a)` on the wall `r` lie over the closed set `K` of the wall.  Then for all
small widths no core point of the collar lies in the open box at the wall `r` over `K`. -/
theorem exists_forall_collar_core_notMem_collarWallBox
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {K : Set (ℝ × ℝ)} (hK : IsClosed K) (r : Bool)
    (hwall : ∀ (j : Fin m) (e : Bool), ((a j (endParam e, 0)).1.1 : ℝ) = wallX r →
      endPt a (j, e) ∉ K) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) k s ∉
        collarWallBox r K := by
  obtain ⟨δ₀, h0, h1, h⟩ := exists_forall_collar_core_mem hg isClosed_empty hK r (Ex := ∅)
    (fun _ _ _ => Set.notMem_empty _) (fun j e _ => hwall j e)
  refine ⟨δ₀, h0, h1, fun δ hδ k s hs hmem => ?_⟩
  rcases h δ hδ k s hs (Or.inr hmem) with ⟨i, -, hi⟩ | ⟨j, -, -, hj⟩ | ⟨j, e, τ, -, hEx, -⟩
  · exact hi
  · exact hj
  · exact hEx

end Collar

section Picture

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- **The core points of a parametrisation with standard strands in the picture.**  A
core point which lies in the part `x₀ ≤ β` of the half-ball of the picture, `β ≤ 5/2`, is the
point of the core of one of the two strands over `x₀ = μ τ ≤ β`. -/
theorem _root_.Skein.KRel.IsStrandParam.exists_fromEnd_of_core_mem {n m : ℕ}
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}
    (h : IsStrandParam orientation ψ f c a ju jl eu el μu μl) {β : ℝ} (hβ : β ≤ 5 / 2)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hmem : core c a k s ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ β})) :
    (k = Sum.inr ju ∧ ∃ τ ∈ Icc (0 : ℝ) (β / μu), s = fromEnd eu τ) ∨
      (k = Sum.inr jl ∧ ∃ τ ∈ Icc (0 : ℝ) (β / μl), s = fromEnd el τ) := by
  obtain ⟨hbs, -⟩ := h.param
  obtain ⟨-, -, -, hainj, -, hdisj⟩ := hbs
  -- the core point is a point of the bands
  have hband : core c a k s ∈ bandSystemSet c a := by
    rcases k with i | j
    · exact Or.inl ⟨i, s, 0, by norm_num, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨j, (s, 0), ⟨hs, by norm_num, by norm_num⟩, rfl⟩)
  -- a point of a rectangle which is the core point is the point of the core of this rectangle
  have huniq : ∀ (j₀ : Fin m) (t s' : ℝ), (t, s') ∈ bandRect → core c a k s = a j₀ (t, s') →
      k = Sum.inr j₀ ∧ s = t := by
    intro j₀ t s' hts heq
    rcases k with i | j
    · exact absurd heq (fun he => Set.disjoint_left.1 hdisj ⟨i, s, 0, by norm_num, rfl⟩
        (mem_iUnion.2 ⟨j₀, (t, s'), hts, he.symm⟩))
    · obtain ⟨rfl, he⟩ := hainj j j₀ (s, 0) ⟨hs, by norm_num, by norm_num⟩ (t, s') hts heq
      exact ⟨rfl, congrArg Prod.fst he⟩
  obtain ⟨z, ⟨hzB, hzβ⟩, hz⟩ := hmem
  have hzβ' : z.1.1 0 ≤ β := hzβ
  have hin : core c a k s ∈ Prod.map ψ f '' (endStrands ∩ standardHalfBall) := by
    rw [← h.inter]
    exact ⟨hband, z, hzB, hz⟩
  obtain ⟨z', ⟨hzS, hzB'⟩, hz'⟩ := hin
  have hzz : z' = z :=
    Skein.KRel.injOn_prodMap_standardHalfBall h.chart.2.2.1 h.height.2 hzB' hzB (hz'.trans hz.symm)
  rw [hzz] at hzS
  have hx0 : 0 ≤ z.1.1 0 := z.1.2
  have hμu : 0 < μu := lt_of_lt_of_le (by norm_num) h.speed_upper
  have hμl : 0 < μl := lt_of_lt_of_le (by norm_num) h.speed_lower
  have hpt : ∀ b : ℝ, z.1.1 1 = b → z.1 = halfPlanePt (z.1.1 0) b := fun b hb =>
    Skein.halfPlane_ext (by rw [halfPlanePt_val_zero, max_eq_left hx0])
      (by rw [halfPlanePt_val_one, hb])
  rcases hzS with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the upper strand
    left
    have h2' := abs_le.1 h2
    set s' : ℝ := 4 * (z.2 - Real.smoothTransition (1 - z.1.1 0)) with hs'
    have hs'I : s' ∈ Icc (-1 : ℝ) 1 :=
      ⟨by rw [hs']; linarith [h2'.1], by rw [hs']; linarith [h2'.2]⟩
    have hτ : z.1.1 0 / μu ∈ Icc (0 : ℝ) (5 / 2 / μu) :=
      ⟨div_nonneg hx0 hμu.le, div_le_div_of_nonneg_right (hzβ'.trans hβ) hμu.le⟩
    have hup := h.upper (z.1.1 0 / μu) hτ s' hs'I
    rw [mul_div_cancel₀ _ hμu.ne', upperStrand_apply] at hup
    have hcore : core c a k s = a ju (fromEnd eu (z.1.1 0 / μu), s') := by
      rw [hup, ← hz]
      refine Prod.ext (congrArg ψ (hpt (-1) h1)) ?_
      change f z.2 = f (Real.smoothTransition (1 - z.1.1 0) + s' / 4)
      rw [hs']
      congr 1
      ring
    have hle1 : z.1.1 0 / μu ≤ 1 := by
      rw [div_le_one hμu]
      linarith [h.speed_upper]
    obtain ⟨hk, hsk⟩ := huniq ju _ s'
      ⟨fromEnd_mem_Icc eu ⟨hτ.1, hle1⟩, hs'I⟩ hcore
    exact ⟨hk, z.1.1 0 / μu, ⟨hτ.1, div_le_div_of_nonneg_right hzβ' hμu.le⟩, hsk⟩
  · -- the lower strand
    right
    have h2' := abs_le.1 h2
    set s' : ℝ := 4 * z.2 with hs'
    have hs'I : s' ∈ Icc (-1 : ℝ) 1 :=
      ⟨by rw [hs']; linarith [h2'.1], by rw [hs']; linarith [h2'.2]⟩
    have hτ : z.1.1 0 / μl ∈ Icc (0 : ℝ) (5 / 2 / μl) :=
      ⟨div_nonneg hx0 hμl.le, div_le_div_of_nonneg_right (hzβ'.trans hβ) hμl.le⟩
    have hlo := h.lower (z.1.1 0 / μl) hτ s' hs'I
    rw [mul_div_cancel₀ _ hμl.ne', lowerStrand_apply] at hlo
    have hcore : core c a k s = a jl (fromEnd el (z.1.1 0 / μl), s') := by
      rw [hlo, ← hz]
      refine Prod.ext (congrArg ψ (hpt 1 h1)) ?_
      change f z.2 = f (s' / 4)
      rw [hs']
      congr 1
      ring
    have hle1 : z.1.1 0 / μl ≤ 1 := by
      rw [div_le_one hμl]
      linarith [h.speed_lower]
    obtain ⟨hk, hsk⟩ := huniq jl _ s'
      ⟨fromEnd_mem_Icc el ⟨hτ.1, hle1⟩, hs'I⟩ hcore
    exact ⟨hk, z.1.1 0 / μl, ⟨hτ.1, div_le_div_of_nonneg_right hzβ' hμl.le⟩, hsk⟩

/-- The image of the part `x₀ ≤ β` of the half-ball of a picture is compact. -/
theorem isCompact_image_standardHalfBall_inter (hψ : Continuous ψ) (hf : Continuous f) (β : ℝ) :
    IsCompact (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ β})) := by
  have hc : IsCompact (standardHalfBall ∩ {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 ≤ β}) :=
    (TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).inter_right
      (isClosed_le ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)) continuous_const)
  exact hc.image (hψ.prodMap hf)

/-- The image of the part `x₀ ≤ β` of the half-ball is a neighbourhood of the image of every
point `((0, b), h)` of the wall with `|b| < 3` and `|h| < 3`. -/
theorem image_standardHalfBall_inter_mem_nhds (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) {β : ℝ} (hβ : 0 < β) {b h : ℝ} (hb : |b| < 3) (hh : |h| < 3) :
    Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ β}) ∈ 𝓝 (ψ (halfPlanePt 0 b), f h) := by
  have hq : ∀ k, |((halfPlanePt 0 b, h) : EuclideanHalfSpace 2 × ℝ).1.val k| < 3 := by
    intro k
    fin_cases k
    · change |max (0 : ℝ) 0| < 3
      norm_num
    · exact hb
  have h1 : Prod.map ψ f '' standardHalfBall ∈ 𝓝 (ψ (halfPlanePt 0 b), f h) :=
    image_standardHalfBall_mem_nhds hψ hf (q := (halfPlanePt 0 b, h)) hq hh
  -- the far part of the half-ball is compact and does not contain the point
  have hc : IsCompact (standardHalfBall ∩ {p : EuclideanHalfSpace 2 × ℝ | β ≤ p.1.1 0}) :=
    (TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)))
  have hF : IsClosed (Prod.map ψ f '' (standardHalfBall ∩ {p | β ≤ p.1.1 0})) :=
    (hc.image (hψ.1.continuous.prodMap hf.1.continuous)).isClosed
  have hmemB : ((halfPlanePt 0 b, h) : EuclideanHalfSpace 2 × ℝ) ∈ standardHalfBall :=
    ⟨fun k => (hq k).le, abs_le.1 hh.le⟩
  have hnot : ((ψ (halfPlanePt 0 b), f h) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∉
      Prod.map ψ f '' (standardHalfBall ∩ {p | β ≤ p.1.1 0}) := by
    rintro ⟨z, ⟨hzB, hzβ⟩, hz⟩
    have hzeq : z = (halfPlanePt 0 b, h) :=
      Skein.KRel.injOn_prodMap_standardHalfBall hψ.2.2.1 hf.2 hzB hmemB hz
    have hzβ' : β ≤ z.1.1 0 := hzβ
    rw [hzeq] at hzβ'
    have h0 : ((halfPlanePt 0 b, h) : EuclideanHalfSpace 2 × ℝ).1.1 0 = 0 := by
      change max (0 : ℝ) 0 = 0
      norm_num
    linarith
  filter_upwards [h1, hF.isOpen_compl.mem_nhds hnot] with p hp hp'
  obtain ⟨z, hzB, rfl⟩ := hp
  refine ⟨z, ⟨hzB, ?_⟩, rfl⟩
  by_contra hcon
  have hcon' : β < z.1.1 0 := not_le.1 hcon
  exact hp' ⟨z, ⟨hzB, hcon'.le⟩, rfl⟩

/-- **A box at the wall over a compact set inside the half-ball.**  Let `K` be a compact set of
points `(y, h)` of the trace on the wall of the interior of the half-ball of the picture
`(ψ, f)`.  Then for every `β > 0` there is `η > 0` such that every point of the thickened strip
over `K` at the distance at most `η` from the wall of the picture is a point of the part
`x₀ ≤ β` of the half-ball. -/
theorem exists_wallBox_subset_image_standardHalfBall (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKsub : ∀ e ∈ K, ∃ b h : ℝ, |b| < 3 ∧ |h| < 3 ∧ e = ((ψ (halfPlanePt 0 b)).2, f h))
    {β : ℝ} (hβ : 0 < β) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, |(p.1.1 : ℝ) - ((ψ 0).1 : ℝ)| ≤ η →
      (p.1.2, p.2) ∈ K → p ∈ Prod.map ψ f '' (standardHalfBall ∩ {q | q.1.1 0 ≤ β}) := by
  set N : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
    Prod.map ψ f '' (standardHalfBall ∩ {q | q.1.1 0 ≤ β}) with hN
  have hΦ : Continuous fun z : ℝ × ℝ × ℝ => stripPt z.1 z.2.1 z.2.2 :=
    ((continuous_projIcc.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)
  have hsub : ({((ψ 0).1 : ℝ)} : Set ℝ) ×ˢ K ⊆
      (fun z : ℝ × ℝ × ℝ => stripPt z.1 z.2.1 z.2.2) ⁻¹' interior N := by
    rintro ⟨x, y, h'⟩ ⟨hx, hyK⟩
    obtain ⟨b, h, hb, hh, heq⟩ := hKsub _ hyK
    have hx' : x = ((ψ (halfPlanePt 0 b)).1 : ℝ) := by
      rw [fst_halfPlanePt_eq hψ b]
      exact hx
    have hy : y = (ψ (halfPlanePt 0 b)).2 := congrArg Prod.fst heq
    have hh' : h' = f h := congrArg Prod.snd heq
    have hpt : stripPt x y h' = (ψ (halfPlanePt 0 b), f h) := by
      rw [hx', hy, hh']
      exact stripPt_coords ((ψ (halfPlanePt 0 b), f h) : (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    rw [mem_preimage]
    change stripPt x y h' ∈ interior N
    rw [hpt]
    exact mem_interior_iff_mem_nhds.2 (image_standardHalfBall_inter_mem_nhds hψ hf hβ hb hh)
  obtain ⟨u, v, hu, -, heu, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK
    (isOpen_interior.preimage hΦ) hsub
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hu _ (heu rfl)
  refine ⟨η / 2, half_pos hη, fun p hp hpK => ?_⟩
  have hmem : ((p.1.1 : ℝ), (p.1.2, p.2)) ∈ u ×ˢ v :=
    ⟨hball (by rw [Metric.mem_ball, Real.dist_eq]; linarith), hKv hpK⟩
  have h2 : stripPt (p.1.1 : ℝ) p.1.2 p.2 ∈ interior N := huv hmem
  have h3 : stripPt (p.1.1 : ℝ) p.1.2 p.2 = p := stripPt_coords p
  rw [h3] at h2
  exact interior_subset h2

/-- Along the boundary line of the half-plane the second coordinate of a chart of the strip at a
wall is strictly monotone. -/
theorem strictMonoOn_or_strictAntiOn_snd_halfPlanePt (hψ : IsOrientedHalfDisc orientation ψ) :
    StrictMonoOn (fun b : ℝ => (ψ (halfPlanePt 0 b)).2) (Icc (-3) 3) ∨
      StrictAntiOn (fun b : ℝ => (ψ (halfPlanePt 0 b)).2) (Icc (-3) 3) := by
  have hgc : Continuous fun b : ℝ => (ψ (halfPlanePt 0 b)).2 :=
    continuous_snd.comp (hψ.1.continuous.comp
      (continuous_halfPlanePt.comp (by fun_prop : Continuous fun u : ℝ => ((0 : ℝ), u))))
  have hgi : InjOn (fun b : ℝ => (ψ (halfPlanePt 0 b)).2) (Icc (-3) 3) := by
    intro u hu v hv huv
    have h1 : ψ (halfPlanePt 0 u) = ψ (halfPlanePt 0 v) :=
      Prod.ext (Subtype.ext ((fst_halfPlanePt_eq hψ u).trans (fst_halfPlanePt_eq hψ v).symm)) huv
    have h2 := hψ.2.2.1 (halfPlanePt_mem_standardHalfDisc (by norm_num) (abs_le.2 hu))
      (halfPlanePt_mem_standardHalfDisc (by norm_num) (abs_le.2 hv)) h1
    simpa only [halfPlanePt_val_one] using congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h2
  exact ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) hgc.continuousOn hgi

/-- Finitely many real numbers below `Y` are below a number `y < Y`, which can be taken above
a given number below `Y`. -/
theorem exists_lt_forall_lt_of_finite {ι : Type*} [Finite ι] (F : ι → ℝ) (p : ι → Prop)
    {lo Y : ℝ} (hlo : lo < Y) (hF : ∀ i, p i → F i < Y) :
    ∃ y : ℝ, lo < y ∧ y < Y ∧ ∀ i, p i → F i < y := by
  set T : Set ℝ := insert lo {y | ∃ i, p i ∧ F i = y} with hT
  have hfin : T.Finite :=
    ((Set.finite_range F).subset (by rintro y ⟨i, -, rfl⟩; exact mem_range_self i)).insert lo
  have hne : T.Nonempty := ⟨lo, mem_insert _ _⟩
  have hM : sSup T ∈ T := hne.csSup_mem hfin
  have hMY : sSup T < Y := by
    rcases hM with h | ⟨i, hi, h⟩
    · rw [h]
      exact hlo
    · rw [← h]
      exact hF i hi
  have hle : ∀ t ∈ T, t ≤ sSup T := fun t ht => le_csSup hfin.bddAbove ht
  refine ⟨(sSup T + Y) / 2, ?_, by linarith, fun i hi => ?_⟩
  · have := hle lo (mem_insert _ _)
    linarith
  · have := hle (F i) (mem_insert_of_mem _ ⟨i, hi, rfl⟩)
    linarith

/-- **A rectangle of the wall in the gap of the ends.**  Let every end of the arcs `a` outside
`Ex` on the wall `r` be below and before the two ends `(ψ (0, 1), f 0)`, `(ψ (0, -1), f 1)` of
the picture, or above and after them.  Then there is a closed rectangle
`[y₀, y₁] × [h₀, h₁]` of the wall with the two ends of the picture in its interior, inside the
trace of the interior of the half-ball, over which no end of `a` outside `Ex` on the wall `r`
lies. -/
theorem exists_gapRect (hψ : IsOrientedHalfDisc orientation ψ) (hf : IsHeightChange f)
    {m : ℕ} (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (r : Bool) (Ex : Set (Fin m × Bool))
    (hgap : ∀ (j : Fin m) (b : Bool), (j, b) ∉ Ex →
      ((a j (endParam b, 0)).1.1 : ℝ) = wallX r →
      ((a j (endParam b, 0)).2 < f 0 ∧ (a j (endParam b, 0)).1.2 <
          min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2) ∨
        (f 1 < (a j (endParam b, 0)).2 ∧
          max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 <
            (a j (endParam b, 0)).1.2)) :
    ∃ y₀ y₁ h₀ h₁ : ℝ,
      y₀ < min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 ∧
      max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 < y₁ ∧ h₀ < f 0 ∧ f 1 < h₁ ∧
      (∀ e ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁, ∃ b h : ℝ, |b| < 3 ∧ |h| < 3 ∧
        e = ((ψ (halfPlanePt 0 b)).2, f h)) ∧
      ∀ (j : Fin m) (b : Bool), (j, b) ∉ Ex → ((a j (endParam b, 0)).1.1 : ℝ) = wallX r →
        endPt a (j, b) ∉ Icc y₀ y₁ ×ˢ Icc h₀ h₁ := by
  set g : ℝ → ℝ := fun b => (ψ (halfPlanePt 0 b)).2 with hg
  have hgc : Continuous g :=
    continuous_snd.comp (hψ.1.continuous.comp
      (continuous_halfPlanePt.comp (by fun_prop : Continuous fun u : ℝ => ((0 : ℝ), u))))
  have hfm : StrictMono f := strictMono_of_deriv_pos hf.2
  -- the second coordinates of the points of the wall between `b = -2` and `b = 2`
  have hlo : min (g (-2)) (g 2) < min (g 1) (g (-1)) ∧ max (g 1) (g (-1)) < max (g (-2)) (g 2) := by
    have m2 : (-2 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
    have m1 : (-1 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
    have p1 : (1 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
    have p2 : (2 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
    rcases strictMonoOn_or_strictAntiOn_snd_halfPlanePt hψ with hm | hm
    · have e1 : g (-2) < g (-1) := hm m2 m1 (by norm_num)
      have e2 : g (-1) < g 1 := hm m1 p1 (by norm_num)
      have e3 : g 1 < g 2 := hm p1 p2 (by norm_num)
      rw [min_eq_left (by linarith), min_eq_right e2.le, max_eq_left e2.le,
        max_eq_right (by linarith)]
      exact ⟨e1, e3⟩
    · have e1 : g (-1) < g (-2) := hm m2 m1 (by norm_num)
      have e2 : g 1 < g (-1) := hm m1 p1 (by norm_num)
      have e3 : g 2 < g 1 := hm p1 p2 (by norm_num)
      rw [min_eq_right (by linarith), min_eq_left e2.le, max_eq_right e2.le,
        max_eq_left (by linarith)]
      exact ⟨e3, e1⟩
  have hgI : ∀ y ∈ Icc (min (g (-2)) (g 2)) (max (g (-2)) (g 2)), ∃ b : ℝ, |b| < 3 ∧ g b = y := by
    intro y hy
    have huI : y ∈ uIcc (g (-2)) (g 2) := hy
    obtain ⟨b, hb, hgb⟩ := intermediate_value_uIcc (a := (-2 : ℝ)) (b := 2) hgc.continuousOn huI
    rw [uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hb
    exact ⟨b, abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩, hgb⟩
  -- the ends below and before the picture, the ends above and after it
  obtain ⟨y₀, hy₀lo, hy₀, hy₀e⟩ := exists_lt_forall_lt_of_finite
    (fun q : Fin m × Bool => (a q.1 (endParam q.2, 0)).1.2)
    (fun q => (a q.1 (endParam q.2, 0)).1.2 < min (g 1) (g (-1))) hlo.1 (fun _ h => h)
  obtain ⟨z₁, hz₁lo, hz₁, hz₁e⟩ := exists_lt_forall_lt_of_finite
    (fun q : Fin m × Bool => -(a q.1 (endParam q.2, 0)).1.2)
    (fun q => max (g 1) (g (-1)) < (a q.1 (endParam q.2, 0)).1.2)
    (neg_lt_neg hlo.2) (fun _ h => neg_lt_neg h)
  refine ⟨y₀, -z₁, f (-2), f 2, hy₀, by linarith, hfm (by norm_num), hfm (by norm_num),
    ?_, fun j b hq hw hmem => ?_⟩
  · rintro ⟨y, h'⟩ ⟨hy, hh'⟩
    obtain ⟨b, hb, hgb⟩ := hgI y ⟨hy₀lo.le.trans hy.1, hy.2.trans (by linarith)⟩
    obtain ⟨h, hh, hfh⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
      hf.1.continuous.continuousOn hh'
    exact ⟨b, h, hb, abs_lt.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩,
      Prod.ext hgb.symm hfh.symm⟩
  · have hmem' : (a j (endParam b, 0)).1.2 ∈ Icc y₀ (-z₁) := hmem.1
    rcases hgap j b hq hw with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact absurd hmem'.1 (not_le.2 (hy₀e (j, b) h2))
    · have := hz₁e (j, b) h2
      linarith [hmem'.2]

/-- **The picture near the wall lies over an open interval of the wall.**  For an open interval
`(y₀, y₁)` which contains the second coordinates of the points `ψ (0, b)`, `|b| ≤ 1`, and for
`η > 0`, there is a depth `ρ > 0` such that the points `ψ (x₀, x₁)` of the chart with
`0 ≤ x₀ ≤ ρ` and `|x₁| ≤ 1` have their second coordinate in the interval, and their level at
the distance less than `η` from the wall. -/
theorem exists_depth_forall_mem_rect (hψ : IsOrientedHalfDisc orientation ψ)
    {y₀ y₁ η : ℝ} (hy₀ : y₀ < min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2)
    (hy₁ : max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 < y₁) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x₀ ∈ Icc (0 : ℝ) ρ, ∀ x₁ ∈ Icc (-1 : ℝ) 1,
      (ψ (halfPlanePt x₀ x₁)).2 ∈ Ioo y₀ y₁ ∧
        |((ψ (halfPlanePt x₀ x₁)).1 : ℝ) - ((ψ 0).1 : ℝ)| < η := by
  have hG : Continuous fun z : ℝ × ℝ => ψ (halfPlanePt z.1 z.2) :=
    hψ.1.continuous.comp continuous_halfPlanePt
  set O : Set (Icc (0 : ℝ) 1 × ℝ) := {z | z.2 ∈ Ioo y₀ y₁ ∧ |(z.1 : ℝ) - ((ψ 0).1 : ℝ)| < η}
    with hO
  have hOo : IsOpen O :=
    (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt
      (continuous_abs.comp ((continuous_subtype_val.comp continuous_fst).sub continuous_const))
      continuous_const)
  have hsub : ({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆
      (fun z : ℝ × ℝ => ψ (halfPlanePt z.1 z.2)) ⁻¹' O := by
    rintro ⟨x, b⟩ ⟨hx, hb⟩
    have hx0 : x = 0 := hx
    have hb' : b ∈ Icc (-1 : ℝ) 1 := hb
    rw [mem_preimage, hx0]
    refine ⟨?_, ?_⟩
    · have m1 : (-1 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
      have p1 : (1 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
      have hbI : b ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hb'.1], by linarith [hb'.2]⟩
      rcases strictMonoOn_or_strictAntiOn_snd_halfPlanePt hψ with hm | hm
      · have e1 := hm.monotoneOn m1 hbI hb'.1
        have e2 := hm.monotoneOn hbI p1 hb'.2
        exact ⟨lt_of_lt_of_le hy₀ ((min_le_right _ _).trans e1),
          lt_of_le_of_lt (e2.trans (le_max_left _ _)) hy₁⟩
      · have e1 := hm.antitoneOn m1 hbI hb'.1
        have e2 := hm.antitoneOn hbI p1 hb'.2
        exact ⟨lt_of_lt_of_le hy₀ ((min_le_left _ _).trans e2),
          lt_of_le_of_lt (e1.trans (le_max_right _ _)) hy₁⟩
    · change |((ψ (halfPlanePt 0 b)).1 : ℝ) - ((ψ 0).1 : ℝ)| < η
      rw [fst_halfPlanePt_eq hψ b, sub_self, abs_zero]
      exact hη
  obtain ⟨u, v, hu, -, h0u, hIv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc (hOo.preimage hG) hsub
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨ρ / 2, half_pos hρ, fun x₀ hx₀ x₁ hx₁ => ?_⟩
  have hmem : (x₀, x₁) ∈ u ×ˢ v :=
    ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx₀.1]; linarith [hx₀.2]),
      hIv hx₁⟩
  exact huv hmem

end Picture

/-! ### The first germ of an exchange of states -/

section Exchange

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- The free region of the collars of an exchange of states at the wall `r`, in the picture
`(ψ, f)`: the squeeze of the part `x₀ ≤ 231/100` of the half-ball of the picture, and the open
box at the wall over the set `K`. -/
def exchangeFree (r : Bool) (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (K : Set (ℝ × ℝ)) : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) ∪
    collarWallBox r K

/-- **The free region of the collar of the first germ of an exchange.**  Let `(c, a)` be a
parametrisation with standard strands in the picture `(ψ, f)`, and let no end of `a` on the
wall `r`, except the two ends of the strands, lie over the closed set `K`.  Then for all small
widths `δ` every core point of the collar of width `δ` of the clamped germ in the free region is
a point of one of the two strands: at the distance `τ ≤ 3/4` from the end of the strand, in the
leg or the junction (`τ ≤ 1/4`) or the squeeze of the point of the strand over
`x₀ = μ · collarParam δ 1 τ ≤ 231/100`. -/
theorem exists_forall_collar_core_mem_exchangeFree₁ {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}
    (h : IsStrandParam orientation ψ f c a ju jl eu el μu μl)
    (r : Bool) {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    (hends : ∀ (j : Fin m) (b : Bool), (j, b) ≠ (ju, eu) → (j, b) ≠ (jl, el) →
      ((a j (endParam b, 0)).1.1 : ℝ) = wallX r → endPt a (j, b) ∉ K) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s ∈
        exchangeFree r ψ f K →
      (k = Sum.inr ju ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd eu τ ∧
        (τ ≤ 1 / 4 ∨ μu * collarParam δ 1 τ ≤ 231 / 100)) ∨
      (k = Sum.inr jl ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd el τ ∧
        (τ ≤ 1 / 4 ∨ μl * collarParam δ 1 τ ≤ 231 / 100)) := by
  have hμu : 0 < μu := lt_of_lt_of_le (by norm_num) h.speed_upper
  have hμl : 0 < μl := lt_of_lt_of_le (by norm_num) h.speed_lower
  have hP : IsClosed (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) :=
    (isCompact_image_standardHalfBall_inter h.chart.1.continuous h.height.1.continuous _).isClosed
  -- a point of the core of a strand within `β / μ < 1` of its end which is an end is this end
  have hendeq : ∀ (e e' : Bool) (μ τ : ℝ), 5 / 2 ≤ μ → τ ∈ Icc (0 : ℝ) (231 / 100 / μ) →
      endParam e = fromEnd e' τ → e = e' := by
    intro e e' μ τ hμ hτ heq
    have hμ0 : 0 < μ := lt_of_lt_of_le (by norm_num) hμ
    have hτ1 : τ < 1 := lt_of_le_of_lt hτ.2 (by rw [div_lt_one hμ0]; linarith)
    cases e <;> cases e' <;> simp [endParam] at heq ⊢ <;> linarith [hτ.1]
  obtain ⟨δ₀, h0, h1, hfree⟩ := exists_forall_collar_core_mem
    (c := c) (a := clampArc a) h.param.isTangleGerm_clampArc hP hK r
    (Ex := {(ju, eu), (jl, el)})
    (fun j e hq hmem => by
      rw [clampArc_zero] at hmem
      have hmem_e : endParam e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [endParam]
      rcases h.exists_fromEnd_of_core_mem (by norm_num : (231 / 100 : ℝ) ≤ 5 / 2)
        (k := Sum.inr j) (s := endParam e) hmem_e hmem with ⟨hk, τ, hτ, hs⟩ | ⟨hk, τ, hτ, hs⟩
      · obtain rfl : j = ju := Sum.inr.inj hk
        obtain rfl := hendeq e eu μu τ h.speed_upper hτ hs
        exact hq (Or.inl rfl)
      · obtain rfl : j = jl := Sum.inr.inj hk
        obtain rfl := hendeq e el μl τ h.speed_lower hτ hs
        exact hq (Or.inr rfl))
    (fun j e hq hw => by
      have hq' : (j, e) ≠ (ju, eu) ∧ (j, e) ≠ (jl, el) := by
        constructor
        · exact fun he => hq (Or.inl he)
        · exact fun he => hq (Or.inr he)
      rw [clampArc_zero] at hw
      have := hends j e hq'.1 hq'.2 hw
      simpa only [endPt, clampArc_zero] using this)
  refine ⟨δ₀, h0, h1, fun δ hδ k s hs hmem => ?_⟩
  -- the parameter of the strand: the collar carries the distance `τ` to `collarParam δ 1 τ`
  have hparam : ∀ (e : Bool) (τ' : ℝ), collarParam δ 1 s = fromEnd e τ' →
      collarParam δ 1 (fromEnd e s) = τ' := by
    intro e τ' heq
    cases e
    · simpa using heq
    · rw [fromEnd_true, collarParam_one_sub, heq, fromEnd_true]
      ring
  rcases hfree δ hδ k s hs hmem with ⟨i, rfl, hi⟩ | ⟨j, rfl, hsI, hj⟩ | ⟨j, e, τ, rfl, hEx, hτ, rfl⟩
  · -- no closed component
    rcases h.exists_fromEnd_of_core_mem (by norm_num : (231 / 100 : ℝ) ≤ 5 / 2)
      (k := Sum.inl i) (s := s) (mem_univ _) hi with ⟨hk, -⟩ | ⟨hk, -⟩ <;> cases hk
  · -- the squeeze of a point of a strand
    rw [clampArc_zero] at hj
    have hσ : collarParam δ 1 s ∈ Icc (0 : ℝ) 1 :=
      collarParam_mem ⟨hδ.1.le, hδ.2.trans h1⟩ 1 ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
    have hmid : ∀ e : Bool, fromEnd e s ∈ Icc (0 : ℝ) (3 / 4) ∧ s = fromEnd e (fromEnd e s) := by
      intro e
      refine ⟨?_, (fromEnd_fromEnd e s).symm⟩
      cases e
      · exact ⟨by simp; linarith [hsI.1], by simp; linarith [hsI.2]⟩
      · exact ⟨by simp; linarith [hsI.2], by simp; linarith [hsI.1]⟩
    rcases h.exists_fromEnd_of_core_mem (by norm_num : (231 / 100 : ℝ) ≤ 5 / 2)
      (k := Sum.inr j) (s := collarParam δ 1 s) hσ hj with ⟨hk, τ', hτ', hs'⟩ | ⟨hk, τ', hτ', hs'⟩
    · left
      refine ⟨hk, fromEnd eu s, (hmid eu).1, (hmid eu).2, Or.inr ?_⟩
      rw [hparam eu τ' hs']
      have := hτ'.2
      rwa [le_div_iff₀ hμu, mul_comm] at this
    · right
      refine ⟨hk, fromEnd el s, (hmid el).1, (hmid el).2, Or.inr ?_⟩
      rw [hparam el τ' hs']
      have := hτ'.2
      rwa [le_div_iff₀ hμl, mul_comm] at this
  · -- the end zones of the two strands
    have hτ' : τ ∈ Icc (0 : ℝ) (3 / 4) := ⟨hτ.1, by linarith [hτ.2]⟩
    rcases hEx with hq | hq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      exact Or.inl ⟨rfl, τ, hτ', rfl, Or.inl hτ.2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      exact Or.inr ⟨rfl, τ, hτ', rfl, Or.inl hτ.2⟩

end Exchange

end Skein.Bigon
