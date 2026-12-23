/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.FamilySum
import Canon.Lemmas.Skein.Cut.Local
import Canon.Lemmas.Skein.Cut.SeamGlueStates
import Canon.Lemmas.Skein.Cut.Tangent
import Canon.Lemmas.Skein.EndNormal.Uniform
import Canon.Lemmas.Skein.Wall.ArcCrosswise
import Canon.Lemmas.Skein.Wall.RibbonWall
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallDisc

/-!
# Gluing a tangle of a cut surface whose ends over the wall are matched

Let `j : S₀ → S` cut the oriented surface `S` along the wall curve `W` (`Skein.IsWallCut`); the
cut surface may be disconnected, as when `S` is glued from two surfaces.  A tangle of the cut
surface whose ends over the wall are *matched*, every such end having a partner end over the
same point of the wall with its middle at the same height, is glued to a tangle of `S` up to
an isotopy of the tangle of the cut surface: the matched ends are first brought, by the end
normal form, to straight ribbons in the two halves of a wall chart, which makes them seamed
(`Skein.IsSeamed`), and seamed tangles are glued as they stand.  No chart is asked of the user.

The lifts of the glued tangle are the isotoped tangle of the cut surface with the states of
the glued tangle off the wall and any states over the wall which agree on matched ends.  So a
linear map which sends the stated tangles transverse to the wall to the sum of their lifts, as
the map of the cut theorem and the splitting homomorphism do, sends the glued tangle to the sum
of the classes of the given tangle of the cut surface over the states of its matched ends.

## Main statements

* `Skein.IsTransverseAtB.isCrossingAtB`: a transversal crossing is a crossing.
* `Skein.IsWallCut.exists_isotopicB_isSeamed`: a tangle with matched ends over the wall is
  isotopic, with the same middle points of its ends, to a seamed tangle.
* `Skein.IsWallCut.exists_isTangleParam_lifts_of_matched`: the glued tangle, its ends, and its
  lifts for all states at once.
* `Skein.IsWallCut.exists_isTangleParam_apply_mk_of_matched`: the value of a cut map on the
  glued tangle is the sum over the states of the matched ends.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

namespace Skein

section Crossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A curve which crosses a set transversally at a point of the set crosses it there: the local
equation of the set changes its sign along the curve. -/
theorem IsTransverseAtB.isCrossingAtB {c : Set S} {γ : ℝ → S} {t : ℝ}
    (h : IsTransverseAtB I c γ t) (ht : γ t ∈ c) : IsCrossingAtB c γ t := by
  obtain ⟨U, hU, φ, hφ, hc, d, hd, hder⟩ := h
  have h0 : (φ ∘ γ) t = 0 := by
    have h1 : γ t ∈ c ∩ U := ⟨ht, mem_of_mem_nhds hU⟩
    rw [hc] at h1
    exact h1.2
  refine ⟨U, hU, φ, hφ.continuousOn, hc, ?_⟩
  have hslope := hasDerivAt_iff_tendsto_slope.1 hder
  have hlt : 𝓝[<] t ≤ 𝓝[≠] t := nhdsWithin_mono _ fun x hx => ne_of_lt hx
  have hgt : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono _ fun x hx => ne_of_gt hx
  have hval : ∀ τ, slope (φ ∘ γ) t τ = (τ - t)⁻¹ * φ (γ τ) := fun τ => by
    rw [slope_def_field, h0, sub_zero, div_eq_inv_mul]
    rfl
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hev : ∀ᶠ τ in 𝓝[≠] t, slope (φ ∘ γ) t τ < 0 := hslope.eventually (gt_mem_nhds hneg)
    refine Or.inr ⟨?_, ?_⟩
    · filter_upwards [hev.filter_mono hlt, self_mem_nhdsWithin] with τ hτ hτt
      rw [hval] at hτ
      have h1 : (τ - t)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 hτt)
      by_contra h2
      exact absurd hτ (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos h1.le (not_lt.1 h2)))
    · filter_upwards [hev.filter_mono hgt, self_mem_nhdsWithin] with τ hτ hτt
      rw [hval] at hτ
      have h1 : 0 < (τ - t)⁻¹ := inv_pos.2 (sub_pos.2 hτt)
      by_contra h2
      exact absurd hτ (not_lt.2 (mul_nonneg h1.le (not_lt.1 h2)))
  · have hev : ∀ᶠ τ in 𝓝[≠] t, 0 < slope (φ ∘ γ) t τ := hslope.eventually (lt_mem_nhds hpos)
    refine Or.inl ⟨?_, ?_⟩
    · filter_upwards [hev.filter_mono hlt, self_mem_nhdsWithin] with τ hτ hτt
      rw [hval] at hτ
      have h1 : (τ - t)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 hτt)
      by_contra h2
      exact absurd hτ (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h1.le (not_lt.1 h2)))
    · filter_upwards [hev.filter_mono hgt, self_mem_nhdsWithin] with τ hτ hτt
      rw [hval] at hτ
      have h1 : 0 < (τ - t)⁻¹ := inv_pos.2 (sub_pos.2 hτt)
      by_contra h2
      exact absurd hτ (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 h2)))

end Crossing

universe u v

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₀ → S} {W : Set S} {n m : ℕ}
  {c₀ : Fin n → ℝ × ℝ → S₀ × ℝ} {a₀ : Fin m → ℝ × ℝ → S₀ × ℝ}

/-- The straight line through the origin of a wall disc, run through at the speed `ε ≠ 0`
across the wall, is a smooth curve which crosses the wall at the parameter `0`. -/
theorem IsOrientedWallDisc.isCrossingAtB_line {Ψ : EuclideanSpace ℝ (Fin 2) → S}
    (hΨ : IsOrientedWallDisc o W Ψ) {ε : ℝ} (hε : ε ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun x : ℝ => Ψ !₂[ε * x, 0]) ∧
      IsCrossingAtB W (fun x : ℝ => Ψ !₂[ε * x, 0]) 0 := by
  have hlin : ContDiff ℝ ∞ fun x : ℝ => (!₂[ε * x, 0] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro l
    fin_cases l
    · exact contDiff_const.mul contDiff_id
    · exact contDiff_const
  refine ⟨hΨ.1.comp hlin.contMDiff, ?_⟩
  have htr : IsTransverseAtB (𝓡∂ 2) W (fun x : ℝ => Ψ !₂[ε * x, 0]) 0 := by
    refine hΨ.isTransverseAtB_of_eventuallyEq
      (ζ := fun x : ℝ => (!₂[ε * x, 0] : EuclideanSpace ℝ (Fin 2))) (d := ε)
      (EventuallyEq.refl _ _) hlin.continuous.continuousAt hε ?_
    have h1 : HasDerivAt (fun s : ℝ => ε * s) ε 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε
    exact h1
  exact htr.isCrossingAtB ((hΨ.2.2.2 _).2 (by simp))

open KRel in
/-- **A tangle with matched ends is isotopic to a seamed tangle.**  Let `j : S₀ → S` cut the
oriented surface `S` along the wall curve `W`, and let every end over the wall of the tangle
`(c₀, a₀)` of the cut surface have a partner: another end whose middle point has the same image
in `S × ℝ`.  Then the tangle is isotopic, for every labelling of its ends, to a tangle with the
same middle points of the ends which is seamed along the wall (`Skein.IsSeamed`): its ends over
the wall are straight ribbons of one half-height in the two halves of wall charts. -/
theorem IsWallCut.exists_isotopicB_isSeamed [T2Space S₀] (h : IsWallCut o₀ o j W)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀)
    (hmatch : ∀ k e, j (a₀ k (fromEnd e 0, 0)).1 ∈ W → ∃ k' e', (k', e') ≠ (k, e) ∧
      Prod.map j (id : ℝ → ℝ) (a₀ k' (fromEnd e' 0, 0)) =
        Prod.map j (id : ℝ → ℝ) (a₀ k (fromEnd e 0, 0))) :
    ∃ (c' : Fin n → ℝ × ℝ → S₀ × ℝ) (a' : Fin m → ℝ × ℝ → S₀ × ℝ)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c' a'),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam h₀ σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
      (∀ k e, a' k (fromEnd e 0, 0) = a₀ k (fromEnd e 0, 0)) ∧ IsSeamed j W a' := by
  classical
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  -- a wall disc centred at every point of the wall, with its two half-disc lifts
  have hdisc : ∀ w : W, ∃ (Ψ : EuclideanSpace ℝ (Fin 2) → S)
      (ψ₁ ψ₂ : EuclideanHalfSpace 2 → S₀), IsOrientedWallDisc o W Ψ ∧
      IsOrientedHalfDisc o₀ ψ₁ ∧ IsOrientedHalfDisc o₀ ψ₂ ∧ (∀ x, j (ψ₁ x) = Ψ x.1) ∧
      (∀ x, j (ψ₂ x) = Ψ (-x.1)) ∧
      ∀ z : S₀, j z = w → z = ψ₁ (halfPlanePt 0 0) ∨ z = ψ₂ (halfPlanePt 0 0) := by
    rintro ⟨w, hw⟩
    obtain ⟨e, ψ, hψ, hwe, he0, -⟩ :=
      KRel.exists_isWallChart hE o h.isWallCurve hw Filter.univ_mem
    obtain ⟨ψ₁, ψ₂, h1, h2, hj1, hj2, -, hcov⟩ := h.exists_halfDisc_lifts hψ.isOrientedWallDisc
    refine ⟨e.symm, ψ₁, ψ₂, hψ.isOrientedWallDisc, h1, h2, hj1, hj2, fun z hz => ?_⟩
    have hz' : j z = e.symm 0 := by
      rw [hz, ← he0, e.left_inv hwe]
    rcases hcov z 0 hz' with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
    · exact Or.inl (congrArg ψ₁ (eq_halfPlanePt_zero rfl rfl))
    · exact Or.inr (congrArg ψ₂ (eq_halfPlanePt_zero (by simp) (by simp)))
  choose Ψ ψ₁ ψ₂ hΨ hψ₁ hψ₂ hjψ₁ hjψ₂ hcov using hdisc
  -- the chart of an end over the wall: the half-disc lift through its point
  set x : Fin m × Bool → S₀ := fun q => (a₀ q.1 (fromEnd q.2 0, 0)).1 with hx
  set P : Set (Fin m × Bool) := {q | j (x q) ∈ W} with hP
  set sel : W → S₀ → EuclideanHalfSpace 2 → S₀ := fun w z =>
    if z = ψ₁ w (halfPlanePt 0 0) then ψ₁ w else ψ₂ w with hsel
  set ψ : Fin m → Bool → EuclideanHalfSpace 2 → S₀ := fun k e =>
    if hq : j (x (k, e)) ∈ W then sel ⟨_, hq⟩ (x (k, e)) else fun _ => x (k, e) with hψdef
  have hψeq : ∀ (q : Fin m × Bool) (hq : j (x q) ∈ W), ψ q.1 q.2 = sel ⟨_, hq⟩ (x q) :=
    fun q hq => by
      rw [hψdef]
      exact dif_pos hq
  have hψP : ∀ q ∈ P, IsOrientedHalfDisc o₀ (ψ q.1 q.2) := by
    intro q hq
    rw [hψeq q hq, hsel]
    dsimp only
    split_ifs
    · exact hψ₁ _
    · exact hψ₂ _
  have hendP : ∀ q ∈ P, (a₀ q.1 (fromEnd q.2 0, 0)).1 =
      ψ q.1 q.2 (halfPlanePt 0 ((fun _ _ => (0 : ℝ)) q.1 q.2)) := by
    intro q hq
    rw [hψeq q hq, hsel]
    dsimp only
    split_ifs with h1
    · exact h1
    · exact (hcov ⟨_, hq⟩ (x q) rfl).resolve_left h1
  -- the ends over the wall are made straight in these charts, at one speed and half-height
  obtain ⟨ρ₁, hρ₁, hnorm⟩ := h₀.exists_isotopicB_linearEnds_of_mem P hψP
    (y₀ := fun _ _ => 0) (fun _ _ => by simp) hendP
  obtain ⟨c', a', h', δ, hδ, hiso, hmid, hlin⟩ := hnorm ρ₁ hρ₁ le_rfl 1 one_pos
  refine ⟨c', a', h', hiso, hmid, fun k e hk' => ?_⟩
  rw [hmid k e] at hk'
  have hk : (k, e) ∈ P := hk'
  obtain ⟨k', e', hne, hm⟩ := hmatch k e hk'
  have hm1 : j (x (k', e')) = j (x (k, e)) := congrArg (fun r : S × ℝ => r.1) hm
  have hm2 : (a₀ k' (fromEnd e' 0, 0)).2 = (a₀ k (fromEnd e 0, 0)).2 :=
    congrArg (fun r : S × ℝ => r.2) hm
  have hk2 : (k', e') ∈ P := by
    change j (x (k', e')) ∈ W
    rw [hm1]
    exact hk'
  have hww : (⟨_, hk2⟩ : W) = ⟨_, hk⟩ := Subtype.ext hm1
  -- the two ends lie over different points of the cut surface
  have hxne : x (k', e') ≠ x (k, e) := by
    intro hxx
    have h9 : a₀ k' (fromEnd e' 0, 0) = a₀ k (fromEnd e 0, 0) := Prod.ext hxx hm2
    rw [fromEnd_zero, fromEnd_zero] at h9
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨rfl, h11⟩ := h₀.1.2.2.2.1 k' k _ (endParam_mem_bandRect e' h0) _
      (endParam_mem_bandRect e h0) h9
    exact hne (by rw [endParam_injective (congrArg Prod.fst h11)])
  have hlin₁ := hlin (k, e) hk
  have hlin₂ := hlin (k', e') hk2
  rw [hψeq (k, e) hk] at hlin₁
  rw [hψeq (k', e') hk2, hww] at hlin₂
  have hpt : ∀ τ ∈ Icc (0 : ℝ) δ, (halfPlanePt (1 * τ) 0).1 = !₂[τ, 0] := fun τ hτ => by
    rw [one_mul]
    change !₂[max τ 0, 0] = _
    rw [max_eq_left hτ.1]
  by_cases hcase : x (k, e) = ψ₁ ⟨_, hk⟩ (halfPlanePt 0 0)
  · -- the end lies on the first half of the wall disc, its partner on the second
    have hcase' : x (k', e') ≠ ψ₁ ⟨_, hk⟩ (halfPlanePt 0 0) := fun h1 =>
      hxne (h1.trans hcase.symm)
    have hs1 : sel ⟨_, hk⟩ (x (k, e)) = ψ₁ ⟨_, hk⟩ := by
      rw [hsel]
      exact if_pos hcase
    have hs2 : sel ⟨_, hk⟩ (x (k', e')) = ψ₂ ⟨_, hk⟩ := by
      rw [hsel]
      exact if_neg hcase'
    rw [hs1] at hlin₁
    rw [hs2] at hlin₂
    obtain ⟨hsm, hcr⟩ := (hΨ ⟨_, hk⟩).isCrossingAtB_line (ε := -1) (by norm_num)
    refine ⟨k', e', _, δ, (a₀ k (fromEnd e 0, 0)).2, ρ₁, hne, hδ, hsm.contMDiffOn, hcr,
      fun τ hτ s hs => ⟨?_, ?_⟩⟩
    · rw [hlin₁ τ hτ s hs]
      refine Prod.ext ?_ rfl
      change j (ψ₁ ⟨_, hk⟩ (halfPlanePt (1 * τ) 0)) = Ψ ⟨_, hk⟩ !₂[-1 * -τ, 0]
      rw [hjψ₁, hpt τ hτ]
      congr 1
      ext l
      fin_cases l <;> simp
    · rw [hlin₂ τ hτ s hs]
      refine Prod.ext ?_ ?_
      · change j (ψ₂ ⟨_, hk⟩ (halfPlanePt (1 * τ) 0)) = Ψ ⟨_, hk⟩ !₂[-1 * τ, 0]
        rw [hjψ₂, hpt τ hτ]
        congr 1
        ext l
        fin_cases l <;> simp
      · change (a₀ k' (fromEnd e' 0, 0)).2 + ρ₁ * s = _
        rw [hm2]
  · -- the end lies on the second half of the wall disc, its partner on the first
    have hcase' : x (k', e') = ψ₁ ⟨_, hk⟩ (halfPlanePt 0 0) := by
      rcases hcov ⟨_, hk⟩ (x (k', e')) hm1 with h1 | h1
      · exact h1
      · exact absurd (h1.trans ((hcov ⟨_, hk⟩ (x (k, e)) rfl).resolve_left hcase).symm) hxne
    have hs1 : sel ⟨_, hk⟩ (x (k, e)) = ψ₂ ⟨_, hk⟩ := by
      rw [hsel]
      exact if_neg hcase
    have hs2 : sel ⟨_, hk⟩ (x (k', e')) = ψ₁ ⟨_, hk⟩ := by
      rw [hsel]
      exact if_pos hcase'
    rw [hs1] at hlin₁
    rw [hs2] at hlin₂
    obtain ⟨hsm, hcr⟩ := (hΨ ⟨_, hk⟩).isCrossingAtB_line (ε := 1) one_ne_zero
    refine ⟨k', e', _, δ, (a₀ k (fromEnd e 0, 0)).2, ρ₁, hne, hδ, hsm.contMDiffOn, hcr,
      fun τ hτ s hs => ⟨?_, ?_⟩⟩
    · rw [hlin₁ τ hτ s hs]
      refine Prod.ext ?_ rfl
      change j (ψ₂ ⟨_, hk⟩ (halfPlanePt (1 * τ) 0)) = Ψ ⟨_, hk⟩ !₂[1 * -τ, 0]
      rw [hjψ₂, hpt τ hτ]
      congr 1
      ext l
      fin_cases l <;> simp
    · rw [hlin₂ τ hτ s hs]
      refine Prod.ext ?_ ?_
      · change j (ψ₁ ⟨_, hk⟩ (halfPlanePt (1 * τ) 0)) = Ψ ⟨_, hk⟩ !₂[1 * τ, 0]
        rw [hjψ₁, hpt τ hτ, one_mul]
      · change (a₀ k' (fromEnd e' 0, 0)).2 + ρ₁ * s = _
        rw [hm2]

open KRel in
/-- **Gluing a tangle with matched ends: the glued tangle, its ends and its lifts.**  Let
`j : S₀ → S` cut the oriented surface `S` along the wall curve `W`, and let every end over the
wall of the tangle `(c₀, a₀)` of the cut surface have a partner, another end whose middle point
has the same image in `S × ℝ`.  Then there are

* a tangle `(c', a')` of the cut surface, isotopic to `(c₀, a₀)` for every labelling of the
  ends;
* a tangle `(c, a)` of `S`, and a bijection `f` of the ends of the rectangles `a k` to the ends
  of the rectangles of `a₀` off the wall, the middle point of each end of `a` being the image
  under `(z, h) ↦ (j z, h)` of the middle point of the corresponding end,

such that for all states `τ` of the ends of `a` the lifts of the stated tangle `(c, a)` with
the states `τ` are the stated tangles with the bands `(c', a')` and states `σ` which are `τ` on
the corresponding ends off the wall and take the same value on matched ends. -/
theorem IsWallCut.exists_isTangleParam_lifts_of_matched [T2Space S₀] (h : IsWallCut o₀ o j W)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀)
    (hmatch : ∀ k e, j (a₀ k (fromEnd e 0, 0)).1 ∈ W → ∃ k' e', (k', e') ≠ (k, e) ∧
      Prod.map j (id : ℝ → ℝ) (a₀ k' (fromEnd e' 0, 0)) =
        Prod.map j (id : ℝ → ℝ) (a₀ k (fromEnd e 0, 0))) :
    ∃ (c' : Fin n → ℝ × ℝ → S₀ × ℝ) (a' : Fin m → ℝ × ℝ → S₀ × ℝ)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c' a') (n' m' : ℕ)
      (c : Fin n' → ℝ × ℝ → S × ℝ) (a : Fin m' → ℝ × ℝ → S × ℝ)
      (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (f : Fin m' × Bool → Fin m × Bool),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam h₀ σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
      Injective f ∧ (∀ e, e ∈ range f ↔ j (a₀ e.1 (endParam e.2, 0)).1 ∉ W) ∧
      (∀ e', a e'.1 (endParam e'.2, 0) =
        Prod.map j (id : ℝ → ℝ) (a₀ (f e').1 (endParam (f e').2, 0))) ∧
      ∀ (τ : Fin m' → Bool → ℤˣ) (T₀ : StatedSurfaceTangle (𝓡∂ 2) S₀),
        T₀ ∈ IsSplittingHom.lifts j (StatedTangle.ofParam hp τ) ↔
          ∃ σ : Fin m → Bool → ℤˣ, (∀ e', σ (f e').1 (f e').2 = τ e'.1 e'.2) ∧
            (∀ k e k' e', Prod.map j (id : ℝ → ℝ) (a₀ k (endParam e, 0)) =
              Prod.map j (id : ℝ → ℝ) (a₀ k' (endParam e', 0)) → σ k e = σ k' e') ∧
            T₀ = StatedTangle.ofParam h' σ := by
  obtain ⟨c', a', h', hiso, hmid, hseam⟩ := h.exists_isotopicB_isSeamed h₀ hmatch
  have hmid' : ∀ k e, a' k (endParam e, 0) = a₀ k (endParam e, 0) := fun k e => by
    rw [← fromEnd_zero]
    exact hmid k e
  obtain ⟨n', m', c, a, hp, f, -, hf, hinj, hrange, hlifts⟩ :=
    h.isCutMap.exists_isTangleParam_lifts_of_isSeamed h.isWallCurve h' hseam
  -- the image of the middle point of an end is an inner point of the glued end
  have hin : ∀ e' : Fin m' × Bool, ∃ s ∈ Ioo (-1 : ℝ) 1, a e'.1 (endParam e'.2, s) =
      Prod.map j (id : ℝ → ℝ) (a' (f e').1 (endParam (f e').2, 0)) := by
    intro e'
    have h1 : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1, a e'.1 (endParam e'.2, s) =
        Prod.map j (id : ℝ → ℝ) (a' (f e').1 (endParam (f e').2, x)) := by
      intro x hx
      have h2 : Prod.map j (id : ℝ → ℝ) (a' (f e').1 (endParam (f e').2, x)) ∈
          endSegment a e' := by
        rw [hf e']
        exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact h2
    obtain ⟨s₀, hs₀, e₀⟩ := h1 0 ⟨by norm_num, by norm_num⟩
    obtain ⟨s₁, hs₁, e₁⟩ := h1 (-1) ⟨le_rfl, by norm_num⟩
    obtain ⟨s₂, hs₂, e₂⟩ := h1 1 ⟨by norm_num, le_rfl⟩
    have hm' := h'.2.2.1 (f e').1 _ (endParam_mem (f e').2)
    have hm := hp.2.2.1 e'.1 _ (endParam_mem e'.2)
    have l₁ : (a e'.1 (endParam e'.2, s₁)).2 < (a e'.1 (endParam e'.2, s₀)).2 := by
      rw [e₁, e₀]
      exact hm' ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    have l₂ : (a e'.1 (endParam e'.2, s₀)).2 < (a e'.1 (endParam e'.2, s₂)).2 := by
      rw [e₂, e₀]
      exact hm' ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    exact ⟨s₀, ⟨lt_of_le_of_lt hs₁.1 ((hm.lt_iff_lt hs₁ hs₀).1 l₁),
      lt_of_lt_of_le ((hm.lt_iff_lt hs₀ hs₂).1 l₂) hs₂.2⟩, e₀⟩
  choose s hs hsa using hin
  obtain ⟨a'', hp'', hset, hends, hmid''⟩ :=
    hp.exists_comp_crosswise (fun k e => s (k, e)) fun k e => hs (k, e)
  have hT : ∀ τ : Fin m' → Bool → ℤˣ, StatedTangle.ofParam hp'' τ = StatedTangle.ofParam hp τ :=
    fun τ => Subtype.ext (Prod.ext hset (hends τ))
  refine ⟨c', a', h', n', m', c, a'', hp'', f, hiso, hinj, fun e => ?_, fun e' => ?_,
    fun τ T₀ => ?_⟩
  · rw [hrange e, hmid']
  · rw [hmid'' e'.1 e'.2, hsa e', hmid']
  · rw [hT τ, hlifts τ T₀]
    simp only [hmid']

open KRel in
/-- **Gluing a tangle with matched ends: the value of a cut map.**  Let `j : S₀ → S` cut the
oriented surface `S` along the wall curve `W`, and let every end over the wall of the tangle
`(c₀, a₀)` of the cut surface have a partner, another end whose middle point has the same image
in `S × ℝ`.  Then there are a tangle `(c, a)` of `S` and a bijection `f` of the ends of the
rectangles `a k` to the ends of the rectangles of `a₀` off the wall, the middle point of each
end of `a` being the image of the middle point of the corresponding end, with the following
property.  Every linear
map `θ` of stated skein modules which sends the class of each stated tangle transverse to the
wall to the sum of the classes of its lifts, as the map of the cut theorem does, sends the
class of `(c, a)` with the states `τ` to the sum of the classes of `(c₀, a₀)` with the states
`σ`, over all `σ` which are `τ` on the corresponding ends off the wall and take the same value
on matched ends. -/
theorem IsWallCut.exists_isTangleParam_apply_mk_of_matched [T2Space S₀]
    (h : IsWallCut o₀ o j W) (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀)
    (hmatch : ∀ k e, j (a₀ k (fromEnd e 0, 0)).1 ∈ W → ∃ k' e', (k', e') ≠ (k, e) ∧
      Prod.map j (id : ℝ → ℝ) (a₀ k' (fromEnd e' 0, 0)) =
        Prod.map j (id : ℝ → ℝ) (a₀ k (fromEnd e 0, 0))) :
    ∃ (n' m' : ℕ) (c : Fin n' → ℝ × ℝ → S × ℝ) (a : Fin m' → ℝ × ℝ → S × ℝ)
      (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (f : Fin m' × Bool → Fin m × Bool),
      Injective f ∧ (∀ e, e ∈ range f ↔ j (a₀ e.1 (endParam e.2, 0)).1 ∉ W) ∧
      (∀ e', a e'.1 (endParam e'.2, 0) =
        Prod.map j (id : ℝ → ℝ) (a₀ (f e').1 (endParam (f e').2, 0))) ∧
      ∀ {R : Type v} [CommRing R] {r : Rˣ} (θ : StatedSkein o R r →ₗ[R] StatedSkein o₀ R r),
        (∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsWallTransverse W →
          θ (StatedSkein.mk o R r T) =
            ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₀ R r T₁) →
        ∀ τ : Fin m' → Bool → ℤˣ, θ (StatedSkein.mk o R r (StatedTangle.ofParam hp τ)) =
          ∑ᶠ σ ∈ {σ : Fin m → Bool → ℤˣ | (∀ e', σ (f e').1 (f e').2 = τ e'.1 e'.2) ∧
              ∀ k e k' e', Prod.map j (id : ℝ → ℝ) (a₀ k (endParam e, 0)) =
                Prod.map j (id : ℝ → ℝ) (a₀ k' (endParam e', 0)) → σ k e = σ k' e'},
            StatedSkein.mk o₀ R r (StatedTangle.ofParam h₀ σ) := by
  classical
  obtain ⟨c', a', h', n', m', c, a, hp, f, hiso, hinj, hrange, hbase, hlifts⟩ :=
    h.exists_isTangleParam_lifts_of_matched h₀ hmatch
  refine ⟨n', m', c, a, hp, f, hinj, hrange, hbase, fun {R} _ {r} θ hθ τ => ?_⟩
  set Sg : Set (Fin m → Bool → ℤˣ) := {σ | (∀ e', σ (f e').1 (f e').2 = τ e'.1 e'.2) ∧
    ∀ k e k' e', Prod.map j (id : ℝ → ℝ) (a₀ k (endParam e, 0)) =
      Prod.map j (id : ℝ → ℝ) (a₀ k' (endParam e', 0)) → σ k e = σ k' e'}
  have hlifts' : IsSplittingHom.lifts j (StatedTangle.ofParam hp τ) =
      (fun σ => StatedTangle.ofParam h' σ) '' Sg := by
    ext T₀
    rw [hlifts τ T₀]
    constructor
    · rintro ⟨σ, h1, h2, rfl⟩
      exact ⟨σ, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨σ, ⟨h1, h2⟩, rfl⟩
      exact ⟨σ, h1, h2, rfl⟩
  -- states which are `τ` off the wall and `1` over the wall
  have hne : Sg.Nonempty := by
    set σ₁ : Fin m → Bool → ℤˣ := fun k e =>
      if hq : (k, e) ∈ range f then τ hq.choose.1 hq.choose.2 else 1 with hσ₁
    have hpos : ∀ (k : Fin m) (e : Bool) (hq : (k, e) ∈ range f),
        σ₁ k e = τ hq.choose.1 hq.choose.2 := fun k e hq => by
      rw [hσ₁]
      exact dif_pos hq
    have hneg : ∀ (k : Fin m) (e : Bool), (k, e) ∉ range f → σ₁ k e = 1 := fun k e hq => by
      rw [hσ₁]
      exact dif_neg hq
    refine ⟨σ₁, fun e' => ?_, fun k e k' e' hkk => ?_⟩
    · have hq : ((f e').1, (f e').2) ∈ range f := ⟨e', rfl⟩
      rw [hpos _ _ hq, hinj hq.choose_spec]
    · by_cases hq : (k, e) ∈ range f
      · -- off the wall the cut map is injective
        have hw := (hrange (k, e)).1 hq
        have h1 : j (a₀ k (endParam e, 0)).1 = j (a₀ k' (endParam e', 0)).1 :=
          congrArg (fun r : S × ℝ => r.1) hkk
        have h9 : a₀ k (endParam e, 0) = a₀ k' (endParam e', 0) :=
          Prod.ext (h.isCutMap.eq_of_notMem_wall h1 hw) (congrArg (fun r : S × ℝ => r.2) hkk)
        have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        obtain ⟨rfl, h11⟩ := h₀.1.2.2.2.1 k k' _ (endParam_mem_bandRect e h0) _
          (endParam_mem_bandRect e' h0) h9
        rw [endParam_injective (congrArg Prod.fst h11)]
      · have hq' : (k', e') ∉ range f := by
          rw [hrange] at hq ⊢
          have h1 : j (a₀ k (endParam e, 0)).1 = j (a₀ k' (endParam e', 0)).1 :=
            congrArg (fun r : S × ℝ => r.1) hkk
          rwa [← h1]
        rw [hneg _ _ hq, hneg _ _ hq']
  have hinjOn : InjOn (fun σ : Fin m → Bool → ℤˣ => StatedTangle.ofParam h' σ) Sg :=
    fun σ₁ _ σ₂ _ h12 =>
      h'.bandEnds_injective (congrArg (fun T : StatedSurfaceTangle (𝓡∂ 2) S₀ => T.1.2) h12)
  rw [h.apply_mk_eq_finsum_lifts_of_nonempty θ hθ _ (hlifts' ▸ hne.image _), hlifts',
    finsum_mem_image hinjOn]
  exact finsum_mem_congr rfl fun σ _ => (StatedSkein.mk_eq_of_isotopic (hiso σ)).symm

end Skein
