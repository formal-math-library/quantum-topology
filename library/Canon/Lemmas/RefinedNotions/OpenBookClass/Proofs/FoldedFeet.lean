/-
The torus about a binding with the feet of tunnels folded onto their sides.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.Hairpins

/-!
# Folded feet

The tunnels in a page stand on the boundary torus of the tube.  A map folds the half of each foot
that lies over the page onto the upper half of the side of the tunnel, up to its belt, and fixes the
torus off the feet.  So paths on the torus over the page become paths on the surface of the tube
with tunnels.

## Main definitions

* `RefinedNotions.OpenBookClass.foldFeet`: the map.

## Main results

* `RefinedNotions.OpenBookClass.continuousAt_foldFeet`: it is continuous over the page.
* `RefinedNotions.OpenBookClass.foldFeet_injective`: it is injective there.
* `RefinedNotions.OpenBookClass.foldFeet_mem_frontier`: it maps to the surface.
-/

open Set Function Metric Topology Filter FarFloer.LensSpace Manifold3
open FloerAnalysis.Surgery hiding endHeight
open FurtherProofs.ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The distance of a point of a foot from the axis of the tunnel, at most one. -/
def footRadius (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  min 1 √(q 0 ^ 2 + q 1 ^ 2)

/-- The point of a foot goes to the side of the tunnel: its distance from the axis becomes its
height and the direction stays. -/
def foldFoot (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![√(sideSq (footRadius q)) / footRadius q * q 0,
    √(sideSq (footRadius q)) / footRadius q * q 1, footRadius q * q 2]

section Model

variable {q q' : EuclideanSpace ℝ (Fin 3)}

/-- The distance is positive off the axis. -/
theorem footRadius_mem (h : q 0 ^ 2 + q 1 ^ 2 ≠ 0) : footRadius q ∈ Ioc (0 : ℝ) 1 :=
  ⟨lt_min one_pos (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) h.symm)), min_le_left _ _⟩

/-- Off the feet nothing moves. -/
theorem foldFoot_of_one_le (h : 1 ≤ q 0 ^ 2 + q 1 ^ 2) : foldFoot q = q := by
  have h1 : footRadius q = 1 := min_eq_left (Real.one_le_sqrt.2 h)
  ext i
  fin_cases i <;> simp [foldFoot, h1, sideSq_eq_one]

/-- The squared radius of the side is that of the height. -/
theorem sideSq_mul {a z : ℝ} (ha : |a| = 1) : sideSq (z * a) = sideSq z := by
  rw [sideSq, sideSq, mul_pow, ← sq_abs a, ha, one_pow, mul_one]

/-- In a foot the image is on the side. -/
theorem foldFoot_eq_sidePoint {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (u : Circle)
    (h0 : q 0 = r * (u : ℂ).re) (h1 : q 1 = r * (u : ℂ).im) (h2 : |q 2| = 1) :
    foldFoot q = sidePoint (r * q 2) u := by
  have hq : q 0 ^ 2 + q 1 ^ 2 = r ^ 2 := by
    have h := Circle.normSq_coe u
    rw [Complex.normSq_apply] at h
    rw [h0, h1]
    linear_combination r ^ 2 * h
  have h3 : footRadius q = r := by
    rw [footRadius, hq, Real.sqrt_sq hr.1.le, min_eq_right hr.2]
  have hr0 := hr.1.ne'
  ext i
  fin_cases i <;> simp [foldFoot, h3, sidePoint, sideSq_mul h2, h0, h1] <;> field_simp

/-- Polar coordinates of a point of a foot. -/
theorem exists_polar (q : EuclideanSpace ℝ (Fin 3)) : ∃ u : Circle,
    q 0 = √(q 0 ^ 2 + q 1 ^ 2) * (u : ℂ).re ∧ q 1 = √(q 0 ^ 2 + q 1 ^ 2) * (u : ℂ).im := by
  have h1 : ‖(⟨q 0, q 1⟩ : ℂ)‖ = √(q 0 ^ 2 + q 1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
  refine ⟨Circle.exp (Complex.arg ⟨q 0, q 1⟩), ?_, ?_⟩
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← h1, Complex.norm_mul_cos_arg]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, ← h1, Complex.norm_mul_sin_arg]

/-- The map is continuous off the axis. -/
theorem continuousAt_foldFoot (h : q 0 ^ 2 + q 1 ^ 2 ≠ 0) : ContinuousAt foldFoot q := by
  have h1 : Continuous footRadius := by
    unfold footRadius
    fun_prop
  have h2 : ContinuousAt (fun q => √(sideSq (footRadius q)) / footRadius q) q :=
    (Real.continuous_sqrt.comp (continuous_sideSq.comp h1)).continuousAt.div h1.continuousAt
      (footRadius_mem h).1.ne'
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
  fin_cases i
  exacts [h2.mul (by fun_prop), h2.mul (by fun_prop), h1.continuousAt.mul (by fun_prop)]

/-- The map is injective off the axis. -/
theorem foldFoot_injective (h : q 0 ^ 2 + q 1 ^ 2 ≠ 0) (h' : q' 0 ^ 2 + q' 1 ^ 2 ≠ 0)
    (h2 : |q 2| = 1) (h2' : |q' 2| = 1) (he : foldFoot q = foldFoot q') : q = q' := by
  have hr := footRadius_mem h
  have hr' := footRadius_mem h'
  have e : ∀ i, foldFoot q i = foldFoot q' i := fun i => by rw [he]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp only [foldFoot, Matrix.cons_val] at e0 e1 e2
  have e3 : footRadius q = footRadius q' := by
    have := congrArg abs e2
    rwa [abs_mul, abs_mul, h2, h2', mul_one, mul_one, abs_of_pos hr.1, abs_of_pos hr'.1] at this
  rw [e3] at e0 e1 e2
  have h3 : √(sideSq (footRadius q')) / footRadius q' ≠ 0 :=
    (div_pos (Real.sqrt_pos.2 (sideSq_pos (by
      rw [abs_of_pos hr'.1]
      exact hr'.2))) hr'.1).ne'
  ext i
  fin_cases i
  exacts [mul_left_cancel₀ h3 e0, mul_left_cancel₀ h3 e1, mul_left_cancel₀ hr'.1.ne' e2]

/-- A point of an end of the tunnel over a point of the side. -/
theorem eq_of_foldFoot_eq (h : q 0 ^ 2 + q 1 ^ 2 ≠ 0) (h2 : |q 2| = 1) {z : ℝ} {u : Circle}
    (he : foldFoot q = sidePoint z u) : ∃ k, ∃ r ∈ Ioc (0 : ℝ) 1, z = endHeight k * r ∧
      q = WithLp.toLp 2 ![r * (u : ℂ).re, r * (u : ℂ).im, endHeight k] := by
  have hr := footRadius_mem h
  obtain ⟨k, hk⟩ : ∃ k, q 2 = endHeight k := by
    rcases eq_or_eq_neg_of_abs_eq h2 with e | e
    exacts [⟨true, by simp [endHeight, e]⟩, ⟨false, by simp [endHeight, e]⟩]
  have e : ∀ i, foldFoot q i = sidePoint z u i := fun i => by rw [he]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp only [foldFoot, sidePoint, Matrix.cons_val] at e0 e1 e2
  have h3 : 0 < √(sideSq (footRadius q)) := Real.sqrt_pos.2 (sideSq_pos (by
    rw [abs_of_pos hr.1]
    exact hr.2))
  have hr0 := hr.1.ne'
  rw [← e2, sideSq_mul h2] at e0 e1
  refine ⟨k, _, hr, by rw [← e2, hk, mul_comm], ?_⟩
  ext i
  fin_cases i
  · field_simp at e0
    exact e0
  · field_simp at e1
    exact e1
  · exact hk

end Model

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M}

open scoped Classical in
/-- **The feet folded onto the sides.** -/
def foldFeet (H : ℝ → M ≃ₜ M) (G : Fin d → ℝ × ℝ → M) (x : M) : M :=
  if h : ∃ p : Fin d × EuclideanSpace ℝ (Fin 3), p.2 ∈ closedFeet ∧ pageTunnel H G p.1 p.2 = x then
    pageTunnel H G h.choose.1 (foldFoot h.choose.2)
  else x

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Off the feet nothing moves. -/
theorem foldFeet_of_notMem {x : M} (hx : x ∉ ⋃ i, pageTunnel H G i '' closedFeet) :
    foldFeet H G x = x :=
  dif_neg fun ⟨p, hp, e⟩ => hx (mem_iUnion.2 ⟨p.1, p.2, hp, e⟩)

section Charts

variable (h : IsPageTunnels θ H T G)
include h

/-- The map in the chart of a tunnel. -/
theorem foldFeet_pageTunnel (i : Fin d) {q : EuclideanSpace ℝ (Fin 3)} (hq : |q 2| = 1) :
    foldFeet H G (pageTunnel H G i q) = pageTunnel H G i (foldFoot q) := by
  by_cases hm : ∃ p : Fin d × EuclideanSpace ℝ (Fin 3),
      p.2 ∈ closedFeet ∧ pageTunnel H G p.1 p.2 = pageTunnel H G i q
  · rw [foldFeet, dif_pos hm]
    obtain ⟨-, e⟩ := hm.choose_spec
    have h1 : hm.choose.1 = i := by
      by_contra hne
      exact disjoint_left.1 (h.isTunnelCharts.2.1 hne) (mem_range_self _) ⟨_, e.symm⟩
    rw [h1] at e ⊢
    rw [(h.isTunnelCharts.1 i).2 e]
  · rw [foldFeet, dif_neg hm, foldFoot_of_one_le]
    by_contra! h1
    exact hm ⟨(i, q), ⟨hq, h1.le⟩, rfl⟩

/-- A point of a chart on the torus is at an end of the tunnel. -/
theorem abs_eq_one_of_eq_rimPoint {p : ℝ × ℝ} {i : Fin d} {q : EuclideanSpace ℝ (Fin 3)}
    (e : pageTunnel H G i q = rimPoint T p) : |q 2| = 1 := by
  have h1 : pageTunnel H G i q ∈ T.boundaryTorus 0 := e ▸
    T.apply_mem_boundaryTorus_iff.2 ⟨rfl, by rw [norm_neg, Circle.norm_coe]⟩
  rwa [← mem_preimage, preimage_boundaryTorus h.isTunnelCharts] at h1

/-- Over the page a point of a chart is off the axis of the tunnel. -/
theorem sq_add_sq_ne_zero {p : ℝ × ℝ}
    (hp : rimPoint T p ∈ ⋃ i, pageTunnel H G i '' closedFeet → p.2 ∈ Ioo 0 π) {i : Fin d}
    {q : EuclideanSpace ℝ (Fin 3)} (e : pageTunnel H G i q = rimPoint T p) :
    q 0 ^ 2 + q 1 ^ 2 ≠ 0 := fun h0 => by
  have h1 := hp (e ▸ mem_iUnion.2 ⟨i, q, ⟨abs_eq_one_of_eq_rimPoint h e, by
    rw [h0]
    exact zero_le_one⟩, rfl⟩)
  have h2 := (eq_of_pageTunnel_eq_rimPoint h ⟨by linarith [h1.1, Real.pi_pos], h1.2.le⟩ e).1
  have h3 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  rw [h3, Real.arctan_zero] at h2
  exact h1.1.ne h2

/-- **The map is continuous over the page and off the feet.** -/
theorem continuousAt_foldFeet [T2Space M] {p : ℝ × ℝ}
    (hp : rimPoint T p ∈ ⋃ i, pageTunnel H G i '' closedFeet → p.2 ∈ Ioo 0 π) :
    ContinuousAt (fun p => foldFeet H G (rimPoint T p)) p := by
  have hr : ContinuousAt (rimPoint T) p := continuous_rimPoint.continuousAt
  by_cases hm : ∃ i, rimPoint T p ∈ range (pageTunnel H G i)
  · obtain ⟨i, q, hq⟩ := hm
    have he := isOpenEmbedding_chart h.isTunnelCharts i
    have h0 := sq_add_sq_ne_zero h hp hq
    -- the map on the chart
    let g : M → M := fun x => pageTunnel H G i (foldFoot (invFun (pageTunnel H G i) x))
    have hg : ContinuousAt g (rimPoint T p) := by
      rw [← hq, ← he.continuousAt_iff]
      have e : g ∘ pageTunnel H G i = pageTunnel H G i ∘ foldFoot := funext fun q => by
        simp only [g, comp_apply, leftInverse_invFun (h.isTunnelCharts.1 i).2 q]
      rw [e]
      exact he.continuous.continuousAt.comp (continuousAt_foldFoot h0)
    refine (hg.comp hr).congr ?_
    filter_upwards [hr.eventually (he.isOpen_range.mem_nhds ⟨q, hq⟩)] with p' ⟨q', hq'⟩
    simp only [g, comp_apply, ← hq', leftInverse_invFun (h.isTunnelCharts.1 i).2 q']
    exact (foldFeet_pageTunnel h i (abs_eq_one_of_eq_rimPoint h hq')).symm
  · have hc : IsClosed (⋃ i, pageTunnel H G i '' closedFeet) := isClosed_iUnion_of_finite fun i =>
      (isCompact_closedFeet.image (continuous_chart h.isTunnelCharts i)).isClosed
    have hn : rimPoint T p ∉ ⋃ i, pageTunnel H G i '' closedFeet := fun hn => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hn
      exact hm ⟨i, image_subset_range _ _ hi⟩
    refine hr.congr ?_
    filter_upwards [hr.eventually (hc.isOpen_compl.mem_nhds hn)] with p' hp'
    exact (foldFeet_of_notMem hp').symm

/-- **The map is injective over the page and off the feet.** -/
theorem foldFeet_injective {p p' : ℝ × ℝ}
    (hp : rimPoint T p ∈ ⋃ i, pageTunnel H G i '' closedFeet → p.2 ∈ Ioo 0 π)
    (hp' : rimPoint T p' ∈ ⋃ i, pageTunnel H G i '' closedFeet → p'.2 ∈ Ioo 0 π)
    (he : foldFeet H G (rimPoint T p) = foldFeet H G (rimPoint T p')) :
    rimPoint T p = rimPoint T p' := by
  have hoff : ∀ {x}, x ∉ ⋃ i, range (pageTunnel H G i) → foldFeet H G x = x := fun hx =>
    foldFeet_of_notMem fun hn => hx (iUnion_mono (fun i => image_subset_range _ _) hn)
  have key : ∀ {p p' : ℝ × ℝ}, rimPoint T p ∈ ⋃ i, range (pageTunnel H G i) →
      foldFeet H G (rimPoint T p) = foldFeet H G (rimPoint T p') →
        rimPoint T p' ∈ ⋃ i, range (pageTunnel H G i) := fun {p p'} hm he => by
    by_contra hn
    obtain ⟨i, q, hq⟩ := mem_iUnion.1 hm
    rw [hoff hn, ← hq, foldFeet_pageTunnel h i (abs_eq_one_of_eq_rimPoint h hq)] at he
    exact hn (mem_iUnion.2 ⟨i, _, he⟩)
  by_cases hm : rimPoint T p ∈ ⋃ i, range (pageTunnel H G i)
  · obtain ⟨i, q, hq⟩ := mem_iUnion.1 hm
    obtain ⟨i', q', hq'⟩ := mem_iUnion.1 (key hm he)
    have h1 := abs_eq_one_of_eq_rimPoint h hq
    have h1' := abs_eq_one_of_eq_rimPoint h hq'
    rw [← hq, ← hq', foldFeet_pageTunnel h i h1, foldFeet_pageTunnel h i' h1'] at he
    obtain rfl : i = i' := by
      by_contra hne
      exact disjoint_left.1 (h.isTunnelCharts.2.1 hne) (mem_range_self _) ⟨_, he.symm⟩
    rw [← hq, ← hq', foldFoot_injective (sq_add_sq_ne_zero h hp hq) (sq_add_sq_ne_zero h hp' hq')
      h1 h1' ((h.isTunnelCharts.1 i).2 he)]
  · have hm' : rimPoint T p' ∉ ⋃ i, range (pageTunnel H G i) := fun hm' => hm (key hm' he.symm)
    rwa [hoff hm, hoff hm'] at he

/-- A point that is mapped to the side of a tunnel is in its foot. -/
theorem eq_of_foldFeet_eq {p : ℝ × ℝ}
    (hp : rimPoint T p ∈ ⋃ i, pageTunnel H G i '' closedFeet → p.2 ∈ Ioo 0 π) {i : Fin d} {z : ℝ}
    {u : Circle} (he : foldFeet H G (rimPoint T p) = pageTunnel H G i (sidePoint z u)) :
    ∃ k, ∃ r ∈ Ioc (0 : ℝ) 1, z = endHeight k * r ∧ rimPoint T p =
      pageTunnel H G i (WithLp.toLp 2 ![r * (u : ℂ).re, r * (u : ℂ).im, endHeight k]) := by
  have hm : rimPoint T p ∈ ⋃ i, range (pageTunnel H G i) := by
    by_contra hn
    rw [foldFeet_of_notMem fun hn' => hn (iUnion_mono (fun i => image_subset_range _ _) hn')] at he
    exact hn (mem_iUnion.2 ⟨i, _, he.symm⟩)
  obtain ⟨i', q, hq⟩ := mem_iUnion.1 hm
  have h1 := abs_eq_one_of_eq_rimPoint h hq
  rw [← hq, foldFeet_pageTunnel h i' h1] at he
  obtain rfl : i' = i := by
    by_contra hne
    exact disjoint_left.1 (h.isTunnelCharts.2.1 hne) (mem_range_self _) ⟨_, he.symm⟩
  obtain ⟨k, r, hr, hz, rfl⟩ := eq_of_foldFoot_eq (sq_add_sq_ne_zero h hp hq) h1
    ((h.isTunnelCharts.1 i').2 he)
  exact ⟨k, r, hr, hz, hq.symm⟩

/-- **The image lies on the surface of the tube with tunnels.** -/
theorem foldFeet_mem_frontier [T2Space M] {p : ℝ × ℝ}
    (hp : rimPoint T p ∈ ⋃ i, pageTunnel H G i '' closedFeet → p.2 ∈ Ioo 0 π) :
    foldFeet H G (rimPoint T p) ∈ frontier (tunnelBody T (pageTunnel H G)) := by
  by_cases hm : rimPoint T p ∈ ⋃ i, pageTunnel H G i '' closedFeet
  · obtain ⟨i, q, ⟨h2, h3⟩, hq⟩ := mem_iUnion.1 hm
    have h0 := sq_add_sq_ne_zero h hp hq
    have hr := footRadius_mem h0
    rw [← hq, foldFeet_pageTunnel h i h2, ← mem_preimage,
      preimage_frontier_tunnelBody h.isTunnelCharts]
    rcases h3.lt_or_eq with h3 | h3
    · obtain ⟨u, hu0, hu1⟩ := exists_polar q
      have h4 : √(q 0 ^ 2 + q 1 ^ 2) ∈ Ioo (0 : ℝ) 1 :=
        ⟨Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) h0.symm),
          (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])⟩
      rw [foldFoot_eq_sidePoint ⟨h4.1, h4.2.le⟩ u hu0 hu1 h2, tunnelSide_eq]
      refine Or.inl ⟨(_, u), ⟨abs_lt.1 ?_, mem_univ _⟩, rfl⟩
      rw [abs_mul, h2, mul_one, abs_of_pos h4.1]
      exact h4.2
    · rw [foldFoot_of_one_le h3.ge]
      exact Or.inr ⟨h2, fun h4 => h4.2.ne h3⟩
  · rw [foldFeet_of_notMem hm, frontier_tunnelBody h.isTunnelCharts]
    refine Or.inl ⟨T.apply_mem_boundaryTorus_iff.2 ⟨rfl, by rw [norm_neg, Circle.norm_coe]⟩,
      fun hf => ?_⟩
    obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hf
    exact hm (mem_iUnion.2 ⟨i, q, ⟨hq.1, hq.2.le⟩, e⟩)

/-- **The image lies over the page.** -/
theorem pageAngle_foldFeet {p : ℝ × ℝ} (hp : p.2 ∈ Ioo 0 π) :
    pageAngle θ (foldFeet H G (rimPoint T p)) ∈ Ioo 0 π := by
  by_cases hm : rimPoint T p ∈ ⋃ i, pageTunnel H G i '' closedFeet
  · obtain ⟨i, q, ⟨h2, h3⟩, hq⟩ := mem_iUnion.1 hm
    have hr := footRadius_mem (sq_add_sq_ne_zero h (fun _ => hp) hq)
    have h4 : 0 < q 0 := Real.arctan_pos.1 (hp.1.trans_eq
      (eq_of_pageTunnel_eq_rimPoint h ⟨by linarith [hp.1, Real.pi_pos], hp.2.le⟩ hq).1.symm)
    rw [← hq, foldFeet_pageTunnel h i h2, pageAngle_pageTunnel h]
    refine ⟨Real.arctan_pos.2 ?_, (Real.arctan_lt_pi_div_two _).trans (half_lt_self Real.pi_pos)⟩
    have h5 : 0 < √(sideSq (footRadius q)) / footRadius q :=
      div_pos (Real.sqrt_pos.2 (sideSq_pos (by
        rw [abs_of_pos hr.1]
        exact hr.2))) hr.1
    simpa [foldFoot] using mul_pos h5 h4
  · rwa [foldFeet_of_notMem hm, pageAngle_rimPoint h ⟨by linarith [hp.1, Real.pi_pos], hp.2.le⟩]

end Charts

end RefinedNotions.OpenBookClass

end
