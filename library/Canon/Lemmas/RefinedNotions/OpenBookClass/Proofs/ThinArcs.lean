/-
Disjoint arcs over the tunnels on the surface of a tube, close to the page.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.FoldedFeet
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinLegs

/-!
# Thin arcs

Over every tunnel in a page an arc crosses the belt of the tunnel and leads from both feet to a
place beside a meridian.  All this happens close to the page and to the upper halves of the belts:
the arcs pass other tunnels near their belts.

## Main definitions

* `RefinedNotions.OpenBookClass.thinArc`: the arcs.

## Main results

* `RefinedNotions.OpenBookClass.thinArc_injective`: they are embedded and disjoint.
-/

open Set Function Topology FarFloer.LensSpace Manifold3
open FloerAnalysis.Surgery hiding endHeight
open FurtherProofs.ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M} {b δ R : ℝ} {a : Fin d × Bool → ℝ → ℝ} {g : Fin d → ℝ → ℝ}

/-- The arc over the tunnel `j`: across the middle, and from there down the legs. -/
def thinArc (T : Knot.Tube K) (H : ℝ → M ≃ₜ M) (G : Fin d → ℝ × ℝ → M) (b δ R : ℝ)
    (a : Fin d × Bool → ℝ → ℝ) (g : Fin d → ℝ → ℝ) (j : Fin d) (t : ℝ) : M :=
  if |t| ≤ 1 then pageTunnel H G j (sidePoint (R * t) (Circle.exp (g j t)))
  else foldFeet H G (rimPoint T (thinLeg b δ R a g (j, decide (0 < t)) |t|))

variable (h : IsPageTunnels θ H T G)
  (ha : ∀ (k : Fin d × Bool) x, G k.1 (x, endHeight k.2) = rimPoint T (a k x, 0))
include h ha

/-- A point of a foot in the coordinates of the torus. -/
theorem rimPoint_arctan (k : Fin d × Bool) (x z : ℝ) : rimPoint T (a k x, Real.arctan z) =
    pageTunnel H G k.1 (WithLp.toLp 2 ![z, x, endHeight k.2]) := by
  simp only [pageTunnel, Matrix.cons_val]
  rw [ha, rimPoint, rimPoint, h.turn_tube _ _ _ (by simp)]
  simp

variable (hD : IsLegData b δ R a g)
include hD

/-- **The arc is the folded leg.** -/
theorem thinArc_eq (k : Fin d × Bool) {y : ℝ} (hy : 0 < y) :
    thinArc T H G b δ R a g k.1 (endHeight k.2 * y) =
      foldFeet H G (rimPoint T (thinLeg b δ R a g k y)) := by
  have hk : |endHeight k.2| = 1 := by cases k.2 <;> simp [endHeight]
  have habs : |endHeight k.2 * y| = y := by rw [abs_mul, hk, one_mul, abs_of_pos hy]
  have hdec : decide (0 < endHeight k.2 * y) = k.2 := by
    cases k.2 <;> simp [endHeight, hy, hy.le]
  rw [thinArc, habs]
  split_ifs with h1
  · have h2 : R * y ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hD.radius_mem.1 hy,
      mul_le_one₀ hD.radius_mem.2 hy.le h1⟩
    have h3 : thinLeg b δ R a g k y = footPoint R a g k y := by
      rcases thinLeg_cases (b := b) (δ := δ) (R := R) (a := a) (g := g) (k := k)
        ⟨hy.le, h1.trans (by norm_num)⟩ with ⟨-, e⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [e, absurd h1 h.not_ge, absurd (one_lt_two.trans h) h1.not_gt]
    rw [h3, footPoint, rimPoint_arctan h ha, foldFeet_pageTunnel h k.1 (by simpa using hk),
      foldFoot_eq_sidePoint h2 (Circle.exp (g k.1 (endHeight k.2 * y))) (by simp) (by simp)
        (by simpa using hk)]
    congr 2
    simp only [Matrix.cons_val]
    ring
  · rw [hdec]

variable (hfeet : ∀ p : ℝ × ℝ, |p.1 - b| ≤ 2 * δ →
  rimPoint T p ∉ ⋃ i, pageTunnel H G i '' closedFeet)
include hfeet

omit h ha in
/-- Legs are over the page where they meet feet. -/
theorem snd_thinLeg_mem (k : Fin d × Bool) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 3)
    (hm : rimPoint T (thinLeg b δ R a g k y) ∈ ⋃ i, pageTunnel H G i '' closedFeet) :
    (thinLeg b δ R a g k y).2 ∈ Ioo 0 π := by
  rcases hy.2.lt_or_eq with h1 | rfl
  · have h2 := hD.thinLeg_snd_mem (k := k) ⟨hy.1, h1⟩
    exact ⟨h2.1, h2.2.trans (half_lt_self Real.pi_pos)⟩
  · have h1 := hD.hairpinEnd_mem k
    rw [IsLegData.thinLeg_three] at hm
    exact absurd hm (hfeet _ (abs_le.2 ⟨by simp only; linarith [h1.1, hD.pos],
      by simp only; linarith [h1.2, hD.pos]⟩))

/-- The arcs are continuous. -/
theorem continuousOn_thinArc [T2Space M] (j : Fin d) :
    ContinuousOn (thinArc T H G b δ R a g j) (Icc (-3) 3) := by
  have h1 : ContinuousOn (thinArc T H G b δ R a g j) (Icc (-1) 1) := by
    have h0 : Continuous fun t : ℝ => sidePoint (R * t) (Circle.exp (g j t)) :=
      continuous_sidePoint.comp (f := fun t : ℝ => (R * t, Circle.exp (g j t)))
        ((by fun_prop : Continuous fun t : ℝ => R * t).prodMk
          (Circle.exp.continuous.comp (hD.continuous_angle j)))
    have h2 : Continuous fun t : ℝ => pageTunnel H G j (sidePoint (R * t) (Circle.exp (g j t))) :=
      (isOpenEmbedding_chart h.isTunnelCharts j).continuous.comp h0
    refine h2.continuousOn.congr fun t ht => ?_
    rw [thinArc, if_pos (abs_le.2 ht)]
  have hk : ∀ k, endHeight k * endHeight k = 1 := fun k => by cases k <;> simp [endHeight]
  have h3 : ∀ k, ContinuousOn (thinArc T H G b δ R a g j)
      {t | endHeight k * t ∈ Icc (1 : ℝ) 3} := fun k => by
    have h4 : ContinuousOn (fun t : ℝ => foldFeet H G (rimPoint T (thinLeg b δ R a g (j, k)
        (endHeight k * t)))) {t | endHeight k * t ∈ Icc (1 : ℝ) 3} := fun t ht =>
      (ContinuousAt.comp (g := fun p => foldFeet H G (rimPoint T p))
        (f := fun t => thinLeg b δ R a g (j, k) (endHeight k * t))
        (continuousAt_foldFeet h (snd_thinLeg_mem hD hfeet (j, k) ⟨one_pos.trans_le ht.1, ht.2⟩))
          ((hD.continuous_thinLeg (j, k)).comp (by fun_prop)).continuousAt).continuousWithinAt
    refine h4.congr fun t ht => ?_
    have h5 := thinArc_eq h ha hD (j, k) (one_pos.trans_le ht.1)
    rwa [← mul_assoc, hk, one_mul] at h5
  have hcl : ∀ k, IsClosed {t : ℝ | endHeight k * t ∈ Icc (1 : ℝ) 3} := fun k =>
    isClosed_Icc.preimage (by fun_prop)
  refine ((h1.union_of_isClosed (h3 true) isClosed_Icc (hcl true)).union_of_isClosed (h3 false)
    (isClosed_Icc.union (hcl true)) (hcl false)).mono fun t ht => ?_
  simp only [endHeight, mem_union, mem_Icc, mem_ofPred_eq]
  rcases le_total t 1 with h7 | h7
  · rcases le_total (-1) t with h8 | h8
    · exact Or.inl (Or.inl ⟨h8, h7⟩)
    · exact Or.inr (by simp; exact ⟨le_neg.2 h8, by linarith [ht.1]⟩)
  · exact Or.inl (Or.inr (by simpa using ⟨h7, ht.2⟩))

omit h ha hD hfeet [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Numbers off zero as points of halves. -/
theorem exists_endHeight_mul {t : ℝ} (ht : t ≠ 0) (ht3 : t ∈ Icc (-3 : ℝ) 3) :
    ∃ k, ∃ y ∈ Ioc (0 : ℝ) 3, t = endHeight k * y := by
  rcases lt_or_gt_of_ne ht with h | h
  exacts [⟨false, -t, ⟨neg_pos.2 h, neg_le.1 ht3.1⟩, by simp [endHeight]⟩,
    ⟨true, t, ⟨h, ht3.2⟩, by simp [endHeight]⟩]

/-- **The arcs stay close to the page and to the belts**: their points are on the torus at a small
height or on the sides of tunnels near the page. -/
theorem thinArc_cases (j : Fin d) {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) :
    (∃ p : ℝ × ℝ, p.1 ∈ Ioo b (b + 2 * π - 2 * δ) ∧ p.2 ∈ Ico 0 (π / 2) ∧ p.2 ≤ R ∧
      (p.2 = 0 → p.1 < b + δ) ∧ thinArc T H G b δ R a g j t = rimPoint T p) ∨
    ∃ i z s, |z| < 1 ∧ |s| < π / 2 ∧ |z| * Real.cos s ≤ R ∧
      thinArc T H G b δ R a g j t = pageTunnel H G i (sidePoint z (Circle.exp s)) := by
  rcases eq_or_ne t 0 with rfl | h0
  · exact Or.inr ⟨j, 0, g j 0, by simp, hD.abs_lt j 0 (by simp), by simpa using hD.radius_mem.1.le,
      by rw [thinArc, if_pos (by simp), mul_zero]⟩
  obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_mul h0 ht
  have hfeet' := snd_thinLeg_mem hD hfeet (j, k) hy
  obtain ⟨h1, ⟨x, hx, h2⟩, h3, h4⟩ := hD.thinLeg_mem (k := (j, k)) (Ioc_subset_Icc_self hy)
  have hE := hD.hairpinEnd_mem (j, k)
  have hend : (thinLeg b δ R a g (j, k) y).2 = 0 → (thinLeg b δ R a g (j, k) y).1 < b + δ :=
    fun h5 => by
      obtain rfl : y = 3 := by
        by_contra hne
        exact (hD.thinLeg_snd_mem (k := (j, k)) ⟨hy.1, lt_of_le_of_ne hy.2 hne⟩).1.ne' h5
      rw [IsLegData.thinLeg_three]
      exact hE.2
  obtain ⟨p, hp⟩ : ∃ p, p = thinLeg b δ R a g (j, k) y := ⟨_, rfl⟩
  rw [← hp] at hfeet' h1 h2 h3 h4 hend
  have h5 : p.2 ≤ Real.arctan R := h3.trans (Real.arctan_strictMono.monotone (by
    rw [mul_one]
    exact mul_le_of_le_one_right hD.radius_mem.1.le (Real.cos_le_one _)))
  have h6 : p.2 ∈ Ico 0 (π / 2) := ⟨h4, h5.trans_lt (Real.arctan_lt_pi_div_two _)⟩
  rw [thinArc_eq h ha hD (j, k) hy.1, ← hp]
  by_cases hm : ∃ i q, pageTunnel H G i q = rimPoint T p ∧ q 0 ^ 2 + q 1 ^ 2 < 1
  · obtain ⟨i, q, hq, hq1⟩ := hm
    have h7 := abs_eq_one_of_eq_rimPoint h hq
    have h8 := sq_add_sq_ne_zero h hfeet' hq
    have h9 := (eq_of_pageTunnel_eq_rimPoint h ⟨by linarith [Real.pi_pos], by linarith [h6.2,
      Real.pi_pos]⟩ hq).1
    have hq0 : 0 < q 0 := by
      rw [← Real.arctan_pos, h9]
      exact (hfeet' (hq ▸ mem_iUnion.2 ⟨i, q, ⟨h7, hq1.le⟩, rfl⟩)).1
    have hr : √(q 0 ^ 2 + q 1 ^ 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) h8.symm),
        (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])⟩
    obtain ⟨u, hu0, hu1⟩ := exists_polar q
    have hu : 0 < (u : ℂ).re := by
      rw [hu0] at hq0
      exact (mul_pos_iff_of_pos_left hr.1).1 hq0
    have hcos : Real.cos (Complex.arg (u : ℂ)) = (u : ℂ).re := by
      rw [Complex.cos_arg (Circle.coe_ne_zero u), Circle.norm_coe, div_one]
    refine Or.inr ⟨i, √(q 0 ^ 2 + q 1 ^ 2) * q 2, Complex.arg (u : ℂ), ?_,
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hu), ?_, ?_⟩
    · rw [abs_mul, h7, mul_one, abs_of_pos hr.1]
      exact hr.2
    · rw [abs_mul, h7, mul_one, abs_of_pos hr.1, hcos, ← hu0, ← Real.arctan_le_arctan_iff, h9]
      exact h5
    · rw [← hq, foldFeet_pageTunnel h i h7, Circle.exp_arg,
        foldFoot_eq_sidePoint ⟨hr.1, hr.2.le⟩ u hu0 hu1 h7]
  · push Not at hm
    refine Or.inl ⟨p, ⟨hE.1.trans_le h1, h2.trans_lt (hD.mem _ x hx).2⟩, h6,
      h5.trans ?_, hend, ?_⟩
    · exact ((Real.lt_tan (Real.arctan_pos.2 hD.radius_mem.1)
        (Real.arctan_lt_pi_div_two R)).trans_eq (Real.tan_arctan R)).le
    by_cases hn : rimPoint T p ∈ ⋃ i, pageTunnel H G i '' closedFeet
    · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hn
      rw [← e, foldFeet_pageTunnel h i hq.1, foldFoot_of_one_le (hm i q e)]
    · exact foldFeet_of_notMem hn

/-- **The arcs are embedded and disjoint.** -/
theorem thinArc_injective {i j : Fin d} {t t' : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (ht' : t' ∈ Icc (-3 : ℝ) 3)
    (he : thinArc T H G b δ R a g i t = thinArc T H G b δ R a g j t') : i = j ∧ t = t' := by
  have hmid : ∀ i, thinArc T H G b δ R a g i 0 =
      pageTunnel H G i (sidePoint 0 (Circle.exp (g i 0))) := fun i => by
    rw [thinArc, if_pos (by simp), mul_zero]
  have key : ∀ {i j t'}, t' ≠ 0 → t' ∈ Icc (-3 : ℝ) 3 →
      thinArc T H G b δ R a g i 0 ≠ thinArc T H G b δ R a g j t' := fun {i j t'} h0 ht' he => by
    obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_mul h0 ht'
    rw [hmid, thinArc_eq h ha hD (j, k) hy.1] at he
    obtain ⟨k', r, hr, h1, -⟩ := eq_of_foldFeet_eq h (snd_thinLeg_mem hD hfeet (j, k) hy) he.symm
    exact mul_ne_zero (by cases k' <;> simp [endHeight]) hr.1.ne' h1.symm
  rcases eq_or_ne t 0 with rfl | h0 <;> rcases eq_or_ne t' 0 with rfl | h0'
  · rw [hmid, hmid] at he
    refine ⟨by_contra fun hne => ?_, rfl⟩
    exact disjoint_left.1 (h.isTunnelCharts.2.1 hne) (mem_range_self _) ⟨_, he.symm⟩
  · exact absurd he (key h0' ht')
  · exact absurd he.symm (key h0 ht)
  · obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_mul h0 ht
    obtain ⟨k', y', hy', rfl⟩ := exists_endHeight_mul h0' ht'
    rw [thinArc_eq h ha hD (i, k) hy.1, thinArc_eq h ha hD (j, k') hy'.1] at he
    have h1 := foldFeet_injective h (snd_thinLeg_mem hD hfeet (i, k) hy)
      (snd_thinLeg_mem hD hfeet (j, k') hy') he
    have h2 : ∀ (k : Fin d × Bool), ∀ y ∈ Ioc (0 : ℝ) 3,
        (thinLeg b δ R a g k y).1 ∈ Ico b (b + 2 * π) ∧
          (thinLeg b δ R a g k y).2 ∈ Ioc (-π) π := fun k y hy => by
      obtain ⟨h3, ⟨x, hx, h4⟩, h5, h6⟩ := hD.thinLeg_mem (k := k) (Ioc_subset_Icc_self hy)
      have h7 := Real.arctan_lt_pi_div_two (R * 1 * Real.cos (g k.1 (endHeight k.2 * 1)))
      exact ⟨⟨(hD.hairpinEnd_mem k).1.le.trans h3, by linarith [(hD.mem k x hx).2, hD.pos]⟩,
        by linarith [Real.pi_pos], h5.trans (h7.le.trans (half_le_self Real.pi_pos.le))⟩
    have h3 := rimPoint_injective (h2 (i, k) y hy).1 (h2 (j, k') y' hy').1 (h2 (i, k) y hy).2
      (h2 (j, k') y' hy').2 h1
    obtain ⟨h4, rfl⟩ := hD.thinLeg_injective hy hy' h3
    rw [Prod.mk.injEq] at h4
    exact ⟨h4.1, by rw [h4.2]⟩

/-- **The points of the arcs on the side of a tunnel**: those of its own arc near the middle and the
legs that pass over one of its feet. -/
theorem eq_or_of_thinArc_eq {i j : Fin d} {t z : ℝ} {u : Circle} (ht : t ∈ Icc (-3 : ℝ) 3)
    (he : thinArc T H G b δ R a g i t = pageTunnel H G j (sidePoint z u)) :
    (i = j ∧ |t| ≤ 1 ∧ z = R * t ∧ u = Circle.exp (g i t)) ∨
      ∃ k k', 1 < endHeight k * t ∧ ∃ r ∈ Ioc (0 : ℝ) 1, z = endHeight k' * r ∧
        r * (u : ℂ).re = R * Real.cos (g i (endHeight k)) ∧
          a (j, k') (r * (u : ℂ).im) ≤ a (i, k) (R * Real.sin (g i (endHeight k))) := by
  rcases le_or_gt |t| 1 with h1 | h1
  · rw [thinArc, if_pos h1] at he
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (h.isTunnelCharts.2.1 hne) (mem_range_self _) ⟨_, he.symm⟩
    have h2 := sidePoint_injective (by
      rw [abs_mul, abs_of_pos hD.radius_mem.1]
      exact mul_le_one₀ hD.radius_mem.2 (abs_nonneg t) h1) ((h.isTunnelCharts.1 i).2 he)
    exact Or.inl ⟨rfl, h1, h2.1.symm, h2.2.symm⟩
  · obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_mul (by
      rintro rfl
      norm_num at h1) ht
    have hk : endHeight k * endHeight k = 1 := by cases k <;> simp [endHeight]
    have hk1 : |endHeight k| = 1 := by cases k <;> simp [endHeight]
    rw [abs_mul, hk1, one_mul, abs_of_pos hy.1] at h1
    rw [thinArc_eq h ha hD (i, k) hy.1] at he
    obtain ⟨k', r, hr, hz, e⟩ := eq_of_foldFeet_eq h (snd_thinLeg_mem hD hfeet (i, k) hy) he
    refine Or.inr ⟨k, k', by rwa [← mul_assoc, hk, one_mul], r, hr, hz, ?_⟩
    obtain ⟨h2, ⟨x, hx, h3⟩, h4, h5⟩ := hD.thinLeg_mem (k := (i, k)) (Ioc_subset_Icc_self hy)
    have h6 := Real.arctan_lt_pi_div_two (R * 1 * Real.cos (g i (endHeight k * 1)))
    have h7 : (thinLeg b δ R a g (i, k) y).2 ∈ Ioc (-π) π :=
      ⟨by linarith [Real.pi_pos], h4.trans (h6.le.trans (half_le_self Real.pi_pos.le))⟩
    obtain ⟨h8, h9⟩ := eq_of_pageTunnel_eq_rimPoint h h7 e.symm
    have hE := hD.hairpinEnd_mem (i, k)
    have him : r * (u : ℂ).im ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_mul, abs_of_pos hr.1]
      exact mul_le_one₀ hr.2 (abs_nonneg _)
        ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe u))
    have h10 := hD.mem (j, k') _ him
    simp only [Matrix.cons_val] at h8 h9
    rw [ha (j, k')] at h9
    have h11 : a (j, k') (r * (u : ℂ).im) = (thinLeg b δ R a g (i, k) y).1 :=
      congrArg Prod.fst (rimPoint_injective (b := b) (p := (_, 0)) (p' := (_, 0))
        ⟨by linarith [h10.1, hD.pos], by linarith [h10.2, hD.pos]⟩
        ⟨hE.1.le.trans h2, by linarith [(hD.mem (i, k) x hx).2, hD.pos]⟩
        ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos.le⟩ ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos.le⟩ h9)
    rcases thinLeg_cases (b := b) (δ := δ) (R := R) (a := a) (g := g) (k := (i, k))
      (Ioc_subset_Icc_self hy) with ⟨h12, -⟩ | ⟨h12, h13, e'⟩ | ⟨h12, e'⟩
    · exact absurd h12 h1.not_ge
    · have hc := hD.mem (i, k) _ (hD.mul_sin_mem (i, k) (y := 1) (by simp))
      rw [e'] at h8 h11
      have h14 := Real.arctan_injective h8
      rw [mul_one, mul_one] at h14 hc
      refine ⟨h14, h11.trans_le ?_⟩
      simp only [footPoint, mul_one]
      nlinarith [hE.2, hc.1, hD.pos]
    · rw [e'] at h11
      simp only at h11
      linarith [hE.2, h10.1, hD.pos]

/-- The arcs lie on the surface of the tube with tunnels. -/
theorem thinArc_mem_frontier [T2Space M] (j : Fin d) {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) :
    thinArc T H G b δ R a g j t ∈ frontier (tunnelBody T (pageTunnel H G)) := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [thinArc, if_pos (by simp), mul_zero, ← mem_preimage,
      preimage_frontier_tunnelBody h.isTunnelCharts, tunnelSide_eq]
    exact Or.inl ⟨(0, _), ⟨by simp, mem_univ _⟩, rfl⟩
  · obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_mul h0 ht
    rw [thinArc_eq h ha hD (j, k) hy.1]
    exact foldFeet_mem_frontier h (snd_thinLeg_mem hD hfeet (j, k) hy)

/-- The arcs lie over the page up to their ends. -/
theorem pageAngle_thinArc (j : Fin d) :
    (∀ t ∈ Ioo (-3 : ℝ) 3, pageAngle θ (thinArc T H G b δ R a g j t) ∈ Ioo 0 π) ∧
      ∀ t : ℝ, |t| = 3 → pageAngle θ (thinArc T H G b δ R a g j t) = 0 := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases eq_or_ne t 0 with rfl | h0
    · rw [thinArc, if_pos (by simp), mul_zero, pageAngle_pageTunnel h]
      refine ⟨Real.arctan_pos.2 ?_, (Real.arctan_lt_pi_div_two _).trans (half_lt_self Real.pi_pos)⟩
      have h1 := _root_.abs_lt.1 (hD.abs_lt j 0 (by simp))
      have h2 : 0 < √(sideSq 0) := Real.sqrt_pos.2 (sideSq_pos (by simp))
      simpa [sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using
        mul_pos h2 (Real.cos_pos_of_mem_Ioo h1)
    · obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_mul h0 (Ioo_subset_Icc_self ht)
      have hy3 : y < 3 := by
        cases k
        exacts [by linarith [show -3 < -1 * y from ht.1], by linarith [show 1 * y < 3 from ht.2]]
      have h1 := hD.thinLeg_snd_mem (k := (j, k)) ⟨hy.1, hy3⟩
      rw [thinArc_eq h ha hD (j, k) hy.1]
      exact pageAngle_foldFeet h ⟨h1.1, h1.2.trans (half_lt_self Real.pi_pos)⟩
  · obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_mul (t := t) (by
      rintro rfl
      norm_num at ht) (abs_le.1 ht.le)
    have hk : |endHeight k| = 1 := by cases k <;> simp [endHeight]
    obtain rfl : y = 3 := by rwa [abs_mul, hk, one_mul, abs_of_pos hy.1] at ht
    have h1 := hD.hairpinEnd_mem (j, k)
    rw [thinArc_eq h ha hD (j, k) hy.1, IsLegData.thinLeg_three, foldFeet_of_notMem
      (hfeet _ (abs_le.2 ⟨by simp only; linarith [h1.1, hD.pos],
        by simp only; linarith [h1.2, hD.pos]⟩)), pageAngle_rimPoint h
          ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos.le⟩]

end RefinedNotions.OpenBookClass

end
