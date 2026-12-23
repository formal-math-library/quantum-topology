/-
The base of the band of two components: the punctured disc less one more point.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.DiscBase
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.DistinctChart
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.SumGluing
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# The base of the band of two components

In the chart of `BallSum.exists_distinctChart` the band lies over the open unit disc less the
centre and one more point: near the centre lies the far part of the second solid torus, and near
the other point that of the first, by a Moebius map of the disc, and these two are apart.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.discMoebius`: the Moebius map.

## Main results

* `SeibergWitten.TorsionSide.BallCut.BallSum.exists_distinctBase`: the base.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

/-- The involution of the disc exchanging `0` and `d`. -/
def discMoebius (d : ℝ) (u : ℂ) : ℂ :=
  ((d : ℂ) - u) / (1 - (d : ℂ) * u)

theorem discMoebius_zero (d : ℝ) : discMoebius d 0 = d := by
  simp [discMoebius]

variable {d : ℝ} {u : ℂ}

theorem one_sub_mul_ne_zero (hd0 : 0 ≤ d) (hd1 : d < 1) (hu : ‖u‖ ≤ 1) :
    (1 : ℂ) - d * u ≠ 0 := fun h => by
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd0] at h1
  nlinarith [norm_nonneg u]

theorem hasDerivAt_discMoebius (h : (1 : ℂ) - d * u ≠ 0) :
    HasDerivAt (discMoebius d) (((d : ℂ) ^ 2 - 1) / (1 - d * u) ^ 2) u := by
  have h1 : HasDerivAt (fun z : ℂ => (d : ℂ) - z) (-1) u := (hasDerivAt_id u).const_sub _
  have h2 : HasDerivAt (fun z : ℂ => 1 - (d : ℂ) * z) (-(d : ℂ)) u := by
    simpa using ((hasDerivAt_id u).const_mul (d : ℂ)).const_sub (1 : ℂ)
  refine (h1.div h2 h).congr_deriv ?_
  ring

theorem sq_sub_one_ne_zero (hd0 : 0 ≤ d) (hd1 : d < 1) : ((d : ℂ) ^ 2 - 1) ≠ 0 := fun h => by
  have h1 : (d ^ 2 - 1 : ℝ) = 0 := by exact_mod_cast h
  nlinarith

/-- The map is smooth and its differential injective on the closed disc, and injective there. -/
theorem discMoebius_spec (hd0 : 0 ≤ d) (hd1 : d < 1) (hu : ‖u‖ ≤ 1) :
    ContDiffAt ℝ ∞ (discMoebius d) u ∧ Function.Injective (fderiv ℝ (discMoebius d) u) ∧
      (‖u‖ < 1 → ‖discMoebius d u‖ < 1) ∧
      ∀ v, ‖v‖ ≤ 1 → discMoebius d u = discMoebius d v → u = v := by
  have hne := one_sub_mul_ne_zero hd0 hd1 hu
  have hc : ContDiffAt ℂ ∞ (discMoebius d) u :=
    (contDiffAt_const.sub contDiffAt_id).div
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) hne
  refine ⟨hc.restrict_scalars ℝ, ?_, fun h1 => ?_, fun v hv e => ?_⟩
  · have h := (hasDerivAt_discMoebius hne).hasFDerivAt.restrictScalars ℝ
    rw [h.fderiv]
    intro x y e
    exact mul_right_cancel₀ (div_ne_zero (sq_sub_one_ne_zero hd0 hd1) (pow_ne_zero 2 hne))
      (show x * _ = y * _ by simpa [ContinuousLinearMap.smulRight_apply] using e)
  · rw [discMoebius, norm_div, div_lt_one (norm_pos_iff.2 hne), ← sq_lt_sq₀ (norm_nonneg _)
      (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have h2 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
    nlinarith [mul_pos (sub_pos.2 h2) (show 0 < 1 - d ^ 2 by nlinarith)]
  · have hne' := one_sub_mul_ne_zero hd0 hd1 hv
    rw [discMoebius, discMoebius, div_eq_div_iff hne hne'] at e
    exact mul_left_cancel₀ (sq_sub_one_ne_zero hd0 hd1) (by linear_combination e)

/-- The radius over the point `u` is at least `1` up to `√2 - 1`. -/
theorem one_le_norm_discFibre {p : Circle × ℂ} (h0 : p.2 ≠ 0) (h : ‖p.2‖ ≤ √2 - 1) :
    1 ≤ ‖(discFibre p).2‖ := by
  have hs : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hn := norm_pos_iff.2 h0
  have h1 : 0 ≤ 1 - ‖p.2‖ ^ 2 := by nlinarith
  rw [discFibre, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by positivity),
    le_div_iff₀ (by positivity)]
  have h2 : (‖p.2‖ + 1) ^ 2 ≤ 2 := by
    have h3 : ‖p.2‖ + 1 ≤ √2 := by linarith
    calc (‖p.2‖ + 1) ^ 2 ≤ √2 ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem coreRadius_sub_norm_le {v : ℂ} (hv : 1 ≤ ‖v‖) : coreRadius v - ‖v‖ ≤ √2 - 1 := by
  have h := coreRadius_sq v
  have h2 : (√2 - 1) ^ 2 + 2 * (√2 - 1) = 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  by_contra hc
  rw [not_le] at hc
  have hs : (0 : ℝ) ≤ √2 - 1 := by
    linarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 2 by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hv hs, coreRadius_sub_norm_pos v]

/-- The circle missing from the chart lies over the point `(1 - κ ^ 2) / (1 + κ ^ 2)`. -/
theorem discPoint_eq_iff_missing {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {q : Circle × ℂ}
    (hq : q.2 ≠ 0) :
    discPoint q = ((1 - κ ^ 2) / (1 + κ ^ 2) : ℝ) ↔
      (q.1 : ℂ).im = 0 ∧ ‖q.2‖ = κ ^ 2 * torusChartDen 0 1 q := by
  have hk : 0 < κ ^ 2 := by positivity
  have hk1 : κ ^ 2 < 1 := by nlinarith
  have hR := coreRadius_sq q.2
  have hR1 := one_le_coreRadius q.2
  have hn := norm_pos_iff.2 hq
  have hden : torusChartDen 0 1 q = coreRadius q.2 + (q.1 : ℂ).re := by
    rw [torusChartDen]
    ring
  have hpt : discPoint q = ((coreRadius q.2 - ‖q.2‖ : ℝ) : ℂ) * (q.1 : ℂ) := rfl
  rw [hden]
  constructor
  · intro e
    have hnorm := congrArg norm e
    rw [norm_discPoint, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))] at hnorm
    rw [hpt, hnorm] at e
    have hc : (((1 - κ ^ 2) / (1 + κ ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_pos (by linarith) (by linarith)).ne'
    have ha : (q.1 : ℂ) = 1 := mul_left_cancel₀ hc (by rw [e, mul_one])
    refine ⟨by rw [ha]; simp, ?_⟩
    rw [ha, Complex.one_re]
    rw [eq_div_iff (by linarith)] at hnorm
    nlinarith [hnorm]
  · rintro ⟨him, hr⟩
    have ha := re_sq_add_im_sq q.1
    rw [him] at ha
    rcases mul_self_eq_one_iff.1 (show (q.1 : ℂ).re * (q.1 : ℂ).re = 1 by nlinarith) with h1 | h1
    · rw [h1] at hr
      have hRv : coreRadius q.2 - ‖q.2‖ = (1 - κ ^ 2) / (1 + κ ^ 2) := by
        rw [eq_div_iff (by linarith)]
        nlinarith [mul_pos hk hk]
      rw [hpt, show (q.1 : ℂ) = 1 from Complex.ext h1 him, mul_one, hRv]
    · rw [h1] at hr
      nlinarith [mul_lt_mul_of_pos_right hk1 hn]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M} {L' : Link (𝓡 3) Y m}
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- **The base of the band of two components.**  The band is the circle times the punctured disc
less the point `d`: the far part of the second solid torus lies around `0`, that of the first
around `d`, by the Moebius map, apart from it, and the joined component at the rim. -/
theorem BallSum.exists_distinctBase (S : BallSum T o L' oY) (hne : S.comp 0 ≠ S.comp 1) :
    ∃ (K : Circle × ℂ → Y) (J : Circle × ℂ → Y) (Ω : Set (Circle × ℂ)) (d : ℝ),
      0 < d ∧ d < 1 ∧
      (∀ p : Circle × ℂ, p.2 ≠ 0 → ‖p.2‖ < 1 → p.2 ≠ (d : ℂ) →
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ K p) ∧
      InjOn K {p | p.2 ≠ 0 ∧ ‖p.2‖ < 1 ∧ p.2 ≠ (d : ℂ)} ∧
      K '' {p | p.2 ≠ 0 ∧ ‖p.2‖ < 1 ∧ p.2 ≠ (d : ℂ)} = S.toFun '' S.band ∧
      (∀ x : ℂ, ‖x‖ ≤ √2 - 1 → √2 - 1 < ‖discMoebius d x‖) ∧
      (∀ (a : Circle) (w : ℂ), 1 ≤ ‖w‖ →
        S.toFun (tubeMap T (S.comp 1) (S.base 1) (a, w)) =
            K (Pants.direction w, discPoint (a, w)) ∧
          S.toFun (tubeMap T (S.comp 0) (S.base 0) (a, w)) =
            K (Pants.direction w, discMoebius d (discPoint (a, w)))) ∧
      IsOpen Ω ∧ (∀ a : Circle, (a, (0 : ℂ)) ∈ Ω) ∧
      (∀ q ∈ Ω, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ J q) ∧ InjOn J Ω ∧
      (∀ a : Circle, J (a, 0) ∈ L'.carrier ∧
        J (a, 0) ∈ S.toFun '' ((⋃ k, range (T (S.comp k))) \ S.openBalls)) ∧
      S.toFun '' (((⋃ k, range (T (S.comp k))) ∩ L₀.carrier) \ S.openBalls) ⊆
        range (fun a : Circle => J (a, 0)) ∧
      ∀ q : Circle × ℂ, q.2 ≠ 0 → J q = K (Pants.direction q.2, discPoint q) := by
  obtain ⟨J, Ω, κ, hκ, hκ1, hΩ, hΩiff, hloc, hinj, himg, hcore, hcover, hend1, hend0⟩ :=
    S.exists_distinctChart hne
  have hk2 : 0 < κ ^ 2 := by positivity
  have hk1 : κ ^ 2 < 1 := by nlinarith
  set d := (1 - κ ^ 2) / (1 + κ ^ 2) with hddef
  have hd0 : 0 < d := div_pos (by linarith) (by linarith)
  have hd1 : d < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hΩp : ∀ p : Circle × ℂ, p.2 ≠ 0 → ‖p.2‖ < 1 → (discFibre p ∈ Ω ↔ p.2 ≠ (d : ℂ)) := by
    intro p h0 h1
    have hv : (discFibre p).2 ≠ 0 := discChart.map_source ⟨h0, h1⟩
    have hpt : discPoint (discFibre p) = p.2 := congrArg Prod.snd (discChart.left_inv ⟨h0, h1⟩)
    rw [hΩiff, hddef, ← hpt, ne_eq, ← not_iff_not, not_not, not_not,
      discPoint_eq_iff_missing hκ hκ1 hv]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hv⟩⟩
  have hK : ∀ q : Circle × ℂ, q.2 ≠ 0 →
      J q = J (discFibre (Pants.direction q.2, discPoint q)) := fun q hq => by
    rw [discFibre_discPoint hq]
  have hμ : ∀ (a : Circle) (w : ℂ) (q : Circle × ℂ),
      discPoint q * (1 + κ ^ 2 - (1 - κ ^ 2) * discPoint (a, w)) =
        (1 - κ ^ 2 : ℂ) - (1 + κ ^ 2) * discPoint (a, w) → w ≠ 0 →
      discPoint q = discMoebius d (discPoint (a, w)) := by
    intro a w q h hw
    have hne := one_sub_mul_ne_zero hd0.le hd1 (norm_discPoint_lt_one (q := (a, w)) hw).le
    rw [discMoebius, eq_div_iff hne]
    have hk : (1 : ℂ) + (κ : ℂ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < 1 + κ ^ 2 := by positivity
      exact_mod_cast this.ne'
    rw [hddef]
    push_cast
    field_simp
    linear_combination h
  refine ⟨fun p => J (discFibre p), J, Ω, d, hd0, hd1, fun p h0 h1 h2 => ?_, ?_, ?_, ?_,
    fun a w hw => ?_, hΩ, fun a => (hcore a).1, hloc, hinj, fun a => (hcore a).2, hcover, hK⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) Y
      (PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ discChart
        (show p ∈ discChart.source from ⟨h0, h1⟩))
      (hloc _ ((hΩp p h0 h1).2 h2))
  · rintro p ⟨h0, h1, h2⟩ p' ⟨h0', h1', h2'⟩ e
    exact discChart.injOn (show p ∈ discChart.source from ⟨h0, h1⟩)
      (show p' ∈ discChart.source from ⟨h0', h1'⟩)
      (hinj ((hΩp p h0 h1).2 h2) ((hΩp p' h0' h1').2 h2') e)
  · rw [← himg]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨h0, h1, h2⟩, rfl⟩
      exact ⟨_, ⟨(hΩp p h0 h1).2 h2, discChart.map_source ⟨h0, h1⟩⟩, rfl⟩
    · rintro _ ⟨q, ⟨hq, hv⟩, rfl⟩
      have hu := discPoint_ne_zero q
      have hu1 := norm_discPoint_lt_one hv
      exact ⟨(Pants.direction q.2, discPoint q), ⟨hu, hu1,
        (hΩp _ hu hu1).1 (by rw [discFibre_discPoint hv]; exact hq)⟩, (hK q hv).symm⟩
  · -- the far parts of the two solid tori are apart
    intro x hx
    by_contra hle
    rw [not_lt] at hle
    have hs : √2 - 1 < 1 := by
      linarith [(Real.sqrt_lt' (show (0 : ℝ) < 2 by norm_num)).2 (show (2 : ℝ) < 2 ^ 2 by norm_num)]
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [discMoebius_zero] at hle
      have hdc : ((1 : Circle), (d : ℂ)).2 ≠ 0 := Complex.ofReal_ne_zero.2 hd0.ne'
      have hnd : ‖(d : ℂ)‖ < 1 := hle.trans_lt hs
      refine (hΩp ((1 : Circle), (d : ℂ)) hdc hnd).1 ?_ rfl
      have h := one_le_norm_discFibre (p := ((1 : Circle), (d : ℂ))) hdc hle
      exact (hend1 (discFibre (1, (d : ℂ))).1 _ h).1
    obtain ⟨q, hq, hJq, ⟨k, hk, hqk⟩, hrel⟩ := hend0 (discFibre (1, x)).1 (discFibre (1, x)).2
      (one_le_norm_discFibre (p := ((1 : Circle), x)) hx0 hx)
    have hw1 : 1 ≤ ‖(discFibre ((1 : Circle), x)).2‖ :=
      one_le_norm_discFibre (p := ((1 : Circle), x)) hx0 hx
    have hw0 : (discFibre ((1 : Circle), x)).2 ≠ 0 := norm_pos_iff.1 (by linarith)
    have hx' : discPoint (discFibre ((1 : Circle), x)) = x :=
      congrArg Prod.snd (discChart.left_inv ⟨hx0, hx.trans_lt hs⟩)
    have hu := hμ _ _ q hrel hw0
    rw [show ((discFibre ((1 : Circle), x)).1, (discFibre ((1 : Circle), x)).2) =
      discFibre ((1 : Circle), x) from rfl, hx'] at hu
    have hv : q.2 ≠ 0 := by
      rw [hqk]
      exact smul_ne_zero hk.ne' hw0
    have h1 : 1 ≤ ‖q.2‖ := by
      have h := one_le_norm_discFibre (p := (Pants.direction q.2, discPoint q))
        (discPoint_ne_zero q) (hu ▸ hle)
      rwa [discFibre_discPoint hv] at h
    have he := (hend1 q.1 q.2 h1).2
    rw [show ((q.1, q.2) : Circle × ℂ) = q from rfl, hJq] at he
    have hdom : ∀ (k : Fin 2) (p : Circle × ℂ), 1 ≤ ‖p.2‖ →
        tubeMap T (S.comp k) (S.base k) p ∈ (ballChart T (S.comp 0) (S.base 0) S.size ''
          {X | sizeSq X ≤ 1} ∪
          ballChart T (S.comp 1) (S.base 1) S.size '' {X | sizeSq X < 1})ᶜ := fun k p hp => by
      refine S.outside_subset_domain ?_
      obtain ⟨⟨t, w⟩, e⟩ := (range_tubeMap T (S.comp k) (S.base k)).le ⟨p, rfl⟩
      rw [← e]
      refine S.mem_outside_of_one_le _ _ ?_
      rw [show w = p.2 from (T.injective e).2.1]
      exact hp
    exact hne (comp_eq_of_tubeMap_eq T (S.injOn (hdom 0 _ hw1) (hdom 1 q h1) he))
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨q, hq, hJq, ⟨k, hk, hqk⟩, hrel⟩ := hend0 a w hw
    have hv : q.2 ≠ 0 := by
      rw [hqk]
      exact smul_ne_zero hk.ne' hw0
    have hdir : Pants.direction q.2 = Pants.direction w := by
      conv_lhs => rw [hqk, ← Pants.norm_smul_direction w, smul_smul]
      exact Pants.direction_smul (mul_pos hk (norm_pos_iff.2 hw0)) _
    refine ⟨(hend1 a w hw).2.symm.trans (hK (a, w) hw0), hJq.symm.trans ?_⟩
    show J q = J (discFibre (Pants.direction w, _))
    rw [hK q hv, hdir, hμ a w q hrel hw0]

end SeibergWitten.TorsionSide.BallCut

end
