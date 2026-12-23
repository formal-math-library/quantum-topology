/-
Perturbations at reducible connections are controlled by the curvature.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallReducible
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.BackwardUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.InstantonFloer.Closed.ChernSimonsGauge
import Canon.Lemmas.InstantonFloer.Closed.DegreeInteger

/-!
# Perturbations at reducible connections

A reducible connection `B` has a parallel imaginary unit `n` and curvature `f n`, with `f` free
of divergence, as the Chern-Simons functional is constant under the rotations about `n`.  So
`f = curl t` with `t` bounded by `f` in square mean and `B - t n` is flat and reducible, hence
gauge trivial.  By invariance the gradient of a perturbation and its change from the trivial
connection are then controlled by the curvature of `B`.

## Main results

* `FarTopology.InstantonClosed.exists_trivial_add_parallel`: the coclosed form along the unit.
* `FarTopology.InstantonClosed.exists_trivial_near_of_reducible`: the gauge trivial connection
  near a reducible one.
* `FarTopology.InstantonClosed.exists_abelian_bounds`: the bounds on gradient and value.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory InstantonFloer.Closed
open Manifold.FrameHodge (codifferential)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {x₀ : M}

omit [ConnectedSpace M] in
/-- **The curvature along a parallel unit is divergence free.** -/
theorem codifferential_inner_starCurvature {A : Form M} (hA : IsConnection A) {n : M → ℍ[ℝ]}
    (hns : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn : ∀ x, (n x).re = 0 ∧ ‖n x‖ = 1)
    (hnd : ∀ k x, e.deriv k n x = n x * A k x - A k x * n x) (x : M) :
    codifferential e.isFrame (fun k y => ⟪starCurvature e A k y, n y⟫) x = 0 := by
  refine codifferential_eq_zero_of_forall_integral
    (f := fun y k => ⟪starCurvature e A k y, n y⟫) (contMDiff_pi_space.2 fun k =>
      contDiff_inner.comp_contMDiff (((isConnection_starCurvature hA) k).1.prodMk_space hns))
    (fun φ hφ => ?_) x
  set b : Form M := fun k y => Manifold.frameDeriv e.toFun k φ y • n y
  have hb : IsConnection b := fun k =>
    ⟨(contMDiff_pi_space.1 (Manifold.FrameHodge.contMDiff_frameDeriv_pi e.isFrame hφ) k).smul hns,
      fun y => by simp [b, (hn y).1]⟩
  have hpath : IsSmoothPath fun r : ℝ => A + r • b := fun a =>
    ((hA a).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hb a).1.comp contMDiff_snd))
  have hconn : ∀ r : ℝ, IsConnection (A + r • b) := fun r => hA.add (hb.smul r)
  have hint : ∀ r : ℝ, ∃ k : ℤ, chernSimons e (A + r • b) - chernSimons e A = k := fun r => by
    obtain ⟨g, hg, h⟩ := gaugeTransform_rotation e hns hn hnd hφ r
    obtain ⟨k, hk⟩ := exists_int_gaugeDegree_eq (e := e) hg
    exact ⟨k, by rw [← h, chernSimons_gaugeTransform e hA hg, hk, add_sub_cancel_left]⟩
  set u : ℝ → ℝ := fun r => chernSimons e (A + r • b) - chernSimons e A
  have hu : ∀ r, HasDerivAt u (-(1 / (2 * Real.pi ^ 2)) *
      l2Inner e (starCurvature e (A + r • b)) (formVelocity (fun r : ℝ => A + r • b) r)) r :=
    fun r => (hasDerivAt_chernSimons e hpath hconn r).sub_const _
  have h0 : ∀ r, u r = u 0 := fun r => by
    choose k hk using hint
    have hk' : Continuous k := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2
      ((continuous_iff_continuousAt.2 fun r => (hu r).continuousAt).congr hk)
    simp only [u, hk, (isPreconnected_univ (α := ℝ)).constant hk'.continuousOn (mem_univ r)
      (mem_univ 0)]
  have hd := (hu 0).unique ((hasDerivAt_const (0 : ℝ) (u 0)).congr_of_eventuallyEq
    (.of_forall h0))
  rw [mul_eq_zero, neg_eq_zero, zero_smul, add_zero] at hd
  have hv : formVelocity (fun r : ℝ => A + r • b) 0 = b := funext fun a => funext fun y =>
    (((hasDerivAt_id (0 : ℝ)).smul_const (b a y)).const_add (A a y)).deriv.trans (one_smul ℝ _)
  rw [hv] at hd
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    (hd.resolve_left (by positivity))
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right]

/-- **A reducible connection is a gauge trivial one plus a coclosed form along a parallel unit**,
bounded by the curvature in square mean. -/
theorem exists_trivial_add_parallel (e : OrientedFrame o)
    (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Form M, IsConnection B → ¬ IsIrreducible e B →
      ∃ g ∈ gaugeGroup M, ∃ (n : M → ℍ[ℝ]) (t : M → Fin 3 → ℝ),
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n ∧ (∀ x, (n x).re = 0 ∧ ‖n x‖ = 1) ∧
        (∀ k x, e.deriv k n x = n x * B k x - B k x * n x) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ t ∧
        (∀ x, codifferential e.isFrame (fun i y => t y i) x = 0) ∧
        (∀ k x, B k x = gaugeTransform e g 0 k x + t x k • n x) ∧
        ∫ x, ∑ k, t x k ^ 2 ∂Manifold.frameVolume e.toFun ≤
          C * l2Inner e (starCurvature e B) (starCurvature e B) := by
  obtain ⟨C, hC0, hC⟩ := exists_primitive_le e hπ
  refine ⟨C, hC0, fun B hB hirr => ?_⟩
  have hirr' := hirr
  simp only [InstantonFloer.Closed.IsIrreducible, not_forall, not_or] at hirr'
  obtain ⟨g, hg, hfix, hg1, hg2⟩ := hirr'
  obtain ⟨n, hns, hn, hnd, hcomm⟩ := exists_parallel_unit e hg hfix hg1 hg2
  set F := starCurvature e B
  have hFc : IsConnection F := isConnection_starCurvature hB
  set f : M → Fin 3 → ℝ := fun y k => ⟪F k y, n y⟫
  have hFn : ∀ k x, F k x = f x k • n x := fun k x => by
    have h := starCurvature_gaugeTransform (e := e) hg hB k x
    rw [hfix] at h
    have h2 := congrArg (g x * ·) h
    simp only [← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul] at h2
    exact eq_inner_smul_of_commute ((hFc k).2 x) (hn x).1 (hn x).2 ((hcomm _ x).1 h2).symm
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f := contMDiff_pi_space.2 fun k =>
    contDiff_inner.comp_contMDiff ((hFc k).1.prodMk_space hns)
  obtain ⟨t, ht, hco, hcurl, hbound⟩ := hC f hf (codifferential_inner_starCurvature hB hns hn hnd)
  set u : Form M := fun k x => (-t x k) • n x
  have hu : IsConnection u := fun k =>
    ⟨((contMDiff_pi_space.1 ht k).neg).smul hns, fun x => by simp [u, (hn x).1]⟩
  have hflat : starCurvature e (B + u) = 0 := by
    funext k x
    refine (starCurvature_add_smul_parallel e hB hns hnd (t := fun y l => -t y l)
      (contMDiff_pi_space.2 fun l => (contMDiff_pi_space.1 ht l).neg) k x).trans ?_
    have hneg : Manifold.frameCurl e.isFrame (fun i y => -t y i) k x =
        -Manifold.frameCurl e.isFrame (fun i y => t y i) k x := by
      have hd : ∀ a b, Manifold.frameDeriv e.toFun a (fun y => -t y b) x =
          -Manifold.frameDeriv e.toFun a (fun y => t y b) x := fun a b =>
        Manifold.frameDeriv_clm_apply e.toFun a (-ContinuousLinearMap.id ℝ ℝ)
          (((contMDiff_pi_space.1 ht b) x).mdifferentiableAt (by simp))
      simp only [Manifold.frameCurl, hd, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hneg, hcurl, show starCurvature e B k x = F k x from rfl, hFn, neg_smul,
      add_neg_cancel, Pi.zero_apply, Pi.zero_apply]
  have hufix := gaugeTransform_add_eq_of_commute e hg hfix (d := u) fun k x => by
    simp only [u, mul_smul_comm, smul_mul_assoc, (hcomm (n x) x).2 rfl]
  obtain ⟨g', hg', hg'B⟩ := exists_eq_gaugeTransform_zero hπ (hB.add hu) hflat
    fun h => (h g hg hufix).elim hg1 hg2
  refine ⟨g', hg', n, t, hns, hn, hnd, ht, hco, fun k x => ?_, hbound.trans_eq ?_⟩
  · rw [← hg'B]
    simp [u]
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun x => Finset.sum_congr rfl fun k _ => ?_)
    rw [hFn, real_inner_self_eq_norm_sq, norm_smul, (hn x).2, mul_one, Real.norm_eq_abs, sq_abs]

/-- **A reducible connection is near a gauge trivial one**, by its curvature in square mean. -/
theorem exists_trivial_near_of_reducible (e : OrientedFrame o)
    (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Form M, IsConnection B → ¬ IsIrreducible e B →
      ∃ g ∈ gaugeGroup M, ∃ d : Form M, IsConnection d ∧ B = gaugeTransform e g 0 + d ∧
        l2Inner e d d ≤ C * l2Inner e (starCurvature e B) (starCurvature e B) := by
  obtain ⟨C, hC0, hC⟩ := exists_trivial_add_parallel e hπ
  refine ⟨C, hC0, fun B hB hirr => ?_⟩
  obtain ⟨g, hg, n, t, hns, hn, -, ht, -, hBt, hbound⟩ := hC B hB hirr
  refine ⟨g, hg, fun k x => t x k • n x, fun k =>
    ⟨(contMDiff_pi_space.1 ht k).smul hns, fun x => by simp [(hn x).1]⟩,
    funext fun k => funext fun x => hBt k x, le_of_eq_of_le ?_ hbound⟩
  simp [l2Inner, norm_smul, (hn _).2, sq_abs]

omit [ConnectedSpace M] [T2Space M] [CompactSpace M] in
/-- The value of a perturbation does not see gauge transformations. -/
theorem perturbation_eval_gaugeTransform (P : PerturbationFamily e) (π : P.Element)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : Form M} (hA : IsConnection A) :
    P.eval π (gaugeTransform e g A) = P.eval π A :=
  tsum_congr fun i => by rw [(P.data i).eval_gaugeTransform e hg hA]

/-- **At reducible connections a perturbation is controlled by the curvature**: its gradient in
square mean and its change from the trivial connection. -/
theorem exists_abelian_bounds (P : PerturbationFamily e)
    (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (π : P.Element) (B : Form M), IsConnection B → ¬ IsIrreducible e B →
      l2Inner e (P.gradient π B) (P.gradient π B) ≤
          (C * P.norm π) ^ 2 * l2Inner e (starCurvature e B) (starCurvature e B) ∧
        |P.eval π B - P.eval π 0| ≤
          C * P.norm π * l2Inner e (starCurvature e B) (starCurvature e B) := by
  obtain ⟨C, hC0, hC⟩ := exists_trivial_near_of_reducible e hπ
  obtain ⟨K, hK0, hK⟩ := exists_l2_lipschitz P
  refine ⟨(K + 1) * (C + 1), by positivity, fun π B hB hirr => ?_⟩
  obtain ⟨g, hg, d, hd, hBd, hdF⟩ := hC B hB hirr
  set A := gaugeTransform e g 0
  have hA : IsConnection A := isConnection_gaugeTransform e hg isConnection_trivial
  have hN : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set N := P.norm π
  set Φ := l2Inner e (starCurvature e B) (starCurvature e B)
  have hΦ : 0 ≤ Φ := l2Inner_self_nonneg _
  have hG0 : P.gradient π A = 0 := by
    rw [P.gradient_gaugeTransform π hg isConnection_trivial, gradient_zero P π]
    funext k x
    simp
  have hsq : ∀ b : Form M, l2Inner e b b =
      ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun := fun b => by simp [l2Inner]
  have hline : ∀ r ∈ Icc (0 : ℝ) 1, l2Inner e (P.gradient π (A + r • d))
      (P.gradient π (A + r • d)) ≤ (K * N) ^ 2 * l2Inner e d d := fun r hr => by
    have h := hK π _ A (hA.add (hd.smul r)) hA
    rw [hG0, sub_zero, add_sub_cancel_left, ← hsq, ← hsq] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    simp only [l2Inner, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
      ← Finset.mul_sum, integral_const_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (l2Inner_self_nonneg d) (mul_le_one₀ hr.2 hr.1 hr.2)
  refine ⟨?_, ?_⟩
  · refine (le_of_eq_of_le ?_ (hline 1 ⟨zero_le_one, le_rfl⟩)).trans ?_
    · rw [hBd, one_smul]
    refine (mul_le_mul_of_nonneg_left hdF (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hΦ
    have h1 : C ≤ (C + 1) ^ 2 := by nlinarith
    calc (K * N) ^ 2 * C ≤ ((K + 1) * N) ^ 2 * (C + 1) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith) 2) h1 hC0 (sq_nonneg _)
      _ = _ := by ring
  · have hinner : ∀ r ∈ Icc (0 : ℝ) 1,
        ‖l2Inner e (P.gradient π (A + r • d)) d‖ ≤ (K + 1) * N * l2Inner e d d := fun r hr => by
      set G := P.gradient π (A + r • d)
      have hGc : ∀ a, Continuous (G a) := fun a =>
        (P.isConnection_gradient π (hA.add (hd.smul r)) a).1.continuous
      have hdc : ∀ a, Continuous (d a) := fun a => (hd a).1.continuous
      have hG := hline r hr
      have hq : ∀ c : ℝ, 0 ≤ l2Inner e G G + 2 * c * l2Inner e G d + c ^ 2 * l2Inner e d d :=
        fun c => by
          have h := l2Inner_self_nonneg (e := e) ((1 : ℝ) • G + c • d)
          rw [l2Inner_add_smul_self e hGc hdc] at h
          linarith
      have hd0 := l2Inner_self_nonneg (e := e) d
      rcases (mul_nonneg hK0 hN).eq_or_lt with h0 | h0
      · rw [← h0] at hG
        have hGG : l2Inner e G G = 0 := le_antisymm (by simpa using hG) (l2Inner_self_nonneg G)
        have hGd : l2Inner e G d = 0 := by
          rcases hd0.eq_or_lt with h2 | h2
          · have h3 := hq (-l2Inner e G d)
            rw [hGG, ← h2] at h3
            nlinarith
          · have h3 := hq (-l2Inner e G d / l2Inner e d d)
            rw [hGG] at h3
            field_simp at h3
            nlinarith
        rw [hGd, norm_zero]
        positivity
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [hq (K * N), hq (-(K * N)), mul_nonneg hN hd0]
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r : ℝ => P.eval π (A + r • d))
      (fun r _ => (hasDerivAt_eval_line P π hA hd r).hasDerivWithinAt) hinner (convex_Icc 0 1)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simp only [one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one, Real.norm_eq_abs,
      ← hBd] at h
    rw [show P.eval π A = P.eval π 0 from
      perturbation_eval_gaugeTransform P π hg isConnection_trivial] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hdF (by positivity)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hΦ
    nlinarith [mul_nonneg (add_nonneg hK0 zero_le_one) hN]

end FarTopology.InstantonClosed

end
