/-
Pushing points of the plane, with their frames, along a family of motions.
-/
import Canon.Lemmas.Port.Manifold.Surface.Twists.Displacement
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Framed pushes of points of the plane

A family of motions gives, for each parameter `τ`, moving distinct points `c k (τ, t)` of the
plane with turning angles `a k (τ, t)`.  It is followed by diffeomorphisms of the plane, smooth in
the parameter, supported in a disc round the motion, which near each first point are the
translation to the last point with the rotation by the total angle, and which are the identity for
the parameters whose motion rests.  The motion is cut into steps so short that each is one small
translation with a small bump and one rotation of a disc.

## Main definitions and results

* `FarTopology.ConformalBlocks.FramedPush.IsPush R p q θ G`: the family `G` of diffeomorphisms
  pushes the points `p` to `q` with the turning angles `θ` inside the disc of radius `R`.
* `FarTopology.ConformalBlocks.FramedPush.exists_isPush_step`: one short step;
  `FarTopology.ConformalBlocks.FramedPush.IsPush.comp`: two steps in turn.
* `FarTopology.ConformalBlocks.FramedPush.exists_isPush`: the push along a family of motions.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.FramedPush

/-- A bump, `1` on the disc of radius `r` and `0` off that of radius `2 r`, invariant under the
rotations. -/
def bump (r : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((4 * r ^ 2 - ‖z‖ ^ 2) / (3 * r ^ 2))

/-- The bump is smooth. -/
theorem contDiff_bump (r : ℝ) : ContDiff ℝ ∞ (bump r) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- The bump is `1` on the inner disc. -/
theorem bump_of_le {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) : bump r z = 1 := by
  refine Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).2 ?_)
  nlinarith [norm_nonneg z]

/-- The bump vanishes off the outer disc. -/
theorem bump_of_ge {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 2 * r ≤ ‖z‖) : bump r z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  nlinarith

/-- The derivative of a bump is bounded. -/
theorem exists_bound_fderiv_bump {r : ℝ} (hr : 0 < r) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ (bump r) z‖ ≤ C := by
  have hsupp : HasCompactSupport (bump r) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * r)) fun z hz =>
      bump_of_ge hr (le_of_lt (by simpa [mem_closedBall_zero_iff] using hz))
  obtain ⟨C, hC⟩ := ((contDiff_bump r).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

variable {ι : Type*} [Fintype ι]

/-- The family `G` pushes the points `p` to the points `q` with the turning angles `θ`, inside the
disc of radius `R`: each stage is a diffeomorphism of the plane, smooth in the parameter with its
inverse, the identity off the disc and, near each point, the translation with the rotation; where
nothing moves it is the identity. -/
structure IsPush (R : ℝ) (p q : ℝ → ι → ℂ) (θ : ℝ → ι → ℝ) (G : ℝ → ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ fun x : ℝ × ℂ => G x.1 x.2
  exists_inverse : ∃ H : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun x : ℝ × ℂ => H x.1 x.2) ∧
    (∀ τ z, H τ (G τ z) = z) ∧ ∀ τ z, G τ (H τ z) = z
  eq_self : ∀ τ z, R ≤ ‖z‖ → G τ z = z
  germ : ∀ τ k, ∀ᶠ z in 𝓝 (p τ k),
    G τ z = q τ k + (z - p τ k) * Complex.exp ((θ τ k : ℂ) * Complex.I)

omit [Fintype ι] in
/-- A push sends each point to its image. -/
theorem IsPush.apply_eq {R : ℝ} {p q : ℝ → ι → ℂ} {θ : ℝ → ι → ℝ} {G : ℝ → ℂ → ℂ}
    (h : IsPush R p q θ G) (τ : ℝ) (k : ι) : G τ (p τ k) = q τ k := by
  simpa using (h.germ τ k).self_of_nhds

omit [Fintype ι] in
/-- Two pushes in turn. -/
theorem IsPush.comp {R : ℝ} {p q u : ℝ → ι → ℂ} {θ η : ℝ → ι → ℝ} {G G' : ℝ → ℂ → ℂ}
    (h : IsPush R p q θ G) (h' : IsPush R q u η G') :
    IsPush R p u (fun τ k => θ τ k + η τ k) fun τ z => G' τ (G τ z) := by
  obtain ⟨H, hH, hl, hr⟩ := h.exists_inverse
  obtain ⟨H', hH', hl', hr'⟩ := h'.exists_inverse
  refine ⟨h'.contDiff.comp (contDiff_fst.prodMk h.contDiff), ⟨fun τ z => H τ (H' τ z),
    hH.comp (contDiff_fst.prodMk hH'), fun τ z => ?_, fun τ z => ?_⟩, fun τ z hz => ?_,
    fun τ k => ?_⟩
  · simp only [hl', hl]
  · simp only [hr, hr']
  · rw [h.eq_self τ z hz, h'.eq_self τ z hz]
  · have hc : Tendsto (G τ) (𝓝 (p τ k)) (𝓝 (q τ k)) :=
      ((h.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).tendsto' _ _
        (h.apply_eq τ k))
    filter_upwards [h.germ τ k, hc.eventually (h'.germ τ k)] with z hz hz'
    rw [hz', hz]
    push_cast
    rw [add_sub_cancel_left, add_mul, Complex.exp_add]
    ring

/-- The rotations of small discs about the points `p` by the angles `θ`. -/
def turns (r : ℝ) (p : ι → ℂ) (θ : ι → ℝ) (z : ℂ) : ℂ :=
  z + ∑ k, (z - p k) * (Complex.exp (((θ k * bump r (z - p k) : ℝ) : ℂ) * Complex.I) - 1)

/-- The translations of small discs about the points `p` by the vectors `v`. -/
def shifts (r : ℝ) (p v : ι → ℂ) (z : ℂ) : ℂ :=
  z + ∑ k, bump r (z - p k) • v k

/-- Off the discs the rotations do nothing. -/
theorem turns_eq_self {r : ℝ} (hr : 0 < r) {p : ι → ℂ} (θ : ι → ℝ) {z : ℂ}
    (h : ∀ k, 2 * r ≤ ‖z - p k‖) : turns r p θ z = z := by
  simp [turns, bump_of_ge hr (h _)]

/-- Off the discs the translations do nothing. -/
theorem shifts_eq_self {r : ℝ} (hr : 0 < r) {p : ι → ℂ} (v : ι → ℂ) {z : ℂ}
    (h : ∀ k, 2 * r ≤ ‖z - p k‖) : shifts r p v z = z := by
  simp [shifts, bump_of_ge hr (h _)]

/-- In the disc of one point the rotations are the turn about it. -/
theorem turns_apply {r : ℝ} (hr : 0 < r) {p : ι → ℂ} (θ : ι → ℝ) {z : ℂ} {j : ι}
    (hsep : ∀ k, k ≠ j → 4 * r ≤ ‖p k - p j‖) (hz : ‖z - p j‖ ≤ 2 * r) :
    turns r p θ z =
      p j + (z - p j) * Complex.exp (((θ j * bump r (z - p j) : ℝ) : ℂ) * Complex.I) := by
  rw [turns, Finset.sum_eq_single j]
  · ring
  · intro k _ hk
    have h : 2 * r ≤ ‖z - p k‖ := by
      have h1 := norm_sub_le (z - p j) (z - p k)
      rw [show z - p j - (z - p k) = p k - p j by ring] at h1
      linarith [hsep k hk]
    simp [bump_of_ge hr h]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- The opposite rotations undo the rotations. -/
theorem turns_neg_turns {r : ℝ} (hr : 0 < r) {p : ι → ℂ}
    (hsep : ∀ j k, k ≠ j → 4 * r ≤ ‖p k - p j‖) (θ : ι → ℝ) (z : ℂ) :
    turns r p (fun k => -θ k) (turns r p θ z) = z := by
  by_cases h : ∀ k, 2 * r ≤ ‖z - p k‖
  · rw [turns_eq_self hr θ h, turns_eq_self hr _ h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [turns_apply hr θ (hsep j) hj.le]
    set w := (z - p j) * Complex.exp (((θ j * bump r (z - p j) : ℝ) : ℂ) * Complex.I) with hw
    have hn : ‖w‖ = ‖z - p j‖ := by
      rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hb : bump r w = bump r (z - p j) := by simp only [bump, hn]
    rw [turns_apply hr _ (hsep j) (by rw [add_sub_cancel_left, hn]; exact hj.le),
      add_sub_cancel_left, hb, hw, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
    simp

/-- The sum of small translations is a contraction. -/
theorem exists_lipschitz_shifts {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ p v : ι → ℂ, (∀ k, ‖v k‖ ≤ ε) →
      LipschitzWith (1 / 2) (fun z : ℂ => ∑ k, bump r (z - p k) • v k) ∧
        Bijective (shifts r p v) ∧ ∀ z, Injective (fderiv ℝ (shifts r p v) z) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fderiv_bump hr
  refine ⟨1 / (2 * (C + 1) * (Fintype.card ι + 1)), by positivity, fun p v hv => ?_⟩
  set f := fun z : ℂ => ∑ k, bump r (z - p k) • v k with hf
  have hterm : ∀ k z, HasFDerivAt (fun z : ℂ => bump r (z - p k) • v k)
      ((fderiv ℝ (bump r) (z - p k)).smulRight (v k)) z := fun k z =>
    (((contDiff_bump r).differentiable (by simp) _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const (p k))).smul_const (v k)
  have hd : ∀ z, HasFDerivAt f (∑ k, (fderiv ℝ (bump r) (z - p k)).smulRight (v k)) z := fun z =>
    HasFDerivAt.fun_sum fun k _ => hterm k z
  have hb : ∀ z, ‖∑ k, (fderiv ℝ (bump r) (z - p k)).smulRight (v k)‖ ≤ 1 / 2 := fun z => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (C * (1 / (2 * (C + 1) * (Fintype.card ι + 1)))) fun k _ => ?_).trans ?_)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hC _) (hv k) (norm_nonneg _) hC0
    · rw [Finset.card_univ, nsmul_eq_mul, one_div, ← mul_assoc, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  have hL : LipschitzWith (1 / 2) f :=
    lipschitzWith_of_nnnorm_fderiv_le (fun z => (hd z).differentiableAt) fun z => by
      rw [(hd z).fderiv]
      exact_mod_cast hb z
  refine ⟨hL, ⟨fun z w h => ?_, fun y => ?_⟩, fun z => ?_⟩
  · have h1 : z - w = f w - f z := by linear_combination (norm := skip) h; simp [shifts, hf]; ring
    have h2 := hL.norm_sub_le w z
    rw [← h1, norm_sub_rev w z] at h2
    have h3 : ‖z - w‖ = 0 := by
      push_cast at h2
      linarith [norm_nonneg (z - w)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  · have hc : ContractingWith (1 / 2) fun z => y - f z :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => by
        rw [dist_sub_left]
        exact hL.dist_le_mul a b⟩
    refine ⟨ContractingWith.fixedPoint _ hc, ?_⟩
    have h := ContractingWith.fixedPoint_isFixedPt hc
    show ContractingWith.fixedPoint _ hc + f (ContractingWith.fixedPoint _ hc) = y
    exact eq_sub_iff_add_eq.1 h.symm
  · have hF : HasFDerivAt (shifts r p v) (ContinuousLinearMap.id ℝ ℂ +
        ∑ k, (fderiv ℝ (bump r) (z - p k)).smulRight (v k)) z := (hasFDerivAt_id z).add (hd z)
    rw [hF.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 : u = -(∑ k, (fderiv ℝ (bump r) (z - p k)).smulRight (v k)) u :=
      eq_neg_of_add_eq_zero_left (by simpa using hu)
    have h2 := (ContinuousLinearMap.le_opNorm
      (∑ k, (fderiv ℝ (bump r) (z - p k)).smulRight (v k)) u).trans
      (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg u))
    have h3 : ‖u‖ = ‖(∑ k, (fderiv ℝ (bump r) (z - p k)).smulRight (v k)) u‖ := by
      conv_lhs => rw [h1, norm_neg]
    exact norm_eq_zero.1 (by linarith [norm_nonneg u])

/-- **One step**: points which move a little, staying apart, are pushed. -/
theorem exists_isPush_step {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ (R : ℝ) (p q : ℝ → ι → ℂ) (θ : ℝ → ι → ℝ),
      (∀ k, ContDiff ℝ ∞ fun τ => p τ k) → (∀ k, ContDiff ℝ ∞ fun τ => q τ k) →
      (∀ k, ContDiff ℝ ∞ fun τ => θ τ k) → (∀ τ j k, k ≠ j → 4 * r ≤ ‖p τ k - p τ j‖) →
      (∀ τ k, ‖p τ k‖ + 2 * r ≤ R) → (∀ τ k, ‖q τ k - p τ k‖ ≤ ε) →
      ∃ G, IsPush R p q θ G ∧
        ∀ τ, (∀ k, q τ k = p τ k) → (∀ k, θ τ k = 0) → ∀ z, G τ z = z := by
  obtain ⟨ε, hε, hε'⟩ := exists_lipschitz_shifts (ι := ι) hr
  refine ⟨ε, hε, fun R p q θ hp hq hθ hsep hR hpq => ?_⟩
  set v := fun τ k => q τ k - p τ k with hv
  have hv' : ∀ τ, ∀ k, ‖v τ k‖ ≤ ε := fun τ k => hpq τ k
  have hS : ContDiff ℝ ∞ fun x : ℝ × ℂ => shifts r (p x.1) (v x.1) x.2 :=
    contDiff_snd.add (ContDiff.sum fun k _ => ((contDiff_bump r).comp
      (contDiff_snd.sub ((hp k).comp contDiff_fst))).smul
        (((hq k).sub (hp k)).comp contDiff_fst))
  have hT : ∀ η : ℝ → ι → ℝ, (∀ k, ContDiff ℝ ∞ fun τ => η τ k) →
      ContDiff ℝ ∞ fun x : ℝ × ℂ => turns r (p x.1) (η x.1) x.2 := fun η hη =>
    contDiff_snd.add (ContDiff.sum fun k _ =>
      (contDiff_snd.sub ((hp k).comp contDiff_fst)).mul ((((Complex.ofRealCLM.contDiff.comp
        (((hη k).comp contDiff_fst).mul ((contDiff_bump r).comp
          (contDiff_snd.sub ((hp k).comp contDiff_fst))))).mul contDiff_const).cexp).sub
            contDiff_const))
  obtain ⟨H, hH, hl, hr'⟩ := Port.exists_inverse_family hS (fun τ => (hε' _ _ (hv' τ)).2.1)
    fun τ z => (hε' _ _ (hv' τ)).2.2 z
  refine ⟨fun τ z => shifts r (p τ) (v τ) (turns r (p τ) (θ τ) z),
    ⟨hS.comp (contDiff_fst.prodMk (hT θ hθ)),
      ⟨fun τ z => turns r (p τ) (fun k => -θ τ k) (H τ z),
        (hT _ fun k => (hθ k).neg).comp (contDiff_fst.prodMk hH), fun τ z => ?_, fun τ z => ?_⟩,
      fun τ z hz => ?_, fun τ k => ?_⟩, fun τ hq0 hθ0 z => ?_⟩
  · simp only [hl]
    exact turns_neg_turns hr (hsep τ) _ z
  · have h := turns_neg_turns hr (hsep τ) (fun k => -θ τ k) (H τ z)
    simp only [neg_neg] at h
    simp only [h, hr']
  · have h : ∀ k, 2 * r ≤ ‖z - p τ k‖ := fun k => by
      linarith [norm_sub_norm_le z (p τ k), hR τ k]
    show shifts r (p τ) (v τ) (turns r (p τ) (θ τ) z) = z
    rw [turns_eq_self hr _ h, shifts_eq_self hr _ h]
  · filter_upwards [closedBall_mem_nhds (p τ k) hr] with z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [turns_apply hr _ (hsep τ k) (by linarith), bump_of_le hr hz, mul_one]
    set w := (z - p τ k) * Complex.exp ((θ τ k : ℂ) * Complex.I) with hw
    have hn : ‖w‖ ≤ r := by rwa [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [shifts, Finset.sum_eq_single k]
    · rw [add_sub_cancel_left, bump_of_le hr hn, one_smul, hv]
      ring
    · intro j _ hj
      have h : 2 * r ≤ ‖p τ k + w - p τ j‖ := by
        have h1 := norm_sub_le w (p τ k + w - p τ j)
        rw [show w - (p τ k + w - p τ j) = p τ j - p τ k by ring] at h1
        linarith [hsep τ k j hj]
      rw [bump_of_ge hr h, zero_smul]
    · exact fun h => absurd (Finset.mem_univ k) h
  · have e1 : turns r (p τ) (θ τ) z = z := by simp [turns, hθ0]
    simp [e1, shifts, hv, hq0]

/-- **The push along a family of motions**: distinct points moving for each parameter, with
turning angles, are followed by a family of diffeomorphisms, read at the parameter made constant
off the unit interval. -/
theorem exists_isPush (c : ι → ℝ × ℝ → ℂ) (a : ι → ℝ × ℝ → ℝ) (hc : ∀ k, ContDiff ℝ ∞ (c k))
    (ha : ∀ k, ContDiff ℝ ∞ (a k)) {R : ℝ}
    (hinj : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Injective fun k => c k x)
    (hR : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖c k x‖ < R) :
    ∃ G, IsPush R (fun τ k => c k (Real.smoothTransition τ, 0))
        (fun τ k => c k (Real.smoothTransition τ, 1))
        (fun τ k => a k (Real.smoothTransition τ, 1) - a k (Real.smoothTransition τ, 0)) G ∧
      ∀ τ, (∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
          c k (Real.smoothTransition τ, t) = c k (Real.smoothTransition τ, 0) ∧
            a k (Real.smoothTransition τ, t) = a k (Real.smoothTransition τ, 0)) →
        ∀ z, G τ z = z := by
  have hsq : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨r, hr, hsep, hrR⟩ : ∃ r > 0,
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ j k, k ≠ j → 4 * r ≤ ‖c k x - c j x‖) ∧
        ∀ k, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖c k x‖ + 2 * r ≤ R := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (∀ j k, k ≠ j → ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 4 * r ≤ ‖c k x - c j x‖) ∧
          ∀ k, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖c k x‖ + 2 * r ≤ R := by
      refine (eventually_all.2 fun j => eventually_all.2 fun k => ?_).and
        (eventually_all.2 fun k => ?_)
      · by_cases hjk : k = j
        · exact Eventually.of_forall fun _ h => absurd hjk h
        obtain ⟨x₀, hx₀, hmin⟩ := hsq.exists_isMinOn ⟨(0, 0), by simp⟩
          (((hc k).continuous.sub (hc j).continuous).norm.continuousOn)
        have hpos : 0 < ‖c k x₀ - c j x₀‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 fun h => hjk (hinj x₀ hx₀ h))
        filter_upwards [nhdsWithin_le_nhds (ge_mem_nhds (show (0 : ℝ) < ‖c k x₀ - c j x₀‖ / 4 by
          linarith))] with r hr _ x hx
        have := hmin hx
        simp only [Set.mem_ofPred_eq, Pi.sub_apply] at this
        linarith
      · obtain ⟨x₀, hx₀, hmax⟩ := hsq.exists_isMaxOn ⟨(0, 0), by simp⟩
          ((hc k).continuous.norm.continuousOn)
        filter_upwards [nhdsWithin_le_nhds (ge_mem_nhds (show (0 : ℝ) < (R - ‖c k x₀‖) / 2 by
          linarith [hR k x₀ hx₀]))] with r hr x hx
        have := hmax hx
        simp only [Set.mem_ofPred_eq] at this
        linarith
    obtain ⟨r, ⟨h1, h2⟩, hr⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨r, hr, fun x hx j k hjk => h1 j k hjk x hx, h2⟩
  obtain ⟨ε, hε, hstep⟩ := exists_isPush_step (ι := ι) hr
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ k, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, dist x y < δ → dist (c k x) (c k y) ≤ ε := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, dist x y < δ → dist (c k x) (c k y) ≤ ε := by
      refine eventually_all.2 fun k => ?_
      obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
        (hsq.uniformContinuousOn_of_continuous (hc k).continuous.continuousOn) ε hε
      filter_upwards [nhdsWithin_le_nhds (ge_mem_nhds hδ)] with δ' hδ' x hx y hy hxy
      exact (h x hx y hy (hxy.trans_le hδ')).le
    obtain ⟨δ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  set σ := Real.smoothTransition
  have hσ : ∀ τ, σ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hσc : ∀ (f : ℝ × ℝ → ℂ) (t : ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun τ => f (σ τ, t) :=
    fun f t hf => hf.comp (Real.smoothTransition.contDiff.prodMk contDiff_const)
  have hσa : ∀ (f : ℝ × ℝ → ℝ) (t : ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun τ => f (σ τ, t) :=
    fun f t hf => hf.comp (Real.smoothTransition.contDiff.prodMk contDiff_const)
  have hN0 : 0 < N := by
    by_contra! h
    obtain rfl : N = 0 := by omega
    have : (0 : ℝ) < 1 / δ := by positivity
    simp at hN
    linarith
  have hmem : ∀ i ≤ N, ((i : ℝ) / N) ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)⟩
  suffices h : ∀ i ≤ N, ∃ G, IsPush R (fun τ k => c k (σ τ, 0)) (fun τ k => c k (σ τ, i / N))
      (fun τ k => a k (σ τ, i / N) - a k (σ τ, 0)) G ∧
      ∀ τ, (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, c k (σ τ, t) = c k (σ τ, 0) ∧ a k (σ τ, t) = a k (σ τ, 0)) →
        ∀ z, G τ z = z by
    simpa [div_self (Nat.cast_ne_zero.2 hN0.ne' : (N : ℝ) ≠ 0)] using h N le_rfl
  intro i
  induction i with
  | zero =>
    exact fun _ => ⟨fun _ z => z, ⟨contDiff_snd, ⟨fun _ z => z, contDiff_snd, fun _ _ => rfl,
      fun _ _ => rfl⟩, fun _ _ _ => rfl, fun τ k => .of_forall fun z => by simp⟩, fun _ _ _ => rfl⟩
  | succ i ih =>
    intro hi
    obtain ⟨G, hG, hG'⟩ := ih (by omega)
    have hd : ((i + 1 : ℕ) : ℝ) / N - i / N = 1 / N := by push_cast; ring
    obtain ⟨S, hS, hS'⟩ := hstep R (fun τ k => c k (σ τ, i / N))
      (fun τ k => c k (σ τ, ((i + 1 : ℕ) : ℝ) / N))
      (fun τ k => a k (σ τ, ((i + 1 : ℕ) : ℝ) / N) - a k (σ τ, i / N))
      (fun k => hσc _ _ (hc k)) (fun k => hσc _ _ (hc k))
      (fun k => (hσa _ _ (ha k)).sub (hσa _ _ (ha k)))
      (fun τ j k => hsep _ ⟨hσ τ, hmem i (by omega)⟩ j k)
      (fun τ k => hrR k _ ⟨hσ τ, hmem i (by omega)⟩) fun τ k => by
        rw [← dist_eq_norm]
        refine hδ' k _ ⟨hσ τ, hmem _ hi⟩ _ ⟨hσ τ, hmem i (by omega)⟩ ?_
        rw [Prod.dist_eq, dist_self, Real.dist_eq, hd, abs_of_nonneg (by positivity),
          max_eq_right (by positivity), div_lt_iff₀ (by exact_mod_cast hN0)]
        rwa [div_lt_iff₀ hδ, mul_comm] at hN
    refine ⟨fun τ z => S τ (G τ z), ?_, fun τ h z => ?_⟩
    · have h := hG.comp hS
      simp only [sub_add_sub_cancel'] at h
      exact h
    · show S τ (G τ z) = z
      rw [hG' τ h z, hS' τ (fun k => ?_) fun k => ?_]
      · rw [(h k _ (hmem _ hi)).1, (h k _ (hmem i (by omega))).1]
      · rw [(h k _ (hmem _ hi)).2, (h k _ (hmem i (by omega))).2, sub_self]

end FarTopology.ConformalBlocks.FramedPush
