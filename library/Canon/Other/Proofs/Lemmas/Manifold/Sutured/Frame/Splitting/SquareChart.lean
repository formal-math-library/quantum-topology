import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.SquarePlane
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Turn.DiscShift

/-!
# Half disc coordinates about a square

A square of a frame that meets the edge has half disc coordinates: in them the height has the
sign of the imaginary part, above it the core that the square reaches that of the distance from
the origin less one, and the square is the upper half disc in the middle level.

Route: half disc coordinates in the level of the square, thickened along a field on which the
level rises at unit speed and which keeps the zeros of the height and of the core, then squeezed
towards the half disc.

## Main results

* `Canon.Sutured.exists_squareChart_of_level`
* `Canon.Sutured.Frame.exists_squareChart`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The plane squeezed into a ball of radius little over one, keeping the unit disc and the sign
of the imaginary part, and the line scaled down. -/
private theorem exists_squeeze {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), A.source = univ ∧
      ContDiff ℝ ∞ A ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
      upperHalfBall ×ˢ {0} ⊆ A.target ∧
      ∀ p, (∃ c > 0, (A p).1.im = c * p.1.im) ∧ (1 < ‖(A p).1‖ ↔ 1 < ‖p.1‖) ∧
        (‖(A p).1‖ = 1 ↔ ‖p.1‖ = 1) ∧ ‖(A p).1‖ < 1 + δ ∧ (A p).2 = δ / 2 * p.2 := by
  set a : ℝ := δ / (1 + δ) with ha_def
  have ha : 0 < a := div_pos hδ (by linarith)
  have ha1 : (1 + δ) * (1 - a) = 1 := by rw [ha_def]; field_simp; ring
  have ha1' : 0 < 1 - a := by nlinarith
  set q : ℂ → ℝ := fun w => a + (1 - a) * ‖w‖ ^ 2
  set r : ℂ → ℝ := fun u => a / (1 - (1 - a) * ‖u‖ ^ 2)
  have hq : ∀ w, 0 < q w := fun w => add_pos_of_pos_of_nonneg ha (by positivity)
  have hnq : ∀ w, ‖(Real.sqrt (q w))⁻¹ • w‖ ^ 2 = ‖w‖ ^ 2 / q w := fun w => by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (hq w).le,
      inv_mul_eq_div]
  set T : Set (ℂ × ℝ) := {p | (1 - a) * ‖p.1‖ ^ 2 < 1}
  have hr : ∀ p ∈ T, 0 < r p.1 := fun p hp => div_pos ha (sub_pos.2 hp)
  have hT : ∀ w, (1 - a) * (‖w‖ ^ 2 / q w) < 1 := fun w => by
    rw [← mul_div_assoc, div_lt_one (hq w)]
    simp only [q]
    linarith
  have hqsmooth : ContDiff ℝ ∞ fun p : ℂ × ℝ => (Real.sqrt (q p.1))⁻¹ :=
    ((contDiff_const.add (contDiff_const.mul (contDiff_fst.norm_sq ℝ))).sqrt
      fun p => (hq p.1).ne').inv fun p => (Real.sqrt_pos.2 (hq p.1)).ne'
  have hrsmooth : ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => Real.sqrt (r p.1)) T :=
    (contDiffOn_const.div (contDiff_const.sub
      (contDiff_const.mul (contDiff_fst.norm_sq ℝ))).contDiffOn
        fun p hp => (sub_pos.2 hp).ne').sqrt fun p hp => (hr p hp).ne'
  have hfwd : ContDiff ℝ ∞ fun p : ℂ × ℝ => ((Real.sqrt (q p.1))⁻¹ • p.1, δ / 2 * p.2) :=
    (hqsmooth.smul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hbwd : ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => (Real.sqrt (r p.1) • p.1, p.2 / (δ / 2))) T :=
    (hrsmooth.smul contDiffOn_fst).prodMk (contDiffOn_snd.div_const _)
  let A : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
    { toFun := fun p => ((Real.sqrt (q p.1))⁻¹ • p.1, δ / 2 * p.2)
      invFun := fun p => (Real.sqrt (r p.1) • p.1, p.2 / (δ / 2))
      source := univ
      target := T
      map_source' := fun p _ => by
        show (1 - a) * ‖(Real.sqrt (q p.1))⁻¹ • p.1‖ ^ 2 < 1
        rw [hnq]
        exact hT p.1
      map_target' := fun p _ => mem_univ _
      left_inv' := fun p _ => by
        have h : r ((Real.sqrt (q p.1))⁻¹ • p.1) = q p.1 := by
          simp only [r]
          rw [hnq, div_eq_iff (sub_pos.2 (hT p.1)).ne', mul_sub, mul_one, mul_left_comm,
            mul_div_cancel₀ _ (hq p.1).ne']
          simp only [q]
          ring
        refine Prod.ext ?_ (mul_div_cancel_left₀ _ (by positivity))
        simp only
        rw [h, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hq p.1)).ne', one_smul]
      right_inv' := fun p hp => by
        have hn : ‖Real.sqrt (r p.1) • p.1‖ ^ 2 = r p.1 * ‖p.1‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hr p hp).le]
        have h : q (Real.sqrt (r p.1) • p.1) = r p.1 := by
          have h1 : r p.1 * (1 - (1 - a) * ‖p.1‖ ^ 2) = a := div_mul_cancel₀ a (sub_pos.2 hp).ne'
          simp only [q]
          rw [hn]
          linear_combination -h1
        refine Prod.ext ?_ (mul_div_cancel₀ _ (by positivity))
        simp only
        rw [h, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 (hr p hp)).ne', one_smul]
      open_source := isOpen_univ
      open_target := isOpen_lt (by fun_prop) continuous_const
      continuousOn_toFun := hfwd.continuous.continuousOn
      continuousOn_invFun := hbwd.continuousOn }
  refine ⟨A, rfl, hfwd, hbwd, ?_, fun p => ?_⟩
  · rintro ⟨u, t⟩ ⟨hu, -⟩
    show (1 - a) * ‖u‖ ^ 2 < 1
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu.1
    nlinarith [norm_nonneg u]
  · have hA : (A p).1 = (Real.sqrt (q p.1))⁻¹ • p.1 := rfl
    have hsq : ‖(A p).1‖ ^ 2 = ‖p.1‖ ^ 2 / q p.1 := by rw [hA, hnq]
    refine ⟨⟨(Real.sqrt (q p.1))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (hq p.1)), by
      rw [hA, Complex.smul_im, smul_eq_mul]⟩, ?_, ?_, ?_, rfl⟩
    · rw [← one_lt_sq_iff₀ (norm_nonneg _), hsq, one_lt_div (hq p.1),
        ← one_lt_sq_iff₀ (norm_nonneg p.1)]
      simp only [q]
      constructor <;> intro h <;> nlinarith
    · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hsq,
        div_eq_one_iff_eq (hq p.1).ne', ← pow_eq_one_iff_of_nonneg (norm_nonneg p.1) two_ne_zero]
      simp only [q]
      constructor <;> intro h <;> nlinarith
    · have h := hT p.1
      rw [← hsq] at h
      nlinarith [norm_nonneg (A p).1]

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {O D : Set N} {G : N → ℝ} {σ : Bool → N → ℝ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Along a field on which a function rises at constant speed near a point, so does the function
along the flow for short times. -/
private theorem eventually_flow_eq {f : N → ℝ} {c : ℝ} {W : Set N}
    {X : (y : N) → TangentSpace (𝓡 3) y} {Φ : ℝ → N → N}
    (hΦ : Continuous fun p : ℝ × N => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hint : ∀ x, IsMIntegralCurve (fun t => Φ t x) X) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hW : IsOpen W) (hWX : ∀ y ∈ W, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (X y) = c) {x : N} (hx : x ∈ W) :
    ∀ᶠ p : ℝ × N in 𝓝 (0, x), f (Φ p.1 p.2) = f p.2 + p.1 * c := by
  have h : (fun p : ℝ × N => Φ p.1 p.2) ⁻¹' W ∈ 𝓝 ((0 : ℝ), x) :=
    hΦ.continuousAt.preimage_mem_nhds (hW.mem_nhds (by rwa [h0]))
  rw [nhds_prod_eq, mem_prod_iff] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := h
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (ball_mem_nhds (0 : ℝ) hr) hV] with p hp
  have hpr : |p.1| < r := by simpa using hp.1
  have hmem : ∀ s ∈ Icc (min 0 p.1) (max 0 p.1), Φ s p.2 ∈ W := fun s hs => by
    refine hUV (mk_mem_prod (hrU (mem_ball_zero_iff.2 ?_)) hp.2)
    rw [Real.norm_eq_abs, abs_lt]
    obtain ⟨h1, h2⟩ := abs_lt.1 hpr
    exact ⟨(lt_min (neg_lt_zero.2 hr) h1).trans_le hs.1, hs.2.trans_lt (max_lt hr h2)⟩
  simpa [h0] using map_curve_eq_add_smul (hint p.2) hf.continuous hW
    (fun y hy => ⟨hf.mdifferentiableAt (by simp), hWX y hy⟩)
    (show (0 : ℝ) ∈ Icc (min 0 p.1) (max 0 p.1) from ⟨min_le_left _ _, le_max_left _ _⟩)
    (fun s hs _ => hmem s hs) p.1 ⟨min_le_right _ _, le_max_right _ _⟩

/-- **Half disc coordinates about a disc in a level.** -/
theorem exists_squareChart_of_level (hO : IsOpen O) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hσ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ b))
    (hind : ∀ x ∈ O, G x = 0 → IndependentAt G σ x)
    (hD : Nonempty (D ≃ₜ closedBall (0 : ℂ) 1)) (hDO : ∀ x ∈ D, x ∈ O ∧ G x = 0)
    (hside : ∀ x ∈ D, 0 ≤ σ false x ∧ σ true x ≤ 0)
    (hloc : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, G y = 0 → 0 ≤ σ false y → σ true y ≤ 0 → y ∈ D)
    (hconn : IsPreconnected (D ∩ {y | σ true y = 0}))
    (htop : (D ∩ {y | σ true y = 0}).Nonempty) (hbot : (D ∩ {y | σ false y = 0}).Nonempty) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N,
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧
      {p : ℂ × ℝ | |p.1.re| ≤ 1 ∧ p.1.im ∈ Icc 0 2 ∧ |p.2| ≤ 1} ⊆ e.source ∧ e.target ⊆ O ∧
      (∀ p ∈ e.source, (0 < σ false (e p) ↔ 0 < p.1.im) ∧ (σ false (e p) = 0 ↔ p.1.im = 0)) ∧
      (∀ p ∈ e.source, 0 ≤ p.1.im →
        (0 < σ true (e p) ↔ 1 < ‖p.1‖) ∧ (σ true (e p) = 0 ↔ ‖p.1‖ = 1)) ∧
      D = e '' {p | p.2 = 0 ∧ 0 ≤ p.1.im ∧ ‖p.1‖ ≤ 1} := by
  classical
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨j, V, hV, hKV, hj, hji, hleft, hjK, hjV⟩ :=
    exists_squarePlane hO hG hσ hind hD hDO hside hloc hconn htop hbot
  have hKc : IsCompact upperHalfBall :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hDc : IsCompact D := hjK ▸ hKc.image_of_continuousOn (hj.continuousOn.mono hKV)
  obtain ⟨X, K', VG, W, hX, hK', hX0, hVG, hDVG, hXG, hW⟩ := exists_constrained_field
    (Z := fun b => {x | σ b x = 0}) hG hσ hDc
    (fun b => isClosed_eq (hσ b).continuous continuous_const)
    fun x hx => hind x (hDO x hx).1 (hDO x hx).2
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hX hK' hX0
  have hΦs := contMDiff_flow_of_eq_zero hX h0 hint hK' hX0
  have hΦ : Continuous fun p : ℝ × N => Φ p.1 p.2 := hΦs.continuous
  set F : ℂ × ℝ → N := fun p => Φ p.2 (j p.1)
  have hFs : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ F {p | p.1 ∈ V} :=
    hΦs.comp_contMDiffOn ((contDiff_snd.contMDiff.contMDiffOn).prodMk
      (hj.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp))
  have hgood : ∀ z ∈ upperHalfBall, ∀ᶠ p : ℂ × ℝ in 𝓝 (z, 0),
      p.1 ∈ V ∧ F p ∈ O ∧ G (F p) = p.2 ∧
        ∀ b, (0 < σ b (F p) ↔ 0 < σ b (j p.1)) ∧ (σ b (F p) = 0 ↔ σ b (j p.1) = 0) := by
    intro z hz
    have hjz : j z ∈ D := hjK ▸ mem_image_of_mem j hz
    have hjc : ContinuousAt j z := hj.continuousOn.continuousAt (hV.mem_nhds (hKV hz))
    have hlim : Tendsto (fun p : ℂ × ℝ => (p.2, j p.1)) (𝓝 (z, 0)) (𝓝 ((0 : ℝ), j z)) :=
      continuous_snd.continuousAt.prodMk (hjc.comp_of_eq continuous_fst.continuousAt rfl)
    have hFlim : Tendsto F (𝓝 (z, 0)) (𝓝 (j z)) := by
      have h := (hΦ.tendsto ((0 : ℝ), j z)).comp hlim
      rwa [h0] at h
    refine ((continuous_fst.tendsto (z, (0 : ℝ))).eventually_mem (hV.mem_nhds (hKV hz))).and
      ((hFlim.eventually_mem (hO.mem_nhds (hDO _ hjz).1)).and (Eventually.and ?_
        (eventually_all.2 fun b => ?_)))
    · filter_upwards [hlim.eventually (eventually_flow_eq (c := 1) hΦ h0 hint hG hVG hXG
        (hDVG hjz)), (continuous_fst.tendsto (z, (0 : ℝ))).eventually_mem (hV.mem_nhds (hKV hz))]
        with p hp hpV
      simpa [F, (hjV p.1 hpV).1.2] using hp
    · by_cases hb : σ b (j z) = 0
      · filter_upwards [hlim.eventually (eventually_flow_eq (c := 0) hΦ h0 hint (hσ b) (hW b).1
          (hW b).2.2 ((hW b).2.1 ⟨hjz, hb⟩))] with p hp
        simp only [mul_zero, add_zero] at hp
        exact ⟨by rw [show σ b (F p) = _ from hp], by rw [show σ b (F p) = _ from hp]⟩
      · have hc := (hσ b).continuous.tendsto (j z)
        have hc' := hc.comp (hjc.tendsto.comp (continuous_fst.tendsto (z, (0 : ℝ))))
        rcases (Ne.lt_or_gt hb) with hb | hb
        · filter_upwards [(hc.comp hFlim).eventually_lt_const hb, hc'.eventually_lt_const hb]
            with p hp hq
          exact ⟨iff_of_false hp.not_gt hq.not_gt, iff_of_false hp.ne hq.ne⟩
        · filter_upwards [(hc.comp hFlim).eventually_const_lt hb, hc'.eventually_const_lt hb]
            with p hp hq
          exact ⟨iff_of_true hp hq, iff_of_false hp.ne' hq.ne'⟩
  obtain ⟨E, hKE, hEU, hEF, hEs, hEs'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) (by simp [Complex.finrank_real_complex]) (f := F)
    (hKc.prod (isCompact_singleton (x := (0 : ℝ))))
    (isOpen_interior (s := {p : ℂ × ℝ | p.1 ∈ V ∧ F p ∈ O ∧ G (F p) = p.2 ∧
      ∀ b, (0 < σ b (F p) ↔ 0 < σ b (j p.1)) ∧ (σ b (F p) = 0 ↔ σ b (j p.1) = 0)}))
    (fun ⟨z, t⟩ ⟨hz, (ht : t = 0)⟩ => mem_interior_iff_mem_nhds.2 (ht ▸ hgood z hz))
    (hFs.mono fun p hp => (interior_subset hp).1)
    (fun ⟨z, t⟩ ⟨hz, (ht : t = 0)⟩ ⟨z', t'⟩ ⟨hz', (ht' : t' = 0)⟩ h => by
      subst ht ht'
      simp only [F, h0] at h
      exact Prod.ext (hji (hKV hz) (hKV hz') h) rfl)
    fun ⟨z, t⟩ ⟨hz, (ht : t = 0)⟩ => by
      subst ht
      obtain ⟨L, hL, hLj⟩ := hleft z (hKV hz)
      refine ⟨fun y => (L (Φ (-G y) y), G y), ?_, ?_⟩
      · refine ContMDiffAt.prodMk_space (hL.comp_of_eq ?_ ?_) hG.contMDiffAt
        · exact (hΦs.comp (hG.neg.prodMk contMDiff_id)).contMDiffAt
        · simp [F, h0, (hjV z (hKV hz)).1.2]
      · filter_upwards [hgood z hz, (continuous_fst.tendsto (z, (0 : ℝ))).eventually hLj]
          with p hp hpL
        simp only [hp.2.2.1]
        simp only [F, ← hadd, neg_add_cancel, h0, hpL]
  obtain ⟨δ, hδ, hδE⟩ :=
    (hKc.prod (isCompact_singleton (x := (0 : ℝ)))).exists_thickening_subset_open E.open_source hKE
  obtain ⟨A, hAsrc, hA, hA', hAK, hAp⟩ := exists_squeeze hδ
  have hsrc : ∀ p : ℂ × ℝ, p ∈ (A.trans E).source → A p ∈ E.source := fun p hp => hp.2
  have hsig : ∀ p ∈ (A.trans E).source, ∀ b,
      (0 < σ b (E (A p)) ↔ 0 < σ b (j (A p).1)) ∧ (σ b (E (A p)) = 0 ↔ σ b (j (A p).1) = 0) :=
    fun p hp b => by rw [hEF]; exact (interior_subset (hEU (hsrc p hp))).2.2.2 b
  have hmemV : ∀ p ∈ (A.trans E).source, (A p).1 ∈ V := fun p hp =>
    (interior_subset (hEU (hsrc p hp))).1
  refine ⟨A.trans E, hEs.comp hA.contMDiff.contMDiffOn fun p hp => hp.2,
    (hA'.contMDiffOn).comp (hEs'.mono inter_subset_left) fun y hy => hy.2, ?_, ?_,
    fun p hp => ?_, fun p hp hi => ?_, ?_⟩
  · rintro p ⟨-, hi, ht⟩
    refine ⟨show p ∈ A.source by rw [hAsrc]; trivial,
      show A p ∈ E.source from hδE (mem_thickening_iff.2 ?_)⟩
    obtain ⟨⟨c, hc, hcim⟩, -, -, hn, h2⟩ := hAp p
    have him : 0 ≤ (A p).1.im := hcim ▸ mul_nonneg hc.le hi.1
    set u := (A p).1
    refine ⟨((max 1 ‖u‖)⁻¹ • u, 0), ⟨⟨?_, ?_⟩, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left
        zero_le_one), inv_mul_le_one₀ (lt_max_of_lt_left one_pos)]
      exact le_max_right _ _
    · show 0 ≤ ((max 1 ‖u‖)⁻¹ • u).im
      rw [Complex.smul_im, smul_eq_mul]
      exact mul_nonneg (by positivity) him
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by rw [h2, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (half_pos hδ)]; nlinarith⟩
      show dist u _ < δ
      rcases le_total ‖u‖ 1 with h | h
      · simpa [max_eq_left h] using hδ
      · rw [max_eq_right h, dist_eq_norm, show u - ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • u by
          rw [sub_smul, one_smul], norm_smul, Real.norm_of_nonneg
          (sub_nonneg.2 (inv_le_one_of_one_le₀ h)), sub_mul, one_mul,
          inv_mul_cancel₀ (zero_lt_one.trans_le h).ne']
        linarith
  · intro y hy
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (A.trans E).source, E (A p) = y :=
      ⟨_, (A.trans E).map_target hy, (A.trans E).right_inv hy⟩
    rw [hEF]
    exact (interior_subset (hEU (hsrc p hp))).2.1
  · obtain ⟨⟨c, hc, hcim⟩, -⟩ := hAp p
    have h := (hjV _ (hmemV p hp)).2.1
    show (0 < σ false (E (A p)) ↔ _) ∧ (σ false (E (A p)) = 0 ↔ _)
    rw [(hsig p hp false).1, (hsig p hp false).2, h.1, h.2, hcim]
    exact ⟨mul_pos_iff_of_pos_left hc, mul_eq_zero_iff_left hc.ne'⟩
  · obtain ⟨⟨c, hc, hcim⟩, h1, h2, -⟩ := hAp p
    have h := (hjV _ (hmemV p hp)).2.2 (hcim ▸ mul_nonneg hc.le hi)
    show (0 < σ true (E (A p)) ↔ _) ∧ (σ true (E (A p)) = 0 ↔ _)
    rw [(hsig p hp true).1, (hsig p hp true).2, h.1, h.2]
    exact ⟨h1, h2⟩
  · have hiff : ∀ p, (A p ∈ upperHalfBall ×ˢ {0}) ↔ p.2 = 0 ∧ 0 ≤ p.1.im ∧ ‖p.1‖ ≤ 1 := fun p => by
      obtain ⟨⟨c, hc, hcim⟩, h1, -, -, h2⟩ := hAp p
      simp only [upperHalfBall, mem_prod, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq,
        mem_singleton_iff, h2, hcim, mul_nonneg_iff_of_pos_left hc,
        mul_eq_zero_iff_left (half_pos hδ).ne']
      rw [← not_lt, h1, not_lt]
      tauto
    have himg : A '' {p | p.2 = 0 ∧ 0 ≤ p.1.im ∧ ‖p.1‖ ≤ 1} = upperHalfBall ×ˢ {0} := by
      refine Subset.antisymm (image_subset_iff.2 fun p hp => (hiff p).2 hp) fun q hq => ?_
      have hq' := A.right_inv (hAK hq)
      exact ⟨A.symm q, (hiff _).1 (by rwa [hq']), hq'⟩
    rw [OpenPartialHomeomorph.coe_trans, image_comp, himg, hEF, ← hjK]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, 0), ⟨hz, rfl⟩, h0 _⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, (ht : t = 0)⟩, rfl⟩
      exact ⟨z, hz, by simp [F, ht, h0]⟩

namespace Frame

variable {P : Piece N}

/-- Half disc coordinates about a square that meets the edge: the height has the sign of `im w`,
above it the core of the square that of `‖w‖ - 1`, and the square is the upper half disc at
`t = 0`. -/
theorem exists_squareChart (F : Frame O P) {D : Set N} (hD : D ∈ F.discs) {i : Fin F.card}
    (hi : (D ∩ {y | F.core i y = 0}).Nonempty) (hDE : (D ∩ P.edge).Nonempty) {U : Set N}
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N,
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧
      {p : ℂ × ℝ | |p.1.re| ≤ 1 ∧ p.1.im ∈ Icc 0 2 ∧ |p.2| ≤ 1} ⊆ e.source ∧ e.target ⊆ U ∧
      (∀ p ∈ e.source, (0 < P.height (e p) ↔ 0 < p.1.im) ∧ (P.height (e p) = 0 ↔ p.1.im = 0)) ∧
      (∀ p ∈ e.source, 0 ≤ p.1.im →
        (0 < F.core i (e p) ↔ 1 < ‖p.1‖) ∧ (F.core i (e p) = 0 ↔ ‖p.1‖ = 1)) ∧
      (∀ j, j ≠ i → ∀ p ∈ e.source, F.core j (e p) < 0) ∧
      D = e '' {p | p.2 = 0 ∧ 0 ≤ p.1.im ∧ ‖p.1‖ ≤ 1} := by
  classical
  have hsub := F.subset_discSet hD
  have hk : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core j) := fun j =>
    (F.isStage j).isCompactSide.contMDiff
  obtain ⟨u, hu, huV⟩ := F.exists_turn_extension
  set V₀ : Set N := {x | (1 / 2 : ℝ) < (F.disc x).re}
  have hV₀ : IsOpen V₀ :=
    isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)
  have hdV : ∀ x ∈ discSet P F.core F.disc, x ∈ V₀ := fun x hx => by
    show (1 / 2 : ℝ) < (F.disc x).re
    rw [show F.disc x = 1 from hx.2]
    norm_num
  have huval : ∀ x ∈ V₀, u x = turn (F.disc x) := fun x hx => (huV x hx).eq_of_nhds
  -- the square reaches one core only
  have hone : ∀ x ∈ D, ∀ j, F.core j x = 0 → j = i := fun x hx j hj => by
    have hp := F.isPreconnected_bottom x (hsub hx)
    rw [F.eq_of_mem_discs hD hx] at hp
    by_contra hne
    obtain ⟨y₀, hy₀, hy₀i⟩ := hi
    obtain ⟨y, -, hyi, hyr⟩ := isPreconnected_closed_iff.1 hp {y | F.core i y = 0}
      (⋃ k ∈ ({k | k ≠ i} : Set (Fin F.card)), {y | F.core k y = 0})
      (isClosed_eq (F.continuous_core i) continuous_const)
      ((toFinite _).isClosed_biUnion fun k _ => isClosed_eq (F.continuous_core k) continuous_const)
      (fun y ⟨_, k, hk'⟩ => (em (k = i)).imp (fun h : k = i => h ▸ hk') fun h =>
        mem_biUnion (show k ∈ {k | k ≠ i} from h) hk')
      ⟨y₀, ⟨hy₀, i, hy₀i⟩, hy₀i⟩ ⟨x, ⟨hx, j, hj⟩, mem_biUnion (show j ∈ {k | k ≠ i} from hne) hj⟩
    obtain ⟨k, hki, hyk⟩ := mem_iUnion₂.1 hyr
    exact (F.disjoint hki).le_bot
      ⟨(show F.core k y = 0 from hyk).ge, (show F.core i y = 0 from hyi).ge⟩
  let σ : Bool → N → ℝ := fun b => cond b (F.core i) P.height
  have hσ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ b) := fun b => by
    cases b
    exacts [P.isCompactSide.contMDiff, hk i]
  set O' : Set N := U ∩ V₀ ∩ (⋂ j ∈ ({j | j ≠ i} : Set (Fin F.card)), {y | F.core j y < 0}) ∩
    interior {x | IndependentAt u σ x}
  have hO' : IsOpen O' := ((hU.inter hV₀).inter ((toFinite _).isOpen_biInter fun j _ =>
    isOpen_lt (F.continuous_core j) continuous_const)).inter isOpen_interior
  have hDO : ∀ x ∈ D, x ∈ O' ∧ u x = 0 := fun x hx => by
    refine ⟨⟨⟨⟨hDU hx, hdV x (hsub hx)⟩, mem_iInter₂.2 fun j hj =>
      ((hsub hx).1.2 j).lt_of_ne fun h => hj (hone x hx j h)⟩, ?_⟩, ?_⟩
    · refine mem_interior_iff_mem_nhds.2 (eventually_independent
        (Z := fun b => {y | σ b y = 0}) hu hσ
        (fun b => isClosed_eq (hσ b).continuous continuous_const) fun a v => ?_)
      obtain ⟨w, hw, hh, -, hkw⟩ := F.independentTurn_of_mem_discSet (hsub hx) a (v false) 0
        fun _ => v true
      refine ⟨w, by rw [(huV x (hdV x (hsub hx))).mfderiv_eq]; exact hw, fun b hb => ?_⟩
      cases b
      exacts [hh hb, hkw i hb]
    · rw [huval x (hdV x (hsub hx)), show F.disc x = 1 from (hsub hx).2]
      simpa using turn_exp (t := 0) (by norm_num)
  obtain ⟨z, hz⟩ := hi
  have hDd : Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) := F.eq_of_mem_discs hD hz.1 ▸
    F.isDisc z (hsub hz.1)
  have hloc : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, u y = 0 → 0 ≤ σ false y → σ true y ≤ 0 → y ∈ D := by
    intro x hx
    obtain ⟨W, hW, hxW, -, hpre, -⟩ := F.exists_disc_box (hsub hx) (U := univ) univ_mem
    filter_upwards [hW.mem_nhds hxW, hO'.mem_nhds (hDO x hx).1] with y hyW hyO hy0 hyh hyc
    have hyoff : y ∈ offCores P F.core := ⟨hyh, fun j => by
      by_cases hj : j = i
      · exact hj ▸ hyc
      · exact (mem_iInter₂.1 hyO.1.2 j hj : F.core j y < 0).le⟩
    have hy1 : F.disc y = 1 := by
      rw [← exp_turn (F.norm_eq_one y hyoff), ← huval y hyO.1.1.2, hy0]
      simp
    rw [← F.eq_of_mem_discs hD hx]
    exact hpre.subset_connectedComponentIn ⟨hxW, hsub hx⟩ inter_subset_right ⟨hyW, hyoff, hy1⟩
  have hconn : IsPreconnected (D ∩ {y | σ true y = 0}) := by
    have h : D ∩ {y | σ true y = 0} = D ∩ {y | ∃ j, F.core j y = 0} :=
      Subset.antisymm (fun y hy => ⟨hy.1, i, hy.2⟩) fun y ⟨hy, j, hj⟩ =>
        ⟨hy, show F.core i y = 0 from hone y hy j hj ▸ hj⟩
    rw [h, ← F.eq_of_mem_discs hD hz.1]
    exact F.isPreconnected_bottom z (hsub hz.1)
  obtain ⟨e, he, he', hbox, het, hh, hc, hDe⟩ := exists_squareChart_of_level hO' hu hσ
    (fun x hx _ => interior_subset hx.2) hDd hDO
    (fun x hx => ⟨(hsub hx).1.1, (hsub hx).1.2 i⟩) hloc hconn ⟨z, hz⟩
    (hDE.mono fun y hy => ⟨hy.1, hy.2⟩)
  exact ⟨e, he, he', hbox, fun y hy => (het hy).1.1.1, hh, hc,
    fun j hj p hp => mem_iInter₂.1 (het (e.map_source hp)).1.2 j hj, hDe⟩

end Frame

end Canon.Sutured

end
