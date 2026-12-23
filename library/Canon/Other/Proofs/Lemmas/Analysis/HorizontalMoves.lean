import Canon.Other.Proofs.Lemmas.Analysis.PointMoves
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moving curves across a line along that line

Finitely many disjoint curves across the real axis are graphs over the height. A family of
horizontal moves of a strip, each increasing on every line and supported in a compact set, carries
such graphs near the axis onto others in the same order; the feet travel between their first and
last places. The heights range over a closed set, so the strip may be a half plane.

## Main result

* `Canon.exists_horizontal_move`
-/

noncomputable section

open Set Filter Function Metric
open Real (smoothTransition)
open scoped Topology ContDiff

namespace Canon

/-- A product with a cut-off is smooth on a whole set when the other factor is smooth near the
support of the cut-off. -/
lemma contDiffOn_cutoff_mul {J W : Set ℝ} (hW : IsOpen W) {η f : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hsupp : tsupport η ⊆ W) (hf : ContDiffOn ℝ ∞ f (J ∩ W)) :
    ContDiffOn ℝ ∞ (fun y => η y * f y) J := by
  intro y hy
  by_cases hyW : y ∈ W
  · exact (hη.contDiffAt.contDiffWithinAt.mul (hf y ⟨hy, hyW⟩)).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hyW)))
  · have h0 : ∀ᶠ u in 𝓝 y, η u * f u = 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 fun h => hyW (hsupp h)).mono fun u hu =>
        mul_eq_zero_of_left hu _
    exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds h0) h0.self_of_nhds

/-- Graphs over the height in increasing order are carried near the axis onto others in the same
order by a family of horizontal moves with compact support, increasing on each line. -/
theorem exists_horizontal_move {J : Set ℝ} (hJc : IsClosed J)
    (h0J : (0 : ℝ) ∈ J) {n : ℕ} {g g' : Fin n → ℝ → ℝ} {W : Set ℝ} (hW : IsOpen W)
    (h0W : (0 : ℝ) ∈ W) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (J ∩ W))
    (hg' : ∀ i, ContDiffOn ℝ ∞ (g' i) (J ∩ W)) (hm : StrictMono fun i => g i 0)
    (hm' : StrictMono fun i => g' i 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : ℝ → ℝ × ℝ → ℝ) (C : Set (ℝ × ℝ)),
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => φ q.1 q.2) (univ ×ˢ (univ ×ˢ J)) ∧
      IsCompact C ∧ C ⊆ univ ×ˢ (J ∩ closedBall 0 ε) ∧
      (∀ s, ∀ z ∈ univ ×ˢ J, z ∉ C → φ s z = z.1) ∧ (∀ z, φ 0 z = z.1) ∧
      (∀ s, ∀ y ∈ J, Bijective fun x => φ s (x, y)) ∧
      (∀ s, ∀ z ∈ univ ×ˢ J, 0 < fderivWithin ℝ (φ s) (univ ×ˢ J) z (1, 0)) ∧
      (∀ᶠ y in 𝓝[J] 0, ∀ i, φ 1 (g i y, y) = g' i y) ∧
      ∀ s i, φ s (g i 0, 0) ∈ uIcc (g i 0) (g' i 0) := by
  classical
  set T := Finset.univ.image fun i => g i 0
  set T' := Finset.univ.image fun i => g' i 0
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 < R ∧ ∀ t ∈ T ∪ T', |t| < R := by
    obtain ⟨R, hR⟩ := ((T ∪ T').image fun t => |t|).finite_toSet.bddAbove
    exact ⟨max R 0 + 1, by positivity, fun t ht =>
      (hR (Finset.mem_image_of_mem _ ht)).trans_lt ((le_max_left R 0).trans_lt (lt_add_one _))⟩
  obtain ⟨σ, hσs, hσd, hσout, hσT⟩ := exists_move_finset n (p := -R) (q := R) (T := T) (T' := T')
    (by simp [T, Finset.card_image_of_injective _ hm.injective])
    (by simp [T', Finset.card_image_of_injective _ hm'.injective])
    (fun t ht => abs_lt.1 (hR t (Finset.mem_union_left _ ht)))
    (fun t ht => abs_lt.1 (hR t (Finset.mem_union_right _ ht)))
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσd
  have hσg : ∀ i, σ (g i 0) = g' i 0 := by
    have h := StrictMono.range_inj (hσm.comp hm) hm'
    refine congrFun (h.1 ?_)
    have := congrArg (fun s : Finset ℝ => (s : Set ℝ)) hσT
    simpa [T, T', ← range_comp] using this
  -- bumps about the new feet
  obtain ⟨ρ, hρ, hρR, hρd⟩ : ∃ ρ > 0, (∀ i, |g' i 0| + 2 * ρ < R) ∧
      ∀ i j, i ≠ j → 4 * ρ < |g' i 0 - g' j 0| := by
    have h : ∀ᶠ ρ in 𝓝 (0 : ℝ), (∀ i, |g' i 0| + 2 * ρ < R) ∧
        ∀ i j, i ≠ j → 4 * ρ < |g' i 0 - g' j 0| := by
      refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => eventually_all.2 fun j =>
        ?_)
      · refine ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 (|g' i 0|)
          (by simp)).eventually (eventually_lt_nhds (hR _ (Finset.mem_union_right _ ?_)))
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · by_cases hij : i = j
        · exact Eventually.of_forall fun ρ h => absurd hij h
        · exact (((continuous_const.mul continuous_id).tendsto' 0 (0 : ℝ) (by simp)).eventually
            (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (hm'.injective.ne hij))))).mono
            fun ρ h _ => h
    obtain ⟨ρ, h⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ∈ Ioi 0)).exists
    exact ⟨ρ, h.2, h.1⟩
  let χ : ∀ i : Fin n, ContDiffBump (g' i 0) := fun i => ⟨ρ, 2 * ρ, hρ, by linarith⟩
  have hχs : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => (χ i).contDiff
  have hχ0 : ∀ i (u : ℝ), 2 * ρ ≤ |u - g' i 0| → χ i u = 0 := fun i u hu =>
    (χ i).zero_of_le_dist (by rwa [Real.dist_eq])
  have hχ1 : ∀ i j (u : ℝ), |u - g' i 0| ≤ ρ → χ j u = if j = i then 1 else 0 := fun i j u hu => by
    split_ifs with h
    · subst h
      exact (χ j).one_of_mem_closedBall (by rwa [mem_closedBall, Real.dist_eq])
    · refine hχ0 j u ?_
      have h1 : |g' i 0 - g' j 0| ≤ |u - g' i 0| + |u - g' j 0| := by
        have := abs_sub (u - g' j 0) (u - g' i 0)
        rw [sub_sub_sub_cancel_left] at this
        linarith
      linarith [hρd i j (Ne.symm h)]
  choose K hK using fun i => ((χ i).hasCompactSupport.deriv).exists_bound_of_continuous
    ((hχs i).continuous_deriv (by simp))
  -- a small window of heights
  set d : Fin n → ℝ → ℝ := fun i y => g' i y - σ (g i y)
  have hd : ∀ i, ContDiffOn ℝ ∞ (d i) (J ∩ W) := fun i =>
    (hg' i).sub (hσs.comp_contDiffOn (hg i))
  have hd0 : ∀ i, d i 0 = 0 := fun i => by simp [d, hσg]
  have hsum : ∀ᶠ y in 𝓝[J] (0 : ℝ), ∑ i, |d i y| * |K i| < 1 / 2 := by
    have hc : ContinuousWithinAt (fun y => ∑ i, |d i y| * |K i|) (J ∩ W) 0 :=
      tendsto_finsetSum _ fun i _ =>
        (((hd i).continuousOn 0 ⟨h0J, h0W⟩).abs).mul continuousWithinAt_const
    have h := hc.tendsto.eventually (eventually_lt_nhds (b := 1 / 2) (by simp [hd0]))
    rwa [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds h0W))] at h
  obtain ⟨r, hr, hrW, hrε, hrd⟩ : ∃ r > 0, closedBall (0 : ℝ) (2 * r) ⊆ W ∧ 2 * r ≤ ε ∧
      ∀ y ∈ J ∩ closedBall 0 (2 * r), ∑ i, |d i y| * |K i| < 1 / 2 := by
    obtain ⟨r₀, hr₀, h⟩ := (nhds_basis_closedBall.eventually_iff).1
      (Filter.Eventually.and (hW.mem_nhds h0W) (eventually_nhdsWithin_iff.1 hsum))
    refine ⟨min r₀ ε / 2, by positivity, fun y hy => (h (closedBall_subset_closedBall ?_ hy)).1,
      by linarith [min_le_right r₀ ε],
      fun y hy => (h (closedBall_subset_closedBall ?_ hy.2)).2 hy.1⟩ <;>
      linarith [min_le_left r₀ ε]
  let θ : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  have hθ0 : θ (0 : ℝ) = 1 := θ.one_of_mem_closedBall (mem_closedBall_self hr.le)
  set D : Fin n → ℝ → ℝ := fun i y => θ y * d i y
  have hD : ∀ i, ContDiffOn ℝ ∞ (D i) J := fun i =>
    contDiffOn_cutoff_mul hW θ.contDiff (by rw [θ.tsupport_eq]; exact hrW) (hd i)
  have hDsum : ∀ y ∈ J, ∑ i, |D i y| * |K i| < 1 / 2 := fun y hy => by
    by_cases h : y ∈ closedBall (0 : ℝ) (2 * r)
    · refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
        (abs_nonneg _)) (hrd y ⟨hy, h⟩)
      rw [abs_mul, abs_of_nonneg θ.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) θ.le_one
    · simp [D, θ.zero_of_le_dist (not_le.1 h).le]
  -- the moved abscissa
  set F : ℝ × ℝ → ℝ := fun z => σ z.1 + ∑ i, χ i (σ z.1) * D i z.2
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ J) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => σ z.1) (univ ×ˢ J) :=
      (hσs.comp contDiff_fst).contDiffOn
    exact h1.add (ContDiffOn.sum fun i _ => ((hχs i).comp_contDiffOn h1).mul
      ((hD i).comp contDiff_snd.contDiffOn fun z hz => hz.2))
  set φ : ℝ → ℝ × ℝ → ℝ := fun s z => z.1 + smoothTransition s * θ z.2 * (F z - z.1)
  have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => φ q.1 q.2) (univ ×ˢ (univ ×ˢ J)) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn.add
      (((smoothTransition.contDiff.comp contDiff_fst).mul
        (θ.contDiff.comp (contDiff_snd.comp contDiff_snd))).contDiffOn.mul
        ((hF.comp contDiff_snd.contDiffOn fun q hq => hq.2).sub
          (contDiff_fst.comp contDiff_snd).contDiffOn))
  have hc01 : ∀ s y, smoothTransition s * θ y ∈ Icc (0 : ℝ) 1 := fun s y =>
    ⟨mul_nonneg (smoothTransition.nonneg s) θ.nonneg,
      mul_le_one₀ (smoothTransition.le_one s) θ.nonneg θ.le_one⟩
  have houtF : ∀ x, x ∉ Ioo (-R) R → ∀ y, F (x, y) = x := fun x hx y => by
    have h : ∀ i, χ i x = 0 := fun i => hχ0 i x <| by
      by_contra hn
      rw [not_le, abs_lt] at hn
      obtain ⟨h1, h2⟩ := abs_lt.1 (show |g' i 0| < R - 2 * ρ by linarith [hρR i])
      exact hx ⟨by linarith, by linarith⟩
    simp [F, hσout x hx, h]
  have hdx : ∀ s y, y ∈ J → ∀ x, ∃ e > 0, HasDerivAt (fun x => φ s (x, y)) e x := fun s y hy x => by
    set c := smoothTransition s * θ y
    set a := deriv σ x
    set b : ℝ := ∑ i, deriv (χ i) (σ x) * D i y
    have hb : |b| < 1 / 2 := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans_lt
        (hDsum y hy)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (((hK i) _).trans (le_abs_self _)) (abs_nonneg _)
    have hd1 : HasDerivAt σ a x := (hσs.differentiable (by simp) x).hasDerivAt
    have hd2 : HasDerivAt (fun x => F (x, y)) (a + b * a) x := by
      refine hd1.add ?_
      rw [show b * a = ∑ i, deriv (χ i) (σ x) * a * D i y by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring]
      exact HasDerivAt.fun_sum fun i _ =>
        (((hχs i).differentiable (by simp) _).hasDerivAt.comp x hd1).mul_const (D i y)
    refine ⟨1 + c * (a + b * a - 1), ?_,
      (hasDerivAt_id x).add ((hd2.sub (hasDerivAt_id x)).const_mul c)⟩
    have hc0 : 0 ≤ c := (hc01 s y).1
    have hc1 : c ≤ 1 := (hc01 s y).2
    have hp : 0 < a + b * a := by nlinarith [hσd x, (abs_lt.1 hb).1]
    rcases hc0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [mul_pos h hp]
  refine ⟨φ, Icc (-R) R ×ˢ (J ∩ closedBall 0 (2 * r)), hφ,
    isCompact_Icc.prod ((isCompact_closedBall _ _).inter_left hJc),
    fun z hz => ⟨trivial, hz.2.1, closedBall_subset_closedBall hrε hz.2.2⟩,
    fun s z hz hn => ?_, fun z => by simp [φ, smoothTransition.zero],
    fun s y hy => ?_, fun s z hz => ?_, ?_, fun s i => ?_⟩
  · by_cases hzx : z.1 ∈ Ioo (-R) R
    · have : θ z.2 = 0 := θ.zero_of_le_dist (le_of_lt (not_le.1 fun h =>
        hn ⟨Ioo_subset_Icc_self hzx, hz.2, h⟩))
      simp [φ, this]
    · simp [φ, houtF z.1 hzx z.2]
  · have hmono : StrictMono fun x => φ s (x, y) := strictMono_of_deriv_pos fun x => by
      obtain ⟨e, he, h⟩ := hdx s y hy x
      rwa [h.deriv]
    have hsame : ∀ x, x ∉ Ioo (-R) R → φ s (x, y) = x := fun x hx => by simp [φ, houtF x hx y]
    refine ⟨hmono.injective, Continuous.surjective ?_ ?_ ?_⟩
    · exact continuous_iff_continuousAt.2 fun x => (hdx s y hy x).choose_spec.2.continuousAt
    · exact tendsto_id.congr' ((eventually_ge_atTop R).mono fun x hx =>
        (hsame x fun h => h.2.not_ge hx).symm)
    · exact tendsto_id.congr' ((eventually_le_atBot (-R)).mono fun x hx =>
        (hsame x fun h => h.1.not_ge hx).symm)
  · obtain ⟨e, he, h⟩ := hdx s z.2 hz.2 z.1
    have hline : HasDerivAt (fun x : ℝ => (x, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    have hd : HasFDerivWithinAt (φ s) (fderivWithin ℝ (φ s) (univ ×ˢ J) z) (univ ×ˢ J) z :=
      (((hφ.comp (contDiff_prodMk_right s).contDiffOn fun w hw => ⟨trivial, hw⟩).differentiableOn
        (by simp)) z hz).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun x => φ s (x, z.2))
        (fderivWithin ℝ (φ s) (univ ×ˢ J) z (1, 0)) univ z.1 :=
      hd.comp_hasDerivWithinAt (f := fun x => (x, z.2)) z.1 hline.hasDerivWithinAt
        fun x _ => show (x, z.2) ∈ univ ×ˢ J from ⟨trivial, hz.2⟩
    rwa [← h.unique (hasDerivWithinAt_univ.1 h2)]
  · have h1 : ∀ᶠ y in 𝓝[J] (0 : ℝ), ∀ i, |σ (g i y) - g' i 0| ≤ ρ := eventually_all.2 fun i => by
      have hc : ContinuousWithinAt (fun y => σ (g i y) - g' i 0) (J ∩ W) 0 :=
        ((hσs.continuous.continuousAt).comp_continuousWithinAt
          ((hg i).continuousOn 0 ⟨h0J, h0W⟩)).sub continuousWithinAt_const
      have h := hc.abs.tendsto.eventually (eventually_le_nhds (b := ρ) (by simpa [hσg] using hρ))
      rwa [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds h0W))] at h
    filter_upwards [h1, eventually_nhdsWithin_of_eventually_nhds θ.eventuallyEq_one] with y hy hθy i
    have hy1 : θ y = 1 := hθy
    simp only [φ, F, D, hy1, one_mul, smoothTransition.one]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hχ1 i j _ (hy i), if_neg hj, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h), hχ1 i i _ (hy i), if_pos rfl]
    simp [d]
  · have hF0 : F (g i 0, 0) = g' i 0 := by simp [F, D, hd0, hσg]
    simp only [φ, hF0, hθ0, mul_one]
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨smoothTransition s, ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩,
      by simp only [smul_eq_mul]⟩

end Canon

end
