import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscGauge
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimMirror
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Runs
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A picture can be reflected in a rim that it crosses transversally

About a point of the disc off the picture the plane is reflected by sending the radius `n` to
`2 - n`. In a band round the rim, where the strands are graphs over the radius, the rays are
turned so that each strand goes to itself.

## Main results

* `Canon.Link.exists_rimMirror`.
-/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Canon.Link

open DiscGauge

/-- An open disc has a point off the picture. -/
theorem exists_notMem_shadow (L : Link) (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ q ∈ openRoundDisc c r, ∀ i s, L.shadow i s ≠ q := by
  have hdim : dimH (⋃ i, range (L.shadow i)) < Module.finrank ℝ (ℝ × ℝ) := by
    rw [dimH_iUnion]
    refine (iSup_le fun i => ((L.contDiff_shadow_infty i).of_le (by simp)).dimH_range_le).trans_lt
      (Nat.cast_lt.2 ?_)
    simp
  have hopen : IsOpen (openRoundDisc c r) := by
    exact isOpen_lt (by fun_prop) continuous_const
  have hc : c ∈ openRoundDisc c r := by
    show (c.1 - c.1) ^ 2 + (c.2 - c.2) ^ 2 < r ^ 2
    simpa using sq_pos_of_pos hr
  obtain ⟨q, hq, hqc⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open hopen ⟨c, hc⟩
  exact ⟨q, hqc, fun i s h => hq (mem_iUnion.2 ⟨i, s, h⟩)⟩

/-- A picture crossed transversally by a rim can be reflected in it. -/
theorem exists_rimMirror {L : Link} {c : ℝ × ℝ} {r : ℝ} {k : ℕ} {e : Fin k → PictureEnd}
    (hL : L.IsGeneric) (hr : 0 < r) (he : L.IsRimList c r e) :
    Nonempty (L.RimMirror c r) := by
  obtain ⟨q, hq, hqsh⟩ := L.exists_notMem_shadow c hr
  set N : ℝ × ℝ → ℝ := gauge c q r with hNdef
  have hpos : ∀ i s, 0 < N (L.shadow i s) := fun i s => gauge_pos hq (hqsh i s)
  have hg : ∀ i, ContDiff ℝ ∞ fun u => N (L.shadow i u) := fun i =>
    contDiff_iff_contDiffAt.2 fun u =>
      (contDiffAt_gauge hq (hqsh i u)).comp u (L.contDiff_shadow_infty i).contDiffAt
  -- the strands at the rim, with the radius for parameter
  choose ι s₀ hcurve hspeed _ using he.1
  set T : Fin k → ℝ × ℝ := fun j => L.shadow (ι j) (s₀ j) with hTdef
  have hT : ∀ j, T j = ((e j).1 0, (e j).1 1) := fun j => by
    simp only [T, Link.shadow, hcurve]
  have hcirc : ∀ j, N (T j) = 1 := fun j => by
    refine (gauge_eq_one_iff hq).2 ?_
    obtain ⟨θ, -, -, hpt⟩ := he.2.2
    rw [hT, hpt]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ j)
  have hdg : ∀ j, deriv (fun u => N (L.shadow (ι j) u)) (s₀ j) ≠ 0 := by
    intro j h0
    set γ := L.shadow (ι j)
    set g := fun u => N (γ u)
    have hγd : HasDerivAt γ (deriv γ (s₀ j)) (s₀ j) :=
      ((L.contDiff_shadow_infty (ι j)).differentiable (by simp) _).hasDerivAt
    have h1 : HasDerivAt (fun u => (γ u).1) (deriv γ (s₀ j)).1 (s₀ j) :=
      hγd.fst
    have h2 : HasDerivAt (fun u => (γ u).2) (deriv γ (s₀ j)).2 (s₀ j) :=
      hγd.snd
    have hgd : HasDerivAt g 0 (s₀ j) := h0 ▸ ((hg (ι j)).differentiable (by simp) _).hasDerivAt
    set A := fun u => (r ^ 2 - (q.1 - c.1) ^ 2 - (q.2 - c.2) ^ 2) * (g u + 1) -
      2 * ((q.1 - c.1) * ((γ u).1 - q.1) + (q.2 - c.2) * ((γ u).2 - q.2))
    have hAd : DifferentiableAt ℝ A (s₀ j) :=
      ((hgd.differentiableAt.add_const 1).const_mul _).sub
        ((((h1.differentiableAt.sub_const q.1).const_mul _).add
          ((h2.differentiableAt.sub_const q.2).const_mul _)).const_mul 2)
    have hL : HasDerivAt (fun u => ((γ u).1 - c.1) ^ 2 + ((γ u).2 - c.2) ^ 2 - r ^ 2)
        (2 * L.radialSpeed c (ι j) (s₀ j)) (s₀ j) := by
      refine ((((h1.sub_const c.1).pow 2).add ((h2.sub_const c.2).pow 2)).sub_const
        _).congr_deriv ?_
      simp only [radialSpeed, γ]
      push_cast
      ring
    have hR : HasDerivAt (fun u => ((γ u).1 - c.1) ^ 2 + ((γ u).2 - c.2) ^ 2 - r ^ 2) 0
        (s₀ j) := by
      have := (hgd.sub_const 1).mul hAd.hasDerivAt
      rw [show g (s₀ j) = 1 from hcirc j, sub_self, zero_mul, zero_mul, add_zero] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun u => (power_eq_gauge hq _).2)
    exact hspeed j (by linarith [hL.unique hR])
  have hchart : ∀ j, ∃ ψ : OpenPartialHomeomorph ℝ ℝ, s₀ j ∈ ψ.source ∧
      (∀ u, ψ u = N (L.shadow (ι j) u)) ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target := fun j =>
    exists_chart_of_bijective_fderiv (hg (ι j)) <| by
      set d := deriv (fun u => N (L.shadow (ι j) u)) (s₀ j)
      have hd : ∀ v, fderiv ℝ (fun u => N (L.shadow (ι j) u)) (s₀ j) v = v * d := fun v => by
        simp [fderiv_eq_smul_deriv, d]
      exact ⟨fun a b hab => mul_right_cancel₀ (hdg j) (by rwa [hd, hd] at hab),
        fun v => ⟨v / d, by rw [hd]; exact div_mul_cancel₀ v (hdg j)⟩⟩
  choose ψ hsrc hψ hsymm using hchart
  set σ : Fin k → ℝ → ℝ := fun j => (ψ j).symm
  have hσN : ∀ j, ∀ n ∈ (ψ j).target, N (L.shadow (ι j) (σ j n)) = n := fun j n hn => by
    rw [← hψ]
    exact (ψ j).right_inv hn
  have h1t : ∀ j, (1 : ℝ) ∈ (ψ j).target := fun j => by
    rw [← hcirc j, hTdef, ← hψ]
    exact (ψ j).map_source (hsrc j)
  have hσ1 : ∀ j, σ j 1 = s₀ j := fun j => by
    conv_lhs => rw [← hcirc j, hTdef, ← hψ]
    exact (ψ j).left_inv (hsrc j)
  have hσd : ∀ j, ∀ n ∈ (ψ j).target, ContDiffAt ℝ ∞ (σ j) n := fun j n hn =>
    (hsymm j).contDiffAt ((ψ j).open_target.mem_nhds hn)
  set Ej : Fin k → ℝ → ℝ × ℝ := fun j n => n⁻¹ • (L.shadow (ι j) (σ j n) - q) with hEjdef
  set zj : Fin k → ℝ → ℝ := fun j n => L.curve (ι j) (σ j n) 2
  set E₁ : Fin k → ℝ × ℝ := fun j => T j - q
  have hEj1 : ∀ j, Ej j 1 = E₁ j := fun j => by simp [Ej, E₁, T, hσ1]
  have hgE₁ : ∀ j, N (q + E₁ j) = 1 := fun j => by simp [E₁, hcirc j]
  have hE₁inj : Function.Injective E₁ := fun a b hab => he.injective_shadow hr <| by
    show ((e a).1 0, (e a).1 1) = ((e b).1 0, (e b).1 1)
    rw [← hT, ← hT]
    exact sub_left_inj.1 hab
  -- separate the rim points, and their rays
  obtain ⟨η, hη, hsep⟩ : ∃ η > 0, ∀ a b, a ≠ b → 4 * η < dist (E₁ a) (E₁ b) := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ a b, a ≠ b → 4 * η < dist (E₁ a) (E₁ b) := by
      refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ h => absurd hab h
      · have hd : 0 < dist (E₁ a) (E₁ b) := dist_pos.2 (hE₁inj.ne hab)
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < dist (E₁ a) (E₁ b) / 4 by positivity)]
          with x hx _
        linarith [hx.2]
    exact (eventually_mem_nhdsWithin.and this).exists
  have hNc : Continuous N := continuous_gauge
  obtain ⟨ρ, hρ, hρη, hray⟩ : ∃ ρ > 0, ρ ≤ η ∧ ∀ j, ∀ w ∈ ball (E₁ j) (2 * ρ),
      1 / 2 < N (q + w) ∧ dist ((N (q + w))⁻¹ • w) (E₁ j) < η := by
    have key : ∀ j, ∀ᶠ w in 𝓝 (E₁ j), 1 / 2 < N (q + w) ∧
        dist ((N (q + w))⁻¹ • w) (E₁ j) < η := fun j => by
      have hc : ContinuousAt (fun w => N (q + w)) (E₁ j) :=
        (hNc.comp (continuous_const.add continuous_id)).continuousAt
      have hd : ContinuousAt (fun w => (N (q + w))⁻¹ • w) (E₁ j) :=
        (hc.inv₀ (by simp [hgE₁])).smul continuousAt_id
      exact (hc.eventually (eventually_gt_nhds
        (show (1 / 2 : ℝ) < N (q + E₁ j) by rw [hgE₁]; norm_num))).and
        (hd.eventually_mem (s := ball (E₁ j) η) (by simpa [hgE₁] using ball_mem_nhds (E₁ j) hη))
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j, ∀ w ∈ ball (E₁ j) (2 * ρ),
        1 / 2 < N (q + w) ∧ dist ((N (q + w))⁻¹ • w) (E₁ j) < η := eventually_all.2 fun j => by
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (key j)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 2 by positivity)] with x hx w hw
      exact hb w (ball_subset_ball (by linarith [hx.2]) hw)
    obtain ⟨ρ, ⟨hρ, hρη⟩, h⟩ :=
      ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 η from Ioo_mem_nhdsGT hη).and this).exists
    exact ⟨ρ, hρ, hρη.le, h⟩
  have hdisj : ∀ a b w, w ∈ ball (E₁ a) (2 * ρ) → w ∈ ball (E₁ b) (2 * ρ) → a = b :=
    fun a b w ha hb => by
      by_contra hab
      have := hsep a b hab
      linarith [dist_triangle_left (E₁ a) (E₁ b) w, mem_ball.1 ha, mem_ball.1 hb]
  -- the band
  have hEjd : ∀ j, ∀ n ∈ (ψ j).target, n ≠ 0 → ContDiffAt ℝ ∞ (Ej j) n := fun j n hn h0 =>
    (contDiffAt_inv ℝ h0).smul
      (((L.contDiff_shadow_infty (ι j)).contDiffAt.comp n (hσd j n hn)).sub contDiffAt_const)
  obtain ⟨δ, hδ, hδ2, hband, hcover⟩ : ∃ δ > 0, δ ≤ 1 / 2 ∧
      (∀ j n, |n - 1| < δ → n ∈ (ψ j).target ∧ Ej j n ∈ ball (E₁ j) ρ) ∧
      ∀ i u, |N (L.shadow i u) - 1| < δ →
        ∃ j, L.curve i u = L.curve (ι j) (σ j (N (L.shadow i u))) := by
    have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j n, |n - 1| < δ →
        n ∈ (ψ j).target ∧ Ej j n ∈ ball (E₁ j) ρ := eventually_all.2 fun j => by
      have hev : ∀ᶠ n in 𝓝 (1 : ℝ), n ∈ (ψ j).target ∧ Ej j n ∈ ball (E₁ j) ρ :=
        ((ψ j).open_target.eventually_mem (h1t j)).and
          ((hEjd j 1 (h1t j) one_ne_zero).continuousAt.eventually_mem
            (by rw [hEj1]; exact ball_mem_nhds _ hρ))
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
      filter_upwards [eventually_lt_nhds hε] with x hx n hn
      exact hb (by rw [Real.dist_eq]; linarith)
    have h2 : ∀ i, ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, |N (L.shadow i u) - 1| < δ →
        ∃ j, L.curve i u = L.curve (ι j) (σ j (N (L.shadow i u))) := by
      intro i
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
      by_cases hu : N (L.shadow i u) = 1
      · obtain ⟨j, hj⟩ := he.2.1 i u ((gauge_eq_one_iff hq).1 hu)
        obtain ⟨hij, m, hm⟩ := L.eq_imp (ι j) i (s₀ j) u ((hcurve j).trans hj)
        subst hij
        have hev : ∀ᶠ u' in 𝓝 u, u' - (m : ℝ) ∈ (ψ j).source :=
          (tendsto_id.sub_const (m : ℝ)).eventually_mem
            ((ψ j).open_source.mem_nhds (by simpa [hm] using hsrc j))
        rw [nhds_prod_eq]
        refine (hev.prod_inr (𝓝 (0 : ℝ))).mono ?_
        rintro ⟨_, u'⟩ hu' -
        refine ⟨j, ?_⟩
        have hp : L.curve (ι j) (u' - m) = L.curve (ι j) u' := by
          simpa using (L.periodic (ι j)).sub_int_mul_eq m (x := u')
        have hl := (ψ j).left_inv hu'
        rw [hψ] at hl
        have hN : N (L.shadow (ι j) (u' - m)) = N (L.shadow (ι j) u') := by
          simp only [Link.shadow, hp]
        rw [hN] at hl
        rw [show σ j (N (L.shadow (ι j) u')) = u' - m from hl, hp]
      · have hd : 0 < |N (L.shadow i u) - 1| := abs_pos.2 (sub_ne_zero.2 hu)
        have hc : Continuous fun u' => |N (L.shadow i u') - 1| :=
          ((hg i).continuous.sub continuous_const).abs
        rw [nhds_prod_eq]
        refine ((eventually_lt_nhds (half_pos hd)).prod_mk
          (hc.continuousAt.eventually (eventually_gt_nhds (half_lt_self hd)))).mono ?_
        rintro ⟨x, u'⟩ ⟨hx, hu'⟩ hlt
        linarith
    obtain ⟨δ, ⟨⟨hδ, hδ2⟩, hb, hc⟩⟩ :=
      ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc 0 (1 / 2) from Ioc_mem_nhdsGT (by norm_num)).and
        ((h1.and (eventually_all.2 h2)).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨δ, hδ, hδ2, hb, fun i u hu => ?_⟩
    have hp : L.curve i (Int.fract u) = L.curve i u :=
      (congrArg _ (by rw [mul_one]; rfl)).trans ((L.periodic i).sub_int_mul_eq ⌊u⌋)
    have hs : L.shadow i (Int.fract u) = L.shadow i u := by simp only [Link.shadow, hp]
    obtain ⟨j, hj⟩ := hc i (Int.fract u) ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩ (hs ▸ hu)
    exact ⟨j, by rw [← hp, hj, hs]⟩
  have hband2 : ∀ j n, |n - 1| < δ → 2 - n ∈ (ψ j).target ∧ Ej j (2 - n) ∈ ball (E₁ j) ρ :=
    fun j n hn => hband j _ (by rwa [show 2 - n - 1 = -(n - 1) by ring, abs_neg])
  let χ : ContDiffBump (1 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let β : ∀ j, ContDiffBump (E₁ j) := fun j => ⟨ρ, 2 * ρ, hρ, by linarith⟩
  set U : ℝ × ℝ → ℝ × ℝ := unitVec c q r with hUdef
  set F : ℝ × ℝ → ℝ × ℝ := fun p =>
    χ (N p) • ∑ j, β j (U p) • (Ej j (2 - N p) - Ej j (N p)) with hFdef
  set H : ℝ × ℝ → ℝ := fun p => χ (N p) * ∑ j, β j (U p) * (zj j (2 - N p) - zj j (N p))
  set P : ℝ × ℝ → ℝ × ℝ := fun p => radialPoint c q r (2 - N p) (q + (U p + F p)) with hPdef
  -- the picture in and off the band
  have hU : ∀ p, p ≠ q → N (q + U p) = 1 := fun p hp => by
    simp only [U, unitVec, N]
    rw [gauge_scale (inv_nonneg.2 (gauge_pos hq hp).le), inv_mul_cancel₀ (gauge_pos hq hp).ne']
  have hback : ∀ p, p ≠ q → q + N p • U p = p := fun p hp => by
    simp [U, unitVec, N, smul_smul, mul_inv_cancel₀ (gauge_pos hq hp).ne']
  have hoff : ∀ p, δ / 2 ≤ |N p - 1| → F p = 0 ∧ H p = 0 := fun p h => by
    have : χ (N p) = 0 := χ.zero_of_le_dist (by rw [Real.dist_eq]; exact h)
    simp [F, H, this]
  have hon : ∀ j n, |n - 1| < δ →
      U (L.shadow (ι j) (σ j n)) = Ej j n ∧
      F (L.shadow (ι j) (σ j n)) = χ n • (Ej j (2 - n) - Ej j n) ∧
      H (L.shadow (ι j) (σ j n)) = χ n * (zj j (2 - n) - zj j n) := fun j n hn => by
    obtain ⟨ht, hb⟩ := hband j n hn
    have hN := hσN j n ht
    have hUj : U (L.shadow (ι j) (σ j n)) = Ej j n := by
      simp only [U, unitVec, Ej, ← hNdef, hN]
    have h1 : β j (Ej j n) = 1 := (β j).one_of_mem_closedBall (ball_subset_closedBall hb)
    have h0 : ∀ b, b ≠ j → β b (Ej j n) = 0 := fun b hbj => by
      refine (β b).zero_of_le_dist (le_of_not_gt fun hlt => hbj ?_)
      exact hdisj b j _ (mem_ball.2 hlt) (ball_subset_ball (by linarith) hb)
    refine ⟨hUj, ?_, ?_⟩
    · simp only [F, hN, hUj]
      rw [Finset.sum_eq_single j (fun b _ hb' => by rw [h0 b hb', zero_smul]) (by simp), h1,
        one_smul]
    · simp only [H, hN, hUj]
      rw [Finset.sum_eq_single j (fun b _ hb' => by rw [h0 b hb', zero_mul]) (by simp), h1,
        one_mul]
  have hlocal : ∀ i u, δ ≤ |N (L.shadow i u) - 1| ∨ ∃ j, |N (L.shadow i u) - 1| < δ ∧
      L.curve i u = L.curve (ι j) (σ j (N (L.shadow i u))) ∧
      U (L.shadow i u) + F (L.shadow i u) ∈ ball (E₁ j) ρ := by
    intro i u
    refine (le_or_gt δ |N (L.shadow i u) - 1|).imp id fun h => ?_
    obtain ⟨j, hj⟩ := hcover i u h
    refine ⟨j, h, hj, ?_⟩
    have hs : L.shadow i u = L.shadow (ι j) (σ j (N (L.shadow i u))) := by
      simp only [Link.shadow] at hj ⊢
      simp [← hj]
    obtain ⟨hU', hF', -⟩ := hon j _ h
    rw [← hs] at hU' hF'
    rw [hU', hF']
    exact (convex_ball (E₁ j) ρ).add_smul_sub_mem (hband j _ h).2 (hband2 j _ h).2
      ⟨χ.nonneg, χ.le_one⟩
  have hw : ∀ i u, 1 / 2 < N (q + (U (L.shadow i u) + F (L.shadow i u))) := by
    intro i u
    rcases hlocal i u with h | ⟨j, -, -, h⟩
    · rw [(hoff _ (by linarith)).1, add_zero, hU _ (hqsh i u)]
      norm_num
    · exact (hray j _ (ball_subset_ball (by linarith) h)).1
  have hw0 : ∀ i u, q + (U (L.shadow i u) + F (L.shadow i u)) ≠ q := fun i u h => by
    have := hw i u
    rw [h, hNdef, gauge_self] at this
    linarith
  have hP : ∀ i u, N (L.shadow i u) < 2 → N (P (L.shadow i u)) = 2 - N (L.shadow i u) :=
    fun i u h => gauge_radialPoint hq (hw0 i u) (by linarith)
  have hPne : ∀ i u, N (L.shadow i u) < 2 → P (L.shadow i u) ≠ q := fun i u h =>
    radialPoint_ne hq (hw0 i u) (by linarith)
  have hev : ∀ i s, δ / 2 < |N (L.shadow i s) - 1| → P =ᶠ[𝓝 (L.shadow i s)]
      fun x => radialPoint c q r (2 - gauge c q r x) x := fun i s h => by
    have hc : Continuous fun p => |N p - 1| := (hNc.sub continuous_const).abs
    filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds h),
      isOpen_ne.eventually_mem (hqsh i s)] with x hx hxq
    simp only [P, (hoff x hx.le).1, add_zero]
    have h1 : gauge c q r (q + U x) = 1 := hU x hxq
    rw [radialPoint, h1, div_one, add_sub_cancel_left, radialPoint_eq_add, hNdef, hUdef]
  have hsmooth : ∀ i s, N (L.shadow i s) ≤ 1 →
      ContDiffAt ℝ ∞ P (L.shadow i s) ∧ ContDiffAt ℝ ∞ H (L.shadow i s) := by
    intro i s hle
    set p := L.shadow i s
    have hN : ContDiffAt ℝ ∞ N p := contDiffAt_gauge hq (hqsh i s)
    have hUd : ContDiffAt ℝ ∞ U p :=
      (hN.inv (gauge_pos hq (hqsh i s)).ne').smul (contDiffAt_id.sub contDiffAt_const)
    have hFH : ContDiffAt ℝ ∞ F p ∧ ContDiffAt ℝ ∞ H p := by
      rcases lt_or_ge (δ / 2) |N p - 1| with h | h
      · have hc : Continuous fun x => |N x - 1| := (hNc.sub continuous_const).abs
        have hz : ∀ᶠ x in 𝓝 p, F x = 0 ∧ H x = 0 :=
          (hc.continuousAt.eventually (eventually_gt_nhds h)).mono fun x hx => hoff x hx.le
        exact ⟨contDiffAt_const.congr_of_eventuallyEq (hz.mono fun _ h => h.1),
          contDiffAt_const.congr_of_eventuallyEq (hz.mono fun _ h => h.2)⟩
      · have hlt : |N p - 1| < δ := by linarith
        have hp2 : ContDiffAt ℝ ∞ (fun x => 2 - N x) p := contDiffAt_const.sub hN
        have hne : N p ≠ 0 := (hpos i s).ne'
        have hne2 : 2 - N p ≠ 0 := by linarith
        have hz : ∀ j, ∀ n ∈ (ψ j).target, ContDiffAt ℝ ∞ (zj j) n := fun j n hn =>
          (contDiff_euclidean.1 (L.smooth (ι j)) 2).contDiffAt.comp n (hσd j n hn)
        refine ⟨(χ.contDiff.contDiffAt.comp p hN).smul (ContDiffAt.sum fun j _ => ?_),
          (χ.contDiff.contDiffAt.comp p hN).mul (ContDiffAt.sum fun j _ => ?_)⟩
        · exact ((β j).contDiff.contDiffAt.comp p hUd).smul
            ((ContDiffAt.comp (g := Ej j) (f := fun x => 2 - N x) p
              (hEjd j (2 - N p) (hband2 j _ hlt).1 hne2) hp2).sub
              ((hEjd j _ (hband j _ hlt).1 hne).comp p hN))
        · exact ((β j).contDiff.contDiffAt.comp p hUd).mul
            ((ContDiffAt.comp (g := zj j) (f := fun x => 2 - N x) p
              (hz j (2 - N p) (hband2 j _ hlt).1) hp2).sub
              ((hz j _ (hband j _ hlt).1).comp p hN))
    refine ⟨?_, hFH.2⟩
    have hwd : ContDiffAt ℝ ∞ (fun x => q + (U x + F x)) p :=
      contDiffAt_const.add (hUd.add hFH.1)
    exact contDiffAt_const.add (((contDiffAt_const.sub hN).div
      (ContDiffAt.comp (g := gauge c q r) (f := fun x => q + (U x + F x)) p
        (contDiffAt_gauge hq (hw0 i s)) hwd) (gauge_pos hq (hw0 i s)).ne').smul
        (hwd.sub contDiffAt_const))
  have hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc c r → N (L.shadow i s) < 1 :=
    fun i s h => (gauge_lt_one_iff hq).2 h
  have hcrossP : ∀ i s, N (L.shadow i s) < 1 → δ / 2 < |N (L.shadow i s) - 1| →
      ∃ a : ℝ, a < 0 ∧ ∀ u w, planeCross (fderiv ℝ P (L.shadow i s) u)
        (fderiv ℝ P (L.shadow i s) w) = a * planeCross u w := fun i s h1 h2 => by
    obtain ⟨a, ha, hcr⟩ := planeCross_fderiv_reflect hq (hqsh i s)
      (show gauge c q r (L.shadow i s) < 2 by
        linarith [show gauge c q r (L.shadow i s) < 1 from h1])
    exact ⟨a, ha, by rw [(hev i s h2).fderiv_eq]; exact hcr⟩
  exact ⟨{
    plane := P
    rise := H
    smoothAt := fun i s h => hsmooth i s ((gauge_le_one_iff hq).2 h)
    notMem_disc := fun i s h hm => by
      have := hP i s (by linarith [hdisc i s h])
      linarith [(gauge_le_one_iff hq).2 hm, hdisc i s h, this]
    injOn := fun i j s t hi hj heq => by
      have hN : N (L.shadow i s) = N (L.shadow j t) := by
        have := congrArg N heq
        rw [hP i s (by linarith [hdisc i s hi]), hP j t (by linarith [hdisc j t hj])] at this
        linarith
      have h2 : (2 : ℝ) - N (L.shadow i s) ≠ 0 := by linarith [hdisc i s hi]
      simp only [P, radialPoint, ← hNdef, add_sub_cancel_left, add_right_inj] at heq
      rw [← hN, div_eq_mul_inv, div_eq_mul_inv, ← smul_smul, ← smul_smul] at heq
      have hnorm := smul_right_injective (ℝ × ℝ) h2 heq
      rcases hlocal i s with h | ⟨a, ha, hca, hwa⟩
      · rw [(hoff _ (by linarith)).1, (hoff _ (by rw [← hN]; linarith)).1, add_zero, add_zero,
          hU _ (hqsh i s), hU _ (hqsh j t)] at hnorm
        simp only [inv_one, one_smul] at hnorm
        rw [← hback _ (hqsh i s), ← hback _ (hqsh j t), hN, hnorm]
      · rcases hlocal j t with h | ⟨b, hb, hcb, hwb⟩
        · rw [← hN] at h
          linarith
        · have hab : a = b := by
            by_contra hab
            have h1 := (hray a _ (ball_subset_ball (by linarith) hwa)).2
            have h2 := (hray b _ (ball_subset_ball (by linarith) hwb)).2
            rw [hnorm] at h1
            linarith [hsep a b hab, dist_triangle_left (E₁ a) (E₁ b)
              ((N (q + (U (L.shadow j t) + F (L.shadow j t))))⁻¹ •
                (U (L.shadow j t) + F (L.shadow j t)))]
          subst hab
          rw [← hN, ← hca] at hcb
          simp only [Link.shadow, hcb]
    immersed := fun i s h hzero => by
      have h1 := hdisc i s h
      rcases hlocal i s with hfar | ⟨j, hlt, hc, -⟩
      · obtain ⟨a, ha, hcr⟩ := hcrossP i s h1 (by linarith)
        set v := deriv (L.shadow i) s
        have := hcr v (-v.2, v.1)
        rw [hzero] at this
        simp only [planeCross, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero] at this
        have h0 := (mul_eq_zero.1 this.symm).resolve_left ha.ne
        have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.2]
        have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1]
        exact hL.immersed i s (Prod.ext hv1 hv2)
      · have hd := ((L.contDiff_shadow_infty i).differentiable (by simp) s).hasDerivAt
        have hPd : HasDerivAt (fun u => P (L.shadow i u)) 0 s := by
          have := ((hsmooth i s h1.le).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            s hd
          rwa [hzero] at this
        have hNP : HasDerivAt (fun u => N (P (L.shadow i u))) 0 s := by
          have := ((contDiffAt_gauge hq (hPne i s (by linarith))).differentiableAt
            (by simp)).hasFDerivAt.comp_hasDerivAt s hPd
          exact this.congr_deriv (map_zero _)
        have hg0 : deriv (fun u => N (L.shadow i u)) s = 0 := by
          have h2 : HasDerivAt (fun u => 2 - N (L.shadow i u)) 0 s := by
            refine hNP.congr_of_eventuallyEq ?_
            filter_upwards [(hg i).continuous.continuousAt.eventually
              (eventually_lt_nhds (show N (L.shadow i s) < 2 by linarith))] with u hu
            exact (hP i u hu).symm
          have h3 := h2.const_sub 2
          simp only [sub_sub_cancel, neg_zero] at h3
          exact h3.deriv
        set n := N (L.shadow i s)
        obtain ⟨ht, -⟩ := hband j n hlt
        have hs : deriv (L.shadow i) s = deriv (L.shadow (ι j)) (σ j n) := by
          rw [L.deriv_shadow, L.deriv_shadow, L.deriv_eq_of_curve_eq hc]
        have hp : L.shadow i s = L.shadow (ι j) (σ j n) := by simp only [Link.shadow, hc]
        have hchain : deriv (fun u => N (L.shadow (ι j) u)) (σ j n) = 0 := by
          have e1 := ((contDiffAt_gauge hq (hqsh i s)).differentiableAt (by simp)).hasFDerivAt
          have d1 := e1.comp_hasDerivAt s hd
          have e2 : HasFDerivAt N (fderiv ℝ N (L.shadow i s)) (L.shadow (ι j) (σ j n)) := hp ▸ e1
          have d2 := e2.comp_hasDerivAt (σ j n)
            ((L.contDiff_shadow_infty (ι j)).differentiable (by simp) _).hasDerivAt
          rw [← hs] at d2
          exact d2.deriv.trans (d1.deriv.symm.trans hg0)
        have hid : HasDerivAt (fun m => N (L.shadow (ι j) (σ j m))) 1 n := by
          refine (hasDerivAt_id' n).congr_of_eventuallyEq ?_
          filter_upwards [(ψ j).open_target.eventually_mem ht] with m hm
          exact hσN j m hm
        have hzero' := ((hg (ι j)).differentiable (by simp) _).hasDerivAt.comp n
          ((hσd j n ht).differentiableAt (by simp)).hasDerivAt
        rw [hchain, zero_mul] at hzero'
        exact one_ne_zero (hid.unique hzero')
    reverses := fun i j s t h hst hcross => by
      have h1 := hdisc i s h
      rcases hlocal i s with hfar | ⟨a, hlt, hca, -⟩
      · obtain ⟨d, hd, hcr⟩ := hcrossP i s h1 (by linarith)
        rw [hcr]
        exact mul_neg_of_neg_of_pos hd hcross
      · obtain ⟨b, hcb⟩ := hcover j t (by rwa [← hst])
        rw [← hst] at hcb
        have hab : a = b := by
          refine hdisj a b (U (L.shadow i s)) ?_ ?_
          · rw [show L.shadow i s = L.shadow (ι a) (σ a (N (L.shadow i s))) by
              simp only [Link.shadow] at hca ⊢; simp [← hca]]
            rw [(hon a _ hlt).1]
            exact ball_subset_ball (by linarith) (hband a _ hlt).2
          · rw [show L.shadow i s = L.shadow (ι b) (σ b (N (L.shadow i s))) by
              rw [hst] at hcb ⊢; simp only [Link.shadow] at hcb ⊢; simp [← hcb]]
            rw [(hon b _ hlt).1]
            exact ball_subset_ball (by linarith) (hband b _ hlt).2
        subst hab
        have hd : deriv (L.shadow i) s = deriv (L.shadow j) t := by
          rw [L.deriv_shadow, L.deriv_shadow, L.deriv_eq_of_curve_eq (hca.trans hcb.symm)]
        rw [hd] at hcross
        simp [planeCross, mul_comm] at hcross
    reflects := fun i s h => by
      obtain ⟨j, hj⟩ := he.2.1 i s h
      obtain ⟨hij, m, hm⟩ := L.eq_imp (ι j) i (s₀ j) s ((hcurve j).trans hj)
      subst hij
      have hper : ∀ u, L.curve (ι j) (u + m) = L.curve (ι j) u := fun u => by
        simpa using (L.periodic (ι j)).int_mul m u
      set g := fun u => N (L.shadow (ι j) u)
      have hgper : ∀ u, g (u + m) = g u := fun u => by simp only [g, Link.shadow, hper]
      have hgs : g s = 1 := by rw [hm, hgper]; exact hcirc j
      have hσat : ContDiffAt ℝ ∞ (σ j) (2 - g s) := by
        rw [hgs]
        norm_num
        exact hσd j 1 (h1t j)
      refine ⟨fun u => σ j (2 - g u) + m, ?_,
        (hσat.comp s (contDiff_const.sub (hg (ι j))).contDiffAt).add contDiffAt_const, ?_, ?_⟩
      · show σ j (2 - g s) + m = s
        rw [hgs, hm]
        norm_num [hσ1]
      · have hgd : HasDerivAt g (deriv g (s₀ j)) (s₀ j) :=
          ((hg (ι j)).differentiable (by simp) _).hasDerivAt
        have hgd' : HasDerivAt g (deriv g (s₀ j)) s := by
          have hh : HasDerivAt g (deriv g (s₀ j)) (s - m) := by
            rw [hm, add_sub_cancel_right]; exact hgd
          exact (hh.comp_sub_const s (m : ℝ)).congr_of_eventuallyEq
            (Eventually.of_forall fun u => by
              have := hgper (u - m)
              rw [sub_add_cancel] at this
              exact this)
        have hinv : deriv (σ j) 1 * deriv g (s₀ j) = 1 := by
          have h1 : HasDerivAt (fun u => σ j (g u)) (deriv (σ j) 1 * deriv g (s₀ j)) (s₀ j) := by
            have hs := ((hσd j 1 (h1t j)).differentiableAt (by simp)).hasDerivAt
            rw [← hcirc j] at hs
            exact hcirc j ▸ hs.comp (s₀ j) hgd
          refine h1.unique ((hasDerivAt_id' (s₀ j)).congr_of_eventuallyEq ?_)
          filter_upwards [(ψ j).open_source.eventually_mem (hsrc j)] with u hu
          show σ j (g u) = u
          rw [show g u = ψ j u from (hψ j u).symm]
          exact (ψ j).left_inv hu
        have hs1 : HasDerivAt (σ j) (deriv (σ j) 1) (2 - g s) := by
          rw [show (2 : ℝ) - g s = 1 by rw [hgs]; norm_num]
          exact ((hσd j 1 (h1t j)).differentiableAt (by simp)).hasDerivAt
        have hd : HasDerivAt (fun u => σ j (2 - g u) + m) (deriv (σ j) 1 * -deriv g (s₀ j)) s :=
          (hs1.comp s (hgd'.const_sub 2)).add_const (m : ℝ)
        rw [hd.deriv, mul_neg, hinv]
        norm_num
      · have e1 : ∀ᶠ u in 𝓝 s, |g u - 1| ≤ δ / 4 :=
          (((hg (ι j)).continuous.sub continuous_const).abs.continuousAt.eventually
            (eventually_le_nhds (show |g s - 1| < δ / 4 by rw [hgs]; simp; linarith)))
        have e2 : ∀ᶠ u in 𝓝 s, u - (m : ℝ) ∈ (ψ j).source :=
          (tendsto_id.sub_const (m : ℝ)).eventually_mem
            ((ψ j).open_source.mem_nhds (by simpa [hm] using hsrc j))
        filter_upwards [e1, e2] with u hu hsu
        have hlt : |g u - 1| < δ := by linarith
        have hσu : σ j (g u) = u - m := by
          have := (ψ j).left_inv hsu
          rw [hψ] at this
          rwa [show N (L.shadow (ι j) (u - m)) = g u by
            show g (u - m) = g u
            rw [← hgper (u - m), sub_add_cancel]] at this
        have hcu : L.curve (ι j) u = L.curve (ι j) (σ j (g u)) := by
          rw [hσu, ← hper (u - m), sub_add_cancel]
        have hsu' : L.shadow (ι j) u = L.shadow (ι j) (σ j (g u)) := by
          simp only [Link.shadow, ← hcu]
        obtain ⟨hUu, hFu, hHu⟩ := hon j (g u) hlt
        rw [← hsu'] at hUu hFu hHu
        have hχ : χ (g u) = 1 :=
          χ.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq]; exact hu)
        rw [hχ, one_smul] at hFu
        rw [hχ, one_mul] at hHu
        have hne : (2 : ℝ) - g u ≠ 0 := by linarith [abs_lt.1 hlt]
        have ht := hσN j _ (hband2 j _ hlt).1
        have hEeq : q + (2 - g u) • Ej j (2 - g u) = L.shadow (ι j) (σ j (2 - g u)) := by
          simp [Ej, smul_smul, mul_inv_cancel₀ hne]
        have hgE : gauge c q r (q + Ej j (2 - g u)) = 1 := by
          rw [← hU _ (hqsh (ι j) (σ j (2 - g u))), (hon j (2 - g u) (by
            rwa [show 2 - g u - 1 = -(g u - 1) by ring, abs_neg])).1]
        constructor
        · show P (L.shadow (ι j) u) = L.shadow (ι j) (σ j (2 - g u) + m)
          have hper' : L.shadow (ι j) (σ j (2 - g u) + m) = L.shadow (ι j) (σ j (2 - g u)) := by
            simp only [Link.shadow, hper]
          rw [hper', ← hEeq]
          simp only [P, hUu, hFu, add_sub_cancel, radialPoint, hgE, div_one, add_sub_cancel_left]
          rfl
        · show L.curve (ι j) u 2 + H (L.shadow (ι j) u) = L.curve (ι j) (σ j (2 - g u) + m) 2
          rw [hHu, hper, hcu]
          simp [zj] }⟩

end Canon.Link

end
