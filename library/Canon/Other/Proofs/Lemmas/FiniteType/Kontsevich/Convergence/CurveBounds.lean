import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Branches
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Openness

/-!
# Uniform bounds along a compact family of Morse curves

Along a compact family of curves of links with fixed critical parameters, points at one level are
horizontally apart by a multiple of the distance of their parameters on the circle, the slope of
the height is at least a multiple of the distance to the critical parameters, and velocities and
second derivatives are bounded.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.Kontsevich

/-- A function whose derivative stays within `e` of `V` on an interval changes there by `V` times
the increment, up to `e` times its size. -/
lemma norm_sub_sub_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Differentiable ℝ f) {s : Set ℝ} (hs : Convex ℝ s) {e : ℝ} {V : E}
    (hV : ∀ x ∈ s, ‖deriv f x - V‖ ≤ e) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ‖f b - f a - (b - a) • V‖ ≤ e * |b - a| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => f u - u • V)
    (f' := fun u => deriv f u - V) (fun x _ => by
      simpa using (((hf x).hasDerivAt).fun_sub ((hasDerivAt_id x).smul_const V)).hasDerivWithinAt)
    hV hs ha hb
  rw [Real.norm_eq_abs] at h
  refine le_of_eq_of_le ?_ h
  rw [sub_smul]
  congr 1
  abel

/-- A vector of height zero has the length of its horizontal position. -/
lemma norm_eq_norm_horizontal {v : EuclideanSpace ℝ (Fin 3)} (h : height v = 0) :
    ‖v‖ = ‖horizontal v‖ := by
  have h2 : v 2 = 0 := h
  rw [EuclideanSpace.norm_eq, Complex.norm_def, Fin.sum_univ_three, h2]
  simp [horizontal, Complex.normSq_apply, pow_two]

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {G : X → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
  {K : Set X}

namespace IsC2Family

/-- Along a compact family the velocities and the second derivatives of the heights are bounded. -/
theorem exists_velocity_bound (hG : IsC2Family G) (hK : IsCompact K) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ K, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖deriv (horizontal ∘ G x i) s‖ ≤ B ∧ |deriv (height ∘ G x i) s| ≤ B ∧
        |deriv (deriv (height ∘ G x i)) s| ≤ B := by
  have h : ∀ i, ∃ B, ∀ p ∈ K ×ˢ Icc (0 : ℝ) 1, ‖deriv (G p.1 i) p.2‖ ≤ B ∧
      ‖deriv (deriv (height ∘ G p.1 i)) p.2‖ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      (hG.cont_deriv i).continuousOn (s := K ×ˢ Icc (0 : ℝ) 1)
    obtain ⟨B', hB'⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      (hG.cont_deriv2 i).continuousOn (s := K ×ˢ Icc (0 : ℝ) 1)
    exact ⟨max B B', fun p hp => ⟨(hB p hp).trans (le_max_left _ _),
      (hB' p hp).trans (le_max_right _ _)⟩⟩
  choose B hB using h
  set C : ℝ := ‖horizontalCLM‖ + 1 with hC
  refine ⟨C * ∑ i, |B i|,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _),
    fun x hx i s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hB i (x, s) ⟨hx, hs⟩
  have hle : B i ≤ ∑ i, |B i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i))
  have hsum : 0 ≤ ∑ i, |B i| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hC1 : ∑ i, |B i| ≤ C * ∑ i, |B i| :=
    le_mul_of_one_le_left hsum (le_add_of_nonneg_left (norm_nonneg _))
  have hd := ((hG.smooth x i).differentiable (by simp) s).hasDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have hh := (horizontalCLM.hasFDerivAt (x := G x i s)).comp_hasDerivAt s hd
    rw [show horizontal ∘ G x i = horizontalCLM ∘ G x i from
      funext fun u => (horizontalCLM_apply _).symm, hh.deriv]
    exact (horizontalCLM.le_opNorm _).trans (mul_le_mul (by linarith) (h1.trans hle)
      (norm_nonneg _) (by positivity))
  · rw [show deriv (height ∘ G x i) s = deriv (G x i) s 2 from deriv_coord (hG.smooth x i) 2 s]
    exact (abs_coord_le _ 2).trans (((h1.trans hle)).trans hC1)
  · exact ((Real.norm_eq_abs _).ge.trans h2).trans (hle.trans hC1)

/-- Along a compact family of curves of links, two points of one component at one level are
horizontally apart by a multiple of the distance of their parameters on the circle. -/
theorem exists_separation_same (hG : IsC2Family G) (hK : IsCompact K)
    (hL : ∀ x ∈ K, IsLinkCurves (G x)) (i : Fin n) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ p ∈ K ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)),
      height (G p.1 i (p.2.1 + p.2.2)) = height (G p.1 i p.2.1) →
        c * |p.2.2| ≤ ‖horizontal (G p.1 i (p.2.1 + p.2.2)) - horizontal (G p.1 i p.2.1)‖ := by
  refine (hK.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    fun ⟨x, s, δ⟩ ⟨hx, _, hδ⟩ => ?_
  set F : X × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    G p.1 i (p.2.1 + p.2.2) - G p.1 i p.2.1
  have hF : Continuous F := ((hG.cont i).comp (continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)))).sub
    ((hG.cont i).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hflat : ∀ p : X × ℝ × ℝ, height (G p.1 i (p.2.1 + p.2.2)) = height (G p.1 i p.2.1) →
      ‖horizontal (G p.1 i (p.2.1 + p.2.2)) - horizontal (G p.1 i p.2.1)‖ = ‖F p‖ := by
    intro p hp
    rw [norm_eq_norm_horizontal (v := F p)]
    · simp only [F, ← horizontalCLM_apply, map_sub]
    · simp only [height] at hp ⊢
      simp [F, hp]
  rcases eq_or_ne δ 0 with rfl | hδ0
  · -- close parameters: compare with the velocity
    have hV0 : 0 < ‖deriv (G x i) s‖ := norm_pos_iff.2 ((hL x hx).deriv_ne_zero i s)
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (((hG.cont_deriv i).continuousAt
      (x := (x, s))).preimage_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hV0)))
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hW
    have hev : ∀ᶠ q : ℝ × X × ℝ × ℝ in 𝓝 ((0 : ℝ), x, s, (0 : ℝ)),
        q.2.1 ∈ U ∧ q.1 < ‖deriv (G x i) s‖ / 2 ∧ q.2.2.1 ∈ Metric.ball s ρ ∧
          q.2.2.1 + q.2.2.2 ∈ Metric.ball s ρ :=
      ((continuous_fst.comp continuous_snd).continuousAt.eventually_mem hU).and
        (((continuous_fst (X := ℝ) (Y := X × ℝ × ℝ)).continuousAt
            (x := ((0 : ℝ), x, s, (0 : ℝ)))).eventually_lt_const (half_pos hV0) |>.and
          (((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually_mem
            (Metric.ball_mem_nhds s hρ)).and
            (((continuous_fst.comp (continuous_snd.comp continuous_snd)).add
              (continuous_snd.comp
                  (continuous_snd.comp continuous_snd))).continuousAt.eventually_mem
              (by simpa using Metric.ball_mem_nhds s hρ))))
    filter_upwards [hev] with q ⟨hq, hc, h1, h2⟩ hh
    rw [hflat _ hh]
    have hd := norm_sub_sub_smul_le ((hG.smooth q.2.1 i).differentiable (by simp))
      (convex_ball s ρ) (V := deriv (G x i) s) (fun y hy => by
        simpa [dist_eq_norm] using hUW (show (q.2.1, y) ∈ U ×ˢ W from ⟨hq, hball hy⟩)) h1 h2
    rw [add_sub_cancel_left] at hd
    have hn : |q.2.2.2| * ‖deriv (G x i) s‖ - ‖F q.2‖ ≤
        ‖F q.2 - q.2.2.2 • deriv (G x i) s‖ := by
      rw [norm_sub_rev (F q.2), ← Real.norm_eq_abs, ← norm_smul]
      exact norm_sub_norm_le _ _
    have hd' : ‖F q.2 - q.2.2.2 • deriv (G x i) s‖ ≤
        ‖deriv (G x i) s‖ / 2 * |q.2.2.2| := by
      simp only [F]
      exact hd
    nlinarith [abs_nonneg q.2.2.2, hn, hd', hc]
  · by_cases hh : height (G x i (s + δ)) = height (G x i s)
    · have hne : 0 < ‖F (x, s, δ)‖ := norm_pos_iff.2 fun h0 => by
        obtain ⟨-, k, hk⟩ := (hL x hx).eq_imp i i _ _ (sub_eq_zero.1 h0)
        have h1 : ((k : ℤ) : ℝ) < 1 := by linarith [hδ.1, hδ.2]
        have h2 : (-1 : ℝ) < k := by linarith [hδ.1, hδ.2]
        norm_cast at h1 h2
        obtain rfl : k = 0 := by omega
        exact hδ0 (by simp at hk; linarith)
      have hc : ∀ᶠ q : ℝ × X × ℝ × ℝ in 𝓝 ((0 : ℝ), x, s, δ), q.1 * |q.2.2.2| < ‖F q.2‖ :=
        (continuous_fst.mul
          (continuous_snd.comp (continuous_snd.comp continuous_snd)).abs).continuousAt.eventually_lt
          (hF.norm.comp continuous_snd).continuousAt (by simpa using hne)
      filter_upwards [hc] with q hq hh'
      rw [hflat _ hh']
      exact hq.le
    · have hne : F (x, s, δ) 2 ≠ 0 := by
        simpa [F, height, sub_eq_zero] using hh
      have hc : ∀ᶠ q : ℝ × X × ℝ × ℝ in 𝓝 ((0 : ℝ), x, s, δ), F q.2 2 ≠ 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (hF.comp continuous_snd)).continuousAt.eventually_ne hne
      filter_upwards [hc] with q hq hh'
      exact absurd (show F q.2 2 = 0 by simp only [height] at hh'; simp [F, hh']) hq

/-- Along a compact family of curves of links, points of two components at one level are
horizontally apart. -/
theorem exists_separation_other (hG : IsC2Family G) (hK : IsCompact K)
    (hL : ∀ x ∈ K, IsLinkCurves (G x)) {i j : Fin n} (hij : i ≠ j) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ p ∈ K ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      height (G p.1 i p.2.1) = height (G p.1 j p.2.2) →
        c ≤ ‖horizontal (G p.1 i p.2.1) - horizontal (G p.1 j p.2.2)‖ := by
  refine (hK.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    fun ⟨x, s, s'⟩ ⟨hx, _, _⟩ => ?_
  set F : X × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => G p.1 i p.2.1 - G p.1 j p.2.2
  have hF : Continuous F := ((hG.cont i).comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).sub
    ((hG.cont j).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hne : 0 < ‖F (x, s, s')‖ := norm_pos_iff.2 fun h0 =>
    hij ((hL x hx).eq_imp i j _ _ (sub_eq_zero.1 h0)).1
  have hc : ∀ᶠ q : ℝ × X × ℝ × ℝ in 𝓝 ((0 : ℝ), x, s, s'), q.1 < ‖F q.2‖ :=
    continuous_fst.continuousAt.eventually_lt (hF.norm.comp continuous_snd).continuousAt hne
  filter_upwards [hc] with q hq hh
  simp only [height] at hh
  rw [norm_eq_norm_horizontal (show height (F q.2) = 0 by simp [F, height, hh])] at hq
  refine hq.le.trans (le_of_eq ?_)
  simp only [F, ← horizontalCLM_apply, map_sub]

/-- Along a compact family with critical parameters in a fixed finite set, the slope of the height
is at least a multiple of the distance to one of these parameters. -/
theorem exists_slope_bound (hG : IsC2Family G) (hK : IsCompact K) (i : Fin n) {N : ℕ}
    (q : Fin (N + 1) → ℝ)
    (hq : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, deriv (height ∘ G x i) s = 0 ↔ ∃ k, q k = s)
    (hq01 : ∀ k, q k ∈ Icc (0 : ℝ) 1) (hM : ∀ x ∈ K, IsMorseCurves (G x)) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ p ∈ K ×ˢ Icc (0 : ℝ) 1,
      ∃ k, c * |p.2 - q k| ≤ |deriv (height ∘ G p.1 i) p.2| := by
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ p ∈ K ×ˢ Icc (0 : ℝ) 1, p.1 ∈ K →
      ∃ k, c * |p.2 - q k| ≤ |deriv (height ∘ G p.1 i) p.2| := by
    refine (hK.prod isCompact_Icc).eventually_forall_of_forall_eventually fun ⟨x, s⟩ ⟨hx, hs⟩ => ?_
    by_cases h0 : deriv (height ∘ G x i) s = 0
    · obtain ⟨k, rfl⟩ := (hq x hx s hs).1 h0
      have hd : 0 < |deriv (deriv (height ∘ G x i)) (q k)| := abs_pos.2 ((hM x hx).morse i _ h0)
      obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (((hG.cont_deriv2 i).continuousAt
        (x := (x, q k))).preimage_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hd)))
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hW
      have hn : ∀ᶠ z : ℝ × X × ℝ in 𝓝 ((0 : ℝ), x, q k), z.2.1 ∈ U ∧
          z.1 < |deriv (deriv (height ∘ G x i)) (q k)| / 2 ∧ z.2.2 ∈ Metric.ball (q k) ρ :=
        ((continuous_fst.comp continuous_snd).continuousAt.eventually_mem hU).and
          (((continuous_fst (X := ℝ) (Y := X × ℝ)).continuousAt
              (x := ((0 : ℝ), x, q k))).eventually_lt_const (half_pos hd) |>.and
            ((continuous_snd.comp continuous_snd).continuousAt.eventually_mem
              (Metric.ball_mem_nhds _ hρ)))
      filter_upwards [hn] with z ⟨hz, hc, hzs⟩ hzK
      refine ⟨k, ?_⟩
      have hb := norm_sub_sub_smul_le
        (hG.differentiable_deriv_height z.2.1 i) (convex_ball (q k) ρ)
        (V := deriv (deriv (height ∘ G x i)) (q k)) (fun y hy => by
          simpa [dist_eq_norm] using hUW (show (z.2.1, y) ∈ U ×ˢ W from ⟨hz, hball hy⟩))
        (Metric.mem_ball_self hρ) hzs
      rw [(hq z.2.1 hzK (q k) (hq01 k)).2 ⟨k, rfl⟩, sub_zero, smul_eq_mul,
        Real.norm_eq_abs] at hb
      have := abs_sub_abs_le_abs_sub ((z.2.2 - q k) * deriv (deriv (height ∘ G x i)) (q k))
        (deriv (height ∘ G z.2.1 i) z.2.2)
      rw [abs_sub_comm] at this
      rw [abs_mul] at this
      nlinarith [abs_nonneg (z.2.2 - q k)]
    · have hc : ∀ᶠ z : ℝ × X × ℝ in 𝓝 ((0 : ℝ), x, s),
          z.1 * |z.2.2 - q 0| < |deriv (height ∘ G z.2.1 i) z.2.2| :=
        (continuous_fst.mul
          ((continuous_snd.comp continuous_snd).sub
              continuous_const).abs).continuousAt.eventually_lt
          ((hG.continuous_slope i).abs.comp continuous_snd).continuousAt
          (by simpa using h0)
      filter_upwards [hc] with z hz _
      exact ⟨0, hz.le⟩
  exact hev.mono fun c h p hp => h p hp hp.1

end IsC2Family

end Canon.Kontsevich
