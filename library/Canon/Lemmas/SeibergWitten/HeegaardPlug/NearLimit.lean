/-
Paths near the limits of sequences of solutions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Stationary
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# Paths near a limit

The zeros of the spinors of a sequence of solutions on a manifold with a plug tend to a holomorphic
curve. If this consists, around a time, of the lines of the points of a tuple of crossings and of a
multiple of the short orbit, then the solutions are in the end near the corresponding generator.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.HasScreenLimit.eventually_isNearLabel`: it is enough to
  know the limit on the screen.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o} {s₀ : ℝ}

/-- Where the limit has no points, there are no small spinors, uniformly on compact sets. -/
theorem PathSequence.eventually_prod_forall_notMem {K : Set M} (hK : IsCompact K)
    (h : ∀ t ∈ Icc (s₀ - 1) (s₀ + 1), ∀ x ∈ K,
      ∀ᶠ z in atTop ×ˢ 𝓝 (t, x), z.2 ∉ P.smallSet z.1) :
    ∀ᶠ z in atTop ×ˢ 𝓝 s₀, ∀ t, |t - z.2| ≤ 1 → ∀ x ∈ K, (t, x) ∉ P.smallSet z.1 := by
  have h1 : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ K, {z : (ℕ × ℝ) × (ℝ × M) |
      (z.1.2 + z.2.1, z.2.2) ∉ P.smallSet z.1.1} ∈ (atTop ×ˢ 𝓝 s₀) ×ˢ 𝓝 q := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    have h2 : Tendsto (fun z : (ℕ × ℝ) × (ℝ × M) => (z.1.1, (z.1.2 + z.2.1, z.2.2)))
        ((atTop ×ˢ 𝓝 s₀) ×ˢ 𝓝 (τ, x)) (atTop ×ˢ 𝓝 (s₀ + τ, x)) := by
      refine (tendsto_fst.comp tendsto_fst).prodMk ?_
      have h3 : Continuous fun z : ℝ × (ℝ × M) => (z.1 + z.2.1, z.2.2) := by fun_prop
      have h4 : Tendsto (fun z : (ℕ × ℝ) × (ℝ × M) => (z.1.2, z.2)) ((atTop ×ˢ 𝓝 s₀) ×ˢ 𝓝 (τ, x))
          (𝓝 (s₀, τ, x)) := by
        rw [nhds_prod_eq (x := s₀)]
        exact (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
      exact (h3.tendsto (s₀, τ, x)).comp h4
    exact h2.eventually (h (s₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x hx)
  have h2 := (isCompact_Icc.prod hK).mem_prod_nhdsSet_of_forall h1
  filter_upwards [Filter.Eventually.curry h2] with z hz t ht x hx
  have h3 := hz.self_of_nhdsSet (t - z.2, x) ⟨abs_le.1 ht, hx⟩
  simpa using h3

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {D : ℝ} {N : ℂ → S → ℕ∞} {l : ℕ}

/-- If the limit has only one point in a disc, the integrals over the disc, and over nearby discs,
are in the end its multiplicity. -/
theorem PathSequence.eventually_discDensity_eq {κ : OpenPartialHomeomorph S ℂ}
    {Φ : ℂ × S → ℝ × M} {ζ w₀ v : ℂ} {r : ℝ} (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hr : 0 < r) (hw : closedBall w₀ r ⊆ κ.target)
    (hP : ∀ w ∈ closedBall w₀ r, P.IsSteadyAt D (Φ (ζ, κ.symm w)).2)
    (hΦ : ∀ w ∈ closedBall w₀ r, P.IsBoxAt Φ (ζ, κ.symm w))
    (hN : ∀ w ∈ closedBall w₀ r, P.TendstoAt Φ N (ζ, κ.symm w)) (hv : v ∈ ball w₀ r)
    (h : ∀ w ∈ closedBall w₀ r, N ζ (κ.symm w) = if w = v then (l : ℕ∞) else 0) :
    ∀ᶠ z in atTop ×ˢ 𝓝 ζ, ∫ w in ball 0 1,
      discDensity (P.form z.1) (fun w => Φ (z.2, κ.symm (w₀ + r * w))) w = l := by
  obtain ⟨-, Q, hQ, h1⟩ := exists_eventually_discDensity_eq hκ hr hw hP hΦ hN fun w hw =>
    (h w (sphere_subset_closedBall hw)).trans (if_neg fun h1 => by
      rw [← h1, mem_ball, hw] at hv
      exact hv.false)
  have h2 : N ζ (κ.symm v) = l := (h v (ball_subset_closedBall hv)).trans (if_pos rfl)
  filter_upwards [h1] with z hz
  rw [hz, Finset.sum_eq_single v, h2, ENat.toNat_natCast]
  · exact fun w hw hwv => absurd ((h w (ball_subset_closedBall ((hQ w).1 hw).1)).trans (if_neg hwv))
      ((hQ w).1 hw).2
  · intro h3
    rw [not_not.1 fun h4 => h3 ((hQ v).2 ⟨hv, h4⟩), ENat.toNat_zero, Nat.cast_zero]

variable {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}
  {B K : ℂ → ℂ → ℕ∞} {ε s : ℝ} {y : SymmetricProductSpace S g} {k : ℕ}

section IsFine

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The lines through the discs about the crossings. -/
theorem PlugField.IsFine.mem_page_source (hε : F.IsFine ε) {p q : S}
    (hp : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) (hq : q ∈ chartDisc p (3 * ε)) {t : ℝ}
    (ht : t ∈ Ioo 1 2) : (q, t) ∈ F.page.source := by
  rw [F.page_source]
  exact ⟨fun h => disjoint_left.1 (hε.disjoint_basepoint p hp) hq ⟨0, by simp, h.symm⟩,
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd ht.1 h.not_gt,
    fun h => absurd ht.2 h.not_gt⟩

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The part of the screen off the short orbit and off the lines near a tuple of crossings is
compact. -/
theorem PlugField.IsFine.isCompact_screen_inter (hε : F.IsFine ε)
    (hy : ∀ p ∈ points y, p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) :
    IsCompact (F.screen ∩ {x | ε ≤ ‖F.winding x‖ ∧
      ∀ p ∈ points y, ∀ q ∈ chartDisc p ε, ∀ t ∈ Ioo 1 2, x ≠ F.page (q, t)}) := by
  let U : Set M := ⋃ p ∈ points y, F.page '' chartDisc p ε ×ˢ Ioo 1 2
  have hU : IsOpen U := isOpen_biUnion fun p hp => by
    refine F.page.isOpen_image_of_subset_source (IsOpen.prod ?_ isOpen_Ioo) ?_
    · exact (chartAt ℂ p).isOpen_image_symm_of_subset_target isOpen_ball
        ((ball_subset_ball (by linarith [hε.pos])).trans (hε.ball_subset p (hy p hp)))
    · rintro ⟨q, t⟩ ⟨hq, ht⟩
      exact hε.mem_page_source (hy p hp)
        (image_mono (ball_subset_ball (by linarith [hε.pos])) hq) ht
  have h1 : {x | ε ≤ ‖F.winding x‖ ∧ ∀ p ∈ points y, ∀ q ∈ chartDisc p ε, ∀ t ∈ Ioo 1 2,
      x ≠ F.page (q, t)} = {x | ε ≤ ‖F.winding x‖} ∩ Uᶜ := by
    refine ext fun x => and_congr_right fun _ => ⟨fun h h1 => ?_, fun h p hp q hq t ht h1 =>
      h (mem_iUnion₂.2 ⟨p, hp, (q, t), ⟨hq, ht⟩, h1.symm⟩)⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_iUnion₂.1 h1
    exact h p hp q.1 hq.1 q.2 hq.2 rfl
  exact F.isCompact_screen.inter_right (h1 ▸
    (isClosed_le continuous_const F.contMDiff_winding.continuous.norm).inter hU.isClosed_compl)

end IsFine

/-- Near a point of the screen where the limit has no points there are no small spinors. -/
theorem PathSequence.HasScreenLimit.eventually_notMem {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} (h : P.HasScreenLimit F D N B K) (hT : 6 < T) {x : M}
    (hx : x ∈ F.screen) (hx0 : F.winding x ≠ 0)
    (hN : ∀ q ∈ F.page.source, q.2 ∈ Icc (11 / 8) (13 / 8) → F.page q = x →
      N (2 - q.2 + (s + F.height q.1) * I) q.1 = 0)
    (hB : ∀ q ∈ F.back.source, q.2 ∈ Icc (11 / 4) (13 / 4) → F.back q = x →
      B (2 - q.2 + (s + F.backHeight q.1) * I) q.1 = 0)
    (hK : ∀ Z w : ℂ, Z.re = s → w ≠ 0 → ‖w‖ ≤ F.short.radius / 2 → K (I * Z) w = 0) :
    ∀ᶠ z in atTop ×ˢ 𝓝 (s, x), z.2 ∉ P.smallSet z.1 := by
  rcases hx with (hx | hx) | ⟨p, hp, rfl⟩
  · obtain ⟨q, hq, hqt, rfl⟩ := F.exists_page_eq hT (by norm_num) (by norm_num) hx hx0
    have h1 : F.pageMap (2 - q.2 + (s + F.height q.1) * I, q.1) = (s, F.page q) := by
      simp [PlugField.pageMap, discMap]
    rw [← h1]
    obtain ⟨h2, h3, h4⟩ := h.page (2 - q.2 + (s + F.height q.1) * I, q.1) (by simpa using hq)
      (by simpa using hqt)
    exact (h4.eq_zero_iff h2 h3.map_nhds).1 (hN q hq hqt rfl)
  · obtain ⟨q, hq, hqt, rfl⟩ := F.exists_back_eq hT (by norm_num) (by linarith) hx hx0
    have h1 : F.backMap (2 - q.2 + (s + F.backHeight q.1) * I, q.1) = (s, F.back q) := by
      simp [PlugField.backMap, discMap]
    rw [← h1]
    obtain ⟨h2, h3, h4⟩ := h.back (2 - q.2 + (s + F.backHeight q.1) * I, q.1) (by simpa using hq)
      (by simpa using hqt)
    exact (h4.eq_zero_iff h2 h3.map_nhds).1 (hB q hq hqt rfl)
  · let w : ℂ := exp (-(p.1 * F.short.rotation 0) * I) * p.2
    have h1 : ‖w‖ = ‖p.2‖ := by
      have h2 := norm_exp_ofReal_mul_I (-(p.1 * F.short.rotation 0))
      push_cast at h2
      rw [norm_mul, h2, one_mul]
    have h2 : F.tubeMap (I * (s + p.1 * I), w) = (s, F.short p) := by
      have h3 : (I * (s + p.1 * I) : ℂ).re = -p.1 := by simp
      have h4 : (I * (s + p.1 * I) : ℂ).im = s := by simp
      rw [PlugField.tubeMap, h3, h4, neg_neg]
      refine congrArg (fun z => (s, F.short (p.1, z))) ?_
      rw [← mul_assoc, ← exp_add]
      simp
    have h3 : w ≠ 0 := fun h4 => hx0 ((F.winding_eq_zero_iff _).2 ⟨p.1, by
      rw [show p = (p.1, 0) from Prod.ext rfl (norm_eq_zero.1 (h1 ▸ norm_eq_zero.2 h4))]⟩)
    rw [← h2]
    obtain ⟨h4, h5, h6⟩ := h.short (I * (s + p.1 * I), w) (h1.trans_le hp)
    exact (h6.eq_zero_iff h4 h5.map_nhds).1 (hK _ w (by simp) h3 (h1.trans_le hp))

variable [IsManifold 𝓘(ℂ) ω S]

/-- **Near a generator**: if the limit near the time `s` consists, on the screen, of the lines of
the points of a tuple and of the short orbit, the paths are near the generator. -/
theorem PathSequence.HasScreenLimit.eventually_isNearLabel {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} (h : P.HasScreenLimit F D N B K)
    (hT : 6 < T) (hε : F.IsFine ε)
    (hy : ∀ p ∈ points y, p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b)
    (hN : ∀ t ∈ Icc (s - 1) (s + 1), ∀ q ∈ F.page.source, q.2 ∈ Icc (11 / 8) (13 / 8) →
      (∀ p ∈ points y, q.1 ∉ chartDisc p ε) → N (2 - q.2 + (t + F.height q.1) * I) q.1 = 0)
    (hN1 : ∀ p ∈ points y, ∃ q ∈ chartDisc p ε, ∀ p' ∈ chartDisc p (3 * ε),
      (p' = q → N (1 / 2 + s * I) p' = 1) ∧ (p' ≠ q → N (1 / 2 + s * I) p' = 0))
    (hB : ∀ t ∈ Icc (s - 1) (s + 1), ∀ q ∈ F.back.source, q.2 ∈ Icc (11 / 4) (13 / 4) →
      ε ≤ ‖F.winding (F.back q)‖ → B (2 - q.2 + (t + F.backHeight q.1) * I) q.1 = 0)
    (hK : ∀ Z w : ℂ, Z.re ∈ Icc (s - 1) (s + 1) → ‖w‖ ≤ F.short.radius / 2 →
      K (I * Z) w = if w = 0 then (k : ℕ∞) else 0) :
    ∀ᶠ z in atTop ×ˢ 𝓝 s, IsNearLabel P F ε y k z.1 z.2 := by
  have hr := F.short.radius_pos
  have h1 := P.eventually_prod_forall_notMem (s₀ := s) (hε.isCompact_screen_inter hy)
    fun t ht x hx => h.eventually_notMem hT hx.1
      (fun h1 => hε.pos.not_ge (hx.2.1.trans_eq (by rw [h1, norm_zero])))
      (fun q hq hqt hqx => hN t ht q hq hqt fun p hp hpq => hx.2.2 p hp q.1 hpq q.2
        ⟨by linarith [hqt.1], by linarith [hqt.2]⟩ hqx.symm)
      (fun q hq hqt hqx => hB t ht q hq hqt (hqx ▸ hx.2.1))
      fun Z w hZ hw0 hw => (hK Z w (hZ ▸ ht) hw).trans (if_neg hw0)
  have h2 : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s, ∀ p ∈ points y, ∫ w in ball 0 1,
      discDensity (P.form z.1) (fun w =>
        (z.2, F.page ((chartAt ℂ p).symm (chartAt ℂ p p + 2 * ε * w), 3 / 2))) w = 1 := by
    refine (eventually_all_finite (points y).finite_toSet).2 fun p hp => ?_
    have hr' : 0 < 2 * ε := by linarith [hε.pos]
    have hball : closedBall (chartAt ℂ p p) (2 * ε) ⊆ ball (chartAt ℂ p p) (3 * ε) :=
      closedBall_subset_ball (by linarith [hε.pos])
    have hpage (w : ℂ) (hw : w ∈ ball (chartAt ℂ p p) (3 * ε)) :=
      h.page (1 / 2 + s * I, (chartAt ℂ p).symm w) (by
        have h3 : (1 / 2 + s * I : ℂ).re = 1 / 2 := by simp
        exact hε.mem_page_source (hy p hp) ⟨w, hw, rfl⟩ (by rw [h3]; norm_num)) (by
        have h3 : (1 / 2 + s * I : ℂ).re = 1 / 2 := by simp
        rw [h3]
        norm_num)
    have hv' (v : ℂ) (hv : v ∈ ball (chartAt ℂ p p) ε) : v ∈ (chartAt ℂ p).symm.source :=
      hε.ball_subset p (hy p hp) (ball_subset_ball (by linarith [hε.pos]) hv)
    obtain ⟨_, ⟨v, hv, rfl⟩, hNq⟩ := hN1 p hp
    have h3 := PathSequence.eventually_discDensity_eq (N := N) (l := 1) (ζ := 1 / 2 + s * I)
      (v := v) (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p) hr'
      (hball.trans (hε.ball_subset p (hy p hp)))
      (fun w hw => (hpage w (hball hw)).1) (fun w hw => (hpage w (hball hw)).2.1)
      (fun w hw => (hpage w (hball hw)).2.2) (ball_subset_ball (by linarith [hε.pos]) hv)
      fun w hw => by
        split_ifs with h4
        · exact (hNq _ ⟨w, hball hw, rfl⟩).1 (h4 ▸ rfl)
        · exact (hNq _ ⟨w, hball hw, rfl⟩).2 fun h5 => h4 ((chartAt ℂ p).symm.injOn
            (hε.ball_subset p (hy p hp) (hball hw)) (hv' v hv) h5)
    have h4 : Tendsto (fun z : ℕ × ℝ => (z.1, 1 / 2 + z.2 * I)) (atTop ×ˢ 𝓝 s)
        (atTop ×ˢ 𝓝 (1 / 2 + s * I)) := by
      have h4 : Continuous fun s : ℝ => (1 / 2 + s * I : ℂ) := by fun_prop
      exact tendsto_fst.prodMk ((h4.tendsto s).comp tendsto_snd)
    filter_upwards [h4.eventually h3] with z hz
    refine (setIntegral_congr_fun (measurableSet_ball (x := (0 : ℂ)) (ε := 1)) fun w hw =>
      discDensity_congr ?_).trans (hz.trans Nat.cast_one)
    filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
    have h5 : chartAt ℂ p p + (2 * ε : ℝ) * w' ∈ ball (chartAt ℂ p p) (3 * ε) := by
      rw [mem_ball, dist_self_add_left, norm_mul, norm_real, Real.norm_of_nonneg hr'.le]
      nlinarith [mem_ball_zero_iff.1 hw', hε.pos]
    have h6 : F.height ((chartAt ℂ p).symm (chartAt ℂ p p + (2 * ε : ℝ) * w')) = 0 :=
      F.height_eq_zero _ fun h7 =>
        disjoint_left.1 (hε.disjoint_basepoint p (hy p hp)) ⟨_, h5, rfl⟩ h7
    have h7 : (1 / 2 + z.2 * I : ℂ).im = z.2 := by simp
    have h8 : 2 - (1 / 2 + z.2 * I : ℂ).re = 3 / 2 := by
      have h9 : (1 / 2 + z.2 * I : ℂ).re = 1 / 2 := by simp
      rw [h9]
      norm_num
    push_cast at h6 ⊢
    rw [PlugField.pageMap, discMap, h6, h7, h8, sub_zero]
  have h3 : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s, ∫ w in ball 0 1, discDensity (P.form z.1)
      (fun w => (z.2, F.short (0, F.short.radius / 2 * w))) w = k := by
    have hs (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) (F.short.radius / 2)) :=
      h.short (I * s, w) (mem_closedBall_zero_iff.1 hw)
    have hs₀ : (s : ℂ).re ∈ Icc (s - 1) (s + 1) := by
      rw [ofReal_re]
      constructor <;> linarith
    have h3 := PathSequence.eventually_discDensity_eq (N := K) (Φ := F.tubeMap) (κ := .refl ℂ)
      (ζ := I * s) (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)) (half_pos hr)
      (subset_univ _) (fun w hw => (hs w hw).1) (fun w hw => (hs w hw).2.1)
      (fun w hw => (hs w hw).2.2) (mem_ball_self (half_pos hr))
      fun w hw => hK s w hs₀ (mem_closedBall_zero_iff.1 hw)
    have h4 : Tendsto (fun z : ℕ × ℝ => (z.1, I * z.2)) (atTop ×ˢ 𝓝 s)
        (atTop ×ˢ 𝓝 (I * s)) := by
      have h4 : Continuous fun s : ℝ => (I * s : ℂ) := by fun_prop
      exact tendsto_fst.prodMk ((h4.tendsto s).comp tendsto_snd)
    filter_upwards [h4.eventually h3] with z hz
    refine (setIntegral_congr_fun (measurableSet_ball (x := (0 : ℂ)) (ε := 1)) fun w hw =>
      discDensity_congr (.of_forall fun w' => ?_)).trans hz
    simp [PlugField.tubeMap]
  filter_upwards [h1, h2, h3] with z h1 h2 h3
  exact ⟨fun t ht x hx h0 hxy => h1 t ht x ⟨hx, h0, hxy⟩, h2, h3⟩

omit [T2Space M] in
/-- A limit of a sequence on a manifold with a plug is one on the screen. -/
theorem IsPlugSequence.hasScreenLimit {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} (h : IsPlugSequence F A D P)
    (hL : HasLimit P (F 0) N B K) : P.HasScreenLimit (F 0) D N B K where
  page q hq _ := ⟨h.isSteadyAt (.inl (.inl ((F 0).page.map_source hq))), h.isBoxAt_pageMap hq,
    hL.page q hq⟩
  back q hq _ := ⟨h.isSteadyAt (.inl (.inr ((F 0).back.map_source hq))), h.isBoxAt_backMap hq,
    hL.back q hq⟩
  short q hq := have hq := hq.trans_lt (half_lt_self (F 0).short.radius_pos)
    ⟨h.isSteadyAt_tubeMap hq, h.isBoxAt_tubeMap hq, hL.short q hq⟩

end SeibergWitten.HeegaardPlug
