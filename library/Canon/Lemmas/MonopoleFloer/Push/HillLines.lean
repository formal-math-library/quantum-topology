/-
Trajectories near a hill at the boundary of the blow-up.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.HillCoefficient
import Canon.Lemmas.Analysis.SemilinearFlow.RadiiForHills
import Canon.Lemmas.MonopoleFloer.Push.Basic

/-!
# Trajectories near a hill

A low hill at the boundary changes the equation of a flow with a radius by a small term, for the
trajectories near a given one.  This term is a map of paths, given by the radii of the paths which
have the same rates.

## Main results

* `SemilinearFlow.IsRadialFlow.exists_replacesTerm`: trajectories off the boundary.
* `SemilinearFlow.IsRadialFlow.exists_replacesTerm_of_eq_zero`: trajectories in the boundary, which
  are lifted to the inner slope.
* `SemilinearFlow.IsRadialFlow.exists_replacesTerm_const`: the trajectories across the top.
-/

open Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace MonopoleFloer.IsHillProfile

variable {k : ℝ → ℝ} {C K : ℝ} (hk : IsHillProfile k C K)
include hk

/-- The function rises up to the top. -/
private theorem strictMonoOn : StrictMonoOn k (Iic (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) hk.contDiff.continuous.continuousOn fun x hx =>
    hk.deriv_pos x (by rwa [interior_Iic] at hx)

/-- The function falls from the top on. -/
private theorem strictAntiOn : StrictAntiOn k (Icc (1 / 2) 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) hk.contDiff.continuous.continuousOn fun x hx =>
    hk.deriv_neg x (by rwa [interior_Icc] at hx)

/-- The outer slope is not negative. -/
theorem nonneg {x : ℝ} (hx : 1 / 2 ≤ x) : 0 ≤ k x := by
  rcases le_total x 1 with h1 | h1
  · exact (hk.eq_zero 1 le_rfl).symm.trans_le
      (hk.strictAntiOn.antitoneOn ⟨hx, h1⟩ ⟨by norm_num, le_rfl⟩ h1)
  · exact (hk.eq_zero x h1).ge

/-- The height is positive. -/
theorem pos : 0 < K := by
  have h1 := hk.strictAntiOn ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    (by norm_num : (1 / 2 : ℝ) < 1)
  rwa [hk.eq_zero 1 le_rfl, hk.apply_half] at h1

/-- The values on the inner slope. -/
theorem exists_rising {l : ℝ} (hl : l ∈ Ioo (-C) K) :
    ∃ s ∈ Ioo (1 / 4 : ℝ) (1 / 2), k s = l ∧ ∀ x, s < x → x ≤ 1 / 2 → l < k x := by
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ioo (1 / 4 : ℝ) (1 / 2), k s = l :=
    intermediate_value_Ioo (by norm_num) hk.contDiff.continuous.continuousOn
      (by rwa [hk.apply_quarter, hk.apply_half])
  exact ⟨s, hs, rfl, fun x hx hx' => hk.strictMonoOn hs.2.le hx' hx⟩

/-- The values on the outer slope. -/
theorem exists_falling {l : ℝ} (hl : l ∈ Ioo 0 K) : ∃ s ∈ Ioo (1 / 2 : ℝ) 1, k s = l ∧
    (∀ x ∈ Ico (1 / 2) s, l < k x) ∧ ∀ x, s < x → k x < l := by
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ioo (1 / 2 : ℝ) 1, k s = l :=
    intermediate_value_Ioo' (by norm_num) hk.contDiff.continuous.continuousOn
      (by rwa [hk.eq_zero 1 le_rfl, hk.apply_half])
  refine ⟨s, hs, rfl, fun x hx => hk.strictAntiOn ⟨hx.1, (hx.2.trans hs.2).le⟩
    (Ioo_subset_Icc_self hs) hx.2, fun x hx => ?_⟩
  rcases le_total x 1 with h1 | h1
  · exact hk.strictAntiOn (Ioo_subset_Icc_self hs) ⟨(hs.1.trans hx).le, h1⟩ hx
  · exact (hk.eq_zero x h1).trans_lt hl.1

end MonopoleFloer.IsHillProfile

namespace SemilinearFlow

open MonopoleFloer (IsHillProfile)

variable {ι H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H}
  {U : Set H} {N : P → H → H} {Λ : P → H → ℝ} {ρ : H → ℝ} {E : H → H}
  (h : IsRadialFlow b lam J U N Λ ρ E) {k : ℝ → ℝ} {C K : ℝ} {x x' : H} {y : ℝ →ᵇ H}
include h

/-- **Trajectories off the boundary.**  Near such a trajectory, whose limits may be on the boundary,
a low hill is a small term.  The limits on the boundary are replaced by others on the two slopes. -/
theorem IsRadialFlow.exists_replacesTerm (hk : IsHillProfile k C K)
    (hy : IsFlowLine b lam (N 0) x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    (h0 : ∀ t, 0 < ρ (y t)) (h₀ : 0 < ρ x ∨ ρ x = 0 ∧ -Λ 0 x ∈ Ioo 0 K)
    (h₁ : 0 < ρ x' ∨ ρ x' = 0 ∧ -Λ 0 x' ∈ Ioo (-C) 0) :
    ∃ r M, ReplacesTerm b lam J (N 0) y (𝓝 0 ×ˢ 𝓝[>] 0) (hillTerm N ρ E k) (fun _ _ => True) r M ∧
      ∀ᶠ p in 𝓝 0 ×ˢ 𝓝[>] 0, ∀ z ∈ closedBall y r, ∀ g : ℝ → ℝ, Continuous g →
        IsSolution b lam (fun t => -(hillTerm N ρ E k p (z t) + g t • J (z t))) z →
        (∀ t, 0 < ρ (z t)) ∧
        (ρ x = 0 → ∀ᶠ t in atBot, ρ (z t) ^ 2 / p.2 ^ 2 ∈ Ioo (1 / 2) 1) ∧
        (ρ x' = 0 → ∀ᶠ t in atTop, ρ (z t) ^ 2 / p.2 ^ 2 ∈ Ioo (1 / 4) (1 / 2)) := by
  obtain ⟨S, hSU, hS, hyS⟩ := exists_isCompact_subset_of_tendsto hy.continuous hy.tendsto_atBot
    hy.tendsto_atTop hyU hx hx'
  have hkc := hk.contDiff.continuous
  have hΛ : ContDiffOn ℝ ∞ (fun p : P × H => Λ p.1 p.2) (univ ×ˢ U) := h.contDiffOn.snd.fst
  have hρ : ContDiffOn ℝ ∞ ρ U := (h.contDiffOn.comp (f := fun a => ((0 : P), a)) (by fun_prop)
    fun a ha => ⟨mem_univ _, ha⟩).snd.snd.fst
  -- the place on the inner slope
  obtain ⟨s₁, hs₁, hend₁⟩ : ∃ s ∈ Ioo (1 / 4 : ℝ) (1 / 2), 0 < ρ x' ∨ s ∈ Ioo 0 1 ∧ 0 < Λ 0 x' ∧
      k s = -Λ 0 x' ∧ 0 < deriv k s ∧ ∀ v, s < v → -Λ 0 x' < k v := by
    rcases h₁ with h₁ | ⟨-, h₁⟩
    · exact ⟨3 / 8, by norm_num, .inl h₁⟩
    obtain ⟨s, hs, hks, hgt⟩ := hk.exists_rising ⟨h₁.1, h₁.2.trans hk.pos⟩
    refine ⟨s, hs, .inr ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [h₁.2], hks,
      hk.deriv_pos s hs.2, fun v hv => ?_⟩⟩
    rcases le_total v (1 / 2) with h2 | h2
    · exact hgt v hv h2
    · exact h₁.2.trans_le (hk.nonneg h2)
  -- the place on the outer slope
  obtain ⟨s₀, hs₀, hend₀⟩ : ∃ s ∈ Ioo (1 / 2 : ℝ) 1, 0 < ρ x ∨ s ∈ Ioo 0 1 ∧ 0 < -Λ 0 x ∧
      -k s = - -Λ 0 x ∧ 0 < deriv (fun v => -k v) s ∧ ∀ v, s < v → - -Λ 0 x < -k v := by
    rcases h₀ with h₀ | ⟨-, h₀⟩
    · exact ⟨3 / 4, by norm_num, .inl h₀⟩
    obtain ⟨s, hs, hks, -, hlt⟩ := hk.exists_falling h₀
    refine ⟨s, hs, .inr ⟨⟨by linarith [hs.1], hs.2⟩, h₀.1, by rw [hks], ?_, fun v hv =>
      neg_lt_neg (hlt v hv)⟩⟩
    rw [deriv.fun_neg]
    exact neg_pos.2 (hk.deriv_neg s hs)
  set ν := min (min (s₁ - 1 / 4) (1 / 2 - s₁)) (min (s₀ - 1 / 2) (1 - s₀)) with hν
  have hν0 : 0 < ν := lt_min (lt_min (sub_pos.2 hs₁.1) (sub_pos.2 hs₁.2))
    (lt_min (sub_pos.2 hs₀.1) (sub_pos.2 hs₀.2))
  obtain ⟨r₁, hr₁, κ₁, hκ₁, hκ₁'⟩ := exists_hillCoefficient h.isOpen hΛ hρ hk.contDiff hk.eq_zero hS
    hSU hyS h0 hx' hy.tendsto_atTop hν0 hend₁
  -- the other direction of the time
  set neg : (ℝ →ᵇ H) → ℝ →ᵇ H := fun z => z.compContinuous ⟨fun t => -t, continuous_neg⟩ with hneg
  obtain ⟨r₀, hr₀, κ₀, hκ₀, hκ₀'⟩ := exists_hillCoefficient h.isOpen
    (Λ := fun p a => -Λ p a) hΛ.neg hρ hk.contDiff.neg
    (fun v hv => by rw [hk.eq_zero v hv, neg_zero]) hS hSU (y := neg y) (fun t => hyS _)
    (fun t => h0 _) hx (hy.tendsto_atBot.comp tendsto_neg_atTop_atBot) hν0 hend₀
  set β : P × ℝ → (ℝ →ᵇ H) → ℝ → ℝ := fun p z t => κ₁ p z t - κ₀ p (neg z) (-t) with hβ
  have hdist (z z' : ℝ →ᵇ H) : dist (neg z) (neg z') ≤ dist z z' :=
    (BoundedContinuousFunction.dist_le dist_nonneg).2 fun t => z.dist_coe_le_dist (g := z') (-t)
  have hball {r : ℝ} (hr : r ≤ min r₁ r₀) {z : ℝ →ᵇ H} (hz : z ∈ closedBall y r) :
      z ∈ closedBall y r₁ ∧ neg z ∈ closedBall (neg y) r₀ :=
    ⟨closedBall_subset_closedBall (hr.trans (min_le_left _ _)) hz,
      (hdist z y).trans ((mem_closedBall.1 hz).trans (hr.trans (min_le_right _ _)))⟩
  have hβle (η : ℝ) (hη : 0 < η) : ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ),
      ∀ z ∈ closedBall y (min r₁ r₀), Continuous (β p z) ∧ ∀ z' ∈ closedBall y (min r₁ r₀), ∀ t,
        |β p z t| ≤ η ∧ |β p z t - β p z' t| ≤ η * ‖z - z'‖ := by
    filter_upwards [hκ₁ (η / 2) (half_pos hη), hκ₀ (η / 2) (half_pos hη)] with p h2 h3 z hz
    obtain ⟨h4, -, h5⟩ := h2 z (hball le_rfl hz).1
    obtain ⟨h6, -, h7⟩ := h3 (neg z) (hball le_rfl hz).2
    refine ⟨h4.sub (h6.comp continuous_neg), fun z' hz' t => ?_⟩
    obtain ⟨h8, h9⟩ := h5 z' (hball le_rfl hz').1 t
    obtain ⟨h10, h11⟩ := h7 (neg z') (hball le_rfl hz').2 (-t)
    have h12 := hdist z z'
    rw [dist_eq_norm, dist_eq_norm] at h12
    refine ⟨(abs_sub _ _).trans (by linarith), ?_⟩
    have h13 : β p z t - β p z' t = κ₁ p z t - κ₁ p z' t -
        (κ₀ p (neg z) (-t) - κ₀ p (neg z') (-t)) := by
      simp only [hβ]
      ring
    rw [h13]
    exact (abs_sub _ _).trans (by nlinarith)
  obtain ⟨r, hr, hrs, hzU, M, hval, hM⟩ := exists_map_add_smul h.isOpen (I := N) (E := E)
    (h.contDiffOn.fst.prodMk h.contDiffOn.snd.snd.snd) hS hSU hyS (l := 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ))
    tendsto_fst (lt_min hr₁ hr₀) hβle
  -- the coefficient is the term of the hill along the solutions
  have hkey : ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ), ∀ z ∈ closedBall y r, Continuous (β p z) ∧
      0 < ρ (z 0) ∧ ((∀ t, HasDerivAt (fun t => ρ (z t)) (-(Λ p.1 (z t) * ρ (z t) + β p z t)) t) →
        ∀ t, β p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t)) ∧
      (IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ (fun t => ρ (z t)) →
        (∀ t, β p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t)) ∧
        (ρ x = 0 → ∀ᶠ t in atBot, |ρ (z t) ^ 2 / p.2 ^ 2 - s₀| < ν) ∧
        (ρ x' = 0 → ∀ᶠ t in atTop, |ρ (z t) ^ 2 / p.2 ^ 2 - s₁| < ν)) := by
    filter_upwards [hκ₁', hκ₀', hκ₁ 1 one_pos, hκ₀ 1 one_pos, hβle 1 one_pos]
      with p h2 h3 h4 h5 h6 z hz
    obtain ⟨hpos, hA, hB⟩ := h2 z (hball hrs hz).1
    obtain ⟨-, hA', hB'⟩ := h3 (neg z) (hball hrs hz).2
    have hzero := (h4 z (hball hrs hz).1).2.1
    have hzero' := (h5 (neg z) (hball hrs hz).2).2.1
    have h7 (t) (ht : 0 ≤ t) : β p z t = κ₁ p z t := by
      simp only [hβ, hzero' (-t) (neg_nonpos.2 ht), sub_zero]
    have h8 (t) (ht : 0 ≤ t) : β p z (-t) = -κ₀ p (neg z) t := by
      simp only [hβ, hzero (-t) (neg_nonpos.2 ht), zero_sub, neg_neg]
    have hneg' (t : ℝ) : neg z (-t) = z t := congrArg z (neg_neg t)
    have h9 (h10 : ∀ t ∈ Ici (0 : ℝ), κ₁ p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t))
        (h11 : ∀ t ∈ Ici (0 : ℝ), κ₀ p (neg z) t =
          -k (ρ (neg z t) ^ 2 / p.2 ^ 2) * ρ (neg z t)) (t) :
        β p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t) := by
      rcases le_total 0 t with ht | ht
      · rw [h7 t ht, h10 t ht]
      · have h12 := h8 (-t) (neg_nonneg.2 ht)
        rw [h11 _ (neg_nonneg.2 ht), neg_neg] at h12
        rw [h12, hneg']
        ring
    refine ⟨(h6 z (closedBall_subset_closedBall hrs hz)).1, hpos, fun h10 => h9 (hA fun t ht =>
      h7 t ht ▸ (h10 t).hasDerivWithinAt) (hA' fun t ht => ?_), fun h10 => ?_⟩
    · refine (((h10 (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_).hasDerivWithinAt
      rw [h8 t ht]
      show (-1 : ℝ) • -(Λ p.1 (z (-t)) * ρ (z (-t)) + -κ₀ p (neg z) t) =
        -(-Λ p.1 (z (-t)) * ρ (z (-t)) + κ₀ p (neg z) t)
      rw [smul_eq_mul]
      ring
    · obtain ⟨h11, h12⟩ := hB (h10.mono (subset_univ _))
      obtain ⟨h13, h14⟩ := hB' (h10.neg.mono fun _ _ => mem_univ _)
      exact ⟨h9 h11 h13, fun hx => (tendsto_neg_atBot_atTop.eventually (h14 hx)).mono fun t ht => by
        rwa [hneg'] at ht, h12⟩
  refine ⟨r, M, ⟨hr, hM, ?_⟩, ?_⟩
  · filter_upwards [hkey, hval] with p hkey hval z hz g hg
    obtain ⟨hc, hpos, hA, hB⟩ := hkey z hz
    have hterm (h2 : ∀ t, β p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t)) :
        (fun t => -(M p z t + g t • J (z t))) =
          fun t => -(hillTerm N ρ E k p (z t) + g t • J (z t)) := by
      funext t
      rw [hval z hz, h2, hillTerm]
    rw [and_true]
    constructor
    · intro hs
      have h2 := hs
      simp only [hval z hz] at h2
      rwa [← hterm (hA (h.hasDerivAt p.1 hc hg z.continuous (hzU z hz) h2))]
    · intro hs
      rwa [hterm (hB (h.isRadiusOn hkc z.continuous (hzU z hz) hg hs hpos)).1]
  · filter_upwards [hkey] with p hkey z hz g hg hs
    obtain ⟨-, hpos, -, hB⟩ := hkey z hz
    have h2 := h.isRadiusOn hkc z.continuous (hzU z hz) hg hs hpos
    obtain ⟨-, h3, h4⟩ := hB h2
    have h8 := le_min_iff.1 (min_le_left (min (s₁ - 1 / 4) (1 / 2 - s₁)) _ : ν ≤ _)
    have h9 := le_min_iff.1 (min_le_right _ (min (s₀ - 1 / 2) (1 - s₀)) : ν ≤ _)
    refine ⟨fun t => h2.pos t (mem_univ t), fun hx => (h3 hx).mono fun t ht => ?_,
      fun hx => (h4 hx).mono fun t ht => ?_⟩ <;> rw [abs_lt] at ht <;>
        constructor <;> linarith [ht.1, ht.2, h8.1, h8.2, h9.1, h9.2]

/-- **Trajectories in the boundary** are lifted to the inner slope of a hill: the radii are given by
the rates, and the solutions near the trajectory solve the equation without the hill up to a small
term. -/
theorem IsRadialFlow.exists_replacesTerm_of_eq_zero (hk : IsHillProfile k C K)
    (hy : IsFlowLine b lam (innerTerm N Λ ρ E 0) x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U)
    (hx' : x' ∈ U) (hΛ : ∀ t, -Λ 0 (y t) ∈ Ioo (-C) K)
    (h₀ : -Λ 0 x ∈ Ioo (-C) K) (h₁ : -Λ 0 x' ∈ Ioo (-C) K) :
    ∃ r M, ReplacesTerm b lam J (innerTerm N Λ ρ E 0) y (𝓝 0 ×ˢ 𝓝[>] 0) (hillTerm N ρ E k)
      (fun p z => ∀ t, 0 < ρ (z t) ∧ ρ (z t) ^ 2 / p.2 ^ 2 ∈ Ioo (1 / 4) (1 / 2)) r M := by
  obtain ⟨S, hSU, hS, hyS⟩ := exists_isCompact_subset_of_tendsto
    (U := U ∩ {a | -Λ 0 a ∈ Ioo (-C) K}) hy.continuous hy.tendsto_atBot hy.tendsto_atTop
    (fun t => ⟨hyU t, hΛ t⟩) ⟨hx, h₀⟩ ⟨hx', h₁⟩
  obtain ⟨C₀, hC₀, hnear⟩ := exists_forall_abs_sub_le h.isOpen h.contDiffOn.snd.fst hS
    (fun a ha => (hSU ha).1) hyS
  -- the rates stay away from the ends
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ > 0, ∀ a ∈ S, -Λ 0 a ∈ Icc (-C + 2 * σ) (K - 2 * σ) := by
    have h2 : ContinuousOn (Λ 0) S := (h.contDiffOn.continuousOn.comp (f := fun a => ((0 : P), a))
      (by fun_prop) fun a ha => ⟨mem_univ _, (hSU ha).1⟩).snd.fst
    obtain ⟨σ, hσ, h3⟩ := hS.exists_forall_le' (f := fun a => min (C - Λ 0 a) (K + Λ 0 a))
      ((continuousOn_const.sub h2).inf (continuousOn_const.add h2)) (a := 0) fun a ha =>
        lt_min (by linarith [(hSU ha).2.1]) (by linarith [(hSU ha).2.2])
    refine ⟨σ / 2, half_pos hσ, fun a ha => ?_⟩
    have h4 := le_min_iff.1 (h3 a ha)
    constructor <;> linarith [h4.1, h4.2]
  obtain ⟨s, hs, hs'⟩ := hnear σ hσ
  obtain ⟨C₁, hC₁⟩ := exists_isRadiusOn_univ hk.contDiff (s₁ := 1 / 4) (s₂ := 1 / 2) (by norm_num)
    (by norm_num) (fun x hx => hk.deriv_pos x hx.2) (κ₁ := -C + σ) (κ₂ := K - σ)
    (by rw [hk.apply_quarter]; linarith) (by rw [hk.apply_half]; linarith)
  have h2 := h.exists_replacesTerm_of_radii hk.contDiff hk.eq_zero hS (fun a ha => (hSU ha).1) hyS
    (G := fun δ r => ∀ t, r t ^ 2 / δ ^ 2 ∈ Ioo (1 / 4) (1 / 2)) (C := max 1 (C₁ * C₀)) hs ?_
  · obtain ⟨r, -, -, M, hM⟩ := h2
    simp only [forall_and] at hM ⊢
    exact ⟨r, M, hM⟩
  filter_upwards [eventually_norm_le_and_pos hs] with p hp z hz
  have hrate {z : ℝ →ᵇ H} (hz : z ∈ closedBall y s) (t : ℝ) :
      -Λ p.1 (z t) ∈ Icc (-C + σ) (K - σ) := by
    have h3 := abs_le.1 (((hs' p.1 hp.1 z hz).2 t).2.2.1)
    have h4 := hσ' _ (hyS t)
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  obtain ⟨h3, h4⟩ := hC₁ p.2 hp.2
  refine ⟨h3 (hs' p.1 hp.1 z hz).1 (hrate hz), fun z' hz' r r' hr hG hr' hG' t => ?_⟩
  obtain ⟨h5, h6⟩ := h4 hr hr' (m := C₀ * ‖z - z'‖) (fun t => ⟨hG t, hG' t, hrate hz t, hrate hz' t,
    ((hs' p.1 hp.1 z hz).2 t).2.2.2 z' hz'⟩) t
  have h7 : C₁ * p.2 * (C₀ * ‖z - z'‖) ≤ max 1 (C₁ * C₀) * p.2 * ‖z - z'‖ :=
    le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right 1 (C₁ * C₀)) hp.2.le) (norm_nonneg (z - z')))
  refine ⟨?_, h5.trans h7, h6.trans h7⟩
  have h8 := (hG t).2
  rw [← div_pow] at h8
  have h9 : r t / p.2 ≤ 1 := (abs_le_of_sq_le_sq' (by linarith) zero_le_one).2
  exact ((div_le_one hp.2).1 h9).trans (le_mul_of_one_le_left hp.2.le (le_max_left _ _))

/-- **The trajectories across the top** of a hill, near a point of the boundary, from the outer
slope to the inner one. -/
theorem IsRadialFlow.exists_replacesTerm_const (hk : IsHillProfile k C K) (hC : 0 ≤ C) (hx : x ∈ U)
    (hΛ : -Λ 0 x ∈ Ioo 0 K) :
    ∃ r M, ReplacesTerm b lam J (innerTerm N Λ ρ E 0) (.const ℝ x) (𝓝 0 ×ˢ 𝓝[>] 0)
      (hillTerm N ρ E k) (fun p z => (∀ t, 0 < ρ (z t)) ∧ ρ (z 0) ^ 2 / p.2 ^ 2 = 1 / 2) r M ∧
      ∀ᶠ p in 𝓝 0 ×ˢ 𝓝[>] 0, ∀ z ∈ closedBall (BoundedContinuousFunction.const ℝ x) r,
        ∀ g : ℝ → ℝ, Continuous g →
        IsSolution b lam (fun t => -(hillTerm N ρ E k p (z t) + g t • J (z t))) z →
        0 < ρ (z 0) → ρ (z 0) ^ 2 / p.2 ^ 2 = 1 / 2 →
        (∀ᶠ t in atBot, ρ (z t) ^ 2 / p.2 ^ 2 ∈ Ioo (1 / 2) 1) ∧
        ∀ᶠ t in atTop, ρ (z t) ^ 2 / p.2 ^ 2 ∈ Ioo (1 / 4) (1 / 2) := by
  have hkc := hk.contDiff.continuous
  obtain ⟨s₁, hs₁, hks₁, hgt₁⟩ := hk.exists_rising (l := -Λ 0 x) ⟨by linarith [hΛ.1], hΛ.2⟩
  obtain ⟨s₂, hs₂, hks₂, hgt₂, -⟩ := hk.exists_falling hΛ
  have hgt (v) (hv : v ∈ Ioo s₁ s₂) : -Λ 0 x < k v := by
    rcases le_total v (1 / 2) with h2 | h2
    · exact hgt₁ v hv.1 h2
    · exact hgt₂ v ⟨h2, hv.2⟩
  set ν := min (min (s₁ - 1 / 4) (1 / 2 - s₁)) (min (s₂ - 1 / 2) (1 - s₂)) with hν
  have hν0 : 0 < ν := lt_min (lt_min (sub_pos.2 hs₁.1) (sub_pos.2 hs₁.2))
    (lt_min (sub_pos.2 hs₂.1) (sub_pos.2 hs₂.2))
  obtain ⟨η, hη, C₁, hC₁⟩ := exists_forall_isRadiusOn_univ hk.contDiff (by linarith [hs₁.1]) hs₁.2
    hs₂.1 hks₁ hks₂ (hk.deriv_pos _ hs₁.2) (hk.deriv_neg _ hs₂) hgt hν0
  obtain ⟨C₀, hC₀, hnear⟩ := exists_forall_abs_sub_le h.isOpen h.contDiffOn.snd.fst
    (y := .const ℝ x) isCompact_singleton (singleton_subset_iff.2 hx) fun t => rfl
  obtain ⟨s, hs, hs'⟩ := hnear η hη
  have h2 := h.exists_replacesTerm_of_radii hk.contDiff hk.eq_zero isCompact_singleton
    (singleton_subset_iff.2 hx) (y := .const ℝ x) (fun t => rfl)
    (G := fun δ r => r 0 ^ 2 / δ ^ 2 = 1 / 2) (C := max C₁ (C₁ * C₀)) hs ?_
  · obtain ⟨r, -, hr, M, hM⟩ := h2
    refine ⟨r, M, hM, ?_⟩
    filter_upwards [eventually_norm_le_and_pos hs] with p hp z hz g hg hsol h3 h4
    have hz' := hs' p.1 hp.1 z (closedBall_subset_closedBall hr hz)
    have h5 := h.isRadiusOn hkc z.continuous (fun t => (hz'.2 t).1) hg hsol h3
    obtain ⟨h6, h7, -⟩ := hC₁ p.2 hp.2 h5 h5 (m := 0) h4 h4 fun t =>
      ⟨(hz'.2 t).2.2.1, (hz'.2 t).2.2.1, by simp⟩
    have h8 := le_min_iff.1 (min_le_left (min (s₁ - 1 / 4) (1 / 2 - s₁)) _ : ν ≤ _)
    have h9 := le_min_iff.1 (min_le_right _ (min (s₂ - 1 / 2) (1 - s₂)) : ν ≤ _)
    refine ⟨h6.mono fun t ht => ?_, h7.mono fun t ht => ?_⟩ <;> rw [abs_lt] at ht <;>
      constructor <;> linarith [ht.1, ht.2, h8.1, h8.2, h9.1, h9.2]
  filter_upwards [eventually_norm_le_and_pos hs] with p hp z hz
  refine ⟨?_, fun z' hz' r r' hr hG hr' hG' t => ?_⟩
  · obtain ⟨r, hr, hr0⟩ := exists_isRadiusOn hk.contDiff hk.eq_zero hp.2 (hs' p.1 hp.1 z hz).1 0
      (mul_pos hp.2 (Real.sqrt_pos.2 (half_pos one_pos)))
    refine ⟨r, hr, ?_⟩
    have := hp.2.ne'
    rw [hr0, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp
  · obtain ⟨h3, h4, h5⟩ := (hC₁ p.2 hp.2 hr hr' (m := C₀ * ‖z - z'‖) hG hG' fun t =>
      ⟨((hs' p.1 hp.1 z hz).2 t).2.2.1, ((hs' p.1 hp.1 z' hz').2 t).2.2.1,
        ((hs' p.1 hp.1 z hz).2 t).2.2.2 z' hz'⟩).2.2 t
    have h7 : C₁ * p.2 * (C₀ * ‖z - z'‖) ≤ max C₁ (C₁ * C₀) * p.2 * ‖z - z'‖ :=
      le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right C₁ (C₁ * C₀)) hp.2.le) (norm_nonneg (z - z')))
    exact ⟨h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.2.le), h4.trans h7,
      h5.trans h7⟩

end SemilinearFlow
