/-
The rim of a disc model and the circle at its origin kill each other.
-/
import Canon.Lemmas.FloerAnalysis.MOV.StarPotential
import Canon.Lemmas.Sutured.Slides.DiscModel
import Canon.Lemmas.Sutured.Slides.PotentialExtension

/-!
# Killing in a disc model

A cocycle with potentials on the circles at the punctures of a disc model has one on the punctured
disc, so on the rim.  With the rim in the place of the circle at the origin the outside of that
rim is filled by an inversion, so the cocycle has a potential on small circles about the origin
and by a homotopy on the circle there.

## Main results

* `Sutured.Slides.DiscModel.isKilledBy_circle`, `Sutured.Slides.DiscModel.isKilledBy_update`.
-/

open Set Function Filter Topology Metric FloerAnalysis IsLocalCocycle
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Sutured.Slides.DiscModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] {n : ℕ}
  {γ : Fin n → Circle → X} {i : Fin n} (M : DiscModel γ i)

omit [T2Space X] in
/-- Close above the radius of the rim there are no punctures. -/
theorem exists_margin :
    ∃ η > 0, ∀ z ∈ M.P, ‖z‖ < nestedRadius M.m + η → ∃ k ≤ M.m, z = axisPoint k := by
  set R := nestedRadius M.m
  obtain ⟨η, hη, hsub⟩ := (isCompact_sphere (0 : ℂ) R).exists_cthickening_subset_open
    M.isClosed_P.isOpen_compl M.sphere_subset
  refine ⟨η, hη, fun z hz hlt => ?_⟩
  rcases le_or_gt ‖z‖ R with h | h
  · exact M.eq_axisPoint z hz h
  have hR := nestedRadius_pos M.m
  refine absurd hz (hsub (mem_cthickening_of_dist_le z ((R / ‖z‖) • z) η _ ?_ ?_))
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (norm_pos_iff.1 (hR.trans h)))]
  · rw [dist_eq_norm, show z - (R / ‖z‖) • z = (1 - R / ‖z‖) • z by rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (by rw [div_le_one (hR.trans h)]; exact h.le)),
      sub_mul, one_mul, div_mul_cancel₀ _ (hR.trans h).ne']
    linarith

/-- The potentials of circles at punctures are potentials of the chart near the punctures. -/
theorem exists_puncturePotential {G : Type} [Group G] {φ : X → X → G} (hφ : IsLocalCocycle φ)
    {k : ℕ} (hk : k ≤ M.m) (h : Killed φ (range (γ (M.idx k)))) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∃ κ : ℂ → G, ∀ a, a ≠ axisPoint k → ‖a - axisPoint k‖ < δ →
      ∀ᶠ b in 𝓝 a, κ a = φ (M.f a) (M.f b) * κ b := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  have hc : IsCompact (range (γ (M.idx k))) := by
    rw [← M.image_end k hk]
    exact (isCompact_sphere 0 1).image_of_continuousOn
      ((M.isSmoothEnd k hk).contMDiffOn.continuousOn.mono fun ζ hζ =>
        show |‖ζ‖ - 1| < _ by simp [mem_sphere_zero_iff_norm.1 hζ, (M.isSmoothEnd k hk).pos])
  obtain ⟨N, hN, hKN, u, hu⟩ := h.exists_isOpen hφ hc
  obtain ⟨δ, hδ, hδ', hin⟩ := M.exists_radius hk hN hKN
  refine ⟨δ, hδ, hδ', fun a => u (M.f a), fun a hne hlt => ?_⟩
  have ha := hin _ (sub_ne_zero.2 hne) hlt
  rw [add_sub_cancel] at ha
  have hP := (M.notMem_P hk (sub_ne_zero.2 hne) (by linarith)).1
  rw [add_sub_cancel] at hP
  exact ((M.contMDiffOn.continuousOn.continuousAt
    (M.isClosed_P.isOpen_compl.mem_nhds hP)).eventually (hu _ ha))

/-- Potentials of the chart near a round circle of the domain give one on its image. -/
theorem killed_image_sphere {G : Type} [Group G] {φ : X → X → G} {r : ℝ}
    (hr : sphere (0 : ℂ) r ⊆ M.Pᶜ) {u : ℂ → G}
    (hu : ∀ a ∈ sphere (0 : ℂ) r, ∀ᶠ b in 𝓝 a, u a = φ (M.f a) (M.f b) * u b) :
    Killed φ (M.f '' sphere 0 r) := by
  have : CompactSpace (sphere (0 : ℂ) r) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 r)
  have hcont : Continuous fun a : sphere (0 : ℂ) r => M.f a :=
    (M.contMDiffOn.continuousOn.mono hr).comp_continuous continuous_subtype_val fun a => a.2
  have h := killed_range (φ := φ) (hcont.isClosedEmbedding fun a b hab =>
      Subtype.ext (M.injOn (hr a.2) (hr b.2) hab)).isEmbedding (ν := fun a => u a)
    fun a => (continuous_subtype_val.tendsto a).eventually (hu a a.2)
  rwa [← image_eq_range] at h

/-- **The rim is killed by the circles.** -/
theorem isKilledBy_circle : IsKilledBy (fun l => range (γ l)) (range M.circle) := by
  intro G _ φ hφ hA
  classical
  set R := nestedRadius M.m
  obtain ⟨η, hη, hmar⟩ := M.exists_margin
  choose! δ hδ hδ' κ hκ using fun k (hk : k ≤ M.m) =>
    M.exists_puncturePotential hφ hk (hA (M.idx k))
  set Q := axisPoint '' Iic M.m
  have hQ : ∀ z ∈ ball (0 : ℂ) (R + η) \ Q, z ∈ M.Pᶜ := fun z hz hzP => by
    obtain ⟨k, hk, rfl⟩ := hmar z hzP (mem_ball_zero_iff.1 hz.1)
    exact hz.2 (mem_image_of_mem _ hk)
  set ix : ℂ → ℕ := invFunOn axisPoint (Iic M.m)
  have hix : ∀ p ∈ Q, ix p ≤ M.m ∧ axisPoint (ix p) = p := fun p hp =>
    ⟨invFunOn_mem (s := Iic M.m) hp, invFunOn_eq (s := Iic M.m) hp⟩
  have hdisj : Q.PairwiseDisjoint fun p => ball p (δ (ix p)) := by
    intro p hp q hq hpq
    obtain ⟨hpm, hp'⟩ := hix p hp
    obtain ⟨hqm, hq'⟩ := hix q hq
    refine ball_disjoint_ball ?_
    by_contra! hlt
    refine hpq ?_
    rw [← hp', ← hq', eq_of_norm_axisPoint_sub_le (k := ix p) (l := ix q)
      (by rw [hp', hq', ← dist_eq_norm]; linarith [hδ' _ hpm, hδ' _ hqm])]
  obtain ⟨u, hu⟩ := exists_potential_punctured hφ (Ω := ball (0 : ℂ) (R + η)) (c := 0) isOpen_ball
    ((convex_ball _ _).starConvex (mem_ball_self (by linarith [nestedRadius_pos M.m])))
    ((finite_Iic M.m).image axisPoint) (g := M.f) (M.contMDiffOn.continuousOn.mono hQ)
    (r := fun p => δ (ix p)) (fun p hp => hδ _ (hix p hp).1) hdisj
    (κ := fun p => κ (ix p)) fun p hp a ha hne => hκ _ (hix p hp).1 a ((hix p hp).2.symm ▸ hne)
      (by rw [(hix p hp).2, ← dist_eq_norm]; exact ha)
  rw [range_circle]
  refine M.killed_image_sphere M.sphere_subset (u := u) fun a ha => hu a ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 ha]; linarith
  · rintro ⟨k, hk, rfl⟩
    exact M.sphere_subset ha (M.axisPoint_mem k hk)

/-- **The circle at the origin is killed by the family with the rim in its place.** -/
theorem isKilledBy_update :
    IsKilledBy (fun l => range (update γ i M.circle l)) (range (γ i)) := by
  intro G _ φ hφ hA
  classical
  have hc := hA i
  simp only [update_self, range_circle] at hc
  set R := nestedRadius M.m with hRdef
  have hR : 0 < R := nestedRadius_pos M.m
  have hR3 : 3 ≤ R := by
    have := one_le_pow₀ (n := M.m) (by norm_num : (1 : ℝ) ≤ 12)
    rw [hRdef, nestedRadius]
    linarith
  have hother : ∀ k, k ≤ M.m ∧ 1 ≤ k → Killed φ (range (γ (M.idx k))) := fun k hk => by
    simpa [update_of_ne (M.idx_ne k hk.2 hk.1)] using hA (M.idx k)
  choose! δ hδ hδ' κ hκ using fun k (hk : k ≤ M.m ∧ 1 ≤ k) =>
    M.exists_puncturePotential hφ hk.1 (hother k hk)
  obtain ⟨uc, huc⟩ := hc
  -- the inverted chart, stopped at the rim
  set w : ℂ → ℂ := fun z => ((R : ℂ) ^ 2) / z
  set g : ℂ → X := fun z => M.f (if ‖w z‖ ≤ R then w z else (R / ‖w z‖) • w z)
  have hwn : ∀ z, ‖w z‖ = R ^ 2 / ‖z‖ := fun z => by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hwinv : ∀ z, w (w z) = z := fun z => div_div_cancel₀ (by simp [hR.ne'])
  set Z := insert (0 : ℂ) (w '' (axisPoint '' Icc 1 M.m))
  have hZ : Z.Finite := (((finite_Icc 1 M.m).image axisPoint).image w).insert 0
  obtain ⟨t, ht, ht1, htε⟩ : ∃ t > 0, t ≤ 1 ∧ t < M.ε 0 :=
    ⟨M.ε 0 / 2, half_pos (M.isSmoothEnd 0 (Nat.zero_le _)).pos,
      by linarith [(M.isSmoothEnd 0 (Nat.zero_le _)).le_one,
        (M.isSmoothEnd 0 (Nat.zero_le _)).pos],
      half_lt_self (M.isSmoothEnd 0 (Nat.zero_le _)).pos⟩
  set T := R ^ 2 / t + 1
  have hT : 0 < T := by positivity
  -- the inverted points of the disc are in the chart
  have hmap : ∀ z ∈ ball (0 : ℂ) T \ Z,
      (if ‖w z‖ ≤ R then w z else (R / ‖w z‖) • w z) ∈ M.Pᶜ := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => hz.2 (Or.inl h)
    have hw0 : 0 < ‖w z‖ := by rw [hwn]; have := norm_pos_iff.2 hz0; positivity
    split_ifs with h
    · intro hP
      obtain ⟨k, hk, hwk⟩ := M.eq_axisPoint _ hP h
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [hwk, axisPoint, if_pos rfl, norm_zero] at hw0
        exact lt_irrefl _ hw0
      · exact hz.2 (Or.inr ⟨axisPoint k, mem_image_of_mem _ ⟨hk1, hk⟩, by rw [← hwk, hwinv]⟩)
    · refine M.sphere_subset (mem_sphere_zero_iff_norm.2 ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw0.ne']
  have hcl : ContinuousOn (fun z => if ‖w z‖ ≤ R then w z else (R / ‖w z‖) • w z)
      (ball (0 : ℂ) T \ Z) := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => hz.2 (Or.inl h)
    have hcw : ContinuousAt w z := continuousAt_const.div continuousAt_id hz0
    have hclamp : Continuous fun x : ℂ => (R / max R ‖x‖) • x :=
      (continuous_const.div (continuous_const.max continuous_norm) fun x =>
        (hR.trans_le (le_max_left R ‖x‖)).ne').smul continuous_id
    refine (ContinuousAt.congr (hclamp.continuousAt.comp hcw)
      (Eventually.of_forall fun y => ?_)).continuousWithinAt
    simp only [Function.comp_apply]
    split_ifs with h
    · rw [max_eq_left h, div_self hR.ne', one_smul]
    · rw [max_eq_right (le_of_lt (not_le.1 h))]
  have hg : ContinuousOn g (ball (0 : ℂ) T \ Z) :=
    M.contMDiffOn.continuousOn.comp hcl hmap
  -- the potentials at the inverted punctures
  set ix : ℂ → ℕ := fun p => invFunOn axisPoint (Icc 1 M.m) (w p)
  have hix : ∀ p ∈ Z, p ≠ 0 → (ix p ≤ M.m ∧ 1 ≤ ix p) ∧ axisPoint (ix p) = w p := by
    rintro p (rfl | ⟨q, hq, rfl⟩) h0
    · exact absurd rfl h0
    have hm : ix (w q) ∈ Icc 1 M.m := by
      show invFunOn axisPoint (Icc 1 M.m) (w (w q)) ∈ _
      rw [hwinv]
      exact invFunOn_mem (s := Icc 1 M.m) hq
    refine ⟨⟨hm.2, hm.1⟩, ?_⟩
    show axisPoint (invFunOn axisPoint (Icc 1 M.m) (w (w q))) = w (w q)
    rw [hwinv]
    exact invFunOn_eq (s := Icc 1 M.m) hq
  have hbig : ∀ p ∈ Z, p ≠ 0 → R < ‖p‖ ∧ ‖w p‖ ≤ R / 3 := fun p hp h0 => by
    obtain ⟨⟨hm, -⟩, he⟩ := hix p hp h0
    have h2 := norm_axisPoint_le hm
    rw [he, ← hRdef] at h2
    refine ⟨?_, h2⟩
    have h3 : R ^ 2 / ‖p‖ ≤ R / 3 := hwn p ▸ h2
    rw [div_le_div_iff₀ (norm_pos_iff.2 h0) three_pos] at h3
    nlinarith
  have hrad : ∀ p ∈ Z, p ≠ 0 → ∃ ρ > 0, ∀ a ∈ ball p ρ, a ≠ 0 ∧ R < ‖a‖ ∧
      dist (w a) (w p) < δ (ix p) := fun p hp h0 => by
    have hcw : ContinuousAt w p := continuousAt_const.div continuousAt_id h0
    have h1 : ∀ᶠ a in 𝓝 p, R < ‖a‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds (hbig p hp h0).1)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (h1.and
      (hcw.eventually (ball_mem_nhds _ (hδ _ (hix p hp h0).1))))
    exact ⟨ρ, hρ, fun a ha => ⟨norm_pos_iff.1 (hR.trans (hball ha).1), (hball ha).1,
      (hball ha).2⟩⟩
  choose! ρ hρ hρb using hrad
  obtain ⟨d₀, hd₀, hsep⟩ : ∃ d₀ > 0, ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → d₀ ≤ dist p q := by
    have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → d ≤ dist p q := by
      refine (eventually_all_finite hZ).2 fun p _ => (eventually_all_finite hZ).2 fun q _ => ?_
      by_cases hpq : p = q
      · exact Eventually.of_forall fun d h => absurd hpq h
      · exact Eventually.mono (nhdsWithin_le_nhds (Iic_mem_nhds (dist_pos.2 hpq))) fun d hd _ => hd
    obtain ⟨d₀, h₀, hd₀⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨d₀, hd₀, h₀⟩
  set r : ℂ → ℝ := fun p => if p = 0 then min R (d₀ / 2) else min (ρ p) (d₀ / 2)
  have hrd : ∀ p, r p ≤ d₀ / 2 := fun p => by
    by_cases h : p = 0 <;> simp [r, h]
  have hr : ∀ p ∈ Z, 0 < r p := fun p hp => by
    by_cases h : p = 0
    · simp [r, h, hR, hd₀]
    · simp [r, h, hρ p hp h, hd₀]
  obtain ⟨u, hu⟩ := exists_potential_punctured hφ (Ω := ball (0 : ℂ) T) (c := 0) isOpen_ball
    ((convex_ball _ _).starConvex (mem_ball_self hT)) hZ (g := g) hg (r := r) hr
    (fun p hp q hq hne => ball_disjoint_ball (by linarith [hrd p, hrd q, hsep p hp q hq hne]))
    (κ := fun p a => if p = 0 then uc (g a) else κ (ix p) (w a)) fun p hp a ha hne => by
      by_cases h0 : p = 0
      · subst h0
        simp only [if_true]
        have hra : ‖a‖ < R := by
          have := mem_ball.1 ha
          simp only [r, if_true, dist_zero_right] at this
          exact this.trans_le (min_le_left _ _)
        have hin : ∀ b : ℂ, b ≠ 0 → ‖b‖ < R → g b ∈ M.f '' sphere 0 R := fun b hb hlt => by
          have hb0 := norm_pos_iff.2 hb
          have hwb : R < ‖w b‖ := by rw [hwn, lt_div_iff₀ hb0]; nlinarith
          refine ⟨(R / ‖w b‖) • w b, ?_, by simp [g, hwb.not_ge]⟩
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ (hR.trans hwb).ne']
        have hnb : {b : ℂ | b ≠ 0 ∧ ‖b‖ < R} ∈ 𝓝 a :=
          (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hne, hra⟩
        have hcg : ContinuousAt g a := by
          have haP : (R / ‖w a‖) • w a ∈ M.Pᶜ := by
            have hwa : 0 < ‖w a‖ := by rw [hwn]; have := norm_pos_iff.2 hne; positivity
            refine M.sphere_subset (mem_sphere_zero_iff_norm.2 ?_)
            rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hwa.ne']
          have hcw : ContinuousAt w a := continuousAt_const.div continuousAt_id hne
          refine ((M.contMDiffOn.continuousOn.continuousAt
            (M.isClosed_P.isOpen_compl.mem_nhds haP)).comp (f := fun b => (R / ‖w b‖) • w b)
            ((continuousAt_const.div hcw.norm (norm_ne_zero_iff.2 (div_ne_zero (by
              simp [hR.ne']) hne))).smul hcw)).congr ?_
          filter_upwards [hnb] with b hb
          have hwb : R < ‖w b‖ := by
            rw [hwn, lt_div_iff₀ (norm_pos_iff.2 hb.1)]; nlinarith [hb.2]
          simp [g, hwb.not_ge]
        exact (tendsto_nhdsWithin_iff.2 ⟨hcg.tendsto, eventually_of_mem hnb fun b hb =>
          hin b hb.1 hb.2⟩).eventually (huc _ (hin a hne hra))
      · simp only [if_neg h0]
        obtain ⟨hk, he⟩ := hix p hp h0
        have hrp : r p ≤ ρ p := by simp [r, h0]
        obtain ⟨ha0, haR, had⟩ := hρb p hp h0 a (ball_subset_ball hrp ha)
        have hg' : ∀ b : ℂ, R < ‖b‖ → g b = M.f (w b) := fun b hb => by
          have : ‖w b‖ ≤ R := by
            rw [hwn, div_le_iff₀ (hR.trans hb)]; nlinarith
          simp [g, this]
        have hcw : ContinuousAt w a := continuousAt_const.div continuousAt_id ha0
        have hwne : w a ≠ axisPoint (ix p) := fun h => hne (by
          rw [← hwinv a, h, he, hwinv])
        filter_upwards [hcw.eventually (hκ _ hk (w a) hwne (by rwa [he, ← dist_eq_norm])),
          continuous_norm.continuousAt.eventually (lt_mem_nhds haR)] with b hb hbR
        rw [hg' a haR, hg' b hbR]
        exact hb
  -- down to the circle at the origin
  have hsm : ∀ z ∈ sphere (0 : ℂ) t, z ∈ M.Pᶜ ∧ w z ∈ ball (0 : ℂ) T \ Z ∧ g (w z) = M.f z := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ ht)
    have hP := (M.notMem_P (Nat.zero_le _) hz0 (hz ▸ ht1)).1
    rw [axisPoint, if_pos rfl, zero_add] at hP
    have hwz : ‖w z‖ = R ^ 2 / t := by rw [hwn, hz]
    refine ⟨hP, ⟨mem_ball_zero_iff.2 (by rw [hwz]; linarith [show T = R ^ 2 / t + 1 from rfl]),
      ?_⟩, ?_⟩
    · rintro (h | ⟨q, hq, hqe⟩)
      · rw [h, norm_zero] at hwz
        exact absurd hwz.symm (by positivity)
      · obtain ⟨k, hk, rfl⟩ := hq
        have h2 : z = axisPoint k := by rw [← hwinv z, ← hqe, hwinv]
        exact hP (h2 ▸ M.axisPoint_mem k hk.2)
    · have : ‖w (w z)‖ ≤ R := by rw [hwinv, hz]; linarith
      simp only [g, if_pos this]
      rw [hwinv]
  have hk0 : Killed φ (M.f '' sphere 0 t) := by
    refine M.killed_image_sphere (fun z hz => (hsm z hz).1) (u := fun z => u (w z)) fun a ha => ?_
    have ha' := hsm a ha
    have ha0 : a ≠ 0 := norm_pos_iff.1 (mem_sphere_zero_iff_norm.1 ha ▸ ht)
    have hcw : ContinuousAt w a := continuousAt_const.div continuousAt_id ha0
    filter_upwards [hcw.eventually (hu _ ha'.2.1),
      continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖a‖ < R by
        rw [mem_sphere_zero_iff_norm.1 ha]; linarith))] with b hb hbR
    have hgb : g (w b) = M.f b := by
      have : ‖w (w b)‖ ≤ R := by rw [hwinv]; exact hbR.le
      simp only [g, if_pos this]
      rw [hwinv]
    rwa [ha'.2.2, hgb] at hb
  have hend := M.isSmoothEnd 0 (Nat.zero_le _)
  set K : I × Circle → X := fun q => M.A 0 (((1 + (1 - (q.1 : ℝ)) * t : ℝ) : ℂ) * q.2)
  have hnK : ∀ q : I × Circle, ‖((1 + (1 - (q.1 : ℝ)) * t : ℝ) : ℂ) * q.2‖ =
      1 + (1 - (q.1 : ℝ)) * t := fun q => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg]
    nlinarith [q.1.2.2]
  have hK : Continuous K := hend.contMDiffOn.continuousOn.comp_continuous (by fun_prop) fun q => by
    show |‖_‖ - 1| < _
    rw [hnK, add_sub_cancel_left, abs_of_nonneg (by nlinarith [q.1.2.2])]
    nlinarith [q.1.2.1]
  have h1 : (fun u : Circle => K (1, u)) = fun u : Circle => M.A 0 u := by
    funext u; simp [K]
  have hcirc : range (fun u : Circle => M.A 0 u) = range (γ i) := by
    rw [show range (γ i) = M.A 0 '' sphere 0 1 by
      rw [M.image_end 0 (Nat.zero_le _), M.idx_zero]]
    simpa using range_comp_mul_circle (M.A 0) one_pos
  rw [← hcirc, ← h1]
  refine Killed.of_homotopy hφ hK ?_ ?_
  · refine ((hK.comp (by fun_prop : Continuous fun u : Circle => ((1 : I), u))).isClosedEmbedding
      fun u v huv => ?_).isEmbedding
    exact Subtype.ext (hend.injOn (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))
      (mem_sphere_zero_iff_norm.2 (Circle.norm_coe v)) (by simpa [K] using huv))
  · convert hk0 using 1
    rw [← range_comp_mul_circle M.f ht]
    refine congrArg range (funext fun u => ?_)
    have hne : (t : ℂ) * u ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') (Circle.coe_ne_zero u)
    have hn : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg ht.le]
    have h := M.end_eq (Nat.zero_le _) hne (by rw [hn]; exact htε)
    rw [axisPoint, if_pos rfl, zero_add] at h
    rw [h, hn, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ ht.ne']
    simp [K]

end Sutured.Slides.DiscModel
