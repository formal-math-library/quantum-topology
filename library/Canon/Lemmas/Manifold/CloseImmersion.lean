/-
Maps that are close to an injective immersion on a compact set.
-/
import Canon.Lemmas.Manifold.AmbientFlow

/-!
# Maps close to an injective immersion

On a compact convex set the maps that are close to an injective immersion, with their first
derivatives, are injective immersions.  Here the immersion is a map of vector spaces followed by a
map that is smooth near its image, and the first of the two is changed.

## Main results

* `Manifold.exists_pos_injOn_of_close`: near a point.
* `Manifold.exists_pos_forall_injective_of_close`: on a compact set.
-/

open Filter Function Metric Set Topology

noncomputable section

namespace Manifold

variable {Y Z W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {R : Z → W} {f : Y → Z} {B : Set Y}

/-- Near a point where the derivative is injective all maps close by are injective immersions. -/
theorem exists_pos_injOn_of_close (hB : Convex ℝ B) (hf : ContDiff ℝ 1 f) {x₀ : Y}
    (hR : ContDiffAt ℝ 1 R (f x₀)) (hd : Injective (fderiv ℝ (R ∘ f) x₀)) :
    ∃ ε > 0, ∀ p : Y → Z, (∀ x ∈ B, DifferentiableAt ℝ p x ∧ ‖p x‖ ≤ ε ∧ ‖fderiv ℝ p x‖ ≤ ε) →
      InjOn (fun x => R (f x + p x)) (B ∩ ball x₀ ε) ∧
        ∀ x ∈ B ∩ ball x₀ ε, Injective (fderiv ℝ (fun x => R (f x + p x)) x) := by
  set φ := fderiv ℝ (R ∘ f) x₀ with hφ
  obtain ⟨P, hP⟩ := Manifold.exists_leftInverse_clm φ hd
  have hφ' : φ = (fderiv ℝ R (f x₀)).comp (fderiv ℝ f x₀) :=
    fderiv_comp x₀ (hR.differentiableAt (by simp)) (hf.differentiable (by simp) x₀)
  -- a linear map near `φ` is injective
  have hc : ∀ v, ‖v‖ ≤ ‖P‖ * ‖φ v‖ := fun v => by
    conv_lhs => rw [← hP v]
    exact P.le_opNorm _
  have hP0 : 0 < ‖P‖ + 1 := by positivity
  have hG : ∀ᶠ z : Z × (Y →L[ℝ] Z) in 𝓝 (f x₀, fderiv ℝ f x₀), DifferentiableAt ℝ R z.1 ∧
      ‖(fderiv ℝ R z.1).comp z.2 - φ‖ < (2 * (‖P‖ + 1))⁻¹ := by
    refine (continuousAt_fst.eventually ((hR.eventually (by simp)).mono fun z hz =>
      hz.differentiableAt (by simp))).and ?_
    have h1 : ContinuousAt (fun z : Z × (Y →L[ℝ] Z) => (fderiv ℝ R z.1).comp z.2 - φ)
        (f x₀, fderiv ℝ f x₀) :=
      (((hR.fderiv_right (m := 0) (by simp)).continuousAt.comp_of_eq continuousAt_fst rfl).clm_comp
        continuousAt_snd).sub continuousAt_const
    refine h1.norm.eventually_lt_const ?_
    simp only [← hφ', sub_self, norm_zero]
    positivity
  obtain ⟨δ, hδ, hG⟩ := Metric.eventually_nhds_iff.1 hG
  have hcont : ContinuousAt (fun x => (f x, fderiv ℝ f x)) x₀ :=
    (hf.continuous.prodMk (hf.continuous_fderiv (by simp))).continuousAt
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (Metric.continuousAt_iff'.1 hcont (δ / 2)
    (by positivity))
  refine ⟨min r (δ / 4), by positivity, fun p hp => ?_⟩
  have h1 : ∀ x ∈ B ∩ ball x₀ (min r (δ / 4)), ∃ L : Y →L[ℝ] W,
      HasFDerivAt (fun x => R (f x + p x)) L x ∧ ‖L - φ‖ < (2 * (‖P‖ + 1))⁻¹ := fun x hx => by
    obtain ⟨hpx, hp0, hp1⟩ := hp x hx.1
    have h2 := hr' (lt_of_lt_of_le (mem_ball.1 hx.2) (min_le_left _ _))
    have h3 : dist (f x + p x, fderiv ℝ f x + fderiv ℝ p x) (f x₀, fderiv ℝ f x₀) < δ := by
      refine (dist_triangle _ (f x, fderiv ℝ f x) _).trans_lt ?_
      have h4 : dist (f x + p x, fderiv ℝ f x + fderiv ℝ p x) (f x, fderiv ℝ f x) ≤ δ / 4 := by
        rw [Prod.dist_eq, dist_self_add_left, dist_self_add_left]
        exact max_le (hp0.trans (min_le_right _ _)) (hp1.trans (min_le_right _ _))
      linarith
    obtain ⟨h4, h5⟩ := hG h3
    exact ⟨_, HasFDerivAt.comp x (f := fun x => f x + p x) h4.hasFDerivAt
      ((hf.differentiable (by simp) x).hasFDerivAt.add hpx.hasFDerivAt), h5⟩
  have h6 : ∀ v, ‖φ v‖ ≤ (2 * (‖P‖ + 1))⁻¹ * ‖v‖ → v = 0 := fun v hv => by
    have h2 := (hc v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg P))
    have h3 : ‖P‖ * ((2 * (‖P‖ + 1))⁻¹ * ‖v‖) ≤ 2⁻¹ * ‖v‖ := by
      have h4 : ‖P‖ * (2 * (‖P‖ + 1))⁻¹ ≤ 2⁻¹ := by
        rw [mul_inv, mul_left_comm, ← div_eq_mul_inv]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hP0).2 (by linarith))
      rw [← mul_assoc]
      gcongr
    exact norm_eq_zero.1 (by linarith [norm_nonneg v])
  choose! L hL hLφ using h1
  refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · have h2 := (hB.inter (convex_ball x₀ _)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hL z hz).hasFDerivWithinAt) (fun z hz => (hLφ z hz).le) hx hy
    have h3 : R (f y + p y) - R (f x + p x) = 0 := sub_eq_zero.2 hxy.symm
    rw [h3, zero_sub, norm_neg] at h2
    exact (sub_eq_zero.1 (h6 _ h2)).symm
  · rw [(hL x hx).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => h6 v ?_
    have h2 : φ v = -((L x - φ) v) := by simp [hv]
    rw [h2, norm_neg]
    exact ((L x - φ).le_opNorm v).trans (by gcongr; exact (hLφ x hx).le)

/-- **Maps near an injective immersion.**  Let `R ∘ f` be an immersion that is injective on the
pairs of a compact set.  Then so is `R ∘ (f + p)` for all small maps `p` with small derivatives. -/
theorem exists_pos_forall_injective_of_close (hB : Convex ℝ B) (hf : ContDiff ℝ 1 f)
    (hR : ∀ x ∈ B, ContDiffAt ℝ 1 R (f x)) (hd : ∀ x ∈ B, Injective (fderiv ℝ (R ∘ f) x))
    {Q : Set (Y × Y)} (hQ : IsCompact Q) (hQB : Q ⊆ B ×ˢ B)
    (hinj : ∀ q ∈ Q, R (f q.1) = R (f q.2) → q.1 = q.2) :
    ∃ ε > 0, ∀ p : Y → Z, (∀ x ∈ B, DifferentiableAt ℝ p x ∧ ‖p x‖ ≤ ε ∧ ‖fderiv ℝ p x‖ ≤ ε) →
      ∀ q ∈ Q, (R (f q.1 + p q.1) = R (f q.2 + p q.2) → q.1 = q.2) ∧
        (q.1 = q.2 → Injective (fderiv ℝ (fun x => R (f x + p x)) q.1)) := by
  refine hQ.induction_on (p := fun S => ∃ ε > 0, ∀ p : Y → Z,
    (∀ x ∈ B, DifferentiableAt ℝ p x ∧ ‖p x‖ ≤ ε ∧ ‖fderiv ℝ p x‖ ≤ ε) →
      ∀ q ∈ S, (R (f q.1 + p q.1) = R (f q.2 + p q.2) → q.1 = q.2) ∧
        (q.1 = q.2 → Injective (fderiv ℝ (fun x => R (f x + p x)) q.1)))
    ⟨1, one_pos, fun p _ q hq => hq.elim⟩ ?_ ?_ fun q hq => ?_
  · rintro S S' hS ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun p hp q hq => h p hp q (hS hq)⟩
  · rintro S S' ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
    refine ⟨min ε ε', lt_min hε hε', fun p hp q hq => hq.elim (h p (fun x hx => ?_) q)
      (h' p (fun x hx => ?_) q)⟩
    · exact ⟨(hp x hx).1, (hp x hx).2.1.trans (min_le_left _ _),
        (hp x hx).2.2.trans (min_le_left _ _)⟩
    · exact ⟨(hp x hx).1, (hp x hx).2.1.trans (min_le_right _ _),
        (hp x hx).2.2.trans (min_le_right _ _)⟩
  · by_cases h1 : q.1 = q.2
    · obtain ⟨ε, hε, h⟩ := exists_pos_injOn_of_close hB hf (hR q.1 (hQB hq).1) (hd q.1 (hQB hq).1)
      refine ⟨Q ∩ ball q.1 ε ×ˢ ball q.1 ε, inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (ball_mem_nhds _ hε)
          (h1 ▸ ball_mem_nhds _ hε))), ε, hε, fun p hp q' hq' => ⟨fun h2 => ?_, fun _ => ?_⟩⟩
      · exact (h p hp).1 ⟨(hQB hq'.1).1, hq'.2.1⟩ ⟨(hQB hq'.1).2, hq'.2.2⟩ h2
      · exact (h p hp).2 _ ⟨(hQB hq'.1).1, hq'.2.1⟩
    · have h2 : ∀ᶠ z : Z × Z in 𝓝 (f q.1, f q.2), R z.1 ≠ R z.2 :=
        (ContinuousAt.ne_iff_eventually_ne (x := (f q.1, f q.2))
          ((hR q.1 (hQB hq).1).continuousAt.comp_of_eq continuousAt_fst rfl)
          ((hR q.2 (hQB hq).2).continuousAt.comp_of_eq continuousAt_snd rfl)).1
          fun h3 => h1 (hinj q hq h3)
      obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h2
      have h3 : ∀ᶠ q' in 𝓝[Q] q, q' ∈ Q ∧ q'.1 ≠ q'.2 ∧
          dist (f q'.1, f q'.2) (f q.1, f q.2) < δ / 2 :=
        eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
          (((ContinuousAt.ne_iff_eventually_ne continuousAt_fst continuousAt_snd).1 h1).and
            (Metric.continuousAt_iff'.1 ((hf.continuous.comp continuous_fst).prodMk
              (hf.continuous.comp continuous_snd)).continuousAt (δ / 2) (by positivity))))
      refine ⟨_, h3, δ / 4, by positivity, fun p hp q' hq' => ⟨fun h4 => ?_, fun h4 =>
        (hq'.2.1 h4).elim⟩⟩
      refine (h2 (y := (f q'.1 + p q'.1, f q'.2 + p q'.2)) ?_ h4).elim
      refine (dist_triangle _ (f q'.1, f q'.2) _).trans_lt ?_
      have h5 : dist (f q'.1 + p q'.1, f q'.2 + p q'.2) (f q'.1, f q'.2) ≤ δ / 4 := by
        rw [Prod.dist_eq, dist_self_add_left, dist_self_add_left]
        exact max_le (hp _ (hQB hq'.1).1).2.1 (hp _ (hQB hq'.1).2).2.1
      linarith [hq'.2.2]

end Manifold

end
