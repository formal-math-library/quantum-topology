import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Charts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Morse curves are stable under C²-small changes

In a family of closed curves that is continuous with two derivatives, the members near a Morse
one are Morse, and their critical points are near the old ones, one at each.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Kontsevich

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- A family of smooth closed curves that depends continuously on its index together with the
velocities and the second derivatives of the heights. -/
structure IsC2Family (M : X → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ∀ x i, ContDiff ℝ ∞ (M x i)
  periodic : ∀ x i, Periodic (M x i) 1
  cont : ∀ i, Continuous fun p : X × ℝ => M p.1 i p.2
  cont_deriv : ∀ i, Continuous fun p : X × ℝ => deriv (M p.1 i) p.2
  cont_deriv2 : ∀ i, Continuous fun p : X × ℝ => deriv (deriv (height ∘ M p.1 i)) p.2

/-- What holds near every parameter of one period and is periodic holds for all parameters of
every nearby member. -/
lemma eventually_forall_param {x₀ : X} {P : X → Fin n → ℝ → Prop}
    (hper : ∀ x i s (k : ℤ), P x i s → P x i (s + k))
    (h : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ p : X × ℝ in 𝓝 (x₀, s), P p.1 i p.2) :
    ∀ᶠ x in 𝓝 x₀, ∀ i s, P x i s := by
  refine eventually_all.2 fun i => ?_
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (P := fun x s => P x i s)
    fun s hs => h i s hs] with x hx s
  simpa using hper x i (Int.fract s) ⌊s⌋ (hx _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩)

/-- On an interval on which the derivative of `g` has no zero, `g` takes a value only once. -/
lemma eq_of_deriv_ne_zero {g : ℝ → ℝ} (hg : Differentiable ℝ g) {U : Set ℝ} (hU : U.OrdConnected)
    (h : ∀ u ∈ U, deriv g u ≠ 0) {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) (he : g a = g b) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hlt
  · obtain ⟨u, hu, h0⟩ := exists_deriv_eq_zero hlt hg.continuous.continuousOn he
    exact absurd h0 (h u (hU.out ha hb (Ioo_subset_Icc_self hu)))
  · exact heq
  · obtain ⟨u, hu, h0⟩ := exists_deriv_eq_zero hlt hg.continuous.continuousOn he.symm
    exact absurd h0 (h u (hU.out hb ha (Ioo_subset_Icc_self hu)))

/-- Numbers close to a non-zero one have its sign. -/
lemma eventually_mul_pos_of_ne {d : ℝ} (hd : d ≠ 0) : ∀ᶠ y in 𝓝 d, 0 < d * y :=
  (continuous_const.mul continuous_id).continuousAt.eventually_const_lt (mul_self_pos.2 hd)

namespace IsC2Family

variable {M : X → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {x₀ : X}

/-- The height of a member is smooth. -/
lemma contDiff_height (h : IsC2Family M) (x : X) (i : Fin n) : ContDiff ℝ ∞ (height ∘ M x i) :=
  contDiff_euclidean.1 (h.smooth x i) 2

/-- So is its derivative. -/
lemma differentiable_deriv_height (h : IsC2Family M) (x : X) (i : Fin n) :
    Differentiable ℝ (deriv (height ∘ M x i)) :=
  (contDiff_infty_iff_deriv.1 (h.contDiff_height x i)).2.differentiable (by simp)

/-- The slope of the height depends continuously on the member and the parameter. -/
lemma continuous_slope (h : IsC2Family M) (i : Fin n) :
    Continuous fun p : X × ℝ => deriv (height ∘ M p.1 i) p.2 := by
  simp only [show ∀ x s, deriv (height ∘ M x i) s = deriv (M x i) s 2 from fun x s =>
    deriv_coord (h.smooth x i) 2 s]
  exact (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (h.cont_deriv i)

/-- A critical point translated by a period is critical. -/
lemma critical_add_int (h : IsC2Family M) (x : X) (i : Fin n) (s : ℝ) (k : ℤ) :
    deriv (height ∘ M x i) (s + k) = deriv (height ∘ M x i) s := by
  rw [← deriv_comp_add_const]
  refine congrArg (deriv · s) (funext fun u => ?_)
  exact congrArg height (by simpa using ((h.periodic x i).int_mul k) u)

/-- Members near curves of a link are curves of links. -/
theorem eventually_isLinkCurves (h : IsC2Family M) (h₀ : IsLinkCurves (M x₀)) :
    ∀ᶠ x in 𝓝 x₀, IsLinkCurves (M x) := by
  obtain ⟨ε, hε, N, ι, c, r, hch, hcov⟩ := exists_charts h₀
  have hd : ∀ᶠ x in 𝓝 x₀, ∀ i s, ‖M x i s - M x₀ i s‖ < ε ∧
      ‖deriv (M x i) s - deriv (M x₀ i) s‖ < ε := by
    refine eventually_forall_param (fun x i s k hs => ?_) fun i s _ => ?_
    · have e : ∀ y, M y i (s + k) = M y i s := fun y => by
        simpa using (h.periodic y i).int_mul k s
      have e' : ∀ y, deriv (M y i) (s + k) = deriv (M y i) s := fun y => by
        rw [← deriv_comp_add_const]
        exact congrArg (deriv · s) (funext fun u => by simpa using (h.periodic y i).int_mul k u)
      rwa [e, e, e', e']
    · have c₁ := (h.cont i).sub ((h.cont i).comp (continuous_const.prodMk continuous_snd
          (f := fun _ : X × ℝ => x₀)))
      have c₂ := (h.cont_deriv i).sub
        ((h.cont_deriv i).comp (continuous_const.prodMk continuous_snd (f := fun _ : X × ℝ => x₀)))
      exact (c₁.norm.continuousAt.eventually_lt_const (by simpa using hε)).and
        (c₂.norm.continuousAt.eventually_lt_const (by simpa using hε))
  filter_upwards [hd] with x hx
  exact (IsCloseTo.mk (h.smooth x) (h.periodic x) (fun i t => (hx i t).1)
    fun i t => (hx i t).2).isLinkCurves hch hcov

/-- Members near Morse curves are Morse. -/
theorem eventually_isMorseCurves (h : IsC2Family M) (h₀ : IsMorseCurves (M x₀)) :
    ∀ᶠ x in 𝓝 x₀, IsMorseCurves (M x) := by
  have hm : ∀ᶠ x in 𝓝 x₀, ∀ i s,
      deriv (height ∘ M x i) s = 0 → deriv (deriv (height ∘ M x i)) s ≠ 0 := by
    refine eventually_forall_param (fun x i s k hs => ?_) fun i s _ => ?_
    · rw [h.critical_add_int, ← deriv_comp_add_const,
        show (fun u => deriv (height ∘ M x i) (u + k)) = deriv (height ∘ M x i) from
          funext fun u => h.critical_add_int x i u k]
      exact hs
    · by_cases hs : deriv (height ∘ M x₀ i) s = 0
      · filter_upwards [(h.cont_deriv2 i).continuousAt.eventually_ne (h₀.morse i s hs)] with p hp _
        exact hp
      · filter_upwards [(h.continuous_slope i).continuousAt.eventually_ne
          (show deriv (height ∘ M (x₀, s).1 i) (x₀, s).2 ≠ 0 from hs)] with p hp h'
        exact absurd h' hp
  filter_upwards [h.eventually_isLinkCurves h₀.toIsLinkCurves, hm] with x hx hx'
  exact ⟨hx, hx'⟩

/-- The critical points of members near `x₀` lie near those of `x₀`. -/
theorem eventually_near_critical (h : IsC2Family M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 x₀, ∀ i s, deriv (height ∘ M x i) s = 0 →
      ∃ c, deriv (height ∘ M x₀ i) c = 0 ∧ |s - c| < δ := by
  refine eventually_forall_param (fun x i s k hs h0 => ?_) fun i s _ => ?_
  · obtain ⟨c, hc, hd⟩ := hs (by rwa [h.critical_add_int] at h0)
    exact ⟨c + k, by rwa [h.critical_add_int], by simpa using hd⟩
  · by_cases hs : deriv (height ∘ M x₀ i) s = 0
    · filter_upwards [prod_mem_nhds univ_mem (Metric.ball_mem_nhds s hδ)] with p hp _
      exact ⟨s, hs, by simpa [Real.dist_eq] using hp.2⟩
    · filter_upwards [(h.continuous_slope i).continuousAt.eventually_ne
        (show deriv (height ∘ M (x₀, s).1 i) (x₀, s).2 ≠ 0 from hs)] with p hp h'
      exact absurd h' hp

/-- The critical points of members near Morse curves are uniformly separated. -/
theorem exists_separation (h : IsC2Family M) (h₀ : IsMorseCurves (M x₀)) :
    ∃ r > 0, ∀ᶠ x in 𝓝 x₀, ∀ i s s', deriv (height ∘ M x i) s = 0 →
      deriv (height ∘ M x i) s' = 0 → |s - s'| < r → s = s' := by
  have key : ∀ᶠ q : X × ℝ in 𝓝 (x₀, 0), ∀ i s s', deriv (height ∘ M q.1 i) s = 0 →
      deriv (height ∘ M q.1 i) s' = 0 → |s - s'| < q.2 → s = s' := by
    refine eventually_forall_param (X := X × ℝ) (fun q i s k hs s' h1 h2 hd => ?_) fun i s _ => ?_
    · have h2' : deriv (height ∘ M q.1 i) (s' - k) = 0 := by
        rwa [← h.critical_add_int q.1 i (s' - k) k, sub_add_cancel]
      have := hs (s' - k) (by rwa [h.critical_add_int] at h1) h2'
        (by rwa [show s - (s' - k) = s + k - s' by ring])
      linarith
    · by_cases hs : deriv (height ∘ M x₀ i) s = 0
      · obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
          ((h.cont_deriv2 i).continuousAt.eventually_ne (x := (x₀, s)) (h₀.morse i s hs))
        obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hV
        have hn : ∀ᶠ p : (X × ℝ) × ℝ in 𝓝 ((x₀, 0), s),
            p.1.1 ∈ U ∧ p.1.2 < ρ / 2 ∧ p.2 ∈ Metric.ball s (ρ / 2) :=
          ((continuous_fst.comp continuous_fst).continuousAt.eventually_mem hU).and
            (((continuous_snd.comp continuous_fst).continuousAt.eventually_lt_const
              (by simpa using half_pos hρ)).and
              (continuous_snd.continuousAt.eventually_mem (Metric.ball_mem_nhds s (half_pos hρ))))
        filter_upwards [hn] with p hp s' h1 h2 hd
        obtain ⟨hx, hr, hsp⟩ := hp
        rw [Metric.mem_ball, Real.dist_eq] at hsp
        refine eq_of_deriv_ne_zero (h.differentiable_deriv_height p.1.1 i)
          (convex_ball s ρ).ordConnected
          (fun u hu => hUV (show (p.1.1, u) ∈ U ×ˢ V from ⟨hx, hball hu⟩)) ?_ ?_
          (h1.trans h2.symm)
        · rw [Metric.mem_ball, Real.dist_eq]; linarith
        · rw [Metric.mem_ball, Real.dist_eq]
          linarith [abs_sub_le s' p.2 s, abs_sub_comm p.2 s']
      · have hc : ContinuousAt (fun p : (X × ℝ) × ℝ => deriv (height ∘ M p.1.1 i) p.2)
            ((x₀, 0), s) :=
          ((h.continuous_slope i).comp
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousAt
        filter_upwards [hc.eventually_ne (show deriv (height ∘ M ((x₀, (0 : ℝ)), s).1.1 i)
          ((x₀, (0 : ℝ)), s).2 ≠ 0 from hs)] with p hp s' h1
        exact absurd h1 hp
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 key
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨r / 2, half_pos hr, mem_of_superset hU fun x hx =>
    hUV (show (x, r / 2) ∈ U ×ˢ V from ⟨hx, hball (by simp [abs_of_pos hr, hr])⟩)⟩

/-- If the critical points of Morse curves stay critical nearby, no others appear. -/
theorem eventually_critical_iff (h : IsC2Family M) (h₀ : IsMorseCurves (M x₀))
    (hfix : ∀ᶠ x in 𝓝 x₀, ∀ i s, deriv (height ∘ M x₀ i) s = 0 → deriv (height ∘ M x i) s = 0) :
    ∀ᶠ x in 𝓝 x₀, ∀ i s, deriv (height ∘ M x i) s = 0 ↔ deriv (height ∘ M x₀ i) s = 0 := by
  obtain ⟨r, hr, hsep⟩ := h.exists_separation h₀
  filter_upwards [hfix, hsep, h.eventually_near_critical hr] with x hx hs hn i s
  refine ⟨fun h0 => ?_, hx i s⟩
  obtain ⟨c, hc, hd⟩ := hn i s h0
  rw [hs i s c h0 (hx i c hc) hd]
  exact hc

/-- A critical point of Morse curves has critical points of all nearby members near it. -/
theorem eventually_exists_critical (h : IsC2Family M) (h₀ : IsMorseCurves (M x₀)) {i : Fin n}
    {c δ : ℝ} (hc : deriv (height ∘ M x₀ i) c = 0) (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 x₀, ∃ s, |s - c| < δ ∧ deriv (height ∘ M x i) s = 0 := by
  set g : X → ℝ → ℝ := fun x => deriv (height ∘ M x i) with hg
  have hd := (h.differentiable_deriv_height x₀ i c).hasDerivAt
  obtain ⟨a, hca, b, hcb, hab⟩ : ∃ a, |a - c| < δ ∧ ∃ b, |b - c| < δ ∧ g x₀ a * g x₀ b < 0 := by
    have hne := h₀.morse i c hc
    have hs := hasDerivAt_iff_tendsto_slope.1 hd
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1
      (hs.eventually (eventually_mul_pos_of_ne hne))
    set t := min ρ δ / 2 with ht
    have htpos : 0 < t := by positivity
    have htρ : t < ρ := by rw [ht]; linarith [min_le_left ρ δ]
    have htδ : t < δ := by rw [ht]; linarith [min_le_right ρ δ]
    have h1 := hρs (show c + t ∈ Metric.ball c ρ ∩ {c}ᶜ from
      ⟨by simpa [abs_of_pos htpos] using htρ, by simp [htpos.ne']⟩)
    have h2 := hρs (show c - t ∈ Metric.ball c ρ ∩ {c}ᶜ from
      ⟨by simpa [abs_of_pos htpos] using htρ, by simp [htpos.ne']⟩)
    simp only [mem_ofPred_eq, slope_def_field, hc, sub_zero, add_sub_cancel_left,
      sub_sub_cancel_left] at h1 h2
    refine ⟨c - t, by simpa [abs_of_pos htpos] using htδ, c + t,
      by simpa [abs_of_pos htpos] using htδ, ?_⟩
    have key : deriv (g x₀) c ^ 2 * ((g x₀ (c - t) / -t) * (g x₀ (c + t) / t)) > 0 := by
      have := mul_pos h2 h1
      simp only [hg] at this ⊢
      linarith [this, show deriv (deriv (height ∘ M x₀ i)) c ^ 2 *
        ((deriv (height ∘ M x₀ i) (c - t) / -t) * (deriv (height ∘ M x₀ i) (c + t) / t)) =
        (deriv (deriv (height ∘ M x₀ i)) c * (deriv (height ∘ M x₀ i) (c - t) / -t)) *
        (deriv (deriv (height ∘ M x₀ i)) c * (deriv (height ∘ M x₀ i) (c + t) / t)) by ring]
    have h3 := pos_of_mul_pos_right key (sq_nonneg _)
    rw [div_mul_div_comm, neg_mul, div_neg, neg_pos, div_neg_iff] at h3
    rcases h3 with ⟨-, h4⟩ | ⟨h4, -⟩
    · exact absurd h4 (mul_pos htpos htpos).not_gt
    · exact h4
  have hca' : ∀ s, Continuous fun x => g x s := fun s =>
    (h.continuous_slope i).comp (continuous_id.prodMk continuous_const)
  filter_upwards [((hca' a).mul (hca' b)).continuousAt.eventually_lt_const hab] with x hx
  have h0 : (0 : ℝ) ∈ uIcc (g x a) (g x b) := by
    rcases mul_neg_iff.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_uIcc.2 (.inr ⟨h2.le, h1.le⟩)
    · exact mem_uIcc.2 (.inl ⟨h1.le, h2.le⟩)
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc
    (h.differentiable_deriv_height x i).continuous.continuousOn h0
  have hsub : uIcc a b ⊆ Metric.ball c δ := (convex_ball c δ).ordConnected.uIcc_subset
    (by simpa [Real.dist_eq] using hca) (by simpa [Real.dist_eq] using hcb)
  exact ⟨s, by simpa [Real.dist_eq] using hsub hs, hs0⟩

end IsC2Family

end Canon.Kontsevich
