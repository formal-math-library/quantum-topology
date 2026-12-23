import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Embedded curves and squares stay embedded

A family of framed curves and of squares, continuous with velocities and differentials, that is
embedded at one parameter is embedded at all parameters near it, if the meetings of curves and
squares persist and there the curves leave the squares across the sides.

## Main definitions

* `Links5.DiagramPath.Family`: families of framed curves and of squares.
* `Links5.DiagramPath.Family.IsEmbedded`: they are embedded, apart from given meetings.

## Main statements

* `Links5.DiagramPath.Family.eventually_isEmbedded`
-/

noncomputable section

open Set Filter Topology Function

namespace Links5.DiagramPath

variable {A E F : Type*} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a₀ : A}

/-- Near a point the maps of a continuously differentiable family are close to one linear map. -/
theorem eventually_norm_sub_le {f : A → E → F} {f' : A → E → E →L[ℝ] F}
    (hf : ∀ a x, HasFDerivAt (f a) (f' a x) x) {x₀ : E}
    (hc : ContinuousAt (fun z : A × E => f' z.1 z.2) (a₀, x₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : A × E × E in 𝓝 (a₀, x₀, x₀),
      ‖f z.1 z.2.2 - f z.1 z.2.1 - f' a₀ x₀ (z.2.2 - z.2.1)‖ ≤ ε * ‖z.2.2 - z.2.1‖ := by
  have h : ∀ᶠ z : A × E in 𝓝 (a₀, x₀), ‖f' z.1 z.2 - f' a₀ x₀‖ < ε := by
    simpa only [dist_eq_norm] using Metric.continuousAt_iff'.1 hc ε hε
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨P, hP, Q, hQ, h⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  have hB : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball x₀ r := Metric.ball_mem_nhds x₀ hr
  rw [nhds_prod_eq, nhds_prod_eq]
  filter_upwards [hP.prod_mk (hB.prod_mk hB)] with z hz
  exact (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x hx => (hf z.1 x).hasFDerivWithinAt) (fun x hx => (h hz.1 (hball x hx)).le) hz.2.1 hz.2.2

/-- Near a point at which the differential of one map of a continuously differentiable family is
injective the maps of the family are injective. -/
theorem eventually_injective [FiniteDimensional ℝ E] {f : A → E → F} {f' : A → E → E →L[ℝ] F}
    (hf : ∀ a x, HasFDerivAt (f a) (f' a x) x) {x₀ : E}
    (hc : ContinuousAt (fun z : A × E => f' z.1 z.2) (a₀, x₀)) (hinj : Injective (f' a₀ x₀)) :
    ∀ᶠ z : A × E × E in 𝓝 (a₀, x₀, x₀), f z.1 z.2.1 = f z.1 z.2.2 → z.2.1 = z.2.2 := by
  obtain ⟨K, hK, hL⟩ := (f' a₀ x₀ : E →ₗ[ℝ] F).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := hK
  filter_upwards [eventually_norm_sub_le hf hc (ε := 1 / (2 * K)) (by positivity)] with z hz he
  rw [he, sub_self, zero_sub, norm_neg] at hz
  have h := hL.le_mul_norm (map_zero _) (z.2.2 - z.2.1)
  by_contra hne
  have hpos : 0 < ‖z.2.2 - z.2.1‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have : ‖z.2.2 - z.2.1‖ ≤ K * (1 / (2 * K) * ‖z.2.2 - z.2.1‖) :=
    h.trans (mul_le_mul_of_nonneg_left hz hK'.le)
  rw [← mul_assoc, show (K : ℝ) * (1 / (2 * K)) = 1 / 2 by field_simp] at this
  linarith

/-- A curve that leaves a square across a side along the second coordinate meets it only at the
common point, and this stays so in a continuously differentiable family. -/
theorem eventually_incident {p v : A → ℝ → F} {k : A → ℝ × ℝ → F} {k' : A → ℝ × ℝ → ℝ × ℝ →L[ℝ] F}
    (hp : ∀ a t, HasDerivAt (p a) (v a t) t) (hk : ∀ a q, HasFDerivAt (k a) (k' a q) q)
    {t₀ : ℝ} {q₀ : ℝ × ℝ} (hv : ContinuousAt (fun z : A × ℝ => v z.1 z.2) (a₀, t₀))
    (hk' : ContinuousAt (fun z : A × ℝ × ℝ => k' z.1 z.2) (a₀, q₀)) (hinj : Injective (k' a₀ q₀))
    {α : ℝ} (hα : α ≠ 0) (hvel : v a₀ t₀ = α • k' a₀ q₀ (0, 1))
    (hinc : ∀ᶠ a in 𝓝 a₀, p a t₀ = k a q₀) :
    ∀ᶠ z : A × ℝ × ℝ × ℝ in 𝓝 (a₀, t₀, q₀), (z.2.2.2 - q₀.2) * (α * (z.2.1 - t₀)) ≤ 0 →
      p z.1 z.2.1 = k z.1 z.2.2 → z.2.1 = t₀ ∧ z.2.2 = q₀ := by
  obtain ⟨K, hK, hL⟩ := (k' a₀ q₀ : ℝ × ℝ →ₗ[ℝ] F).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := hK
  have hα' : 0 < |α| := abs_pos.2 hα
  have h₁ := eventually_norm_sub_le (f' := fun a t => ContinuousLinearMap.toSpanSingleton ℝ (v a t))
    (fun a t => (hp a t).hasFDerivAt) (x₀ := t₀) (a₀ := a₀)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).continuous.continuousAt.comp hv)
    (ε := |α| / (4 * K)) (by positivity)
  have h₂ := eventually_norm_sub_le hk hk' (ε := 1 / (4 * K)) (by positivity)
  have c₁ : Tendsto (fun z : A × ℝ × ℝ × ℝ => (z.1, t₀, z.2.1)) (𝓝 (a₀, t₀, q₀))
      (𝓝 (a₀, t₀, t₀)) := by
    have : Continuous fun z : A × ℝ × ℝ × ℝ => (z.1, t₀, z.2.1) := by fun_prop
    exact this.tendsto' _ _ rfl
  have c₂ : Tendsto (fun z : A × ℝ × ℝ × ℝ => (z.1, q₀, z.2.2)) (𝓝 (a₀, t₀, q₀))
      (𝓝 (a₀, q₀, q₀)) := by
    have : Continuous fun z : A × ℝ × ℝ × ℝ => (z.1, q₀, z.2.2) := by fun_prop
    exact this.tendsto' _ _ rfl
  have c₃ : Tendsto (fun z : A × ℝ × ℝ × ℝ => z.1) (𝓝 (a₀, t₀, q₀)) (𝓝 a₀) :=
    continuous_fst.tendsto' _ _ rfl
  filter_upwards [c₁.eventually h₁, c₂.eventually h₂, c₃.eventually hinc] with ⟨a, t, q⟩ e₁ e₂ e₃
    hside he
  simp only [ContinuousLinearMap.toSpanSingleton_apply, hvel] at e₁
  dsimp only at e₂ e₃ hside he ⊢
  set s := α * (t - t₀)
  have hL' : k' a₀ q₀ (q - q₀ - (0, s)) =
      p a t - p a t₀ - (t - t₀) • α • k' a₀ q₀ (0, 1) -
        (k a q - k a q₀ - k' a₀ q₀ (q - q₀)) := by
    rw [map_sub, show ((0, s) : ℝ × ℝ) = s • (0, 1) by simp, map_smul, smul_smul, mul_comm _ α,
      he, e₃]
    abel
  have h := hL.le_mul_norm (map_zero _) (q - q₀ - (0, s))
  have hle : ‖q - q₀ - (0, s)‖ ≤ K * (|α| / (4 * K) * ‖t - t₀‖ + 1 / (4 * K) * ‖q - q₀‖) :=
    h.trans (mul_le_mul_of_nonneg_left ((congrArg norm hL').le.trans
      ((norm_sub_le _ _).trans (add_le_add e₁ e₂))) hK'.le)
  have hs : |α| * ‖t - t₀‖ = |s| := (abs_mul α (t - t₀)).symm
  have hle' : ‖q - q₀ - (0, s)‖ ≤ (|s| + ‖q - q₀‖) / 4 := by
    refine hle.trans (le_of_eq ?_)
    rw [← hs]
    field_simp
  have hy : |q.2 - q₀.2| + |s| ≤ |q.2 - q₀.2 - s| := by
    refine (sq_le_sq₀ (by positivity) (abs_nonneg _)).1 ?_
    have := (abs_mul (q.2 - q₀.2) s).symm.trans (abs_of_nonpos hside)
    rw [sq_abs, add_sq, sq_abs, sq_abs, mul_assoc, this]
    exact le_of_eq (by ring)
  have hx₁ : |q.1 - q₀.1| ≤ ‖q - q₀ - (0, s)‖ := by
    have := norm_fst_le (q - q₀ - (0, s))
    rwa [Prod.fst_sub, Prod.fst_sub, sub_zero] at this
  have hx₂ : |q.2 - q₀.2 - s| ≤ ‖q - q₀ - (0, s)‖ := by
    exact norm_snd_le (q - q₀ - (0, s))
  have hq : ‖q - q₀‖ ≤ |q.1 - q₀.1| + |q.2 - q₀.2| := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have p₁ := abs_nonneg (q.1 - q₀.1)
  have p₂ := abs_nonneg (q.2 - q₀.2)
  have p₃ := abs_nonneg s
  have z₁ : |q.1 - q₀.1| = 0 := by linarith
  have z₂ : |q.2 - q₀.2| = 0 := by linarith
  have z₃ : |s| = 0 := by linarith
  refine ⟨?_, Prod.ext (sub_eq_zero.1 (abs_eq_zero.1 z₁)) (sub_eq_zero.1 (abs_eq_zero.1 z₂))⟩
  exact sub_eq_zero.1 ((mul_eq_zero.1 (abs_eq_zero.1 z₃)).resolve_left hα)

/-- Families of framed curves and of squares, continuous with velocities and differentials. -/
structure Family (A : Type*) [TopologicalSpace A] (ι κ F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] where
  /-- The curves. -/
  curve : ι → A → ℝ → F
  /-- Their velocities. -/
  velocity : ι → A → ℝ → F
  /-- The vectors along the curves. -/
  framing : ι → A → ℝ → F
  /-- The squares. -/
  square : κ → A → ℝ × ℝ → F
  /-- Their differentials. -/
  squareDeriv : κ → A → ℝ × ℝ → ℝ × ℝ →L[ℝ] F
  hasDerivAt_curve : ∀ i a t, HasDerivAt (curve i a) (velocity i a t) t
  hasFDerivAt_square : ∀ c a q, HasFDerivAt (square c a) (squareDeriv c a q) q
  continuous_curve : ∀ i, Continuous fun z : A × ℝ => curve i z.1 z.2
  continuous_velocity : ∀ i, Continuous fun z : A × ℝ => velocity i z.1 z.2
  continuous_framing : ∀ i, Continuous fun z : A × ℝ => framing i z.1 z.2
  continuous_square : ∀ c, Continuous fun z : A × ℝ × ℝ => square c z.1 z.2
  continuous_squareDeriv : ∀ c, Continuous fun z : A × ℝ × ℝ => squareDeriv c z.1 z.2

namespace Family

variable {ι κ : Type*}

/-- At the parameter `a` the curves and squares are immersed and embedded, except that the curves
in `Closed` close up and that curves meet squares as `Meets` says. -/
structure IsEmbedded (X : Family A ι κ F) (Closed : ι → Prop) (Meets : ι → κ → ℝ → ℝ × ℝ → Prop)
    (a : A) : Prop where
  independent : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![X.velocity i a t, X.framing i a t]
  immersed : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, Injective (X.squareDeriv c a q)
  curves : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, X.curve i a t = X.curve j a t' →
    i = j ∧ (t = t' ∨ Closed i ∧ |t - t'| = 1)
  squares : ∀ c d, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ∀ q' ∈ Icc (0 : ℝ × ℝ) 1,
    X.square c a q = X.square d a q' → c = d ∧ q = q'
  meets : ∀ i c, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, X.curve i a t = X.square c a q →
    Meets i c t q

variable (X : Family A ι κ F) {Closed : ι → Prop} {Meets : ι → κ → ℝ → ℝ × ℝ → Prop}

/-- **Stability.** A family that is embedded at one parameter is so near it, if the meetings of
curves and squares persist and there the curves leave the squares across the sides. -/
theorem eventually_isEmbedded [Finite ι] [Finite κ]
    (hper : ∀ i, Closed i → ∀ a, Periodic (X.curve i a) 1) (h : X.IsEmbedded Closed Meets a₀)
    (hm : ∀ i c, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, Meets i c t q →
      (∀ᶠ a in 𝓝 a₀, X.curve i a t = X.square c a q) ∧
        ∃ α : ℝ, α ≠ 0 ∧ X.velocity i a₀ t = α • X.squareDeriv c a₀ q (0, 1) ∧
          ∀ t' ∈ Icc (0 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ × ℝ) 1, (q'.2 - q.2) * (α * (t' - t)) ≤ 0) :
    ∀ᶠ a in 𝓝 a₀, X.IsEmbedded Closed Meets a := by
  have cI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have cS : IsCompact (Icc (0 : ℝ × ℝ) 1) := isCompact_Icc
  have hD : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z : A × ℝ × ℝ in 𝓝 (a₀, t, t),
      X.curve i z.1 z.2.1 = X.curve i z.1 z.2.2 → z.2.1 = z.2.2 := fun i t ht =>
    eventually_injective (f' := fun a t => ContinuousLinearMap.toSpanSingleton ℝ (X.velocity i a t))
      (fun a t => (X.hasDerivAt_curve i a t).hasFDerivAt)
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).continuous.comp
        (X.continuous_velocity i)).continuousAt
      (smul_left_injective ℝ ((h.independent i t ht).ne_zero 0))
  have h₁ : ∀ᶠ a in 𝓝 a₀, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![X.velocity i a t, X.framing i a t] := by
    refine eventually_all.2 fun i => cI.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : Continuous fun z : A × ℝ => ![X.velocity i z.1 z.2, X.framing i z.1 z.2] :=
      continuous_pi fun j => by
        fin_cases j
        exacts [X.continuous_velocity i, X.continuous_framing i]
    exact (hc.tendsto (a₀, t)).eventually
      (isOpen_setOfPred_linearIndependent.mem_nhds (h.independent i t ht))
  have h₂ : ∀ᶠ a in 𝓝 a₀, ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, Injective (X.squareDeriv c a q) := by
    refine eventually_all.2 fun c => cS.eventually_forall_of_forall_eventually fun q hq => ?_
    exact ((X.continuous_squareDeriv c).tendsto (a₀, q)).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds (h.immersed c q hq))
  have h₃ : ∀ᶠ a in 𝓝 a₀, ∀ i j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      X.curve i a z.1 = X.curve j a z.2 → i = j ∧ (z.1 = z.2 ∨ Closed i ∧ |z.1 - z.2| = 1) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (cI.prod cI).eventually_forall_of_forall_eventually ?_
    rintro ⟨t, t'⟩ ⟨ht, ht'⟩
    by_cases he : X.curve i a₀ t = X.curve j a₀ t'
    · obtain ⟨rfl, rfl | ⟨hC, h1⟩⟩ := h.curves i j t ht t' ht' he
      · exact (hD i t ht).mono fun z hz e => ⟨rfl, .inl (hz e)⟩
      · rcases (abs_eq one_pos.le).1 h1 with h1 | h1
        · obtain rfl : t = 1 := le_antisymm ht.2 (by linarith [ht'.1])
          obtain rfl : t' = 0 := by linarith
          have c : Tendsto (fun z : A × ℝ × ℝ => (z.1, z.2.1, z.2.2 + 1)) (𝓝 (a₀, 1, 0))
              (𝓝 (a₀, 1, 1)) := by
            have : Continuous fun z : A × ℝ × ℝ => (z.1, z.2.1, z.2.2 + 1) := by fun_prop
            exact this.tendsto' _ _ (by simp)
          filter_upwards [c.eventually (hD i 1 ht)] with z hz e
          have := hz (e.trans (hper i hC z.1 z.2.2).symm)
          exact ⟨rfl, .inr ⟨hC, by rw [this]; simp⟩⟩
        · obtain rfl : t' = 1 := le_antisymm ht'.2 (by linarith [ht.1])
          obtain rfl : t = 0 := by linarith
          have c : Tendsto (fun z : A × ℝ × ℝ => (z.1, z.2.1 + 1, z.2.2)) (𝓝 (a₀, 0, 1))
              (𝓝 (a₀, 1, 1)) := by
            have : Continuous fun z : A × ℝ × ℝ => (z.1, z.2.1 + 1, z.2.2) := by fun_prop
            exact this.tendsto' _ _ (by simp)
          filter_upwards [c.eventually (hD i 1 ht')] with z hz e
          have := hz ((hper i hC z.1 z.2.1).trans e)
          exact ⟨rfl, .inr ⟨hC, by rw [← this]; simp⟩⟩
    · have c₁ : Continuous fun z : A × ℝ × ℝ => X.curve i z.1 z.2.1 :=
        (X.continuous_curve i).comp (f := fun z : A × ℝ × ℝ => (z.1, z.2.1)) (by fun_prop)
      have c₂ : Continuous fun z : A × ℝ × ℝ => X.curve j z.1 z.2.2 :=
        (X.continuous_curve j).comp (f := fun z : A × ℝ × ℝ => (z.1, z.2.2)) (by fun_prop)
      exact Filter.mem_of_superset ((isOpen_ne_fun c₁ c₂).mem_nhds (x := (a₀, t, t')) he)
        fun z hz e => absurd e hz
  have h₄ : ∀ᶠ a in 𝓝 a₀, ∀ c d, ∀ z ∈ Icc (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1,
      X.square c a z.1 = X.square d a z.2 → c = d ∧ z.1 = z.2 := by
    refine eventually_all.2 fun c => eventually_all.2 fun d =>
      (cS.prod cS).eventually_forall_of_forall_eventually ?_
    rintro ⟨q, q'⟩ ⟨hq, hq'⟩
    by_cases he : X.square c a₀ q = X.square d a₀ q'
    · obtain ⟨rfl, rfl⟩ := h.squares c d q hq q' hq' he
      exact (eventually_injective (X.hasFDerivAt_square c) (X.continuous_squareDeriv c).continuousAt
        (h.immersed c q hq)).mono fun z hz e => ⟨rfl, hz e⟩
    · have c₁ : Continuous fun z : A × (ℝ × ℝ) × ℝ × ℝ => X.square c z.1 z.2.1 :=
        (X.continuous_square c).comp
          (f := fun z : A × (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.1)) (by fun_prop)
      have c₂ : Continuous fun z : A × (ℝ × ℝ) × ℝ × ℝ => X.square d z.1 z.2.2 :=
        (X.continuous_square d).comp
          (f := fun z : A × (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.2)) (by fun_prop)
      exact Filter.mem_of_superset ((isOpen_ne_fun c₁ c₂).mem_nhds (x := (a₀, q, q')) he)
        fun z hz e => absurd e hz
  have h₅ : ∀ᶠ a in 𝓝 a₀, ∀ i c, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1,
      X.curve i a z.1 = X.square c a z.2 → z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1 →
        Meets i c z.1 z.2 := by
    refine eventually_all.2 fun i => eventually_all.2 fun c =>
      (cI.prod cS).eventually_forall_of_forall_eventually ?_
    rintro ⟨t, q⟩ ⟨ht, hq⟩
    by_cases he : X.curve i a₀ t = X.square c a₀ q
    · have hM := h.meets i c t ht q hq he
      obtain ⟨hinc, α, hα, hvel, hside⟩ := hm i c t ht q hq hM
      refine (eventually_incident (X.hasDerivAt_curve i) (X.hasFDerivAt_square c)
        (X.continuous_velocity i).continuousAt (X.continuous_squareDeriv c).continuousAt
        (h.immersed c q hq) hα hvel hinc).mono fun z hz e hz' => ?_
      obtain ⟨e₁, e₂⟩ := hz (hside _ hz'.1 _ hz'.2) e
      rwa [e₁, e₂]
    · have c₁ : Continuous fun z : A × ℝ × ℝ × ℝ => X.curve i z.1 z.2.1 :=
        (X.continuous_curve i).comp (f := fun z : A × ℝ × ℝ × ℝ => (z.1, z.2.1)) (by fun_prop)
      have c₂ : Continuous fun z : A × ℝ × ℝ × ℝ => X.square c z.1 z.2.2 :=
        (X.continuous_square c).comp (f := fun z : A × ℝ × ℝ × ℝ => (z.1, z.2.2)) (by fun_prop)
      exact Filter.mem_of_superset ((isOpen_ne_fun c₁ c₂).mem_nhds (x := (a₀, t, q)) he)
        fun z hz e => absurd e hz
  filter_upwards [h₁, h₂, h₃, h₄, h₅] with a e₁ e₂ e₃ e₄ e₅
  exact ⟨e₁, e₂, fun i j t ht t' ht' e => e₃ i j (t, t') ⟨ht, ht'⟩ e,
    fun c d q hq q' hq' e => e₄ c d (q, q') ⟨hq, hq'⟩ e,
    fun i c t ht q hq e => e₅ i c (t, q) ⟨ht, hq⟩ e ⟨ht, hq⟩⟩

end Family

/-! ### Curves continued by straight lines -/

/-- The nearest parameter in the unit interval. -/
def clamp (t : ℝ) : ℝ := projIcc 0 1 zero_le_one t

/-- The nearest parameter depends continuously on the parameter. -/
theorem continuous_clamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc

/-- The nearest parameter is one of the unit interval. -/
theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one t).2

/-- A parameter of the unit interval is its own nearest one. -/
theorem clamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ht)

/-- A curve on the unit interval continued by straight lines is differentiable. -/
theorem hasDerivAt_continued {f v : ℝ → F}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (v t) (Icc 0 1) t) (t : ℝ) :
    HasDerivAt (fun u => f (clamp u) + (u - clamp u) • v (clamp u)) (v (clamp t)) t := by
  have hline : ∀ a : ℝ, HasDerivAt (fun u => f a + (u - a) • v a) (v a) t := fun a => by
    simpa using (((hasDerivAt_id' t).sub_const a).smul_const (v a)).const_add (f a)
  have hl : ∀ u ∈ Iic (0 : ℝ), clamp u = 0 := fun u hu =>
    congrArg Subtype.val (projIcc_of_le_left zero_le_one hu)
  have hr : ∀ u ∈ Ici (1 : ℝ), clamp u = 1 := fun u hu =>
    congrArg Subtype.val (projIcc_of_right_le zero_le_one hu)
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ)), ← Icc_union_Ici_eq_Ici zero_le_one]
  refine HasDerivWithinAt.union ?_ (HasDerivWithinAt.union ?_ ?_)
  · by_cases h : t ∈ Iic (0 : ℝ)
    · rw [hl t h]
      exact (hline 0).hasDerivWithinAt.congr (fun u hu => by rw [hl u hu]) (by rw [hl t h])
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Iic.closure_eq])
  · by_cases h : t ∈ Icc (0 : ℝ) 1
    · rw [clamp_of_mem h]
      exact (hf t h).congr (fun u hu => by simp [clamp_of_mem hu]) (by simp [clamp_of_mem h])
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  · by_cases h : t ∈ Ici (1 : ℝ)
    · rw [hr t h]
      exact (hline 1).hasDerivWithinAt.congr (fun u hu => by rw [hr u hu]) (by rw [hr t h])
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Ici.closure_eq])

end Links5.DiagramPath
