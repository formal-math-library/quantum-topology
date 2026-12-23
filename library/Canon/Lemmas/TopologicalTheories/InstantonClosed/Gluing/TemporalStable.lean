/-
The gauge to the temporal gauge depends continuously on the time component.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge.Solution

/-!
# Stability of the temporal gauge

The solutions of `∂u/∂t = -γ u` that are one at `-∞` change with `γ`, in the weighted supremum of
`γ` and of its derivatives along the frame, as `γ` does.  So the transforms to the temporal gauge
of nearby paths with nearby time components are uniformly near each other.

* `FarTopology.InstantonClosed.norm_le_of_linearEquation`: the solution that vanishes at `-∞`.
* `FarTopology.InstantonClosed.norm_temporalGauge_le`,
  `FarTopology.InstantonClosed.norm_temporalGauge_sub_le`: the gauges and their derivatives.
* `FarTopology.InstantonClosed.exists_norm_temporalGauge_sub_le`: the transformed paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- A solution of `w' = c w + f` with imaginary `c` that vanishes at `-∞` is at most a multiple of
the weighted supremum of `f`. -/
theorem norm_le_of_linearEquation {c f w : ℝ → ℍ[ℝ]} {C δ : ℝ} (hδ : 0 < δ) (hc : Continuous c)
    (hcre : ∀ t, (c t).re = 0) (hw : ∀ t, HasDerivAt w (c t * w t + f t) t)
    (hf : ∀ t, ‖f t‖ ≤ C * Real.exp (-δ * |t|)) (h0 : Tendsto w atBot (𝓝 0)) (t : ℝ) :
    ‖w t‖ ≤ 4 * (C / δ) := by
  obtain ⟨u, hu0, hu⟩ := LinearEquationLine.exists_solution hc
  have hu1 := norm_eq_one_of_solution hcre hu0 hu
  have hnorm : ∀ s, ‖star (u s) * w s‖ = ‖w s‖ := fun s => by
    rw [norm_mul, norm_star, hu1, one_mul]
  have hz := norm_sub_zero_time_le (z := fun s => star (u s) * w s) hδ
    (fun s => hasDerivAt_star_mul (hcre s) (hu s) (hw s))
    fun s => by rw [norm_mul, norm_star, hu1, one_mul]; exact hf s
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    (b := atBot) (g := fun s => 4 * (C / δ) + ‖w s‖) ?_ fun s => ?_
  · simpa using h0.norm.const_add (4 * (C / δ))
  · rw [← hnorm t, ← hnorm s]
    linarith [norm_le_insert' (star (u t) * w t) (star (u 0) * w 0),
      norm_le_insert' (star (u 0) * w 0) (star (u s) * w s), hz t, hz s,
      norm_sub_rev (star (u 0) * w 0) (star (u s) * w s)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The derivative along the frame of a solution of `∂u/∂t = -γ u` solves the differentiated
equation. -/
theorem hasDerivAt_deriv_temporalGauge {γ u : ℝ → M → ℍ[ℝ]} (hγ : IsSmoothFamily γ)
    (hu : IsSmoothFamily u) (hud : ∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t)
    (a : Fin 3) (t : ℝ) (x : M) :
    HasDerivAt (fun s => e.deriv a (u s) x)
      (-γ t x * e.deriv a (u t) x + -(e.deriv a (γ t) x * u t x)) t := by
  refine (hasDerivAt_deriv_family (e := e) hu a t x).congr_deriv ?_
  rw [show (fun y => deriv (fun s => u s y) t) = fun y => (-γ t y) * u t y from
    funext fun y => (hud t y).deriv]
  show e.deriv a (fun y => -γ t y * u t y) x = _
  rw [e.deriv_fun_mul a (p := fun y => -γ t y)
    ((contMDiff_slice (F := fun s y => -γ s y) hγ.neg t x).mdifferentiableAt (by simp))
    ((contMDiff_slice hu t x).mdifferentiableAt (by simp)),
    show (fun y => -γ t y) = fun y => (-ContinuousLinearMap.id ℝ ℍ[ℝ]) (γ t y) from rfl,
    deriv_clm_comp _ a ((contMDiff_slice hγ t x).mdifferentiableAt (by simp))]
  simp only [neg_apply, ContinuousLinearMap.id_apply]
  noncomm_ring

/-- The gauge to the temporal gauge is as near one, and its derivatives along the frame as near
zero, as the time component and its derivatives are. -/
theorem norm_temporalGauge_le {δ K : ℝ} (hδ : 0 < δ) {γ u : ℝ → M → ℍ[ℝ]} (hγ : IsSmoothFamily γ)
    (hu : IsSmoothFamily u) (hre : ∀ t x, (γ t x).re = 0) (hg : ∀ t, u t ∈ gaugeGroup M)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) (a : Fin 3) (x : M)
    (h1 : Tendsto (fun t => u t x) atBot (𝓝 1))
    (hd : Tendsto (fun t => e.deriv a (u t) x) atBot (𝓝 0))
    (hK : ∀ t, ‖γ t x‖ ≤ K * Real.exp (-δ * |t|))
    (hKd : ∀ t, ‖e.deriv a (γ t) x‖ ≤ K * Real.exp (-δ * |t|)) (t : ℝ) :
    ‖u t x - 1‖ ≤ 4 * (K / δ) ∧ ‖e.deriv a (u t) x‖ ≤ 4 * (K / δ) := by
  have hc : Continuous fun s => -γ s x := (contDiff_time hγ x).continuous.neg
  have hre0 : ∀ s, (-γ s x).re = 0 := fun s => by simp [hre]
  have hn : ∀ s, ‖u s x‖ = 1 := fun s => (hg s).2 x
  exact ⟨norm_le_of_linearEquation hδ hc hre0 (f := fun s => -γ s x) (w := fun s => u s x - 1)
      (fun s => ((hud s x).sub_const 1).congr_deriv (by noncomm_ring))
      (fun s => (norm_neg _).le.trans (hK s)) (by simpa using h1.sub_const 1) t,
    norm_le_of_linearEquation hδ hc hre0 (f := fun s => -(e.deriv a (γ s) x * u s x))
      (fun s => hasDerivAt_deriv_temporalGauge hγ hu hud a s x)
      (fun s => by rw [norm_neg, norm_mul, hn, mul_one]; exact hKd s) hd t⟩

/-- The gauges to the temporal gauge and their derivatives along the frame differ by a multiple
of the difference of the time components and their derivatives. -/
theorem norm_temporalGauge_sub_le {δ K E : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    {γ γ' u u' : ℝ → M → ℍ[ℝ]} (hγ : IsSmoothFamily γ) (hγ' : IsSmoothFamily γ')
    (hu : IsSmoothFamily u) (hu' : IsSmoothFamily u') (hre : ∀ t x, (γ t x).re = 0)
    (hre' : ∀ t x, (γ' t x).re = 0) (hg : ∀ t, u t ∈ gaugeGroup M)
    (hg' : ∀ t, u' t ∈ gaugeGroup M)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t)
    (hud' : ∀ t x, HasDerivAt (fun s => u' s x) (-γ' t x * u' t x) t) (a : Fin 3) (x : M)
    (h1 : Tendsto (fun t => u t x) atBot (𝓝 1)) (h1' : Tendsto (fun t => u' t x) atBot (𝓝 1))
    (hd : Tendsto (fun t => e.deriv a (u t) x) atBot (𝓝 0))
    (hd' : Tendsto (fun t => e.deriv a (u' t) x) atBot (𝓝 0))
    (hK2 : ∀ t, ‖e.deriv a (γ' t) x‖ ≤ K * Real.exp (-δ * |t|))
    (hE : ∀ t, ‖γ t x - γ' t x‖ ≤ E * Real.exp (-δ * |t|))
    (hEd : ∀ t, ‖e.deriv a (γ t) x - e.deriv a (γ' t) x‖ ≤ E * Real.exp (-δ * |t|)) (t : ℝ) :
    ‖u t x - u' t x‖ ≤ 4 * (E / δ) ∧
      ‖e.deriv a (u t) x - e.deriv a (u' t) x‖ ≤ 4 / δ * E * (1 + 8 * (K / δ)) := by
  have hc : ∀ {φ : ℝ → M → ℍ[ℝ]}, IsSmoothFamily φ → Continuous fun s => -φ s x := fun hφ =>
    (contDiff_time hφ x).continuous.neg
  have hre0 : ∀ s, (-γ s x).re = 0 := fun s => by simp [hre]
  have hre0' : ∀ s, (-γ' s x).re = 0 := fun s => by simp [hre']
  have hn : ∀ {v : ℝ → M → ℍ[ℝ]}, (∀ t, v t ∈ gaugeGroup M) → ∀ s, ‖v s x‖ = 1 :=
    fun hv s => (hv s).2 x
  have hdiff : ∀ s, ‖u s x - u' s x‖ ≤ 4 * (E / δ) :=
    norm_le_of_linearEquation hδ (hc hγ) hre0 (f := fun s => -(γ s x - γ' s x) * u' s x)
      (w := fun s => u s x - u' s x) (fun s => ((hud s x).sub (hud' s x)).congr_deriv
        (by noncomm_ring))
      (fun s => by rw [norm_mul, norm_neg, hn hg', mul_one]; exact hE s)
      (by simpa using h1.sub h1')
  have hda : ∀ s, ‖e.deriv a (u' s) x‖ ≤ 4 * (K / δ) := fun s =>
    norm_le_of_linearEquation hδ (hc hγ') hre0' (f := fun s => -(e.deriv a (γ' s) x * u' s x))
      (fun s => hasDerivAt_deriv_temporalGauge hγ' hu' hud' a s x)
      (fun s => by rw [norm_neg, norm_mul, hn hg', mul_one]; exact hK2 s) hd' s
  refine ⟨hdiff t, ?_⟩
  have hdd : ‖e.deriv a (u t) x - e.deriv a (u' t) x‖ ≤
      4 * ((E * (4 * (K / δ)) + E + K * (4 * (E / δ))) / δ) := by
    refine norm_le_of_linearEquation hδ (hc hγ) hre0
      (f := fun s => -((γ s x - γ' s x) * e.deriv a (u' s) x +
        (e.deriv a (γ s) x - e.deriv a (γ' s) x) * u s x +
        e.deriv a (γ' s) x * (u s x - u' s x)))
      (w := fun s => e.deriv a (u s) x - e.deriv a (u' s) x)
      (fun s => ((hasDerivAt_deriv_temporalGauge hγ hu hud a s x).sub
        (hasDerivAt_deriv_temporalGauge hγ' hu' hud' a s x)).congr_deriv (by noncomm_ring))
      (fun s => ?_) (by simpa using hd.sub hd') t
    rw [norm_neg]
    refine norm_add₃_le.trans ?_
    simp only [norm_mul, hn hg, mul_one]
    have h4 : 0 ≤ 4 * (K / δ) := by positivity
    nlinarith [hE s, hEd s, hK2 s, hda s, hdiff s, norm_nonneg (γ s x - γ' s x),
      norm_nonneg (e.deriv a (γ' s) x), norm_nonneg (e.deriv a (u' s) x),
      norm_nonneg (u s x - u' s x), Real.exp_pos (-δ * |s|)]
  exact hdd.trans_eq (by field_simp; ring)

/-- **The transforms to the temporal gauge are stable**: for time components and their derivatives
along the frame bounded by `K` in the weighted supremum, they differ by a multiple of the
difference of these and of the paths. -/
theorem exists_norm_temporalGauge_sub_le {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ γ' u u' : ℝ → M → ℍ[ℝ]) (B B' : ℝ → Form M) (E : ℝ),
      IsSmoothFamily γ → IsSmoothFamily γ' → IsSmoothFamily u → IsSmoothFamily u' →
      (∀ t x, (γ t x).re = 0) → (∀ t x, (γ' t x).re = 0) →
      (∀ t, u t ∈ gaugeGroup M) → (∀ t, u' t ∈ gaugeGroup M) →
      (∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) →
      (∀ t x, HasDerivAt (fun s => u' s x) (-γ' t x * u' t x) t) →
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) → (∀ x, Tendsto (fun t => u' t x) atBot (𝓝 1)) →
      (∀ a x, Tendsto (fun t => e.deriv a (u t) x) atBot (𝓝 0)) →
      (∀ a x, Tendsto (fun t => e.deriv a (u' t) x) atBot (𝓝 0)) →
      (∀ a t x, ‖e.deriv a (γ t) x‖ ≤ K * Real.exp (-δ * |t|)) →
      (∀ a t x, ‖e.deriv a (γ' t) x‖ ≤ K * Real.exp (-δ * |t|)) →
      (∀ t x, ‖γ t x - γ' t x‖ ≤ E * Real.exp (-δ * |t|)) →
      (∀ a t x, ‖e.deriv a (γ t) x - e.deriv a (γ' t) x‖ ≤ E * Real.exp (-δ * |t|)) →
      ∀ t a x, ‖gaugeTransform e (u t) (B t) a x - gaugeTransform e (u' t) (B' t) a x‖ ≤
        ‖B t a x - B' t a x‖ + C * E * (1 + ‖B t a x‖ + ‖B' t a x‖) := by
  refine ⟨4 / δ * (2 + 12 * (K / δ)), by positivity,
    fun γ γ' u u' B B' E hγ hγ' hu hu' hre hre' hg hg' hud hud' h1 h1' hd hd' hK1 hK2 hE hEd
      t a x => ?_⟩
  have hn : ∀ {v : ℝ → M → ℍ[ℝ]}, (∀ t, v t ∈ gaugeGroup M) → ∀ s y, ‖v s y‖ = 1 :=
    fun hv s y => (hv s).2 y
  have hE0 : 0 ≤ E := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hE 0 x)) (Real.exp_pos _)
  obtain ⟨hdiff, hdd⟩ := norm_temporalGauge_sub_le hδ hK hγ hγ' hu hu' hre hre' hg hg' hud hud' a
    x (h1 x) (h1' x) (hd a x) (hd' a x) (hK2 a · x) (hE · x) (hEd a · x) t
  have hda : ‖e.deriv a (u' t) x‖ ≤ 4 * (K / δ) :=
    norm_le_of_linearEquation hδ ((contDiff_time hγ' x).continuous.neg)
      (fun s => by simp [hre']) (f := fun s => -(e.deriv a (γ' s) x * u' s x))
      (fun s => hasDerivAt_deriv_temporalGauge hγ' hu' hud' a s x)
      (fun s => by rw [norm_neg, norm_mul, hn hg', mul_one]; exact hK2 a s x) (hd' a x) t
  simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup (hg t),
    inv_eq_star_of_mem_gaugeGroup (hg' t)]
  set p := u t x
  set p' := u' t x
  have hp : ‖p‖ = 1 := hn hg t x
  have hp' : ‖p'‖ = 1 := hn hg' t x
  have hsplit : star p * B t a x * p + star p * e.deriv a (u t) x -
      (star p' * B' t a x * p' + star p' * e.deriv a (u' t) x) =
      star p * (B t a x - B' t a x) * p + (star (p - p') * B' t a x * p +
        star p' * B' t a x * (p - p') + (star (p - p') * e.deriv a (u' t) x +
          star p * (e.deriv a (u t) x - e.deriv a (u' t) x))) := by
    simp only [star_sub]
    noncomm_ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq (by
    rw [norm_mul, norm_mul, norm_star, hp, one_mul, mul_one])) ?_)
  refine (norm_add₃_le.trans (add_le_add le_rfl (norm_add_le _ _))).trans ?_
  simp only [norm_mul, norm_star, hp, hp', one_mul, mul_one]
  have h2 := hda
  have h3 : 0 ≤ E / δ := by positivity
  have h5 : 0 ≤ K / δ := by positivity
  have h7 := mul_le_mul_of_nonneg_right hdiff (norm_nonneg (B' t a x))
  have h8 : ‖p - p'‖ * ‖e.deriv a (u' t) x‖ ≤ 4 * (E / δ) * (4 * (K / δ)) :=
    mul_le_mul hdiff h2 (norm_nonneg _) (by positivity)
  calc ‖p - p'‖ * ‖B' t a x‖ + ‖B' t a x‖ * ‖p - p'‖ +
        (‖p - p'‖ * ‖e.deriv a (u' t) x‖ + ‖e.deriv a (u t) x - e.deriv a (u' t) x‖)
      ≤ 2 * (4 * (E / δ) * ‖B' t a x‖) +
        (4 * (E / δ) * (4 * (K / δ)) + 4 / δ * E * (1 + 8 * (K / δ))) := by linarith
    _ = 4 / δ * E * (1 + 12 * (K / δ) + 2 * ‖B' t a x‖) := by ring
    _ ≤ 4 / δ * E * ((2 + 12 * (K / δ)) * (1 + ‖B t a x‖ + ‖B' t a x‖)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (B t a x), norm_nonneg (B' t a x)])
          (by positivity)
    _ = _ := by ring

end FarTopology.InstantonClosed

end
