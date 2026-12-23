/-
The differential of a reading of transforms to the temporal gauge.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalReading
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge.JetBound

/-!
# The differential of a reading in temporal gauge

Two transforms to the temporal gauge are a transform and a correction of it: the quotient of the
gauges is the gauge of the conjugated difference of the time components.  So against a form
orthogonal to the orbit of the first transform, the second differs from it as the conjugated
difference of the paths does, up to a multiple of the square of the size of the differences.

* `FarTopology.InstantonClosed.hasDerivAt_star_mul_temporalGauge`: the quotient of two gauges.
* `FarTopology.InstantonClosed.exists_abs_reading_transform_sub_le`: the reading to first order
  at any transform.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The quotient of two gauges to the temporal gauge** solves the equation of the conjugated
difference of the time components. -/
theorem hasDerivAt_star_mul_temporalGauge {γ γ' u u' : ℝ → M → ℍ[ℝ]}
    (hre : ∀ t x, (γ t x).re = 0) (hug : ∀ t, u t ∈ gaugeGroup M)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t)
    (hud' : ∀ t x, HasDerivAt (fun s => u' s x) (-γ' t x * u' t x) t) (t : ℝ) (x : M) :
    HasDerivAt (fun s => star (u s x) * u' s x)
      (-(star (u t x) * (γ' t x - γ t x) * u t x) * (star (u t x) * u' t x)) t := by
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hs : HasDerivAt (fun s => star (u s x)) (star (-γ t x * u t x)) t := by
    simpa [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt t (hud t x)
  refine (hs.mul (hud' t x)).congr_deriv ?_
  have h1 := mul_star_of_mem_gaugeGroup (hug t) x
  simp only [StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 (hre t x), neg_neg, mul_sub,
    sub_mul, neg_mul, mul_neg, mul_assoc, ← mul_assoc (u t x) (star (u t x)), h1, one_mul]
  abel

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The reading to first order at any transform.**  Against a form `h` orthogonal to the orbit
of the transform of `B` to the temporal gauge, the transform of `B + z` differs from it as the
conjugate of `z` does, up to a multiple of the square of the size `E` of the differences. -/
theorem exists_abs_reading_transform_sub_le {δ Λ Ha K : ℝ} (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hHa : 0 ≤ Ha) (hK : 0 ≤ K) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (f : OrientedFrame o) (B z h : Form M) (γ γ' u u' : ℝ → M → ℍ[ℝ])
      (t E : ℝ), IsConnection B → IsConnection z → IsConnection h →
      (∀ a x, ‖gaugeTransform f (u t) B a x‖ ≤ Ha ∧ ‖h a x‖ ≤ Ha) →
      (∀ a c x, |e.transition f x a c| ≤ Λ) →
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (fun a x => covDeriv f (gaugeTransform f (u t) B) ψ a x) h = 0) →
      IsSmoothFamily γ → IsSmoothFamily γ' → IsSmoothFamily u → IsSmoothFamily u' →
      (∀ t x, (γ t x).re = 0) → (∀ t x, (γ' t x).re = 0) →
      (∀ t, u t ∈ gaugeGroup M) → (∀ t, u' t ∈ gaugeGroup M) →
      (∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) →
      (∀ t x, HasDerivAt (fun s => u' s x) (-γ' t x * u' t x) t) →
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) → (∀ x, Tendsto (fun t => u' t x) atBot (𝓝 1)) →
      (∀ a x, Tendsto (fun t => e.deriv a (u t) x) atBot (𝓝 0)) →
      (∀ a x, Tendsto (fun t => e.deriv a (u' t) x) atBot (𝓝 0)) →
      (∀ t x, ‖γ t x‖ ≤ K * Real.exp (-δ * |t|)) →
      (∀ a t x, ‖e.deriv a (γ t) x‖ ≤ K * Real.exp (-δ * |t|)) →
      0 ≤ E → E ≤ ρ₀ → (∀ a x, ‖z a x‖ ≤ E) →
      (∀ t x, ‖γ' t x - γ t x‖ ≤ E * Real.exp (-δ * |t|)) →
      (∀ a t x, ‖e.deriv a (γ' t) x - e.deriv a (γ t) x‖ ≤ E * Real.exp (-δ * |t|)) →
      |l2Inner e (gaugeTransform f (u' t) (B + z) - gaugeTransform f (u t) B) h -
        l2Inner e (fun a x => star (u t x) * z a x * u t x) h| ≤ C * E ^ 2 := by
  obtain ⟨C, hC, hread⟩ := exists_abs_reading_sub_le (M := M) (o := o) (e := e) hδ hΛ hHa
  set m := 1 + 8 * (K / δ) with hm
  have hm0 : 0 < m := by positivity
  refine ⟨C * m * m, 1 / m, by positivity, fun f B z h γ γ' u u' t E hB hz hh hb hT horth hγ hγ' hu
    hu' hre hre' hug hug' hud hud' h1 h1' hd hd' hγb hγd hE hEρ hzE hγE hγdE => ?_⟩
  have hEm : m * E ≤ 1 := by
    rwa [le_div_iff₀ hm0, mul_comm] at hEρ
  set v : ℝ → M → ℍ[ℝ] := fun s x => star (u s x) * u' s x with hv
  set η : ℝ → M → ℍ[ℝ] := fun s x => star (u s x) * (γ' s x - γ s x) * u s x with hη
  have hgam : IsSmoothFamily fun s x => γ' s x - γ s x := hγ'.sub hγ
  have hηs : IsSmoothFamily η :=
    isSmoothFamily_mul (isSmoothFamily_mul (isSmoothFamily_star hu) hgam) hu
  have hvs : IsSmoothFamily v := isSmoothFamily_mul (isSmoothFamily_star hu) hu'
  have hvg : ∀ s, v s ∈ gaugeGroup M := fun s =>
    mul_mem_gaugeGroup (star_mem_gaugeGroup (hug s)) (hug' s)
  have hn : ∀ s x, ‖u s x‖ = 1 := fun s x => (hug s).2 x
  have hmd : ∀ {F : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F → ∀ s x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (F s) x := fun hF s x =>
    (contMDiff_slice hF s x).mdifferentiableAt (by simp)
  have hvd : ∀ a s x, e.deriv a (v s) x =
      star (u s x) * e.deriv a (u' s) x + star (e.deriv a (u s) x) * u' s x := fun a s x => by
    rw [hv, e.deriv_fun_mul a (p := fun y => star (u s y)) (hmd (isSmoothFamily_star hu) s x)
      (hmd hu' s x), e.deriv_star a (hmd hu s x)]
  have hsub : ∀ a s x, e.deriv a (fun y => γ' s y - γ s y) x =
      e.deriv a (γ' s) x - e.deriv a (γ s) x := fun a s x => by
    have h := e.deriv_fun_add a (p := fun y => γ' s y - γ s y) (q := γ s) (hmd hgam s x)
      (hmd hγ s x)
    simp only [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hη1 : ∀ s x, ‖η s x‖ ≤ E * Real.exp (-δ * |s|) := fun s x => by
    simpa [hη, hn] using hγE s x
  have hηm : ∀ s x, ‖η s x‖ ≤ m * E * Real.exp (-δ * |s|) := fun s x =>
    (hη1 s x).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hE
      (by linarith [show 0 ≤ 8 * (K / δ) by positivity])) (Real.exp_pos _).le)
  have hηd : ∀ a s x, ‖e.deriv a (η s) x‖ ≤ m * E * Real.exp (-δ * |s|) := fun a s x => by
    rw [hη, e.deriv_fun_mul a (p := fun y => star (u s y) * (γ' s y - γ s y))
      (hmd (isSmoothFamily_mul (isSmoothFamily_star hu) hgam) s x) (hmd hu s x),
      e.deriv_fun_mul a (p := fun y => star (u s y)) (hmd (isSmoothFamily_star hu) s x)
      (hmd hgam s x), e.deriv_star a (hmd hu s x), hsub]
    have hdu := (norm_temporalGauge_le hδ hγ hu hre hug hud a x (h1 x) (hd a x) (hγb · x)
      (hγd a · x) s).2
    refine (norm_add_le _ _).trans ((add_le_add le_rfl ((norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)))).trans ?_)
    simp only [norm_mul, norm_star, hn, one_mul, mul_one]
    have e1 := hγdE a s x
    have e2 := mul_le_mul hdu (hγE s x) (norm_nonneg _) (by positivity)
    rw [hm]
    nlinarith [norm_nonneg (e.deriv a (u s) x), norm_nonneg (γ' s x - γ s x)]
  have hv1 : ∀ x, Tendsto (fun s => v s x) atBot (𝓝 1) := fun x => by
    simpa using (continuous_star.tendsto _ |>.comp (h1 x)).mul (h1' x)
  have hvd0 : ∀ a x, Tendsto (fun s => e.deriv a (v s) x) atBot (𝓝 0) := fun a x => by
    simp only [hvd]
    simpa using ((continuous_star.tendsto _).comp (h1 x) |>.mul (hd' a x)).add
      (((continuous_star.tendsto _).comp (hd a x)).mul (h1' x))
  have hzc : IsConnection fun a x => star (u t x) * z a x * u t x := fun a =>
    ⟨(contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
        ((star_mem_gaugeGroup (hug t)).1.prodMk_space (hz a).1)).prodMk_space (hug t).1)),
      fun x => by rw [re_star_mul_mul (star_mul_of_mem_gaugeGroup (hug t) x), (hz a).2 x]⟩
  have hre0 : ∀ s x, (η s x).re = 0 := fun s x => by
    rw [hη, re_star_mul_mul (star_mul_of_mem_gaugeGroup (hug s) x)]
    simp [hre, hre']
  have key := hread f (gaugeTransform f (u t) B) h η (fun _ _ => 0) v (fun _ _ => 1)
    (fun a x => star (u t x) * z a x * u t x) 0 t (m * E) (m * E)
    (isConnection_gaugeTransform f (hug t) hB) hh hb hT hzc
    (fun _ => ⟨contMDiff_const, fun _ => rfl⟩) horth hηs
    contMDiff_const hvs contMDiff_const hre0 (fun _ _ => rfl) hvg (fun _ => one_mem_gaugeGroup)
    (fun s x => hasDerivAt_star_mul_temporalGauge hre hug hud hud' s x)
    (fun s x => by simpa using hasDerivAt_const s (1 : ℍ[ℝ]))
    hv1 (fun _ => tendsto_const_nhds) hvd0
    (fun a x => by simp [OrientedFrame.deriv, Manifold.frameDeriv_fun_const])
    (by positivity) hEm
    (fun a x => by
      simpa [hn] using (hzE a x).trans (le_mul_of_one_le_left hE
        (by linarith [show 0 ≤ 8 * (K / δ) by positivity])))
    (fun a x => by simp; positivity) hηm (fun s x => by simp; positivity)
    hηd (fun a s x => by
      simp only [OrientedFrame.deriv, Manifold.frameDeriv_fun_const, norm_zero]; positivity)
    (fun s x => by simpa using hηm s x)
    (fun a s x => by
      simpa [OrientedFrame.deriv, Manifold.frameDeriv_fun_const] using hηd a s x)
    (fun a x => by
      simpa [hn] using (hzE a x).trans (le_mul_of_one_le_left hE
        (by linarith [show 0 ≤ 8 * (K / δ) by positivity])))
  have hA : gaugeTransform f (u' t) (B + z) = gaugeTransform f (v t)
      (gaugeTransform f (u t) B + fun a x => star (u t x) * z a x * u t x) := by
    have e1 : (fun x => u t x * v t x) = u' t := funext fun x => by
      simp [hv, ← mul_assoc, mul_star_of_mem_gaugeGroup (hug t) x]
    have e2 : gaugeTransform f (u t) B + (fun a x => star (u t x) * z a x * u t x) =
        gaugeTransform f (u t) (B + z) := by
      funext a x
      simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup (hug t), Pi.add_apply, mul_add,
        add_mul]
      abel
    rw [e2, ← gaugeTransform_mul f (hug t) (hvg t), e1]
  have hB0 : gaugeTransform f (fun _ => 1) (gaugeTransform f (u t) B + 0) =
      gaugeTransform f (u t) B := by
    funext a x
    simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  rw [← hA, hB0, sub_zero] at key
  exact key.trans_eq (by ring)

end FarTopology.InstantonClosed

end
