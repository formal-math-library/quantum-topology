/-
The reading of solutions in temporal gauge.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalStable
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# The reading in temporal gauge

Tested against forms orthogonal to the gauge orbits of a path, the transform of a nearby path to
the temporal gauge is, to first order, the path: two transforms differ as the two paths do, up to
a multiple of the size of the data times their difference.  So such a test is a reading which is
close to the functional it gives on the linearised equation.

* `FarTopology.InstantonClosed.norm_transform_taylor_le`: the transform at one point.
* `FarTopology.InstantonClosed.exists_abs_reading_sub_le`: the reading at one time.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- The transform by a unit quaternion near one is affine up to the size times the difference. -/
theorem norm_transform_taylor_le {a b b' d d' p p' : ℍ[ℝ]} {ρ : ℝ} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1)
    (h1 : ‖p - 1‖ ≤ ρ) (h1' : ‖p' - 1‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (hb' : ‖b'‖ ≤ ρ) (hd : ‖d‖ ≤ ρ) :
    ‖star p * (a + b) * p + star p * d - (star p' * (a + b') * p' + star p' * d') -
        (b - b' + (d - d' + ⁅a, p - p'⁆))‖ ≤
      4 * ρ * (1 + ‖a‖) * (‖p - p'‖ + ‖b - b'‖ + ‖d - d'‖) := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h1
  have hs : ∀ {q : ℍ[ℝ]}, ‖q‖ = 1 → star q * q = 1 := fun {q} hq => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq, one_mul,
      Quaternion.coe_one]
  have hsq : star p + p - (star p' + p') =
      star (p' - 1 - (p - 1)) * (p' - 1) + star (p - 1) * (p' - 1 - (p - 1)) := by
    have e : ∀ {q : ℍ[ℝ]}, ‖q‖ = 1 → star q + q = 2 - star (q - 1) * (q - 1) := fun {q} hq => by
      simp only [star_sub, star_one, sub_mul, mul_sub, hs hq, one_mul, mul_one]
      rw [show (2 : ℍ[ℝ]) = 1 + 1 by norm_num]
      abel
    rw [e hp, e hp']
    simp only [star_sub, star_one, sub_mul, mul_sub]
    abel
  have hcc : ‖star p + p - (star p' + p')‖ ≤ 2 * (ρ * ‖p - p'‖) := by
    rw [hsq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star, norm_star, sub_sub_sub_cancel_right, norm_sub_rev p' p]
    nlinarith [norm_nonneg (p - p')]
  have hsplit : star p * (a + b) * p + star p * d - (star p' * (a + b') * p' + star p' * d') -
      (b - b' + (d - d' + ⁅a, p - p'⁆)) =
      (star p + p - (star p' + p')) * a + star (p - p') * a * (p - 1) +
        star (p' - 1) * a * (p - p') + (star (p - p') * b * p + star (p' - 1) * (b - b') * p +
          (b - b') * (p - 1) + star p' * b' * (p - p')) +
        (star (p - p') * d + star (p' - 1) * (d - d')) := by
    simp only [Ring.lie_def, star_sub, star_one]
    noncomm_ring
  rw [hsplit]
  refine (norm_add₃_le.trans (add_le_add (add_le_add norm_add₃_le
    ((norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl))) (norm_add_le _ _))).trans ?_
  simp only [norm_mul, norm_star, hp, hp', one_mul, mul_one]
  have hP := norm_nonneg (p - p')
  have hB := norm_nonneg (b - b')
  have hD := norm_nonneg (d - d')
  have ha := norm_nonneg a
  have e1 := mul_le_mul_of_nonneg_right hcc ha
  have e2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hP ha)
  have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1' ha) hP
  have e4 := mul_le_mul_of_nonneg_left hb hP
  have e5 := mul_le_mul_of_nonneg_right h1' hB
  have e6 := mul_le_mul_of_nonneg_left h1 hB
  have e7 := mul_le_mul_of_nonneg_right hb' hP
  have e8 := mul_le_mul_of_nonneg_left hd hP
  have e9 := mul_le_mul_of_nonneg_right h1' hD
  have hT : 0 ≤ ρ * (‖p - p'‖ + ‖b - b'‖ + ‖d - d'‖) := by positivity
  nlinarith [mul_nonneg hT ha, mul_nonneg hρ hP, mul_nonneg hρ hB, mul_nonneg hρ hD]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The reading at one time.**  Against a form `h` orthogonal to the orbit of `A` in the frame
`f`, the transforms of `A + b` and `A + b'` to the temporal gauge differ as `b` and `b'` do, up to
a multiple of the size `ρ` of the data times the difference `E`. -/
theorem exists_abs_reading_sub_le {δ Λ Ha : ℝ} (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (hHa : 0 ≤ Ha) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : OrientedFrame o) (A h : Form M) (γ γ' u u' : ℝ → M → ℍ[ℝ])
      (b b' : Form M) (t ρ E : ℝ), IsConnection A → IsConnection h →
      (∀ a x, ‖A a x‖ ≤ Ha ∧ ‖h a x‖ ≤ Ha) → (∀ a c x, |e.transition f x a c| ≤ Λ) →
      IsConnection b → IsConnection b' →
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (fun a x => covDeriv f A ψ a x) h = 0) →
      IsSmoothFamily γ → IsSmoothFamily γ' → IsSmoothFamily u → IsSmoothFamily u' →
      (∀ t x, (γ t x).re = 0) → (∀ t x, (γ' t x).re = 0) →
      (∀ t, u t ∈ gaugeGroup M) → (∀ t, u' t ∈ gaugeGroup M) →
      (∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) →
      (∀ t x, HasDerivAt (fun s => u' s x) (-γ' t x * u' t x) t) →
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) → (∀ x, Tendsto (fun t => u' t x) atBot (𝓝 1)) →
      (∀ a x, Tendsto (fun t => e.deriv a (u t) x) atBot (𝓝 0)) →
      (∀ a x, Tendsto (fun t => e.deriv a (u' t) x) atBot (𝓝 0)) →
      0 ≤ ρ → ρ ≤ 1 → (∀ a x, ‖b a x‖ ≤ ρ) → (∀ a x, ‖b' a x‖ ≤ ρ) →
      (∀ t x, ‖γ t x‖ ≤ ρ * Real.exp (-δ * |t|)) → (∀ t x, ‖γ' t x‖ ≤ ρ * Real.exp (-δ * |t|)) →
      (∀ a t x, ‖e.deriv a (γ t) x‖ ≤ ρ * Real.exp (-δ * |t|)) →
      (∀ a t x, ‖e.deriv a (γ' t) x‖ ≤ ρ * Real.exp (-δ * |t|)) →
      (∀ t x, ‖γ t x - γ' t x‖ ≤ E * Real.exp (-δ * |t|)) →
      (∀ a t x, ‖e.deriv a (γ t) x - e.deriv a (γ' t) x‖ ≤ E * Real.exp (-δ * |t|)) →
      (∀ a x, ‖b a x - b' a x‖ ≤ E) →
      |l2Inner e (gaugeTransform f (u t) (A + b) - gaugeTransform f (u' t) (A + b')) h -
        l2Inner e (b - b') h| ≤ C * ρ * E := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set κ := 4 / δ + 1 + 3 * Λ * (4 / δ * (1 + 8 / δ))
  set C₀ := 4 * ((4 / δ + 1 + 3 * Λ * (4 / δ)) * (1 + Ha) * κ) with hC₀
  have hκ : 0 ≤ κ := by positivity
  refine ⟨3 * C₀ * Ha * (Manifold.frameVolume e.toFun).real univ, by positivity,
    fun f A h γ γ' u u' b b' t ρ E hA hh hAh hT hbc hbc' horth hγ hγ' hu hu' hre hre' hg hg' hud
      hud' h1 h1' hd hd' hρ hρ1 hb hb' hγb hγb' hγd hγd' hE hEd hbE => ?_⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · simp [l2Inner, Measure.eq_zero_of_isEmpty]
  obtain ⟨x₀⟩ := hM
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hbE 0 x₀)
  set p := u t
  set p' := u' t
  set z : M → ℍ[ℝ] := fun x => p x - p' x
  have hps : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p := contMDiff_slice hu t
  have hps' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p' := contMDiff_slice hu' t
  have hzs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ z := hps.sub hps'
  set r : Form M := fun a x => gaugeTransform f p (A + b) a x - gaugeTransform f p' (A + b') a x -
    (b a x - b' a x + covDeriv f A z a x)
  have hnorm : ∀ {v : M → ℍ[ℝ]} {S : ℝ} (a : Fin 3) (x : M), 0 ≤ S →
      (∀ c, ‖e.deriv c v x‖ ≤ S) → ‖f.deriv a v x‖ ≤ 3 * Λ * S := fun {v S} a x hS hv => by
    rw [deriv_eq_sum_transition e f a v x]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Λ * S) fun c _ => ?_).trans_eq
      (by simp; ring))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hT a c x) (hv c) (norm_nonneg _) hΛ
  have hsub : ∀ c x, e.deriv c z x = e.deriv c p x - e.deriv c p' x := fun c x => by
    show e.deriv c (fun y => p y - p' y) x = _
    simp only [sub_eq_add_neg]
    rw [e.deriv_fun_add c ((hps x).mdifferentiableAt (by simp))
      ((hps'.neg x).mdifferentiableAt (by simp))]
    exact congrArg _ (deriv_clm_comp (-ContinuousLinearMap.id ℝ ℍ[ℝ]) c
      ((hps' x).mdifferentiableAt (by simp)))
  have hr : ∀ a x, ‖r a x‖ ≤ C₀ * ρ * E := fun a x => by
    have hz := fun c => norm_temporalGauge_sub_le hδ hρ hγ hγ' hu hu' hre hre' hg hg' hud hud' c x
      (h1 x) (h1' x) (hd c x) (hd' c x) (hγd' c · x) (hE · x) (hEd c · x) t
    have hs := fun c => norm_temporalGauge_le hδ hγ hu hre hg hud c x (h1 x) (hd c x) (hγb · x)
      (hγd c · x) t
    have hs' := fun c => norm_temporalGauge_le hδ hγ' hu' hre' hg' hud' c x (h1' x) (hd' c x)
      (hγb' · x) (hγd' c · x) t
    set σ := (4 / δ + 1 + 3 * Λ * (4 / δ)) * ρ with hσ
    have hσ1 : 4 * (ρ / δ) ≤ σ := by
      rw [hσ, mul_div_assoc', show 4 * ρ / δ = 4 / δ * ρ by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hΛ (div_nonneg zero_le_four hδ.le)])
        hρ
    have hσ2 : ρ ≤ σ := le_mul_of_one_le_left hρ
      (by linarith [div_nonneg zero_le_four hδ.le, mul_nonneg hΛ (div_nonneg zero_le_four hδ.le)])
    have hdσ : ‖f.deriv a p x‖ ≤ σ := by
      refine (hnorm a x (by positivity) fun c => (hs c).2).trans ?_
      rw [hσ, show 3 * Λ * (4 * (ρ / δ)) = 3 * Λ * (4 / δ) * ρ by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [div_nonneg zero_le_four hδ.le]) hρ
    have hzd : ‖f.deriv a p x - f.deriv a p' x‖ ≤ 3 * Λ * (4 / δ * (1 + 8 / δ)) * E := by
      have e1 : f.deriv a z x = f.deriv a p x - f.deriv a p' x := by
        rw [deriv_eq_sum_transition e f a z x, deriv_eq_sum_transition e f a p x,
          deriv_eq_sum_transition e f a p' x, ← Finset.sum_sub_distrib]
        simp only [hsub, smul_sub]
      rw [← e1]
      refine (hnorm a x (S := 4 / δ * E * (1 + 8 * (ρ / δ))) (by positivity) fun c => by
        rw [hsub]; exact (hz c).2).trans ?_
      rw [show 3 * Λ * (4 / δ * E * (1 + 8 * (ρ / δ))) =
        3 * Λ * (4 / δ * (1 + 8 * (ρ / δ))) * E by ring]
      gcongr
      rw [show 8 / δ = 8 * (1 / δ) by ring]
      gcongr
    refine le_trans (le_of_eq_of_le ?_ (norm_transform_taylor_le (a := A a x)
      (d' := f.deriv a p' x) ((hg t).2 x) ((hg' t).2 x) ((hs 0).1.trans hσ1)
      ((hs' 0).1.trans hσ1) ((hb a x).trans hσ2) ((hb' a x).trans hσ2) hdσ)) ?_
    · simp only [r, gaugeTransform, covDeriv, inv_eq_star_of_mem_gaugeGroup (hg t),
        inv_eq_star_of_mem_gaugeGroup (hg' t), Pi.add_apply, z, p, p']
      congr 2
      rw [show f.deriv a (fun y => u t y - u' t y) x = f.deriv a (u t) x - f.deriv a (u' t) x by
        rw [deriv_eq_sum_transition e f a _ x, deriv_eq_sum_transition e f a (u t) x,
          deriv_eq_sum_transition e f a (u' t) x, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by rw [← smul_sub]; exact congrArg _ (hsub c x)]
    · calc 4 * σ * (1 + ‖A a x‖) * (‖p x - p' x‖ + ‖b a x - b' a x‖ +
            ‖f.deriv a p x - f.deriv a p' x‖)
          ≤ 4 * σ * (1 + Ha) * (4 / δ * E + E + 3 * Λ * (4 / δ * (1 + 8 / δ)) * E) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [(hAh a x).1])
              (by positivity)) (add_le_add (add_le_add ?_ (hbE a x)) hzd) (by positivity)
              (by positivity)
            exact ((hz 0).1).trans_eq (by ring)
        _ = C₀ * ρ * E := by simp only [hC₀, hσ, κ]; ring
  -- split the pairing
  have hc0 : ∀ a, Continuous (h a) := fun a => (hh a).1.continuous
  have hint : ∀ {v : Form M}, (∀ a, Continuous (v a)) →
      Integrable (fun x => ∑ a, inner ℝ (v a x) (h a x)) (Manifold.frameVolume e.toFun) :=
    fun {v} hv => (continuous_finsetSum _ fun a _ => (hv a).inner (hc0 a)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgt : ∀ {q : M → ℍ[ℝ]} {c : Form M}, q ∈ gaugeGroup M → IsConnection c → ∀ a,
      Continuous (gaugeTransform f q c a) := fun hq hc a =>
    (isConnection_gaugeTransform f hq hc a).1.continuous
  have hcd : ∀ a, Continuous fun x => covDeriv f A z a x := fun a => by
    simp only [covDeriv, Ring.lie_def]
    exact ((f.contMDiff_deriv a hzs).continuous).add
      (((hA a).1.continuous.mul hzs.continuous).sub (hzs.continuous.mul (hA a).1.continuous))
  have hbb : ∀ a, Continuous fun x => b a x - b' a x := fun a =>
    (hbc a).1.continuous.sub (hbc' a).1.continuous
  have hrc : ∀ a, Continuous (r a) := fun a =>
    ((hgt (hg t) (hA.add hbc) a).sub (hgt (hg' t) (hA.add hbc') a)).sub ((hbb a).add (hcd a))
  have hsum : l2Inner e (gaugeTransform f p (A + b) - gaugeTransform f p' (A + b')) h =
      l2Inner e (b - b') h + l2Inner e (fun a x => covDeriv f A z a x) h + l2Inner e r h := by
    simp only [l2Inner]
    rw [← integral_add (hint (v := b - b') hbb) (hint hcd),
      ← integral_add ((hint (v := b - b') hbb).fun_add (hint hcd)) (hint hrc)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [← Finset.sum_add_distrib, ← inner_add_left, r, Pi.sub_apply]
    exact Finset.sum_congr rfl fun a _ => congrArg (inner ℝ · (h a x)) (by abel)
  rw [hsum, horth z hzs, add_zero, add_sub_cancel_left]
  exact (abs_l2Inner_le (e := e) (by positivity) hr fun a x => (hAh a x).2).trans_eq (by ring)

end FarTopology.InstantonClosed

end
