/-
Tame perturbations that change the Dirac operators at reducible pairs only.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineAlgebra
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SpinorDetection

/-!
# Quadratic perturbations

The waves of a phase atlas, without their values at the zero spinor, are gauge invariant functions
that vanish to first order at the reducible pairs. Their second derivatives there are hermitian
forms in the spinor, and these separate the spinors.

## Main results

* `MonopoleFloer.exists_quadratic_isCosineFamily`: the functions.
* `MonopoleFloer.exists_quadratic_tameFamily`: a family of tame perturbations that vanish at all
  reducible pairs and whose derivatives there separate the spinors.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate Real Topology
open MeasureTheory Set Manifold SeibergWitten Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

section Wave

variable (P : PhaseAtlas e)
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0) (V : DenseCurve Y P.Test)

variable (he u) in
/-- A wave without its value at the zero spinor. -/
private def reducedWave (s : ℝ) (x : Field Y) : ℝ :=
  P.wave he u V (s, 0) x + -(2 * π) * Real.cos (P.total he u (V.curve s) 0 x)

omit [CompactSpace Y] in
/-- A wave without its value at the zero spinor vanishes at the reducible pairs. -/
private theorem reducedWave_zero (s : ℝ) (a : Y → Fin 3 → ℝ) :
    reducedWave he u P V s (a, 0) = 0 := by
  have h (w : ℂ) : P.total he u (V.curve s) w (a, 0) = P.total he u (V.curve s) 0 (a, 0) := by
    simp [PhaseAtlas.total, PhaseAtlas.spinor, PhaseAtlas.form, PhaseAtlas.transition, spinorSMul]
  simp only [reducedWave, PhaseAtlas.wave, h, add_zero, setIntegral_const, smul_eq_mul]
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

include hu

private theorem isCosineFamily_reducedWave [T2Space Y] [Nonempty Y] :
    IsCosineFamily e (reducedWave he u P V) := by
  obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu (L := ℝ × ℝ) (V := fun q => V.curve q.1)
    (V.isSmoothFunctionFamily_curve.comp_left contDiff_fst) (w := fun _ => 0) contDiff_const
  have h := (hG.isCosineFamily (Measure.dirac 0) (isCompact_singleton (x := (0 : ℝ)))).congr
    (f' := fun s x => Real.cos (P.total he u (V.curve s) 0 x)) fun p x _ => by simp
  exact ((P.isCosineFamily_wave he hu V).comp_left (g := fun s => (s, (0 : ℝ)))
    (by fun_prop)).add he ((IsCosineFamily.const (-(2 * π))).mul he h)

private theorem reducedWave_gaugeField [Nonempty Y] {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (s : ℝ)
    {x : Field Y} (hx : IsSmoothField x) :
    reducedWave he u P V s (gaugeField he u g x) = reducedWave he u P V s x := by
  obtain ⟨c, hc⟩ := P.exists_constant g hg
  rw [reducedWave, reducedWave, P.wave_gaugeField he hu V hg _ hx,
    P.total_gaugeField he hu hg hc _ _ hx, zero_mul]

/-- The values of a wave at the pairs with a given form. -/
private theorem reducedWave_eq {s τ : ℝ} {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v)
    (hs : ∀ w x, IsSmoothField x → P.total he u (V.curve s) w x = τ * P.total he u v w x)
    {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {φ : Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) : reducedWave he u P V s (a, φ) =
      (∫ α in Icc (-π) π, Real.cos (τ * (P.total he u v 0 (a, 0) +
        (Real.cos α * ∫ y, ⟪P.testSpinor he u a v y, φ y⟫ ∂frameVolume e +
          Real.sin α * ∫ y, ⟪spinorSMul (direction he u y) Complex.I (P.testSpinor he u a v y),
            φ y⟫ ∂frameVolume e)))) + -(2 * π) * Real.cos (τ * P.total he u v 0 (a, 0)) := by
  have h0 : P.total he u v 0 (a, φ) = P.total he u v 0 (a, 0) := by
    simp [PhaseAtlas.total, PhaseAtlas.form, PhaseAtlas.spinor, PhaseAtlas.transition, spinorSMul]
  have h1 := P.total_exp_add he hu (x := (a, 0)) ⟨ha, contMDiff_const⟩ hv hφ
  have hx : IsSmoothField (a, φ) := ⟨ha, hφ⟩
  simp only [reducedWave, PhaseAtlas.wave, hs _ _ hx, h0, add_zero]
  simp only [h1]

/-- **The second derivative of a wave** at a reducible pair. -/
private theorem fieldInner_fieldDerivative_eq {s τ : ℝ} {v : Y → P.Test}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v)
    (hs : ∀ w x, IsSmoothField x → P.total he u (V.curve s) w x = τ * P.total he u v w x)
    {q : Field Y → Field Y} (hq : IsSmoothMap q) (hqs : IsGradientOf e (reducedWave he u P V s) q)
    {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {φ η : Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
    fieldInner e (fieldDerivative q ![(0, φ)] (a, 0)) (0, η) =
      -(τ ^ 2 * π * Real.cos (τ * P.total he u v 0 (a, 0))) *
        ((∫ y, ⟪P.testSpinor he u a v y, φ y⟫ ∂frameVolume e) *
            (∫ y, ⟪P.testSpinor he u a v y, η y⟫ ∂frameVolume e) +
          (∫ y, ⟪spinorSMul (direction he u y) Complex.I (P.testSpinor he u a v y), φ y⟫
              ∂frameVolume e) *
            (∫ y, ⟪spinorSMul (direction he u y) Complex.I (P.testSpinor he u a v y), η y⟫
              ∂frameVolume e)) := by
  have hg := P.contMDiff_testSpinor he hu ha hv
  have hg' := contMDiff_spinorSMul (contMDiff_direction he u hu.1 hu.2)
    (contMDiff_const (c := Complex.I)) hg
  have hs' (r t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • φ + t • η) :=
    ((r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ).add
      ((t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hη)
  have hw (r t : ℝ) := reducedWave_eq P hu V hv hs ha (hs' r t)
  set T := P.total he u v 0 (a, 0)
  set g := P.testSpinor he u a v
  have hl {g : Y → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (r t : ℝ) :
      ∫ y, ⟪g y, (r • φ + t • η) y⟫ ∂frameVolume e =
        r * ∫ y, ⟪g y, φ y⟫ ∂frameVolume e + t * ∫ y, ⟪g y, η y⟫ ∂frameVolume e := by
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, inner_smul_right]
    rw [integral_add, integral_const_mul, integral_const_mul]
    exacts [(integrable_frameVolume he (hg.continuous.inner hφ.continuous)).const_mul _,
      (integrable_frameVolume he (hg.continuous.inner hη.continuous)).const_mul _]
  simp only [hl hg, hl hg'] at hw
  set b := ∫ y, ⟪g y, φ y⟫ ∂frameVolume e
  set b' := ∫ y, ⟪g y, η y⟫ ∂frameVolume e
  set c := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (g y), φ y⟫ ∂frameVolume e
  set c' := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (g y), η y⟫ ∂frameVolume e
  -- the first derivative
  have h1 (r : ℝ) : fieldInner e (q (a, r • φ)) (0, η) = -(τ * ∫ α in Icc (-π) π,
      (Real.cos α * b' + Real.sin α * c') *
        Real.sin (τ * (T + r * (Real.cos α * b + Real.sin α * c)))) := by
    refine (hqs (a, r • φ) (0, η) ⟨ha, by simpa using hs' r 0⟩ ⟨contMDiff_const, hη⟩).unique
      (((hasDerivAt_integral_cos (F := fun α => T + r * (Real.cos α * b + Real.sin α * c))
        (G := fun α => Real.cos α * b' + Real.sin α * c') (by fun_prop) (by fun_prop) τ
          (-π) π).add_const (-(2 * π) * Real.cos (τ * T))).congr_of_eventuallyEq
            (.of_forall fun t => ?_))
    have h2 : (a, r • φ) + t • ((0 : Y → Fin 3 → ℝ), η) = (a, r • φ + t • η) := by simp
    simp only [h2, hw]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun α => ?_)
    ring_nf
  -- the second derivative
  have hq1 := hasDerivAt_fieldInner he hq (x := (a, 0)) (h := (0, φ)) (k := (0, η))
    ⟨ha, contMDiff_const⟩ ⟨contMDiff_const, hφ⟩ ⟨contMDiff_const, hη⟩
  have h3 (r : ℝ) : (a, (0 : Y → ℍ[ℝ])) + r • ((0 : Y → Fin 3 → ℝ), φ) = (a, r • φ) := by simp
  simp only [h3, h1] at hq1
  have h4 := ((hasDerivAt_integral_sin (F := fun α => τ * (Real.cos α * b + Real.sin α * c))
    (G := fun α => Real.cos α * b' + Real.sin α * c') (c := fun _ => τ * T) (by fun_prop)
      (by fun_prop) (by fun_prop) (-π) π).const_mul τ).neg
  have h5 (α : ℝ) : (Real.cos α * b' + Real.sin α * c') *
      (Real.cos (τ * T) * (τ * (Real.cos α * b + Real.sin α * c))) = τ * Real.cos (τ * T) *
        ((Real.cos α * b' + Real.sin α * c') * (0 + (Real.cos α * b + Real.sin α * c))) := by ring
  simp only [h5, integral_const_mul, integral_circle] at h4
  refine (hq1.unique (h4.congr_of_eventuallyEq (.of_forall fun r => ?_))).trans (by ring)
  have h6 (α : ℝ) : τ * (T + r * (Real.cos α * b + Real.sin α * c)) =
      τ * T + r * (τ * (Real.cos α * b + Real.sin α * c)) := by ring
  simp only [h6]
  rfl

end Wave

/-- **Quadratic functions.** There are gauge invariant integrals of cosines which vanish at the
reducible pairs.  Their gradients are a family of tame perturbations which vanish there, too, and
whose derivatives there separate the spinors up to a phase.  The first of the functions is zero. -/
theorem exists_quadratic_isCosineFamily [T2Space Y] [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) :
    ∃ (N : ℝ → Field Y → ℝ) (s : ℕ → ℝ) (Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1)),
      IsCosineFamily e N ∧ (∀ j, s j ∈ Icc 0 1) ∧
      (∀ t, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → N t (gaugeField he u g x) = N t x) ∧
      (∀ t a, N t (a, 0) = 0) ∧ (∀ x, IsSmoothField x → N (s 0) x = 0) ∧
      (∀ j, IsGradientOf e (N (s j)) (Q.map (lp.single 1 j 1))) ∧
      (∀ ε (a : Y → Fin 3 → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → Q.map ε (a, 0) = 0) ∧
      ∀ (a : Y → Fin 3 → ℝ) (φ η : Y → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η → φ ≠ 0 →
        (∀ j, fieldInner e (fieldDerivative (Q.map (lp.single 1 j 1)) ![(0, φ)] (a, 0)) (0, η) =
          0) → ∃ r : ℝ, η = fun y => r • spinorSMul (direction he u y) Complex.I (φ y) := by
  have hn := contMDiff_direction he u hu.1 hu.2
  obtain ⟨P⟩ := nonempty_phaseAtlas he
  obtain ⟨V⟩ := nonempty_denseCurve Y P.Test
  -- small multiples of the test functions
  choose τ hτ h1 using fun n => P.exists_total_curve_eq he hu V (Finsupp.single n 1)
  have hm (n m : ℕ) : τ n / (m + 1) ∈ Icc 0 (τ n) :=
    ⟨div_nonneg (hτ n).le (by positivity), div_le_self (hτ n).le (by simp)⟩
  choose s hs h1 using fun n m => h1 n _ (hm n m)
  simp only [Rat.cast_zero, zero_mul, Finsupp.sum_single_index, Rat.cast_one, one_mul] at h1
  obtain ⟨τ₀, hτ₀, h0⟩ := P.exists_total_curve_eq he hu V 0
  obtain ⟨s₀, hs₀, h0⟩ := h0 0 ⟨le_rfl, hτ₀.le⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun j => j.casesOn s₀ fun j => s j.unpair.1 j.unpair.2 :=
    ⟨_, rfl⟩
  have htK (j : ℕ) : t j ∈ Icc 0 1 := by
    rw [ht]
    cases j
    exacts [hs₀, hs _ _]
  obtain ⟨Q, hQ⟩ := (isCosineFamily_reducedWave P hu V).exists_tameFamily he hu isCompact_Icc htK
    fun j g hg x hx => reducedWave_gaugeField P hu V hg _ hx
  have hqs (j : ℕ) : IsGradientOf e (reducedWave he u P V (t j)) (Q.map (lp.single 1 j 1)) :=
    fun x k hx hk => by
      refine (hQ _ x k hx hk).congr_of_eventuallyEq (.of_forall fun r => ?_)
      refine .trans ?_ (tsum_eq_single j fun i hi => ?_).symm
      · rw [lp.single_apply_self, one_mul]
      · rw [lp.single_apply_ne _ _ _ hi, zero_mul]
  refine ⟨reducedWave he u P V, t, Q, isCosineFamily_reducedWave P hu V, htK,
    fun t g hg x hx => reducedWave_gaugeField P hu V hg t hx, reducedWave_zero P V, fun x hx => ?_,
    hqs, fun ε a ha => ?_, fun a φ η ha hφ hη hφ0 h => ?_⟩
  · have h1 : t 0 = s₀ := congrFun ht 0
    simp only [h1]
    simp only [reducedWave, PhaseAtlas.wave, h0 _ x hx, zero_mul, add_zero, Real.cos_zero,
      setIntegral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  · have hx : IsSmoothField (a, (0 : Y → ℍ[ℝ])) := ⟨ha, contMDiff_const⟩
    have h2 := apply_snd_eq_zero (Q.isTame ε) hu.2 hn ha
    have hqx : IsSmoothField (Q.map ε (a, 0)) := isSmoothField_of_family (P := ℝ)
      (IsSmoothMap.isSmoothFamily (Q.isTame ε).smooth (isSmoothFamily_const hx))
    refine eq_zero_of_fieldInner_self he hqx ((hQ ε _ _ hx hqx).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun r => ?_)))
    have h3 : (a, 0) + r • Q.map ε (a, 0) = (a + r • (Q.map ε (a, 0)).1, 0) :=
      Prod.ext rfl (by simp [h2])
    simp only [h3, reducedWave_zero, mul_zero, tsum_zero]
  · have := isLocallyFiniteMeasure_frameVolume he
    have hi {g : Y → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) : Integrable g (frameVolume e) :=
      hg.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hJ {g : Y → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (w : ℂ) :=
      contMDiff_spinorSMul hn (contMDiff_const (c := w)) hg
    have h2 (n : ℕ) : ∃ m : ℕ, Real.cos (τ n / (m + 1) * P.total he u (V.seq n) 0 (a, 0)) ≠ 0 := by
      have h3 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (τ n)).mul_const
        (P.total he u (V.seq n) 0 (a, 0))
      simp only [mul_one_div, mul_zero, zero_mul] at h3
      exact (((Real.continuous_cos.tendsto _).comp h3).eventually_ne (by simp)).exists
    choose m hm using h2
    have hq' (n : ℕ) : IsGradientOf e (reducedWave he u P V (s n (m n)))
        (Q.map (lp.single 1 (n.pair (m n) + 1) 1)) := by
      simpa [ht] using hqs (n.pair (m n) + 1)
    have key (g : Y → ℍ[ℝ]) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :=
      P.mul_add_mul_eq_zero_of_seq he hu V ha (hi hφ) (hi hη) (hi (hJ hφ (conj Complex.I)))
        (hi (hJ hη (conj Complex.I))) (fun n => by
          have h3 := fieldInner_fieldDerivative_eq P hu V (V.contMDiff_seq n) (h1 n (m n))
            (Q.isTame _).smooth
            (hq' n) ha hφ hη
          rw [h, eq_comm, mul_eq_zero] at h3
          simpa only [inner_spinorSMul_right, Complex.conj_conj] using h3.resolve_left
            (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2
              (div_pos (hτ n) (Nat.cast_add_one_pos (m n))).ne') Real.pi_ne_zero) (hm n)))) hg
    refine ⟨_, funext fun y => eq_of_forall_integral_inner he (ζ := fun _ => 1) contMDiff_const hη
      ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (∫ y, ⟪spinorSMul (direction he u y) Complex.I (φ y),
        η y⟫ ∂frameVolume e) / ∫ y, ⟪φ y, φ y⟫ ∂frameVolume e)).smul (hJ hφ Complex.I))
          (fun g hg => ?_) one_ne_zero⟩
    simp only [one_mul]
    rw [integral_inner_eq_div_mul he hu hφ hφ0 (hi hη) key hg, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => (inner_smul_right _ _ _).symm)

/-- **Quadratic perturbations.** There are tame perturbations with a parameter in `ℓ¹` which vanish
at the reducible pairs, and whose derivatives there separate the spinors up to a phase. -/
theorem exists_quadratic_tameFamily [T2Space Y] [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) :
    ∃ Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1), (∀ ε (a : Y → Fin 3 → ℝ),
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → Q.map ε (a, 0) = 0) ∧
      ∀ (a : Y → Fin 3 → ℝ) (φ η : Y → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η → φ ≠ 0 →
        (∀ ε, ∫ y, ⟪(fieldDerivative (Q.map ε) ![(0, φ)] (a, 0)).2 y, η y⟫ ∂frameVolume e = 0) →
        ∃ s : ℝ, η = fun y => s • spinorSMul (direction he u y) Complex.I (φ y) := by
  obtain ⟨-, -, Q, -, -, -, -, -, -, hQ, h1⟩ := exists_quadratic_isCosineFamily (he := he) ⟨hu, hu0⟩
  exact ⟨Q, hQ, fun a φ η ha hφ hη hφ0 h => h1 a φ η ha hφ hη hφ0 fun j => by
    simpa [fieldInner] using h _⟩

end MonopoleFloer
