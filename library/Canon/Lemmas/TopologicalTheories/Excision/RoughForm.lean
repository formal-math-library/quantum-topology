/-
Elements of the Sobolev spaces of the four-torus with few derivatives.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FourTorusIndex
import Canon.Lemmas.TopologicalTheories.Excision.LacunaryForm

/-!
# Forms on the four-torus with few derivatives

The sum of the functions `2^(-a k) cos (2π 2^k t)` gives an element of the Sobolev space of order
`k ≥ 4` of the four-torus for `k < a` and for no other `k`: its Fourier coefficients at the
frequencies `2^j` are too large.  So these spaces have elements which are not smooth.

## Main results

* `FarTopology.Excision.FourTorus.isSobolevLimit_lacunary_iff`: the order of the sum.
* `FarTopology.Excision.FourTorus.lacunary_mem_iff`: the order of the variations.
* `FarTopology.Excision.FourTorus.exists_rough`: forms and sections which are not smooth.
-/

noncomputable section

namespace FarTopology.Excision.FourTorus

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory InstantonWeb InstantonWeb.EmptyModel
open EllipticTorus (IsPeriodic IsSmoothPeriodic IsSobolevLimit character coeff unitCube weight
  sobNorm)

/-- The sum is a limit in the Sobolev spaces of order less than `a`. -/
theorem isSobolevLimit_lacunary {a k : ℕ} (h : k < a) :
    IsSobolevLimit k periodic (firstComponent (lacunary a)) := by
  refine ⟨_, isSmoothPeriodic_partialSum a, tendsto_firstComponent (by omega), fun C hC => ?_⟩
  simp only [SobolevLimits.normSq_zero]
  rw [← Finset.sum_const_zero (s := Finset.range (k + 1)) (M := ENNReal)]
  exact tendsto_finsetSum _ fun j hj => tendsto_lintegral_partialSum
    (by have := Finset.mem_range.1 hj; omega) firstMap hC

/-! ### Fourier coefficients -/

/-- The frequency `m` along the first coordinate. -/
private def frequency (m : ℤ) : Fin 4 → ℤ := Pi.single 0 m

private theorem character_frequency (m : ℤ) (y : Fin 4 → ℝ) :
    character (frequency m) y = Complex.exp ((2 * Real.pi * m * y 0 : ℝ) * Complex.I) := by
  rw [character, Finset.sum_eq_single 0 (by simp +contextual [frequency]) (by simp)]
  simp only [frequency, Pi.single_eq_same]
  push_cast
  ring_nf

/-- The first component of a triple as a complex number. -/
private def firstPart : (Fin 3 → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0)

/-- The coefficients of the partial sums. -/
private theorem coeff_partialSum {a n j : ℕ} (hj : j < n) :
    coeff (fun y => firstPart (firstComponent (partialSum a n) 0 ((2 : ℝ) • y)))
      (frequency (2 ^ (j + 1))) = 2⁻¹ * 2⁻¹ ^ (a * j) := by
  let c (k : ℕ) : ℂ := 2⁻¹ * 2⁻¹ ^ (a * k)
  have h1 : (fun y => firstPart (firstComponent (partialSum a n) 0 ((2 : ℝ) • y))) =
      ∑ k ∈ Finset.range n, ((fun y => character (frequency (2 ^ (k + 1))) y • c k) +
        fun y => character (frequency (-2 ^ (k + 1))) y • c k) := by
    funext y
    simp only [firstPart, firstComponent, firstMap, partialSum, lacunaryTerm, Finset.sum_apply,
      Pi.add_apply, character_frequency]
    simp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 2 * (Real.pi : ℂ) * 2 ^ k * (2 * (y 0 : ℂ)) = 2 * Real.pi * 2 ^ (k + 1) * y 0 by ring,
      Complex.cos, neg_mul]
    simp only [c, inv_pow]
    ring
  have hi (m : ℤ) (v : ℂ) : IntegrableOn (fun y : Fin 4 → ℝ => character (frequency m) y • v)
      (unitCube (Fin 4)) := EllipticTorus.integrableOn_unitCube
    ((EllipticTorus.contDiff_character _ (k := 0)).continuous.smul continuous_const)
  have hne (k : ℕ) : frequency (2 ^ (j + 1)) ≠ frequency (-2 ^ (k + 1)) := fun h => by
    have h2 := Pi.single_injective (M := fun _ => ℤ) (0 : Fin 4) h
    have h3 : (0 : ℤ) < 2 ^ (j + 1) := by positivity
    have h4 : (0 : ℤ) < 2 ^ (k + 1) := by positivity
    omega
  have he (k : ℕ) : frequency (2 ^ (j + 1)) = frequency (2 ^ (k + 1)) ↔ k = j := by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have h2 := Int.pow_right_injective (a := 2) (by norm_num)
      (Pi.single_injective (M := fun _ => ℤ) (0 : Fin 4) h)
    omega
  rw [h1, EllipticTorus.coeff_sum _ fun k _ => (hi _ _).add (hi _ _), Finset.sum_apply]
  simp only [EllipticTorus.coeff_add (hi _ _) (hi _ _), Pi.add_apply, EllipticTorus.coeff_character,
    hne, he, if_false, add_zero, Finset.sum_ite_eq', Finset.mem_range, hj, if_true, c]

/-- Coefficients converge under uniform convergence. -/
private theorem tendsto_coeff {f : ℕ → (Fin 4 → ℝ) → ℂ} {g : (Fin 4 → ℝ) → ℂ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (h : TendstoUniformlyOn f g atTop (unitCube (Fin 4))) (ν : Fin 4 → ℤ) :
    Tendsto (fun n => coeff (f n) ν) atTop (𝓝 (coeff g ν)) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (δ / 2) (half_pos hδ)] with n hn
  rw [dist_eq_norm, ← Pi.sub_apply, ← EllipticTorus.coeff_sub
    (EllipticTorus.integrableOn_unitCube (hf n)) (EllipticTorus.integrableOn_unitCube hg)]
  refine (EllipticTorus.norm_coeff_le (fun y hy => ?_) ν).trans_lt (half_lt_self hδ)
  rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
  exact (hn y hy).le

/-- A Cauchy sequence of order at least four with a limit at every point converges uniformly. -/
private theorem tendstoUniformlyOn_first {k : ℕ} (hk : 4 ≤ k) {φ : ℕ → Components} {F : Components}
    (hφ : ∀ n, φ n ∈ periodic) (hp : ∀ μ x, Tendsto (fun n => φ n μ x) atTop (𝓝 (F μ x)))
    (hc : ∀ C : Set (Coord 4), IsCompact C → Tendsto (fun n : ℕ × ℕ =>
      normSq 0 k C fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop (𝓝 0)) {C : Set (Fin 4 → ℝ)}
    (hC : IsCompact C) : TendstoUniformlyOn (fun n => φ n 0) (F 0) atTop C := by
  have h1 : UniformCauchySeqOn (fun n (z : Coord 4) μ => φ n μ z.ofLp) atTop
      (WithLp.toLp 2 '' C) :=
    SobolevLimits.uniformCauchySeqOn isOpen_univ (hC.image (PiLp.continuous_toLp 2 _))
      (subset_univ _) (fun n => (contDiff_pi.2 fun μ =>
        (hφ n μ).2.comp (EuclideanSpace.equiv (Fin 4) ℝ).contDiff).contDiffOn) fun C _ hC =>
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc C hC) (fun _ => zero_le)
            fun n => by
              simp only [SobolevLimits.normSq_zero]
              exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h2 : TendstoUniformlyOn (fun n (z : Coord 4) μ => φ n μ z.ofLp) (fun z μ => F μ z.ofLp) atTop
      (WithLp.toLp 2 '' C) :=
    h1.tendstoUniformlyOn_of_tendsto fun z _ => tendsto_pi_nhds.2 fun μ => hp μ z.ofLp
  have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 3 → ℝ)
    0).uniformContinuous.comp_tendstoUniformlyOn (h2.comp (WithLp.toLp 2))
  exact h3.mono fun y hy => mem_image_of_mem _ hy

/-- The first component after doubling the coordinates, as a complex function. -/
private def doubled (f : (Fin 4 → ℝ) → Fin 3 → ℝ) (y : Fin 4 → ℝ) : ℂ :=
  firstPart (f ((2 : ℝ) • y))

private theorem continuous_doubled {f : (Fin 4 → ℝ) → Fin 3 → ℝ} (hf : Continuous f) :
    Continuous (doubled f) :=
  firstPart.continuous.comp (hf.comp (continuous_const_smul _))

private theorem tendsto_coeff_doubled {f : ℕ → (Fin 4 → ℝ) → Fin 3 → ℝ}
    {g : (Fin 4 → ℝ) → Fin 3 → ℝ} (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (h : ∀ C : Set (Fin 4 → ℝ), IsCompact C → TendstoUniformlyOn f g atTop C) (ν : Fin 4 → ℤ) :
    Tendsto (fun n => coeff (doubled (f n)) ν) atTop (𝓝 (coeff (doubled g) ν)) :=
  tendsto_coeff (fun n => continuous_doubled (hf n)) (continuous_doubled hg)
    ((firstPart.uniformContinuous.comp_tendstoUniformlyOn ((h _ (isCompact_Icc.image
      (continuous_const_smul (2 : ℝ)))).comp ((2 : ℝ) • ·))).mono fun _ hy =>
        mem_image_of_mem _ (EllipticTorus.unitCube_subset_Icc hy)) ν

private theorem isPeriodic_comp_two_smul {E : Type*} {f : (Fin 4 → ℝ) → E} (hf : IsPeriodic f) :
    IsPeriodic fun y => f ((2 : ℝ) • y) := fun y ν => by
  have h : (2 : ℝ) • (y + fun i => (ν i : ℝ)) = (2 : ℝ) • y + fun i => ((2 * ν i : ℤ) : ℝ) := by
    rw [smul_add]
    congr 1
    funext i
    simp
  exact (congrArg f h).trans (hf _ _)

/-- The coefficients of the sum. -/
private theorem coeff_lacunary {a : ℕ} (ha : 0 < a) :
    Continuous (firstComponent (lacunary a) 0) ∧ ∀ j,
      coeff (doubled (firstComponent (lacunary a) 0)) (frequency (2 ^ (j + 1))) =
        2⁻¹ * 2⁻¹ ^ (a * j) := by
  have hu := tendstoUniformly_partialSum ha
  have hl : Continuous (firstComponent (lacunary a) 0) :=
    (continuous_apply 0).comp (firstMap.continuous.comp ((hu.continuous (Frequently.of_forall
      fun n => (contDiff_partialSum a n).continuous)).comp (continuous_apply 0)))
  refine ⟨hl, fun j => tendsto_nhds_unique (tendsto_coeff_doubled
    (f := fun n => firstComponent (partialSum a n) 0)
    (fun n => (isSmoothPeriodic_partialSum a n 0).2.continuous) hl (fun C _ => ?_) _)
    (tendsto_const_nhds.congr' ?_)⟩
  · exact (((ContinuousLinearMap.proj 0).comp firstMap).uniformContinuous.comp_tendstoUniformly
      (hu.comp fun x : Fin 4 → ℝ => x 0)).tendstoUniformlyOn
  · filter_upwards [eventually_gt_atTop j] with n hn
    exact (coeff_partialSum hn).symm

/-- The sum is no limit in the Sobolev spaces of order `a` and more. -/
theorem not_isSobolevLimit_lacunary {a k : ℕ} (ha : 0 < a) (hk : 4 ≤ k) (h : a ≤ k) :
    ¬ IsSobolevLimit k periodic (firstComponent (lacunary a)) := by
  rintro ⟨φ, hφ, hp, hc⟩
  obtain ⟨hl, hlim⟩ := coeff_lacunary ha
  have hg := tendsto_coeff_doubled (fun n => (hφ n 0).2.continuous) hl fun C hC =>
    tendstoUniformlyOn_first hk hφ hp hc hC
  obtain ⟨n, hn⟩ : ∃ n, ∀ m ≥ n,
      sobNorm k (coeff (doubled fun x => φ n 0 x - φ m 0 x)) ≤ 1 := by
    obtain ⟨C, hC, K, hK, hb⟩ := EllipticTorus.exists_le_normSq k firstPart
    have h1 : Tendsto (fun n : ℕ × ℕ => K * normSq 0 k C
        fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hc C hC) (.inr hK)
    obtain ⟨n, hn⟩ := eventually_atTop_prod_self.1 (h1.eventually_le_const one_pos)
    refine ⟨n, fun m hm => (pow_le_one_iff two_ne_zero).1 ((hb (fun x => φ n 0 x - φ m 0 x)
      (isPeriodic_comp_two_smul ((hφ n 0).1.comp₂ (hφ m 0).1 _))
      ((hφ n 0).2.sub (hφ m 0).2)).trans (le_trans ?_ (hn n m le_rfl hm)))⟩
    gcongr
    exact EllipticTorus.normSq_apply_le k C (contDiff_pi.2 fun μ =>
      ((hφ n μ).2.sub (hφ m μ).2).comp (EuclideanSpace.equiv (Fin 4) ℝ).contDiff) 0
  have h1 (j : ℕ) : ‖coeff (doubled (φ n 0)) (frequency (2 ^ (j + 1))) - 2⁻¹ * 2⁻¹ ^ (a * j)‖ ≤
      1 / weight (frequency (2 ^ (j + 1))) ^ k := by
    rw [← hlim]
    refine le_of_tendsto (tendsto_const_nhds.sub (hg _)).norm ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    have h2 := EllipticTorus.norm_le_of_sobNorm_le ENNReal.one_ne_top (hn m hm)
      (frequency (2 ^ (j + 1)))
    rw [show doubled (fun x => φ n 0 x - φ m 0 x) = doubled (φ n 0) - doubled (φ m 0) from
      funext fun y => firstPart.map_sub _ _, EllipticTorus.coeff_sub
        (EllipticTorus.integrableOn_unitCube (continuous_doubled (hφ n 0).2.continuous))
        (EllipticTorus.integrableOn_unitCube (continuous_doubled (hφ m 0).2.continuous))] at h2
    simpa using h2
  have h2 := EllipticTorus.sobNorm_coeff_ne_top (k + 1 : ℕ)
    (isPeriodic_comp_two_smul ((hφ n 0).1.comp firstPart))
    (firstPart.contDiff.comp ((hφ n 0).2.comp (contDiff_id.const_smul (2 : ℝ))))
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (sobNorm (k + 1 : ℕ) (coeff fun y =>
    firstPart (φ n 0 ((2 : ℝ) • y)))).toReal one_lt_two
  have h3 := EllipticTorus.norm_le_of_sobNorm_le h2 le_rfl (frequency (2 ^ (j + 1)))
  rw [zpow_natCast] at h3
  generalize (sobNorm (k + 1 : ℕ) (coeff fun y => firstPart (φ n 0 ((2 : ℝ) • y)))).toReal = M
    at h3 hj
  have hw : 2 ^ (j + 1) ≤ weight (frequency (2 ^ (j + 1))) := by
    rw [weight, Fin.sum_univ_four]
    simp [frequency]
  have h4 := h1 j
  generalize weight (frequency (2 ^ (j + 1))) = w at h3 h4 hw
  have hw0 : 0 < w := (by positivity : (0 : ℝ) < 2 ^ (j + 1)).trans_le hw
  have h5 : (2⁻¹ : ℝ) * 2⁻¹ ^ (a * j) ≤ 1 / w ^ k + M / w ^ (k + 1) := by
    calc (2⁻¹ : ℝ) * 2⁻¹ ^ (a * j) = ‖(2⁻¹ : ℂ) * 2⁻¹ ^ (a * j)‖ := by simp
      _ ≤ _ := (norm_le_norm_sub_add _ _).trans (add_le_add ((norm_sub_rev _ _).trans_le h4) h3)
  have h6 : (2⁻¹ : ℝ) * 2⁻¹ ^ (a * j) * w ^ k ≤ 1 + M / w := by
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_
    field_simp
    ring
  have h7 : (2 : ℝ) ^ 4 * 2 ^ (a * j) ≤ w ^ k := by
    calc (2 : ℝ) ^ 4 * 2 ^ (a * j) ≤ 2 ^ k * 2 ^ (k * j) := by
          gcongr <;> norm_num
      _ = (2 ^ (j + 1)) ^ k := by ring
      _ ≤ w ^ k := by gcongr
  have h8 : (8 : ℝ) ≤ 2⁻¹ * 2⁻¹ ^ (a * j) * w ^ k := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h7 (by positivity))
    rw [inv_pow]
    field_simp
    norm_num
  have h9 : M / w ≤ 1 := (div_le_one hw0).2 (hj.le.trans
    ((pow_le_pow_right₀ one_le_two j.le_succ).trans hw))
  linarith

/-- **The order of the sum**: it has fewer than `a` derivatives in square mean. -/
theorem isSobolevLimit_lacunary_iff {a k : ℕ} (ha : 0 < a) (hk : 4 ≤ k) :
    IsSobolevLimit k periodic (firstComponent (lacunary a)) ↔ k < a :=
  ⟨fun h => lt_of_not_ge fun h' => not_isSobolevLimit_lacunary ha hk h' h, isSobolevLimit_lacunary⟩

/-- The quadruple of the sum is not smooth. -/
theorem not_isSmoothPeriodic_lacunary {a : ℕ} (ha : 0 < a) :
    ¬ IsSmoothPeriodic (firstComponent (lacunary a)) := fun h =>
  not_isSobolevLimit_lacunary ha (le_max_left 4 a) (le_max_right 4 a) (.of_mem h)

/-! ### Forms -/

/-- The components of a 1-form are determined by it. -/
theorem formOf_injective : Function.Injective formOf := fun F G h =>
    funext fun μ => funext fun x => by
  have hz : (WithLp.toLp 2 x : Coord 4) ∈ torusAtlas.domain (WithLp.toLp 2 x : Coord 4) :=
    Metric.mem_ball_self (by norm_num)
  have h1 := congrFun (congrFun (congrFun h (WithLp.toLp 2 x : Coord 4)) (WithLp.toLp 2 x)) μ
  simp only [formOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos hz] at h1
  exact Function.LeftInverse.injective toTriple_ofTriple h1

/-- **The orders of the spaces**: the variations have five derivatives and the values four. -/
theorem lacunary_mem_iff (ε : ℝ) {a : ℕ} (ha : 0 < a) :
    (formOf (firstComponent (lacunary a)) ∈ weightedForms (emptyEnd (Iio (-1)) ⟨-1, .inl rfl⟩)
      (emptyEnd (Ioi 1) ⟨1, .inr rfl⟩) torusBundle ε ↔ 5 < a) ∧
    (valueOf (firstComponent (lacunary a)) ∈ weightedValues (emptyEnd (Iio (-1)) ⟨-1, .inl rfl⟩)
      (emptyEnd (Ioi 1) ⟨1, .inr rfl⟩) torusBundle ε ↔ 4 < a) := by
  rw [← isSobolevLimit_lacunary_iff ha (by norm_num), ← isSobolevLimit_lacunary_iff ha le_rfl]
  exact ⟨(Set.ext_iff.1 (variations_product ε) _).trans (formOf_injective.mem_set_image),
    (Set.ext_iff.1 (values_product ε) _).trans (valueOf_injective.mem_set_image)⟩

/-- **Rough forms**: the Sobolev spaces of the torus have elements which are not smooth. -/
theorem exists_rough (ε : ℝ) :
    (∃ u ∈ torusCobordism.variations (waveConnection 1 0) ε, ¬ torusBundle.IsOneForm u) ∧
      ∃ v ∈ torusCobordism.values (waveConnection 1 0) ε, ¬ torusBundle.IsZeroForm v.1 := by
  refine ⟨⟨_, (lacunary_mem_iff ε (a := 6) (by norm_num)).1.2 (by norm_num), fun h => ?_⟩,
    ⟨_, (lacunary_mem_iff ε (a := 6) (by norm_num)).2.2 (by norm_num), fun h => ?_⟩⟩
  · obtain ⟨F, hF, he⟩ := exists_formOf h
    exact not_isSmoothPeriodic_lacunary (by norm_num) (formOf_injective he ▸ hF)
  · have h0 : (valueOf (firstComponent (lacunary 6))).2 = (valueOf 0).2 := by
      simp [valueOf, firstComponent, firstMap]
    have h1 := (valueOf_spec (g := 0) fun _ => ⟨fun _ _ => rfl, contDiff_const⟩).2
    rw [← h0] at h1
    obtain ⟨g, hg, he⟩ := exists_valueOf h h1.1 h1.2
    exact not_isSmoothPeriodic_lacunary (by norm_num) (valueOf_injective he ▸ hg)

end FarTopology.Excision.FourTorus

end
