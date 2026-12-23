/-
The inequality of Sobolev for slow fields along the sheets of a curve in a tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowTubeField

/-!
# The inequality of Sobolev for slow fields

The norm with exponent four of a test field that is slow along the sheets of a holomorphic curve, in
a tube about a periodic orbit, is bounded by the product of two norms in mean square: that of the
slow values of the linearised Seiberg-Witten equations, and that of all derivatives.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_pathFour_sq_le`: the inequality.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine SeibergWitten.VortexSurface SeibergWitten.LargeField Topology
open scoped ComplexConjugate ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- An inequality with two scales gives one for the product. -/
theorem le_two_mul_of_forall_scale {x c a b : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → x ≤ c * (l * a ^ 2 + l⁻¹ * b ^ 2)) : x ≤ 2 * c * (a * b) := by
  have h1 (l : ℝ) : 0 ≤ c * a ^ 2 * (l * l) + -x * l + c * b ^ 2 := by
    obtain hl | hl := le_or_gt l 0
    · nlinarith [mul_nonneg hx (neg_nonneg.2 hl), mul_nonneg hc (sq_nonneg (a * l)),
        mul_nonneg hc (sq_nonneg b)]
    · have h2 := mul_le_mul_of_nonneg_left (h l hl) hl.le
      have h3 : l * (c * (l * a ^ 2 + l⁻¹ * b ^ 2)) = c * a ^ 2 * (l * l) + c * b ^ 2 := by
        field_simp
      linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  exact le_of_sq_le_sq (by nlinarith) (by positivity)

private theorem sq_add_le_mul_sq {a b c r M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ≤ b ^ 2) : 8 * a ^ 2 + 2 * r + (2 * M ^ 2 + 1) * c ^ 2 ≤
      (2 * M ^ 2 + 9) * (a + b + c) ^ 2 := by
  have h1 : a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * M ^ 2 + 9)
  nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg a), mul_nonneg (sq_nonneg M) (sq_nonneg b),
    sq_nonneg a, sq_nonneg b, sq_nonneg c]

private theorem two_mul_add_le {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ≤ b ^ 2) : 2 * r + c ^ 2 ≤ 2 * (a + b + c) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc, sq_nonneg a, sq_nonneg c]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}
  {ν ς S S₀ d : ℝ} {N : ℂ × ℂ → ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- Functions of the flat coordinates in a tube, and their integrals. -/
theorem exists_integral_path_eq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hς : ς = 1 ∨ ς = -1) (hN : Continuous N) (hS : HasEndSupport S N)
    (hper : ∀ b z, N (b + T.period * I, exp (-((ς * ν * T.period : ℝ) * I)) * z) = N (b, z))
    (hd : d < T.radius) (hd0 : ∀ b z, d ≤ ‖z‖ → N (b, z) = 0) : ∃ F : ℝ → Y → ℝ,
      (∀ s p, ‖p.2‖ < T.radius → F s (T p) = N (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2)) ∧
      (∀ s, ∀ y ∉ T.image T.radius, F s y = 0) ∧
      Integrable (fun q : ℝ × Y => F q.1 q.2) (volume.prod (frameVolume e)) ∧
      ∫ q : ℝ × Y, F q.1 q.2 ∂(volume.prod (frameVolume e)) = ∫ p in period T.period, N p := by
  set F : ℝ → Y → ℝ := fun s =>
    T.extend fun p => N (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2) with hF
  have h1 (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) :
      F s (T p) = N (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2) := by
    refine T.extend_apply (fun t z => ?_) hp
    have h2 : (flatPoint ν 1 s (t + T.period, z)).1 =
        (flatPoint ν 1 s (t, z)).1 + T.period * I := by
      apply Complex.ext <;> simp [flatPoint]
    have h3 : (flatPoint ν 1 s (t + T.period, z)).2 =
        exp (-((ν * T.period : ℝ) * I)) * (flatPoint ν 1 s (t, z)).2 := by
      simp only [flatPoint, ofReal_one, one_mul, ← mul_assoc, ← exp_add]
      push_cast
      ring_nf
    rw [h2, h3]
    rcases hς with rfl | rfl
    · simpa using hper (flatPoint ν 1 s (t, z)).1 (flatPoint ν 1 s (t, z)).2
    · rw [← hper, ← mul_assoc, ← exp_add]
      congr 2
      · simp
      · simp
  have h2 (s : ℝ) (y : Y) (hy : y ∉ T.image T.radius) : F s y = 0 := T.extend_eq_zero hy
  obtain ⟨h3, h4⟩ := sq_mul_integral_path (N := fun b z => N (b, z)) he hς one_pos hN hS hper hd
    (fun b z hz => hd0 b z (by rwa [one_mul] at hz)) h1 h2
  refine ⟨F, h1, h2, h3, ?_⟩
  rw [one_pow, one_mul] at h4
  exact h4.trans (endIntegral_eq T.period_pos.le hS hN)

/-- Integrals in the flat coordinates are bounded by integrals over the product. -/
theorem integral_period_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hς : ς = 1 ∨ ς = -1) (hN : Continuous N) (hS : HasEndSupport S N)
    (hper : ∀ b z, N (b + T.period * I, exp (-((ς * ν * T.period : ℝ) * I)) * z) = N (b, z))
    (hd : d < T.radius) (hd0 : ∀ b z, d ≤ ‖z‖ → N (b, z) = 0) {Q : ℝ → Y → ℝ}
    (hQ : Integrable (fun q : ℝ × Y => Q q.1 q.2) (volume.prod (frameVolume e)))
    (hQ0 : ∀ s y, 0 ≤ Q s y) (hNQ : ∀ s p, ‖p.2‖ < T.radius →
      N (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2) ≤ Q s (T p)) :
    ∫ p in period T.period, N p ≤ ∫ q : ℝ × Y, Q q.1 q.2 ∂(volume.prod (frameVolume e)) := by
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_integral_path_eq he hς hN hS hper hd hd0
  rw [← h4]
  refine integral_mono h3 hQ fun q => ?_
  obtain ⟨s, y⟩ := q
  by_cases hy : y ∈ T.image T.radius
  · obtain ⟨p, hp, rfl⟩ := hy
    exact (h1 s p hp).trans_le (hNQ s p hp)
  · exact (h2 s y hy).trans_le (hQ0 s y)

/-- Norms with exponent four in flat coordinates. -/
theorem windowFour_sq_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hς : ς = 1 ∨ ς = -1) {f : Fin 2 → ℂ × ℂ → ℂ} (hf : ∀ i, Continuous (f i))
    (hS : ∀ i, HasEndSupport S (f i)) (hper : ∀ i b z,
      ‖f i (b + T.period * I, exp (-((ς * ν * T.period : ℝ) * I)) * z)‖ = ‖f i (b, z)‖)
    (hd : d < T.radius) (hd0 : ∀ i b z, d ≤ ‖z‖ → f i (b, z) = 0) {V : ℝ → Y → SpinorPair}
    (hV : ∀ s, ∀ y ∉ T.image T.radius, V s y = 0) (hVf : ∀ s p, ‖p.2‖ < T.radius →
      ‖V s (T p)‖ ^ 2 ≤ 2 * ∑ i, ‖f i (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2)‖ ^ 2)
    (χ : ContDiffBump (1 / 2 : ℝ)) (hχ : 1 / 2 ≤ χ.rIn) (σ : ℝ) : windowFour e V σ ^ 2 ≤
      3 * ∑ i, √(∫ p in period T.period, (χ (ς * p.1.re - σ) * ‖f i p‖) ^ 4) := by
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have h1 (i : Fin 2) : HasEndSupport S fun p => (χ (ς * p.1.re - σ) * ‖f i p‖) ^ 4 :=
    (hS i).of_eventuallyEq fun p hp => by simp [hp.self_of_nhds]
  have h2 (i : Fin 2) : Continuous fun p => (χ (ς * p.1.re - σ) * ‖f i p‖) ^ 4 :=
    ((χ.continuous.comp (by fun_prop)).mul (hf i).norm).pow 4
  have h3 (i : Fin 2) := (h1 i).integrableOn (τ := T.period) (h2 i)
  set N : ℂ × ℂ → ℝ := fun p => ∑ i, (χ (ς * p.1.re - σ) * ‖f i p‖) ^ 4 with hN
  obtain ⟨F, h4, h5, h6, h7⟩ := exists_integral_path_eq (N := N) (ν := ν) he hς
    (continuous_finsetSum _ fun i _ => h2 i) (S := S) (by
      have h8 := (h1 0).map₂ (h1 1) (F := fun x y => x + y) (by simp)
      simpa [hN, Fin.sum_univ_two] using h8) (fun b z => by
        have h9 : (b + T.period * I).re = b.re := by simp
        simp only [hN, hper, h9]) hd
    fun b z hz => by simp [hN, hd0 _ b z hz]
  have hF (s : ℝ) (y : Y) : 0 ≤ F s y := by
    by_cases hy : y ∈ T.image T.radius
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [h4 s p hp]
      exact Finset.sum_nonneg fun i _ => pow_nonneg (mul_nonneg χ.nonneg (norm_nonneg _)) 4
    · exact (h5 s y hy).ge
  have h8 : ∫ q in Set.Icc σ (σ + 1) ×ˢ Set.univ, ‖V q.1 q.2‖ ^ 4 ∂(volume.prod (frameVolume e)) ≤
      8 * ∑ i, ∫ p in period T.period, (χ (ς * p.1.re - σ) * ‖f i p‖) ^ 4 := by
    calc _ ≤ ∫ q in Set.Icc σ (σ + 1) ×ˢ Set.univ, 8 * F q.1 q.2
          ∂(volume.prod (frameVolume e)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun q => by positivity)
            (h6.const_mul 8).integrableOn ((ae_restrict_mem
              (measurableSet_Icc.prod MeasurableSet.univ)).mono fun q hq => ?_)
          obtain ⟨s, y⟩ := q
          by_cases hy : y ∈ T.image T.radius
          · obtain ⟨p, hp, rfl⟩ := hy
            have a1 : χ (ς * (ς * (flatPoint ν 1 s p).1).re - σ) = 1 := by
              have a2 : ς * (ς * (flatPoint ν 1 s p).1).re = s := by
                rw [re_ofReal_mul, ← mul_assoc, hς2, one_mul]
                rfl
              rw [a2]
              refine χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall hχ ?_)
              rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
              obtain ⟨a3, a4⟩ := hq.1
              constructor <;> simp only at a3 a4 <;> linarith
            change ‖V s (T p)‖ ^ 4 ≤ 8 * F s (T p)
            rw [h4 s p hp, hN]
            simp only [a1, one_mul]
            have a5 := pow_le_pow_left₀ (sq_nonneg _) (hVf s p hp) 2
            rw [Fin.sum_univ_two] at a5 ⊢
            nlinarith [sq_nonneg (‖f 0 (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2)‖ ^ 2 -
              ‖f 1 (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2)‖ ^ 2)]
          · change ‖V s y‖ ^ 4 ≤ 8 * F s y
            rw [hV s y hy, h5 s y hy]
            simp
      _ ≤ ∫ q : ℝ × Y, 8 * F q.1 q.2 ∂(volume.prod (frameVolume e)) :=
          setIntegral_le_integral (h6.const_mul 8) (ae_of_all _ fun q => by
            change 0 ≤ 8 * F q.1 q.2
            linarith [hF q.1 q.2])
      _ = _ := by
          rw [integral_const_mul, h7, integral_finsetSum _ fun i _ => h3 i]
  have h9 (i : Fin 2) : 0 ≤ ∫ p in period T.period, (χ (ς * p.1.re - σ) * ‖f i p‖) ^ 4 :=
    integral_nonneg fun p => pow_nonneg (mul_nonneg χ.nonneg (norm_nonneg _)) 4
  rw [windowFour, Real.sq_sqrt (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, h8.trans ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  nlinarith [Real.sq_sqrt (h9 0), Real.sq_sqrt (h9 1), mul_nonneg (Real.sqrt_nonneg
    (∫ p in period T.period, (χ (ς * p.1.re - σ) * ‖f 0 p‖) ^ 4)) (Real.sqrt_nonneg
    (∫ p in period T.period, (χ (ς * p.1.re - σ) * ‖f 1 p‖) ^ 4)), h9 0, h9 1]

/-- **The inequality of Sobolev for slow fields along the sheets**, in a tube. -/
theorem IsSheets.exists_pathFour_sq_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
    (hς : ς = 1 ∨ ς = -1) (ha : IsSheets T.period (ς * ν * T.period) S₀ a) :
    ∃ C S₁ : ℝ, S₀ ≤ S₁ ∧
    ∀ (ρ d S : ℝ) (n : ℝ → Y → Fin 3 → ℝ) (w : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair), 1 ≤ ρ →
      d ≤ T.radius → S₁ ≤ S →
      (∀ s p, S < ς * s → ‖p.2‖ < d → n s (T p) = tubePlane ρ (fun i b => a i (ς * b)) ν s p ∧
        w s (T p) = sheetDistance ρ a (ς * ⟨s, p.1⟩) (exp (-(ν * p.1 * I)) * p.2)) →
      IsTestField {q | S < ς * q.1 ∧ q.2 ∈ T.image d} V →
      (∀ t y, slowPart (v y) (n t y) (direction he u y) (V t y) = V t y) →
      pathFour e V ^ 2 ≤ C * (pathMean e (fun t y => slowValue (v y) (n t y) (direction he u y)
          (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) +
        (∑ i, pathMean e fun t y => w t y • VortexSurface.pathDeriv e V t y (unit i)) +
          pathMean e V) * (pathMeanOne e V + ρ * pathMean e V) := by
  set χ : ContDiffBump (1 / 2 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hχ
  obtain ⟨C, S₁, hC, hS₁, h1⟩ := ha.exists_integral_slow_le T.period_pos χ
  obtain ⟨K, S₂, hS₂, h2⟩ := ha.exists_norm_sheetSlope_le T.period_pos
  refine ⟨2 * (6 * C * (2 * (2 * K + |ν|) ^ 2 + 9)), max S₁ S₂, hS₁.trans (le_max_left _ _),
    fun ρ d S n w V hρ hd hS hn hV hslow => ?_⟩
  rw [max_le_iff] at hS
  have ha' := ha.mono (hS₁.trans hS.1)
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have s1 := ha'.contDiffOn_sheetSlope hρ0
  have s2 := (ha'.contDiffOn_sheetDistance hρ0).1
  obtain ⟨hU, hW⟩ := ha'.isCompactPath_slowValue hu hu0 hT hd hρ0 hn hV
  obtain ⟨f, c, d', hd', hf, hF⟩ := ha'.exists_density_le (K := K) hT
    (contMDiff_direction he u hu hu0) hν hς hd hρ0 (fun q hq => by
      obtain ⟨b1, -, b2, -⟩ := h2 ρ q _ hρ (hS.2.trans_lt hq) rfl
      exact ⟨b1, b2⟩) hn hV hslow
  have hint {W : Type} [NormedAddCommGroup W] {f : ℝ → Y → W} (hf : IsCompactPath f) :
      Integrable (fun q : ℝ × Y => ‖f q.1 q.2‖ ^ 2) (volume.prod (frameVolume e)) :=
    (hf.memLp he 2).integrable_norm_pow two_ne_zero
  have hVd (j : Fin 4) := hint (hV.pathDeriv he (unit j)).isCompactPath
  have hV2 := hint hV.isCompactPath
  have hsum {g : Fin 4 → ℝ → Y → SpinorPair} : ∑ j, pathMean e (g j) ^ 2 ≤
      (∑ j, pathMean e (g j)) ^ 2 ∧ 0 ≤ ∑ j, pathMean e (g j) :=
    ⟨Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => pathMean_nonneg _,
      Finset.sum_nonneg fun j _ => pathMean_nonneg _⟩
  set A := pathMean e (fun t y => slowValue (v y) (n t y) (direction he u y)
    (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) + (∑ j, pathMean e fun t y =>
      w t y • VortexSurface.pathDeriv e V t y (unit j)) + pathMean e V with hA
  set B := pathMeanOne e V + ρ * pathMean e V with hB
  have hA0 : 0 ≤ A := add_nonneg (add_nonneg (pathMean_nonneg _) hsum.2) (pathMean_nonneg _)
  have hB0 : 0 ≤ B := add_nonneg (add_nonneg (pathMean_nonneg _) hsum.2)
    (mul_nonneg hρ0.le (pathMean_nonneg _))
  have g1 (i : Fin 2) : ∫ p in period T.period, slowDensity (fun q => sheetSlope ρ a q.1 q.2)
      (fun q => sheetDistance ρ a q.1 q.2) (f i) p ≤ (2 * (2 * K + |ν|) ^ 2 + 9) * A ^ 2 := by
    obtain ⟨f1, f2, f3, f4, f5⟩ := hf i
    obtain ⟨d1, d2⟩ := (f2.density f1 s1 s2.continuousOn).2
    have i1 := (hint hU).const_mul 8
    have i2 := (integrable_finsetSum Finset.univ fun j _ => hint (hW j)).const_mul 2
    have i3 := hV2.const_mul (2 * (2 * K + |ν|) ^ 2 + 1)
    refine (integral_period_le (ν := ν) he hς d2 d1 (fun b z => (f2.density_add f1 f3 f4
      (fun b z hb => ha'.sheetSlope_add ρ hb z) b z).2) hd' (fun b z hz => ?_)
        (Q := fun t y => 8 * ‖slowValue (v y) (n t y) (direction he u y)
          (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)‖ ^ 2 + 2 * (∑ j,
            ‖w t y • VortexSurface.pathDeriv e V t y (unit j)‖ ^ 2) +
              (2 * (2 * K + |ν|) ^ 2 + 1) * ‖V t y‖ ^ 2) ((i1.fun_add i2).fun_add i3)
        (fun s y => by positivity) fun s p hp => ((hF s p hp).2 i).1).trans ?_
    · simp [slowDensity, alongDeriv, (f5 b z hz).fderiv_eq, fibreDeriv_eq_zero (f5 b z hz),
        (f5 b z hz).self_of_nhds]
    · rw [integral_add (i1.fun_add i2) i3, integral_add i1 i2, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hint (hW j)]
      obtain ⟨h3, h4⟩ := hsum (g := fun j t y => w t y • VortexSurface.pathDeriv e V t y (unit j))
      have h5 := sq_add_le_mul_sq (M := 2 * K + |ν|) (pathMean_nonneg (e := e) fun t y =>
        slowValue (v y) (n t y) (direction he u y) (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0)
          V t y)) h4 (pathMean_nonneg (e := e) V) h3
      simp only [pathMean_sq] at h5
      exact h5
  have g2 (i : Fin 2) : ∫ p in period T.period, acrossDensity ρ (f i) p ≤ 2 * B ^ 2 := by
    obtain ⟨f1, f2, f3, f4, f5⟩ := hf i
    obtain ⟨d1, d2⟩ := f2.acrossDensity f1 ρ
    have i2 := (integrable_finsetSum Finset.univ fun j _ => hVd j).const_mul 2
    have i3 := hV2.const_mul (ρ ^ 2)
    refine (integral_period_le (ν := ν) he hς d2 d1 (fun b z => by
      rw [acrossDensity, acrossDensity, norm_fibreDeriv_add f1 f3 f4, f4, norm_mul, f3, one_mul])
        hd' (fun b z hz => ?_) (Q := fun t y =>
          2 * (∑ j, ‖VortexSurface.pathDeriv e V t y (unit j)‖ ^ 2) + ρ ^ 2 * ‖V t y‖ ^ 2)
            (i2.fun_add i3) (fun s y => by positivity) fun s p hp => ((hF s p hp).2 i).2).trans ?_
    · simp [acrossDensity, fibreDeriv_eq_zero (f5 b z hz), (f5 b z hz).self_of_nhds]
    · rw [integral_add i2 i3, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun j _ => hVd j]
      obtain ⟨h3, h4⟩ := hsum (g := fun j t y => VortexSurface.pathDeriv e V t y (unit j))
      have h5 := two_mul_add_le (pathMean_nonneg (e := e) V) h4
        (mul_nonneg hρ0.le (pathMean_nonneg (e := e) V)) h3
      simp only [mul_pow, pathMean_sq] at h5
      exact h5
  refine (le_two_mul_of_forall_scale (sq_nonneg _) (by positivity) hA0 hB0 fun l hl => ?_).trans_eq
    (mul_assoc _ A B).symm
  have h3 (i : Fin 2) := h1 (ς := ς) hρ (by rcases hς with rfl | rfl <;> norm_num) hl
    ((hf i).2.1.mono hS.1) (hf i).1 (hf i).2.2.1 (hf i).2.2.2.1
  choose G g3 g4 g5 using h3
  have h4 (σ : ℝ) := windowFour_sq_le (ν := ν) he hς (fun i => (hf i).1.continuous)
    (fun i => (hf i).2.1) (fun i b z => by rw [(hf i).2.2.2.1, norm_mul, (hf i).2.2.1, one_mul]) hd'
    (fun i b z hz => ((hf i).2.2.2.2 b z hz).self_of_nhds) (V := V) (fun s y hy => by
      by_contra h5
      obtain ⟨-, p, hp, h6⟩ := hV.2.2 (subset_tsupport _ (Function.mem_support.2 h5 : (s, y) ∈ _))
      exact hy ⟨p, lt_of_lt_of_le hp hd, h6⟩) (fun s p hp => (hF s p hp).1) χ (by norm_num [hχ]) σ
  rw [pathFour, Real.sq_sqrt (integral_nonneg fun s => sq_nonneg _)]
  calc _ ≤ ∫ σ, 3 * ∑ i, G i σ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun s => sq_nonneg _)
          ((integrable_finsetSum _ fun i _ => g3 i).const_mul 3) (ae_of_all _ fun σ => ?_)
        exact (h4 σ).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => g4 i σ)
          (by norm_num))
    _ = 3 * ∑ i, ∫ σ, G i σ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => g3 i]
    _ ≤ 3 * ∑ i : Fin 2, C * (l * ((2 * (2 * K + |ν|) ^ 2 + 9) * A ^ 2) + l⁻¹ * (2 * B ^ 2)) := by
        gcongr with i
        refine (g5 i).trans ?_
        gcongr
        · exact g1 i
        · exact g2 i
    _ ≤ _ := by
        rw [Fin.sum_univ_two]
        have h5 : 0 ≤ l⁻¹ * B ^ 2 := by positivity
        have h6 := mul_nonneg hC (mul_nonneg (sq_nonneg (2 * K + |ν|)) h5)
        nlinarith [mul_nonneg hC h5]

end SeibergWitten.VortexEnd
