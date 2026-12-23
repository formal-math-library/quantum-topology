/-
Limits of approximate solutions of the Seiberg-Witten equations on the product.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CovariantHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.RoughSolution

/-!
# Limits of approximate solutions

A sequence of test fields that converges fast in mean square together with its linearised equations,
and whose errors in the Seiberg-Witten equations tend to zero, converges to a smooth solution.

## Main result

* `SeibergWitten.VortexSurface.exists_solution_of_seq`: the limit is a smooth solution.
-/

open Filter Manifold MeasureTheory FurtherProofs FurtherProofs.MonopoleKnot
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- A sequence whose steps are summable in mean square converges, also almost everywhere. -/
private theorem exists_convergesInMean
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {W : Type*}
    [NormedAddCommGroup W] [CompleteSpace W] {F : ℕ → ℝ → Y → W} (hF : ∀ k, IsCompactPath (F k))
    {C : ℝ} (h : ∀ k, pathMean e (fun t y => F (k + 1) t y - F k t y) ≤ C / 2 ^ k) :
    ∃ G : ℝ × Y → W, ConvergesInMean 2 (volume.prod (frameVolume e)) (fun k p => F k p.1 p.2) G ∧
      ∀ᵐ p ∂(volume.prod (frameVolume e)), Tendsto (fun k => F k p.1 p.2) atTop (𝓝 (G p)) := by
  have hm (k : ℕ) := (hF k).memLp he 2
  have h1 (N k : ℕ) : pathMean e (fun t y => F (N + k) t y - F N t y) ≤
      2 * C / 2 ^ N - 2 * C / 2 ^ (N + k) := by
    induction k with
    | zero => simp [pathMean]
    | succ k ih =>
      have h2 := ((hF (N + k + 1)).sub (hF (N + k))).pathMean_add_le he ((hF (N + k)).sub (hF N))
      simp only [sub_add_sub_cancel] at h2
      refine h2.trans ((add_le_add (h (N + k)) ih).trans_eq ?_)
      rw [← add_assoc, pow_succ 2 (N + k)]
      field_simp
      ring
  have hC : 0 ≤ C := by simpa using (pathMean_nonneg _).trans (h 0)
  have h2 (N n : ℕ) (hn : N ≤ n) : pathMean e (fun t y => F n t y - F N t y) ≤ 2 * C / 2 ^ N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (h1 N k).trans (sub_le_self _ (by positivity))
  have hB : ∑' N : ℕ, ENNReal.ofReal ((4 * C + 1) / 2 ^ N) ≠ ⊤ := by
    refine Summable.tsum_ofReal_ne_top ?_
    simp only [div_eq_mul_inv, ← inv_pow]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h3 (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      eLpNorm ((fun p : ℝ × Y => F n p.1 p.2) - fun p => F m p.1 p.2) 2
        (volume.prod (frameVolume e)) < ENNReal.ofReal ((4 * C + 1) / 2 ^ N) := by
    have h4 := (((hF n).sub (hF N)).norm_le_add he (h := fun t y => F n t y - F m t y)
      ((hF m).sub (hF N)) zero_le_one zero_le_one fun t y => by
        rw [one_mul, one_mul, ← sub_sub_sub_cancel_right _ _ (F N t y)]
        exact norm_sub_le _ _).1
    have h5 : eLpNorm ((fun p : ℝ × Y => F n p.1 p.2) - fun p => F m p.1 p.2) 2
        (volume.prod (frameVolume e)) =
          ENNReal.ofReal (pathMean e fun t y => F n t y - F m t y) := by
      rw [((hF n).sub (hF m)).pathMean_eq_lpNorm he, ofReal_lpNorm (((hF n).sub (hF m)).memLp he 2)]
      rfl
    rw [h5, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    refine (h4.trans (add_le_add (mul_le_mul_of_nonneg_left (h2 N n hn) zero_le_one)
      (mul_le_mul_of_nonneg_left (h2 N m hm) zero_le_one))).trans_lt ?_
    rw [one_mul, ← add_div]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  obtain ⟨G, hG, hG1⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae (fun k => (hm k).1)
    (Lp.ae_tendsto_of_cauchy_eLpNorm (fun k => (hm k).1) one_le_two hB h3)
  have h4 := Lp.cauchy_tendsto_of_tendsto (fun k => (hm k).1) G hB h3 hG1
  exact ⟨G, ⟨hm, Lp.memLp_of_cauchy_tendsto one_le_two hm G hG.aestronglyMeasurable h4, h4⟩, hG1⟩

/-- If the norms in mean square tend to zero, then a subsequence tends to zero almost everywhere. -/
private theorem exists_seq_tendsto_zero
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {W : Type*}
    [NormedAddCommGroup W] {R : ℕ → ℝ → Y → W} (hR : ∀ k, IsCompactPath (R k)) {C : ℝ}
    (h : ∀ k, pathMean e (R k) ≤ C / 2 ^ k) : ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ᵐ p ∂(volume.prod (frameVolume e)), Tendsto (fun k => R (m k) p.1 p.2) atTop (𝓝 0) := by
  have h1 (k : ℕ) : eLpNorm ((fun p : ℝ × Y => R k p.1 p.2) - fun _ => 0) 2
      (volume.prod (frameVolume e)) ≤ ENNReal.ofReal (C / 2 ^ k) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (h k))
    rw [(hR k).pathMean_eq_lpNorm he, ofReal_lpNorm ((hR k).memLp he 2)]
    exact congrArg (eLpNorm · 2 _) (sub_zero _)
  have h2 : Tendsto (fun k : ℕ => ENNReal.ofReal (C / 2 ^ k)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simp only [div_eq_mul_inv, ← inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
      (by norm_num)).const_mul C
  exact (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun k => ((hR k).memLp he 2).1)
    aestronglyMeasurable_const (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) h1)).exists_seq_tendsto_ae

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The equations depend continuously on the variation and its derivatives. -/
private theorem tendsto_equation
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℕ → ℝ → Y → SpinorPair} {t : ℝ}
    {y : Y} {W : SpinorPair} {W' : Fin 4 → SpinorPair}
    (h : Tendsto (fun k => V k t y) atTop (𝓝 W))
    (h' : ∀ i, Tendsto (fun k => pathDeriv e (V k) t y (unit i)) atTop (𝓝 (W' i))) :
    Tendsto (fun k => pathHessian he u 1 A φ (V k) t y +
      pathQuadratic (direction he u y) (V k t y) (V k t y)) atTop
        (𝓝 (∑ i, pathSymbol 1 (unit i) (W' i) + sliceTerm u 0 he y W +
          fieldTerm 1 (direction he u y) (A t y) (φ t y) W +
            pathQuadratic (direction he u y) W W)) := by
  have h1 (i : Fin 4) := ((symbolBilin 1 (unit i)).continuous.tendsto (W' i)).comp (h' i)
  have h2 := ((sliceTerm u 0 he y).continuous.tendsto W).comp h
  have h3 := ((fieldMap 1 (direction he u y) (A t y)
    (φ t y)).toContinuousLinearMap.continuous.tendsto W).comp h
  have h4 := (continuous_pathQuadratic_self.tendsto (direction he u y, W)).comp
    (tendsto_const_nhds.prodMk_nhds h)
  exact (((tendsto_finsetSum _ fun i _ => h1 i).add h2).add h3).add h4

variable [T2Space Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {A φ : ℝ → Y → ℍ[ℝ]}
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  {M : ℝ} (hM : ∀ t y, ‖A t y‖ ≤ M ∧ ‖φ t y‖ ≤ M) {E : ℝ → Y → SpinorPair}
  (hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => E p.1 p.2)

include hu hu0 hA hφ hM hE

/-- **The limit of approximate solutions is a smooth solution.** -/
theorem exists_solution_of_seq {E' V : ℕ → ℝ → Y → SpinorPair}
    (hE' : ∀ k, IsTestField Set.univ (E' k))
    (hEE' : ∀ t y, Tendsto (fun k => E' k t y) atTop (𝓝 (E t y)))
    (hV : ∀ k, IsTestField Set.univ (V k)) {C : ℝ}
    (h1 : ∀ k, pathMean e (fun t y => V (k + 1) t y - V k t y) ≤ C / 2 ^ k)
    (h2 : ∀ k, pathMean e (pathHessian he u 1 A φ fun t y => V (k + 1) t y - V k t y) ≤ C / 2 ^ k)
    (h3 : ∀ k, pathMean e (fun t y => pathHessian he u 1 A φ (V k) t y +
      pathQuadratic (direction he u y) (V k t y) (V k t y) + E' k t y) ≤ C / 2 ^ k) :
    ∃ W : ℝ → Y → SpinorPair,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => W p.1 p.2) ∧
      (∀ t y, E t y + pathHessian he u 1 A φ W t y +
        pathQuadratic (direction he u y) (W t y) (W t y) = 0) ∧
      MemLp (fun p : ℝ × Y => W p.1 p.2) 2 (volume.prod (frameVolume e)) ∧
      (∀ k, MemLp (fun p : ℝ × Y => pathDeriv e W p.1 p.2 (unit k)) 2
        (volume.prod (frameVolume e))) ∧
      ∀ᵐ p ∂(volume.prod (frameVolume e)),
        Tendsto (fun k => V k p.1 p.2) atTop (𝓝 (W p.1 p.2)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hμ : frameVolume (InstantonKnot.cylinderFrame e) = volume.prod (frameVolume e) :=
    (InstantonKnot.MetricFrame.ofFrame he).volume_cylinder
  obtain ⟨C₁, hC₁⟩ := exists_pathMeanOne_le (he := he) hu hu0
  -- the sequence and its derivatives converge
  have h4 (k : ℕ) : pathMeanOne e (fun t y => V (k + 1) t y - V k t y) ≤
      |C₁| * (C + max M 1 * C) / 2 ^ k := by
    refine (hC₁ (max M 1) 1 Set.univ A φ _ (le_max_right _ _) (.inl rfl) hA hφ (fun t y _ =>
      ⟨(hM t y).1.trans (le_max_left _ _), (hM t y).2.trans (le_max_left _ _)⟩)
        ((hV (k + 1)).sub (hV k))).trans ?_
    rw [mul_div_assoc, add_div, mul_div_assoc]
    exact mul_le_mul (le_abs_self _) (add_le_add (h2 k) (mul_le_mul_of_nonneg_left (h1 k)
      (zero_le_one.trans (le_max_right _ _)))) (add_nonneg (pathMean_nonneg _)
        (mul_nonneg (zero_le_one.trans (le_max_right _ _)) (pathMean_nonneg _))) (abs_nonneg _)
  obtain ⟨G, hG, hG1⟩ := exists_convergesInMean he (fun k => (hV k).isCompactPath) h1
  have h5 (i : Fin 4) := exists_convergesInMean he
    (fun k => ((hV k).pathDeriv he (unit i)).isCompactPath) (C := |C₁| * (C + max M 1 * C))
    fun k => by
      have h6 : (fun t y => pathDeriv e (V (k + 1)) t y (unit i) - pathDeriv e (V k) t y (unit i)) =
          fun t y => pathDeriv e (fun t y => V (k + 1) t y - V k t y) t y (unit i) := by
        funext t y
        have h7 := pathDeriv_add (e := e) (f := fun t y => V (k + 1) t y - V k t y)
          (((hV (k + 1)).sub (hV k)).1.mdifferentiableAt (x := (t, y)) (by simp))
          ((hV k).1.mdifferentiableAt (x := (t, y)) (by simp)) (unit i)
        simp only [sub_add_cancel] at h7
        exact sub_eq_of_eq_add h7
      rw [h6]
      refine le_trans ?_ (h4 k)
      exact (Finset.single_le_sum (fun i _ => pathMean_nonneg (e := e) fun t y =>
        pathDeriv e (fun t y => V (k + 1) t y - V k t y) t y (unit i)) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left (pathMean_nonneg _))
  choose G' hG' hG1' using h5
  have hGl : PropertyP.IsLocalJet (InstantonKnot.isLocalFrameOn_cylinderFrame he) G G' := by
    have := isLocallyFiniteMeasure_frameVolume (InstantonKnot.isLocalFrameOn_cylinderFrame he)
    refine ⟨fun K _ => ?_, fun i K _ => ?_, fun i => ?_⟩
    · rw [hμ]
      exact hG.2.1.restrict K
    · rw [hμ]
      exact (hG' i).2.1.restrict K
    · refine PropertyP.isWeakFrameDeriv_of_convergesLocally (F := fun k p => V k p.1 p.2)
        (G := fun k p => pathDeriv e (V k) p.1 p.2 (unit i)) (fun k => ?_)
          (hμ ▸ hG).convergesLocally.of_two (hμ ▸ hG' i).convergesLocally.of_two
      exact (isWeakFrameDeriv_frameDeriv _ i ((hV k).1.of_le (by simp))).congr (ae_eq_refl _)
        (ae_of_all _ fun p => (pathDeriv_unit ((hV k).1.mdifferentiableAt (by simp)) i).symm)
  -- the limit solves the equations
  have h5 : ∀ᵐ p ∂(volume.prod (frameVolume e)), E p.1 p.2 +
      (∑ i, pathSymbol 1 (unit i) (G' i p) + sliceTerm u 0 he p.2 (G p) +
        fieldTerm 1 (direction he u p.2) (A p.1 p.2) (φ p.1 p.2) (G p)) +
          pathQuadratic (direction he u p.2) (G p) (G p) = 0 := by
    have hn := (contMDiff_direction he u hu hu0).continuous
    set R : ℕ → ℝ → Y → SpinorPair := fun k t y => pathHessian he u 1 A φ (V k) t y +
      pathQuadratic (direction he u y) (V k t y) (V k t y) + E' k t y
    have hR (k : ℕ) : IsCompactPath (R k) :=
      ((IsTestField.pathHessian (he := he) hu hu0 hA hφ (hV k) 1).isCompactPath.add
        ((hV k).isCompactPath.of_eq_zero (continuous_pathQuadratic_self.comp
          ((hn.comp continuous_snd).prodMk (hV k).1.continuous)) fun t y h => by
            simp [h, pathQuadratic])).add (hE' k).isCompactPath
    obtain ⟨m, hm, h6⟩ := exists_seq_tendsto_zero he hR h3
    filter_upwards [h6, hG1, ae_all_iff.2 hG1'] with p h7 h8 h9
    have h10 := (tendsto_equation (he := he) (u := u) (A := A) (φ := φ) h8 h9).add (hEE' p.1 p.2)
    refine Eq.trans ?_ (tendsto_nhds_unique (h10.comp hm.tendsto_atTop) h7)
    abel
  obtain ⟨W, hW, hGW, hW0⟩ := exists_contMDiff_of_isLocalJet hu hu0 hA hφ hE hGl h5
  refine ⟨W, hW, hW0, hG.2.1.ae_eq (hGW.mono fun p hp => hp.1),
    fun i => (hG' i).2.1.ae_eq (hGW.mono fun p hp => hp.2 i), ?_⟩
  filter_upwards [hG1, hGW] with p hp hp'
  exact hp'.1 ▸ hp

end SeibergWitten.VortexSurface
