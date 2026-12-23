/-
The equation of interpolating data as a downward flow in a fixed frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ComponentsDescent
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationFlowField
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyMeanValue

/-!
# Interpolating data as a descent field

In the components of the first frame the velocity `v` of a solution of interpolating data pairs
with the curvature and gradient to the energy of the velocity in the moving frame, which is
comparable to that of `v` with constants of the data.  So the field is downwards for the
Chern-Simons functional up to constants.  The energy of the components is bounded by the drop of
the perturbed functionals, and small energy bounds their velocity.

## Main results

* `FarTopology.InstantonClosed.isDescentFamily_continuationField`: a descent field.
* `FarTopology.InstantonClosed.exists_components_energy_le_of_flow`,
  `FarTopology.InstantonClosed.exists_components_energy_le`: the energy of the components.
* `FarTopology.InstantonClosed.exists_components_velocity_le`: small energy bounds their velocity.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- **Interpolating data are a descent field** of the Chern-Simons functional in the components
of the first frame. -/
theorem isDescentFamily_continuationField {ι : Type*} :
    IsDescentFamily P P.zero fun _ : ι => continuationField H := by
  obtain ⟨C, hC, hF⟩ := exists_isFramePathBounded_homotopy H
  obtain ⟨L, -, hG⟩ := exists_isBoundedGradient H
  exact isDescentFamily_componentsField (F := fun _ : ι => H.frame)
    (G := fun _ : ι => H.baseGradient) hC (fun _ => hF) fun _ => hG.bound

omit [T2Space M] [CompactSpace M] in
/-- A solution outside the interval of the data has velocity the one in the moving frame. -/
theorem movingVelocity_eq_of_notMem {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {t : ℝ} (hflow : formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t))
    (ht : t ∉ Icc (0 : ℝ) 1) : movingVelocity e H.frame A t = formVelocity A t := by
  rw [movingVelocity_eq_of_flow H hA hA' hflow, frameVelocity_eq_zero_of_notMem H ht, matForm_zero,
    sub_zero]

omit [T2Space M] in
/-- Where the velocity of a path is that in the moving frame, its energy is comparable to that of
the components in the first frame, with a constant of the data. -/
theorem exists_energy_comparison_components : ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ → Form M, IsSmoothPath A →
    (∀ t, IsConnection (A t)) → ∀ t, movingVelocity e H.frame A t = formVelocity A t →
      l2Inner e (formVelocity (fixedComponents e H.frame A) t)
          (formVelocity (fixedComponents e H.frame A) t) ≤
        K * l2Inner (H.frame t) (formVelocity A t) (formVelocity A t) ∧
      l2Inner (H.frame t) (formVelocity A t) (formVelocity A t) ≤
        K * l2Inner e (formVelocity (fixedComponents e H.frame A) t)
          (formVelocity (fixedComponents e H.frame A) t) := by
  obtain ⟨C, hC, hF⟩ := exists_isFramePathBounded_homotopy H
  obtain ⟨K, hK, hcomp⟩ := exists_energy_comparison_moving (e := e) hC
  refine ⟨K, hK, fun A hA hA' t ht => ?_⟩
  have h := hcomp H.frame hF t (formVelocity (fixedComponents e H.frame A) t) fun i =>
    (isConnection_formVelocity (isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) hA)
      (isConnection_fixedComponents hA') t i).1.continuous
  rwa [show matForm (pathMatrix e H.frame t) (formVelocity (fixedComponents e H.frame A) t) =
    formVelocity A t from ht, integral_velocityDensity_eq_l2Inner] at h

/-- **The energy of the components of a solution on an interval** around the interpolation is
bounded by the drop there and a constant. -/
theorem exists_components_energy_le_of_flow : ∃ K C : ℝ, 0 < K ∧ ∀ A : ℝ → Form M, IsSmoothPath A →
    (∀ t, IsConnection (A t)) → ∀ a < 0, ∀ b > (1 : ℝ), (∀ t ∈ Icc a b, formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t)) →
      ∫ t in Icc a b, l2Inner e (formVelocity (fixedComponents e H.frame A) t)
          (formVelocity (fixedComponents e H.frame A) t) ≤
        K * (perturbedChernSimons P π (A a) - perturbedChernSimons P' π' (A b) + C) := by
  obtain ⟨C, -, κ, hκ, hen⟩ := exists_energy_le H
  obtain ⟨K, hK, hcomp⟩ := exists_energy_comparison_components H
  refine ⟨(K + κ⁻¹) * (2 * Real.pi ^ 2), C, by positivity, fun A hA hA' a ha b hb hflow => ?_⟩
  have hE := hen A hA hA' a ha b hb hflow
  set B := fixedComponents e H.frame A
  have hB : IsSmoothPath B := isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) hA
  set g := fun t => l2Inner e (formVelocity B t) (formVelocity B t)
  have hg : Continuous g := continuous_energy e hB
  have hgi : ∀ p q, IntervalIntegrable g volume p q := fun p q => hg.intervalIntegrable p q
  have hside : ∀ (f : OrientedFrame o) (p q : ℝ), p ≤ q →
      (∀ t ∈ Ioo p q, H.frame t = f ∧ t ∈ Icc a b ∧ t ∉ Icc (0 : ℝ) 1) → ∫ t in p..q, g t ≤
        K * ∫ t in Icc p q, l2Inner f (formVelocity A t) (formVelocity A t) :=
      fun f p q hpq hf => by
    rw [intervalIntegral.integral_of_le hpq, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul,
      integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    refine setIntegral_mono_on (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (((continuous_energy f hA).const_mul K).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun t ht => ?_
    obtain ⟨rfl, htab, htI⟩ := hf t ht
    exact (hcomp A hA hA' t (movingVelocity_eq_of_notMem H hA hA' (hflow t htab) htI)).1
  have h1 := hside e a 0 ha.le fun t ht => ⟨H.frame_left t ht.2.le,
    ⟨ht.1.le, by linarith [ht.2]⟩, fun hI => ht.2.not_ge hI.1⟩
  have h3 := hside e' 1 b hb.le fun t ht => ⟨H.frame_right t ht.1.le,
    ⟨by linarith [ht.1], ht.2.le⟩, fun hI => ht.1.not_ge hI.2⟩
  have h2 : ∫ t in (0 : ℝ)..1, g t = ∫ t in Icc (0 : ℝ) 1, g t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have hmid : (0 : ℝ) ≤ ∫ t in Icc (0 : ℝ) 1, g t := integral_nonneg fun t => l2Inner_self_nonneg _
  have hsum : ∫ t in Icc a b, g t =
      (∫ t in a..0, g t) + (∫ t in (0 : ℝ)..1, g t) + ∫ t in 1..b, g t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _),
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  set X₁ := ∫ t in Icc a 0, l2Inner e (formVelocity A t) (formVelocity A t)
  set X₃ := ∫ t in Icc 1 b, l2Inner e' (formVelocity A t) (formVelocity A t)
  have hX₁ : 0 ≤ X₁ := integral_nonneg fun t => l2Inner_self_nonneg _
  have hX₃ : 0 ≤ X₃ := integral_nonneg fun t => l2Inner_self_nonneg _
  change X₁ + κ * (∫ t in Icc (0 : ℝ) 1, g t) + X₃ ≤ _ at hE
  have hκi := mul_le_mul_of_nonneg_left hE (show 0 ≤ K + κ⁻¹ by positivity)
  have hκ1 : κ⁻¹ * (κ * ∫ t in Icc (0 : ℝ) 1, g t) = ∫ t in Icc (0 : ℝ) 1, g t := by field_simp
  have := mul_nonneg hK.le (mul_nonneg hκ.le hmid)
  have := mul_nonneg (inv_nonneg.2 hκ.le) (add_nonneg hX₁ hX₃)
  rw [mul_assoc]
  nlinarith [h1, h2, h3, hsum]

/-- **The energy of the components of a solution** is bounded by the drop and a constant. -/
theorem exists_components_energy_le : ∃ K C : ℝ, 0 ≤ K ∧ ∀ α β A, IsConnection α → IsConnection β →
    H.IsFlowLine α β A → ∀ a b, a ≤ b →
      ∫ t in Icc a b, l2Inner e (formVelocity (fixedComponents e H.frame A) t)
          (formVelocity (fixedComponents e H.frame A) t) ≤
        K * (perturbedChernSimons P π α - perturbedChernSimons P' π' β + C) := by
  obtain ⟨K, C, hK, hen⟩ := exists_components_energy_le_of_flow H
  refine ⟨K, C, hK.le, fun α β A hα hβ h a b _ => ?_⟩
  obtain ⟨hA', hA, hflow, hαs, hβs⟩ := h
  have hl := tendsto_perturbedChernSimons (P := P) (π := π) (Iic_mem_atBot 0)
    tendsto_abs_atBot_atTop hα hA' hαs
  have hr := tendsto_perturbedChernSimons (P := P') (π := π') (S := Ici 0) (Ici_mem_atTop 0)
    tendsto_abs_atTop_atTop hβ hA' (by
      simpa only [turnPair, matForm_one] using isExpSmall_turnPair (e' := e') (T := fun _ => 1)
        (fun _ _ => contMDiff_const) (isSmoothPairPath_sub hA hβ) hβs)
  refine ge_of_tendsto ((((hl.comp tendsto_neg_atTop_atBot).sub hr).add_const C).const_mul K) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (max (-a) b)] with t ht ht'
  have hc : Continuous fun s => l2Inner e (formVelocity (fixedComponents e H.frame A) s)
      (formVelocity (fixedComponents e H.frame A) s) :=
    continuous_energy e (isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) hA)
  refine le_trans (setIntegral_mono_set hc.integrableOn_Icc
    (.of_forall fun s => l2Inner_self_nonneg _)
    (Icc_subset_Icc (by linarith [le_max_left (-a) b])
      (by linarith [le_max_right (-a) b])).eventuallyLE)
    (hen A hA hA' (-t) (by linarith) t ht fun s _ => funext fun i => funext fun x => hflow s i x)

/-- **Small energy of the components bounds their velocity.** -/
theorem exists_components_velocity_le : ∃ ε : ℝ, 0 < ε ∧ ∀ r > 0, ∃ V, ∀ A : ℝ → Form M,
    IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ t,
    (∀ s, |s - t| ≤ r → ∀ᶠ q in 𝓝 s, formVelocity A q =
      matForm (H.frameVelocity q) (A q) + starCurvature (H.frame q) (A q) + H.gradient q (A q)) →
    (∫ s in (t - r)..(t + r), l2Inner e (formVelocity (fixedComponents e H.frame A) s)
        (formVelocity (fixedComponents e H.frame A) s)) ≤ ε →
      ∀ i x, ‖formVelocity (fixedComponents e H.frame A) t i x‖ ≤ V := by
  obtain ⟨L, hL, hG⟩ := exists_isBoundedGradient H
  obtain ⟨ε, hε, h⟩ := exists_components_velocity_le_family (e := e) (F := fun _ => H.frame)
    (c := 0) (d := 0) (a := 0) (b := 1)
    (fun a b => (H.smooth_frame a b).comp (f := fun p : (ℝ × ℝ) × M => (p.1.2, p.2))
      ((contDiff_snd.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd))
    (fun _ _ t ht => H.frame_left t ht.le) (fun _ _ t ht => H.frame_right t ht.le) hL
  refine ⟨ε, hε, fun r hr => (h r hr).imp fun V hV A hA hA' t hflow =>
    hV 0 ⟨le_rfl, le_rfl⟩ H.baseGradient A hG hA hA' t fun s hs => ?_⟩
  filter_upwards [hflow s hs] with q hq
  exact (formVelocity_fixedComponents_eq_iff H isOpen_univ (fun i => (hA i).contMDiffOn)
    (fun s _ => hA' s) (mem_univ q)).2 hq

end FarTopology.InstantonClosed

end
