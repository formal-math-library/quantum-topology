/-
The mass of trajectories where a function grows along the perturbation.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.GrowingMass
import Canon.Lemmas.SeibergWitten.MovingPath.LimitLine

/-!
# The mass of trajectories along a function

Large multiples of a moving field are perturbations of the Seiberg-Witten equations on the product
of the line with a closed three-manifold. A function grows along the field off a compact set. So the
mass of the solutions is bounded where this function grows at a positive rate, in unit intervals of
time, if it is bounded near the compact set.

## Main results

* `SeibergWitten.MovingPath.exists_isLineOver_of_isFlowOn`: trajectories, for the length and the
  direction of the field.
* `SeibergWitten.MovingPath.exists_mass_le_of_growing`: the mass of trajectories.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

private theorem setIntegral_le_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {A B C : Set α} (hB : IntegrableOn f B μ) (hC : IntegrableOn f C μ)
    (h : A ⊆ B ∪ C) : ∫ x in A, f x ∂μ ≤ ∫ x in B, f x ∂μ + ∫ x in C, f x ∂μ :=
  (integral_mono_measure ((Measure.restrict_mono h le_rfl).trans (Measure.restrict_union_le B C))
    (ae_of_all _ hf) (Integrable.add_measure hB hC)).trans_eq (integral_add_measure hB hC)

private theorem norm_sq_le_dotProduct (v : Fin 3 → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  refine (Real.le_sqrt (norm_nonneg v) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).1
    ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => Real.abs_le_sqrt ?_)
  rw [sq]
  exact Finset.single_le_sum (f := fun k => v k * v k) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ k)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y]
  [BorelSpace Y] {z : ℝ → MonopoleFloer.Field Y}

/-- The velocity of a path at one time. -/
private theorem integral_velocity (hz : IsSmoothFamily z) (t : ℝ) :
    ∫ y, (∑ k, deriv (fun s => (z s).1 y k) t ^ 2 + ‖deriv (fun s => (z s).2 y) t‖ ^ 2)
      ∂frameVolume e = fieldNorm e 0 (timeDeriv 1 z t) ^ 2 := by
  rw [fieldNorm_zero_sq]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h1 := hasDerivAt_timeDeriv hz t y
  beta_reduce
  rw [h1.2.deriv, add_comm]
  simp only [(hasDerivAt_pi.1 h1.1 _).deriv]

/-- The velocity of a path in an interval of time. -/
theorem setIntegral_velocity [CompactSpace Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hz : IsSmoothFamily z)
    {a b : ℝ} (hab : a ≤ b) : ∫ p in Icc a b ×ˢ univ, (∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
      ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) =
        ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 := by
  have := isFiniteMeasure_frameVolume he
  have h1 : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have h2 : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have h3 : Continuous fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
      ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2 := (continuous_finsetSum _ fun k _ =>
    (isSmoothFunctionFamily_apply h1 k).deriv.continuous.pow 2).add (h2.deriv.continuous.norm.pow 2)
  rw [setIntegral_prod _ (h3.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
  simp only [Measure.restrict_univ, integral_velocity hz]

/-- Trajectories for a large multiple of a moving field solve the equations for the length and the
direction of the field, where it is not small. -/
theorem exists_isLineOver_of_isFlowOn
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ D : ℝ,
    ∀ {u : (y : Y) → TangentSpace (𝓡 3) y} {O : Set Y} {E r : ℝ} {F : ℝ → Y → Fin 3 → ℝ}
      {z : ℝ → MonopoleFloer.Field Y}, 0 < r → IsSmoothFunctionFamily F →
      (∀ t, ∀ y ∈ O, derivSize e 3 F t y ≤ M ∧ c ≤ √(F t y ⬝ᵥ F t y)) →
      IsFlowOn he u (fun t _ => (r • F t, 0)) univ z →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E * r) →
      ∃ (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ), (∀ t y, 0 < l t y ∧ l t y • v t y = F t y) ∧
        (∀ t, ∀ y ∈ O, l t y = √(F t y ⬝ᵥ F t y)) ∧
          IsLineOver he u O D E l v r fun t => ((z t).1, (√r)⁻¹ • (z t).2) := by
  obtain ⟨D, hD⟩ := exists_isFieldAt he hc M
  refine ⟨D, fun {u O E r F z} hr hF hO hz hE => ?_⟩
  obtain ⟨l, v, h1, h2⟩ := hD F hF
  have h3 (t : ℝ) (y : Y) (hy : y ∈ O) := h2 t y (hO t y hy).2
  refine ⟨l, v, h1, fun t y hy => (h3 t y hy).1, ⟨?_, fun t y hy => (h3 t y hy).2 (hO t y hy).1,
    fun t y hy => ?_, fun a b => ?_⟩⟩
  · exact ⟨hz.1.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hz.1.2⟩
  · refine isPathAt_of_timeDeriv_eq hr hz.1 (fun t => hz.2 t (mem_univ t)) (.of_forall fun p => ?_)
    rw [mul_smul, (h1 _ _).2]
    rfl
  · have h4 (t : ℝ) (y : Y) : r * ‖deriv (fun s => (√r)⁻¹ • (z s).2 y) t‖ ^ 2 =
        ‖deriv (fun s => (z s).2 y) t‖ ^ 2 := by
      rw [deriv_fun_const_smul _ (hasDerivAt_timeDeriv hz.1 t y).2.differentiableAt, norm_smul,
        mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr.le,
        mul_inv_cancel_left₀ hr.ne']
    refine (intervalIntegral.integral_congr fun t _ => ?_).trans_le (b := ∫ t in a..b,
      fieldNorm e 0 (timeDeriv 1 z t) ^ 2) ?_
    · exact (integral_congr_ae (.of_forall fun y => congrArg _ (h4 t y))).trans
        (integral_velocity hz.1 t)
    rcases le_total a b with hab | hab
    · exact hE a b hab
    · rw [intervalIntegral.integral_symm]
      have h5 := intervalIntegral.integral_nonneg (μ := volume) hab fun t _ =>
        sq_nonneg (fieldNorm e 0 (timeDeriv 1 z t))
      have h6 : 0 ≤ E * r := by simpa using hE 0 0 le_rfl
      linarith

/-- **The mass of trajectories** for large multiples of a moving field, where a function grows along
the field, from the mass near a compact set. -/
theorem exists_mass_le_of_growing [CompactSpace Y] [T2Space Y]
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (D E : ℝ) {c k : ℝ} (hc : 0 < c)
    (hk : 0 < k) {O A K L Z : Set Y} (hO : IsOpen O) (hA : IsCompact A) (hAO : A ⊆ O)
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L) (hLO : L ⊆ O) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (h0 : ∀ y ∉ A, ∀ k, frameDeriv e k f y = 0) :
    ∃ C, 1 ≤ C ∧ ∀ F r z, C ≤ r → IsSmoothFunctionFamily F →
      (∀ t, ∀ y ∈ O, derivSize e 3 F t y ≤ D ∧ c ≤ √(F t y ⬝ᵥ F t y)) →
      (∀ t, ∀ y ∉ K, let η k := frameDeriv e k f y
        k * (η ⬝ᵥ η) ≤ η ⬝ᵥ F t y ∧ (y ∈ Z → k ≤ η ⬝ᵥ F t y)) →
      IsFlowOn he u (fun t _ => (r • F t, 0)) univ z →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E * r) →
      (∀ s, ∫ p in Icc s (s + 1) ×ˢ L, |r * √(F p.1 p.2 ⬝ᵥ F p.1 p.2) - ‖(z p.1).2 p.2‖ ^ 2|
        ∂(volume.prod (frameVolume e)) ≤ E) → ∀ s,
      ∫ p in Icc (s - 1) (s + 2) ×ˢ Z, |r * √(F p.1 p.2 ⬝ᵥ F p.1 p.2) - ‖(z p.1).2 p.2‖ ^ 2|
        ∂(volume.prod (frameVolume e)) ≤ C := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨D₁, hD₁⟩ := exists_isLineOver_of_isFlowOn he hc D
  obtain ⟨η, hη⟩ : ∃ η : Y → Fin 3 → ℝ, η = fun y k => frameDeriv e k f y := ⟨_, rfl⟩
  have hη0 (y : Y) (hy : y ∉ A) : η y = 0 := by
    rw [hη]
    exact funext (h0 y hy)
  have hηc : Continuous η := by
    rw [hη]
    exact (FrameHodge.contMDiff_frameDeriv_pi he hf).continuous
  obtain ⟨C₁, hC₁, h₁⟩ := exists_mass_of_growing (he := he) hdir hn (max D₁ (D₁ / k)) (4 * |E|) hO
    hA hAO hK hL hKL hLO hf h0
  have hη' (y : Y) : (fun k => frameDeriv e k f y) = η y := by rw [hη]
  simp only [hη'] at h₁ ⊢
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ > 0, κ = k / (3 * (|D| + 1)) := ⟨_, by positivity, rfl⟩
  refine ⟨C₁ + |3 * |E| + 2 * (C₁ / κ ^ 2)|, by linarith [abs_nonneg (3 * |E| + 2 * (C₁ / κ ^ 2))],
    fun F r z hr hF hFO hFk hz hE hm s => ?_⟩
  have hr1 : C₁ ≤ r := by linarith [abs_nonneg (3 * |E| + 2 * (C₁ / κ ^ 2))]
  have hr0 : 0 < r := by linarith
  obtain ⟨l, v, hlv, hl, hz'⟩ := hD₁ hr0 hF hFO hz hE
  set m : ℝ × Y → ℝ := fun p => |r * √(F p.1 p.2 ⬝ᵥ F p.1 p.2) - ‖(z p.1).2 p.2‖ ^ 2|
  have hmc : Continuous m := ((continuous_const.mul (hF.continuous.dotProduct
    hF.continuous).sqrt).sub (hz.1.2.continuous.norm.pow 2)).abs
  have hm0 (p : ℝ × Y) : 0 ≤ m p := abs_nonneg _
  have hi {g : ℝ × Y → ℝ} (hg : Continuous g) (s t : ℝ) {S : Set Y} (hS : IsCompact S) :
      IntegrableOn g (Icc s t ×ˢ S) (volume.prod (frameVolume e)) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod hS)
  have hE0 : 0 ≤ E := (integral_nonneg hm0).trans (hm 0)
  -- the mass near the compact set in longer intervals
  have h2 (n : ℕ) (s : ℝ) :
      ∫ p in Icc s (s + (n + 1)) ×ˢ L, m p ∂(volume.prod (frameVolume e)) ≤ (n + 1) * E := by
    induction n generalizing s with
    | zero => simpa using hm s
    | succ n ih =>
      refine (setIntegral_le_add hm0 (hi hmc s (s + (n + 1)) hL) (hi hmc (s + (n + 1))
        (s + (n + 1) + 1) hL) ?_).trans ((add_le_add (ih s) (hm _)).trans_eq ?_)
      · rintro p ⟨⟨h1, h2⟩, h3⟩
        push_cast at h2
        rcases le_total p.1 (s + (n + 1)) with h | h
        exacts [.inl ⟨⟨h1, h⟩, h3⟩, .inr ⟨⟨h, by linarith⟩, h3⟩]
      · push_cast
        ring
  -- the mass along the function
  have h3 (s : ℝ) : ∫ p in Icc (s - 1) (s + 1) ×ˢ univ, ‖η p.2‖ ^ 2 * m p
      ∂(volume.prod (frameVolume e)) ≤ C₁ := by
    have h3 (p : ℝ × Y) (hp : p.2 ∈ O) :
        r * |defect l (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) p.1 p.2| = m p := by
      rw [← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0, mul_defect l hr0, hl _ _ hp]
    refine (integral_congr_ae (.of_forall fun p => ?_)).trans_le (h₁ l v r _ hr1 { hz' with
      isFieldAt := fun t y hy => (hz'.isFieldAt t y hy).mono (le_max_left _ _)
      integral_le := fun a b => (hz'.integral_le a b).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self E).trans (by linarith [abs_nonneg E])) hr0.le) } (fun t y hy => ?_) s ?_)
    · by_cases hp : p.2 ∈ O
      · exact congrArg _ (h3 p hp).symm
      · simp [hη0 p.2 fun h => hp (hAO h)]
    · by_cases hyO : y ∈ O
      · have h4 := (mul_le_mul_of_nonneg_left (norm_sq_le_dotProduct (η y)) hk.le).trans
          (hFk t y hy).1
        rw [← (hlv t y).2, dotProduct_smul, smul_eq_mul] at h4
        have h5 : l t y ≤ D₁ := (le_abs_self _).trans ((norm_le_derivSize (e := e) 3 l t y).trans
          (hz'.isFieldAt t y hyO).derivSize_length_le)
        have h6 : 0 ≤ η y ⬝ᵥ v t y :=
          nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ k * ‖η y‖ ^ 2).trans h4) (hlv t y).1
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h6)
        rw [div_mul_eq_mul_div, le_div_iff₀' hk]
        exact h4.trans (mul_le_mul_of_nonneg_right h5 h6)
      · simp [hη0 y fun h => hyO (hAO h)]
    · have h4 := h2 3 (s - 2)
      rw [(by push_cast; ring : s - 2 + ((3 : ℕ) + 1) = s + 2)] at h4
      refine (setIntegral_congr_fun (measurableSet_Icc.prod hL.measurableSet)
        fun p hp => h3 p (hLO hp.2)).trans_le (h4.trans ?_)
      push_cast
      linarith [le_abs_self E]
  -- where the function grows
  set Z' : Set Y := {y | κ ≤ ‖η y‖}
  have hZ' : IsCompact Z' := (isClosed_le continuous_const hηc.norm).isCompact
  have h4 : Z ⊆ L ∪ Z' := fun y hy => by
    by_cases hyK : y ∈ K
    · exact .inl (interior_subset (hKL hyK))
    have h4 := (hFk 0 y hyK).2 hy
    have hyO : y ∈ O := by_contra fun h => by
      rw [hη0 y fun h' => h (hAO h'), zero_dotProduct] at h4
      exact hk.not_ge h4
    have h5 := (le_abs_self _).trans (abs_dotProduct_le (η y) (F 0 y))
    have h6 : ‖F 0 y‖ ≤ |D| + 1 := (norm_le_derivSize (e := e) 3 F 0 y).trans
      ((hFO 0 y hyO).1.trans (by linarith [le_abs_self D]))
    refine .inr (hκ'.trans_le ((div_le_iff₀ (by positivity)).2 (h4.trans (h5.trans ?_))))
    nlinarith [mul_le_mul_of_nonneg_left h6 (norm_nonneg (η y))]
  have h5 : ∫ p in Icc (s - 1) (s + 2) ×ˢ Z', m p ∂(volume.prod (frameVolume e)) ≤
      2 * (C₁ / κ ^ 2) := by
    have hg : Continuous fun p : ℝ × Y => ‖η p.2‖ ^ 2 * m p :=
      ((hηc.comp continuous_snd).norm.pow 2).mul hmc
    have hg0 (p : ℝ × Y) : 0 ≤ ‖η p.2‖ ^ 2 * m p := mul_nonneg (sq_nonneg _) (hm0 p)
    have h5 : κ ^ 2 * ∫ p in Icc (s - 1) (s + 2) ×ˢ Z', m p ∂(volume.prod (frameVolume e)) ≤
        ∫ p in Icc (s - 1) (s + 2) ×ˢ Z', ‖η p.2‖ ^ 2 * m p ∂(volume.prod (frameVolume e)) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on ((hi hmc _ _ hZ').const_mul _) (hi hg _ _ hZ')
        (measurableSet_Icc.prod hZ'.measurableSet) fun p hp =>
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ.le hp.2 2) (hm0 p)
    have h6 := setIntegral_le_add (A := Icc (s - 1) (s + 2) ×ˢ Z') hg0
      (hi hg (s - 1) (s + 1) isCompact_univ) (hi hg (s + 1 - 1) (s + 1 + 1) isCompact_univ)
        fun p hp => by
          rcases le_total p.1 (s + 1) with h | h
          exacts [.inl ⟨⟨hp.1.1, h⟩, trivial⟩, .inr ⟨⟨by linarith, by linarith [hp.1.2]⟩, trivial⟩]
    rw [← mul_div_assoc, le_div_iff₀' (by positivity)]
    linarith [h3 s, h3 (s + 1)]
  have h6 := h2 2 (s - 1)
  rw [(by push_cast; ring : s - 1 + ((2 : ℕ) + 1) = s + 2)] at h6
  refine (setIntegral_le_add hm0 (hi hmc (s - 1) (s + 2) hL) (hi hmc (s - 1) (s + 2) hZ')
    fun p hp => (h4 hp.2).imp (.intro hp.1) (.intro hp.1)).trans ((add_le_add h6 h5).trans ?_)
  push_cast
  linarith [le_abs_self E, le_abs_self (3 * |E| + 2 * (C₁ / κ ^ 2))]

end SeibergWitten.MovingPath
