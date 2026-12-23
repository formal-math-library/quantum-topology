/-
The couplings of a static curve have support near its strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.InsideCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds

/-!
# The support of couplings

The functions on the wide strip of a holomorphic curve are coupled to fields by their modes. These
vanish off a neighbourhood of the strip. So the couplings do not change if they are multiplied with
a function which is one there. At large scales they hardly change if this neighbourhood is narrower.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.isOverStrip_of_mode_ne_zero`: the support of the modes.
* `SeibergWitten.VortexSurface.WideCurve.IsStatic.exists_forall_mem`: narrow neighbourhoods.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_comp_eq`: **the support of the couplings.**
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_norm_sub_narrow_le`: **the couplings in a
  narrower tube** are nearly the same.
-/

open Complex FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open ContinuousLinearMap (adjoint)
open scoped ContDiff Quaternion RealInnerProductSpace Topology
open private eq_of_compLpL_eq from Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {X : WideCurve Y g}

/-- Where the modes of a function on the strip do not vanish, the curve is over the strip. -/
theorem isOverStrip_of_mode_ne_zero (hd : 0 < X.d) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j z, a z j ≠ 0 → z ∈ stripPart Z.r ∅ Z.q' j) {κ ρ t : ℝ} {y : Y}
    (h : X.mode he u κ f ρ a t y ≠ 0 ∨ X.comode he u κ f ρ a t y ≠ 0) :
    ‖X.σ t y‖ < X.d ∧ X.IsOverStrip Z (X.foot (t, y)) := by
  obtain ⟨T, T', hT⟩ := exists_linearMap_modes he u X.v κ f X.σ X.d X.foot ρ t y
  -- one of the lifts has a value at the foot
  have h1 (Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
      (hΛ : spread X.σ X.d X.foot (fun t y => Λ (t, y) (a (X.π (t, y)))) t y ≠ 0) :
      ‖X.σ t y‖ < X.d ∧ ∃ j, X.π (X.foot (t, y)) ∈ stripPart Z.r ∅ Z.q' j ∧
        ∃ b, Λ (X.foot (t, y)) (.single j b) ≠ 0 := by
    refine ⟨?_, ?_⟩
    · by_contra! h2
      refine hΛ ?_
      rw [spread, tubeCutoff_eq_zero hd (by linarith), zero_smul]
    · have h2 : Λ (X.foot (t, y)) (a (X.π (X.foot (t, y)))) ≠ 0 := fun h2 => hΛ (by
        rw [spread]
        exact (congrArg _ h2).trans (smul_zero _))
      obtain ⟨j, hj⟩ : ∃ j, Λ (X.foot (t, y)) (.single j (a (X.π (X.foot (t, y))) j)) ≠ 0 := by
        by_contra! h3
        refine h2 ?_
        have h4 : ∑ j, EuclideanSpace.single j (a (X.π (X.foot (t, y))) j) =
            a (X.π (X.foot (t, y))) := by
          ext i
          simp
        rw [← h4, map_sum]
        exact Finset.sum_eq_zero fun j _ => h3 j
      refine ⟨j, ha j _ fun h3 => hj ?_, _, hj⟩
      have h4 : EuclideanSpace.single j (0 : ℂ) = 0 := by
        ext i
        simp
      rw [h3, h4, map_zero]
  rcases h with h | h
  · obtain ⟨h2, j, h3, b, h4⟩ := h1 X.L fun h2 => h ((hT _).1.trans (by rw [h2, map_zero]))
    exact ⟨h2, j, b, h3, .inl h4⟩
  · obtain ⟨h2, j, h3, b, h4⟩ := h1 X.L' fun h2 => h ((hT _).2.trans (by rw [h2, map_zero]))
    exact ⟨h2, j, b, h3, .inr h4⟩

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] in
/-- Whether a static curve is over its strip does not depend on the time. -/
theorem IsStatic.isOverStrip {c : ℝ} (hs : X.IsStatic c) {t : ℝ} {y : Y} (hy : X.σ 0 y = 0)
    (h : X.IsOverStrip Z (t, y)) : X.IsOverStrip Z (0, y) := by
  obtain ⟨j, b, ⟨-, h1⟩, h2⟩ := h
  rw [(hs.lift_eq t y hy).1, (hs.lift_eq t y hy).2] at h2
  refine ⟨j, b, ⟨notMem_empty _, ?_⟩, h2⟩
  rwa [hs.proj_eq t y hy (h2.imp (fun h h' => h (by rw [h']; rfl)) fun h h' => h (by rw [h']; rfl))]
    at h1

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A narrow tube about a static curve is over the strip only near the places where the curve is. -/
theorem IsStatic.exists_forall_mem [CompactSpace Y] {c : ℝ} (hs : X.IsStatic c)
    (hσ : Continuous (X.σ 0)) {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hR : IsRetraction e X.σ X.d X.foot R) {U : Set Y} (hU : IsOpen U)
    (h : closure {y | X.σ 0 y = 0 ∧ X.IsOverStrip Z (0, y)} ⊆ U) : ∃ d > 0, 2 * d ≤ X.d ∧
      ∀ t y, ‖X.σ t y‖ < d → X.IsOverStrip Z (X.foot (t, y)) → y ∈ U := by
  have h1 {y : Y} (hy : ‖X.σ 0 y‖ < X.d) : X.σ 0 (X.foot (0, y)).2 = 0 := by
    have h2 := hR.eq_zero (0, y) hy
    rwa [hs.section_eq] at h2
  have h2 : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ y ∈ Uᶜ, ‖X.σ 0 y‖ < d → ‖X.σ 0 y‖ < X.d →
      ¬X.IsOverStrip Z (0, (X.foot (0, y)).2) := by
    refine hU.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases h3 : X.σ 0 y = 0
    · have h4 : ContinuousAt X.foot (0, y) := by
        refine hR.contMDiffOn.continuousOn.continuousAt (IsOpen.mem_nhds ?_ ?_)
        · simp only [hs.section_eq]
          exact isOpen_lt (hσ.comp continuous_snd).norm continuous_const
        · simpa [h3] using hR.pos
      have h4 : ContinuousAt (fun p : ℝ × Y => (X.foot (0, p.2)).2) (0, y) :=
        (h4.comp (f := fun p : ℝ × Y => ((0 : ℝ), p.2)) (by fun_prop)).snd
      have h5 : (closure {y | X.σ 0 y = 0 ∧ X.IsOverStrip Z (0, y)})ᶜ ∈
          𝓝 (X.foot (0, y)).2 := by
        rw [hR.eq_self (0, y) h3]
        exact isClosed_closure.isOpen_compl.mem_nhds fun h5 => hy (h h5)
      filter_upwards [h4.preimage_mem_nhds h5] with p hp _ h6 h7
      exact hp (subset_closure ⟨h1 h6, h7⟩)
    · have h4 : ∀ᶠ p : ℝ × Y in 𝓝 (0, y), p.1 < ‖X.σ 0 p.2‖ :=
        continuous_fst.continuousAt.eventually_lt (hσ.comp continuous_snd).norm.continuousAt
          (norm_pos_iff.2 h3)
      filter_upwards [h4] with p hp h5
      exact absurd h5 hp.not_gt
  obtain ⟨d, hd, h3⟩ := Metric.eventually_nhds_iff.1 h2
  have hp := hR.pos
  refine ⟨min (d / 2) (X.d / 2), by positivity, ?_, fun t y h4 h5 => ?_⟩
  · linarith [min_le_right (d / 2) (X.d / 2)]
  · by_contra hy
    rw [hs.section_eq] at h4
    have h6 : ‖X.σ 0 y‖ < X.d := by linarith [h4, min_le_right (d / 2) (X.d / 2)]
    have h7 : dist (min (d / 2) (X.d / 2)) 0 < d := by
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
      linarith [min_le_left (d / 2) (X.d / 2)]
    rw [hs.foot_eq t y h6] at h5
    exact h3 h7 y hy h4 h6 (hs.isOverStrip (h1 h6) h5)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] {η : Fin g → ℝ → ℝ}

/-- **The support of the couplings.** The couplings of a static end do not change if they are
multiplied with a smooth function `χ` which is one where the curve is over its strip. -/
theorem IsWide.exists_comp_eq
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hXZ : X.Z = ∅)
    (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) :
    ∃ ρ₀ : ℝ, ∀ {ρ : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {A φ : Y → ℍ[ℝ]} {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
      {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H}, ρ₀ ≤ ρ →
      X.IsStaticEnd he u Z f η ρ A φ ι R s → DenseRange R →
      ∀ {Θ : H →L[ℝ] H} {χ : Y → ℝ}, adjoint Θ = Θ → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ →
        (∀ V, IsTestField univ V → Θ.compLpL 2 volume (ι V) = ι fun t y => χ y • V t y) →
        (∀ t y, ‖X.σ t y‖ < X.d → X.IsOverStrip Z (X.foot (t, y)) → χ y = 1) →
          Θ ∘L s.n = s.n ∧ Θ ∘L s.n' = s.n' := by
  obtain ⟨ρ₀, h1⟩ := hX.exists_isTestField_modes Z.r_pos hf (by norm_num) hη
    (contDiff_const (c := (1 : ℝ))) (by simp [hXZ])
  refine ⟨ρ₀, fun {ρ H _ _ _ A φ ι R s} hρ hs hR {Θ χ} hΘ hχ hΘι hχ1 => ?_⟩
  -- the support of the modes
  have h2 (a : ℂ → EuclideanSpace ℂ (Fin g)) (t : ℝ) (y : Y)
      (h : X.mode he u (1 / 2) f ρ (cutStrip η 1 a) t y ≠ 0 ∨
        X.comode he u (1 / 2) f ρ (cutStrip η 1 a) t y ≠ 0) : χ y = 1 := by
    refine (isOverStrip_of_mode_ne_zero (Z := Z) hX.isCurveSetting.isRetraction.pos
      (fun j z hz => ⟨notMem_empty z, ?_⟩) h).elim fun h3 h4 => hχ1 t y h3 h4
    have h3 : z.re ∈ Ioo (Z.q j false) (Z.q j true) := by
      by_contra h3
      refine hz ?_
      change (η j z.re * 1) • a z j = 0
      rw [hη.eq_zero h3, zero_mul, zero_smul]
    exact ⟨by linarith [(hX.hasBarriers.left j).2.1, h3.1, Z.r_pos],
      by linarith [(hX.hasBarriers.right j).2.2.1, h3.2, Z.r_pos]⟩
  have h3 {n : IntervalFunctions g Z.α Z.β →L[ℝ] H}
      (hn : ∀ a x, IsStripTest Z.α Z.β a → IsPlanePath a x →
        Θ.compLpL 2 volume (n.compLpL 2 volume (dilatedPath Z.c_pos x)) =
          n.compLpL 2 volume (dilatedPath Z.c_pos x)) : Θ ∘L n = n := by
    refine eq_of_compLpL_eq ?_
    have h4 := (((Θ ∘L n).compLpL 2 volume).continuous.comp (dilatedPath Z.c_pos).continuous).ext_on
      dense_stripPath ((n.compLpL 2 volume).continuous.comp (dilatedPath Z.c_pos).continuous)
      fun x hx => by
        obtain ⟨a, ha, hx⟩ := hx
        exact (compLpL_compLpL Θ n _).symm.trans (hn a x ha hx)
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (dilatedPath Z.c_pos).surjective x
    exact congrFun h4 x
  refine ⟨h3 fun a x ha hx => ?_, h3 fun a x ha hx => ?_⟩
  · obtain ⟨_, _, _, e1, e2, e3, -⟩ := ha.exists_path (by linarith)
    have e4 := hs.isNearCoupling.norm_sub_le ha hx
      (isPlanePath_wideOperator hα hβ (S := X.S) (m := X.m) (c := X.c) e1 e2 e3)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at e4
    rw [e4]
    refine (hΘι _ (h1 ρ hρ a ha).1).trans (congrArg ι (funext₂ fun t y => ?_))
    by_cases h4 : X.mode he u (1 / 2) f ρ (cutStrip η 1 a) t y = 0
    · exact (congrArg _ h4).trans ((smul_zero _).trans h4.symm)
    · rw [h2 a t y (.inl h4), one_smul]
      rfl
  · have e1 : Continuous (cutStrip η 1 a) := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j => (((hη.contDiff j).continuous.comp continuous_re).mul
        continuous_const).smul ((PiLp.continuous_apply 2 _ j).comp ha.contDiff.continuous))
    have e2 : HasCompactSupport (cutStrip η 1 a) := ha.hasCompactSupport.mono fun z hz h4 => hz <|
      PiLp.ext fun j => by
        change (η j z.re * 1) • a z j = 0
        rw [h4, PiLp.zero_apply, smul_zero]
    refine (hs.isPairOperator.dense_testField hR).eq_of_inner_right ℝ ?_
    rintro _ ⟨V, hV, rfl⟩
    have hV' : IsTestField univ fun t y => χ y • V t y :=
      hV.of_eq_zero ((hχ.comp contMDiff_snd).smul hV.1) fun t y h => by rw [h, smul_zero]
    have e3 {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :=
      hs.isNearCoupling.abs_inner_sub_le hx e1 e2 hV (hasBoundedDerivs_const he contMDiff_const)
        (fun _ _ => ⟨zero_le_one, le_rfl⟩) fun _ _ _ => rfl
    simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at e3
    have e4 := inner_adjoint_compLpL Θ (s.n'.compLpL 2 volume (dilatedPath Z.c_pos x)) (ι V)
    rw [hΘ, hΘι V hV] at e4
    rw [← e4, e3 hV', e3 hV]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h4 : X.comode he u (1 / 2) f ρ (cutStrip η 1 a) p.1 p.2 = 0
    · simp only [h4, inner_zero_right]
    · simp only [h2 a p.1 p.2 (.inr h4), one_smul]

/-- **The couplings of a static end in a narrower tube** are near those in the wide one. -/
theorem IsWide.exists_norm_sub_narrow_le
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hXZ : X.Z = ∅)
    (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {d : ℝ}
    (hd : 0 < d) (hdX : 2 * d ≤ X.d) : ∃ C ρ₀ : ℝ, ∀ {ρ : ℝ} {H : Type} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] {A φ A₁ φ₁ : Y → ℍ[ℝ]}
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
      {s s₁ : CoupledEnd (IntervalFunctions g Z.α Z.β) H}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      DenseRange R → X.IsStaticEnd he u Z f η ρ A φ ι R s →
      IsStaticEnd he u Z f η ρ A₁ φ₁ ι R s₁ { X with d := d } →
        ‖s.n - s₁.n‖ ≤ C / ρ ∧ ‖s.n' - s₁.n'‖ ≤ C / ρ := by
  obtain ⟨C, ρ₀, h1⟩ := hX.exists_norm_coupling_sub_le hα hβ hd hdX (hX.narrow hd hdX) hf
    (U := univ) (fun _ _ _ => ⟨rfl, rfl, by simp, by simp⟩) hη (τ := 1) contDiff_const
      (fun _ => ⟨zero_le_one, le_rfl⟩) (by simp [hXZ]) (by simp [hXZ]) 1
  refine ⟨C, ρ₀, fun {ρ H _ _ _ A φ A₁ φ₁ ι R s s₁} hρ hι hR hs hs₁ => ?_⟩
  have hD := hs.isPairOperator.dense_testField hR
  have h2 := h1 (L := .id ℝ H) hρ hι hι hD hD
    (fun _ _ => Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL _))
      ContinuousLinearMap.norm_id_le hs.isNearCoupling hs₁.isNearCoupling
  exact ⟨(norm_sub_rev _ _).trans_le h2.1, (norm_sub_rev _ _).trans_le h2.2⟩

end SeibergWitten.VortexSurface.WideCurve
