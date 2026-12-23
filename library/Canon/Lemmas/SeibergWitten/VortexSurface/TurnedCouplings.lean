/-
Couplings of curves that do not move and have the same ends.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ChangedCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.CopyModes
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.SameEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticModes

/-!
# Couplings in another gauge

The functions on the wide strip of a curve that does not move are coupled to fields along the curve.
If two such curves have the same zeros and the same limits of their normal fields, then gauge
transformations carry their couplings to each other, up to small errors at late scales.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.HasSameEnd.exists_areNearCouplings`: **couplings in another
  gauge.**
-/

open ContinuousLinearMap (adjoint)
open Complex Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Dilated

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {c : ℝ} (hc : 0 < c) {R : PathOperator H}

private theorem adjoint_dilatedOperator [CompleteSpace H] :
    adjoint (dilatedOperator hc R) = dilatedOperator hc (adjoint R) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  change ⟪dilatedPath hc (adjoint R ((dilatedPath hc).symm x)), y⟫ =
    ⟪x, dilatedPath hc (R ((dilatedPath hc).symm y))⟫
  rw [LinearIsometryEquiv.inner_map_eq_flip, ContinuousLinearMap.adjoint_inner_left,
    LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]

/-- Bounds on a dense set, in another unit of time. -/
private theorem norm_compLpL_dilatedOperator_le {β : H →L[ℝ] H} {D : H →L[ℝ] H'} {C L : ℝ}
    (hC : 0 ≤ C) (hβ : ‖β‖ ≤ L) {S : Set (SquarePaths H)} (hS : Dense S)
    (h : ∀ f ∈ S, ‖D.compLpL 2 volume (dilatedPath hc (R f))‖ ≤ C * (‖R f‖ + ‖f‖))
    (f : SquarePaths H) : ‖D.compLpL 2 volume (dilatedOperator hc R f)‖ ≤
      C * (1 + L) * (‖dilatedOperator hc R f‖ +
        ‖greenOperator (dilatedOperator hc R) (.const ℝ β) f‖) := by
  obtain ⟨f, rfl⟩ := (dilatedPath hc).surjective f
  have h1 : dilatedOperator hc R (dilatedPath hc f) = dilatedPath hc (R f) :=
    congrArg (fun f => dilatedPath hc (R f)) ((dilatedPath hc).symm_apply_apply f)
  have h2 : ‖D.compLpL 2 volume (dilatedPath hc (R f))‖ ≤ C * (‖R f‖ + ‖f‖) :=
    hS.induction (P := fun f => ‖D.compLpL 2 volume (dilatedPath hc (R f))‖ ≤ C * (‖R f‖ + ‖f‖)) h
      (isClosed_le (by fun_prop) (by fun_prop)) f
  have h3 : greenOperator (dilatedOperator hc R) (.const ℝ β) (dilatedPath hc f) =
      dilatedPath hc f + β.compLpL 2 volume (dilatedPath hc (R f)) := by
    rw [← h1]
    exact congrArg (dilatedPath hc f + ·) (fibreMul_const _ _)
  have h4 : ‖β.compLpL 2 volume (dilatedPath hc (R f))‖ ≤ L * ‖R f‖ := by
    refine (ContinuousLinearMap.le_of_opNorm_le _
      ((ContinuousLinearMap.norm_compLpL_le β).trans hβ) _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map]
  have h5 : ‖f‖ ≤ ‖greenOperator (dilatedOperator hc R) (.const ℝ β) (dilatedPath hc f)‖ +
      L * ‖R f‖ := by
    rw [h3, ← (dilatedPath hc).norm_map f]
    exact (norm_le_add_norm_add _ _).trans (add_le_add_right h4 _)
  rw [h1, LinearIsometryEquiv.norm_map]
  refine h2.trans ?_
  have hL := (norm_nonneg β).trans hβ
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  nlinarith [norm_nonneg (R f), norm_nonneg
    (greenOperator (dilatedOperator hc R) (.const ℝ β) (dilatedPath hc f))]

end Dilated

/-- The Green operator on a strip and its adjoint have smooth values on dense sets, and there they
bound the energy. -/
private theorem exists_dense_energy_le (d : ℕ) {α β : ℝ} (hαβ : α < β) : ∃ C, 0 < C ∧
    ∀ R ∈ ({timeGreen (intervalInverse α β), adjoint (timeGreen (intervalInverse α β))} :
      Set (PathOperator (IntervalFunctions d α β))),
      Dense {f | ∃ a : ℂ → EuclideanSpace ℂ (Fin d), IsStripTest α β a ∧ IsPlanePath a (R f) ∧
        √(∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2)) ≤
          C * (‖R f‖ + ‖f‖)} := by
  have h1 {σ : ℝ} (hσ : σ * σ = 1) {a : ℂ → EuclideanSpace ℂ (Fin d)}
      {u f : SquarePaths (IntervalFunctions d α β)} (ha : IsStripTest α β a) (hu : IsPlanePath a u)
      (hf : IsPlanePath (fun z => σ • fderiv ℝ a z I +
        ((intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1)) f) :
      √(∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2)) ≤
        3 * (1 + |intervalMass α β|) * (‖u‖ + ‖f‖) := by
    rw [add_comm ‖u‖]
    simpa only [Pi.one_apply, one_smul, add_zero] using
      ha.sqrt_integral_le hαβ hσ hu hf (θ := 1) (k := 0) contDiff_const (by simp) (by simp)
  refine ⟨3 * (1 + |intervalMass α β|), by positivity, ?_⟩
  rintro R (rfl | rfl)
  · refine (dense_isStripTest hαβ).mono ?_
    rintro f ⟨a, ha, hf⟩
    obtain ⟨u, u', y, hu, hu', hy, h, hG⟩ := ha.exists_path hαβ
    have h2 : u' + y = f := (hu'.add hy).unique hf
    have h3 := h.timeGreen_eq (isSymmetric_intervalInverse hαβ subset_rfl) hG
    rw [h2] at h3
    rw [← h3] at hu
    exact ⟨a, ha, hu, h1 (mul_one 1) ha hu (by simpa only [one_smul] using hf)⟩
  · refine (dense_adjoint_timeGreen hαβ).mono ?_
    rintro f ⟨a, ha, hu, hf⟩
    exact ⟨a, ha, hu, h1 (by norm_num) ha hu hf⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g}

/-- Couplings whose differences are bounded by the energy of functions on the strip. -/
private theorem exists_areNearCouplings_of_energy (hαβ : Z.α < Z.β) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C, 0 < C ∧ ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
      {n n' : IntervalFunctions g Z.α Z.β →L[ℝ] H} {ε : ℝ}, 0 ≤ ε → ‖s.β₁‖ ≤ L →
      (∀ a x, IsStripTest Z.α Z.β a → IsPlanePath a x →
        let E := √(∫ z in {z : ℂ | z.re ∈ Icc Z.α Z.β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2))
        ‖(n - s.n).compLpL 2 volume (dilatedPath Z.c_pos x)‖ ≤ ε * E ∧
          ‖(n' - s.n').compLpL 2 volume (dilatedPath Z.c_pos x)‖ ≤ ε * E) →
      s.AreNearCouplings (ε * C) Z.green n n' := by
  obtain ⟨C, hC, h1⟩ := exists_dense_energy_le g hαβ
  refine ⟨C * (1 + L), by positivity, fun {H _ _ _ s n n' ε} hε hs h => ?_⟩
  rw [← mul_assoc]
  refine ⟨fun f => ?_, fun f => ?_⟩
  · refine norm_compLpL_dilatedOperator_le Z.c_pos (by positivity) hs (h1 _ (.inl rfl)) ?_ f
    rintro f ⟨a, ha, hx, hE⟩
    rw [mul_assoc]
    exact (h a _ ha hx).1.trans (mul_le_mul_of_nonneg_left hE hε)
  · rw [StripSize.green, adjoint_dilatedOperator]
    refine norm_compLpL_dilatedOperator_le Z.c_pos (by positivity)
      ((LinearIsometryEquiv.norm_map _ _).trans_le hs) (h1 _ (.inr rfl)) ?_ f
    rintro f ⟨a, ha, hx, hE⟩
    rw [mul_assoc]
    exact (h a _ ha hx).2.trans (mul_le_mul_of_nonneg_left hE hε)

namespace WideCurve

variable [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {f : ℂ → ℝ} {X X₀ : WideCurve Y g} {η : Fin g → ℝ → ℝ}

/-- **Couplings in another gauge.** Let a gauge transformation carry the spinors near a static curve
to those near another one with the same functions on the wide strip. Then, at late scales, it nearly
carries the couplings of these functions to each other. -/
theorem HasSameEnd.exists_areNearCouplings (hX : X.HasSameEnd he u Z X₀) (hf : IsProfile (1 / 2) f)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ ρ in atTop, ∀ {A φ A₀ φ₀ : Y → ℍ[ℝ]} {k : Y → ℂ} {H : Type} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {R : PathOperator H} {s s₀ : CoupledEnd (IntervalFunctions g Z.α Z.β) H}, k ∈ gaugeGroup Y →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      X.IsNear he u (1 / 2) f δ ρ (fun _ => A) (fun _ => φ) →
      X₀.IsNear he u (1 / 2) f δ ρ (fun _ => A₀) (fun _ => φ₀) →
      (∀ y, ‖(gaugeField he u k (0, φ)).2 y - φ₀ y‖ ≤ δ * ρ) →
      X.IsStaticEnd he u Z f η ρ A φ
        (fun V => ι fun t y => gaugePair (direction he u y) (k y) (V t y)) R s →
      X₀.IsStaticEnd he u Z f η ρ A₀ φ₀ ι R s₀ → s₀.AreNearCouplings ε Z.green s.n s.n' := by
  have hη' (j : Fin g) : ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∉ Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2), η j s = 0 := by
    refine ⟨hη.contDiff j, hη.mem_Icc j, fun s hs => hη.eq_zero fun h1 => hs ?_⟩
    have h2 := Z.r_pos
    have h3 := hX.isWide.hasBarriers.left j
    have h4 := hX.isWide.hasBarriers.right j
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hW := hX.isWide
  obtain ⟨_, hW₀⟩ := hX.isWide'
  have hS := hW.isCurveSetting
  obtain ⟨Q, hQZ, h0, hne, hQ⟩ := hX.exists_liftEnd
  obtain ⟨C, hC, h1⟩ := exists_areNearCouplings_of_energy (Z := Z) (by linarith)
    (norm_nonneg (X₀.stripTerm Z))
  obtain ⟨ρ₁, δ, hδ, h2⟩ := hW₀.exists_pathMean_static_sub_le hW Z.r_pos Z.c_pos hX.isStatic'
    hX.isStatic hX.eq_empty' hX.eq_empty (hQ X₀ (.inr rfl)) (hQ X (.inl rfl))
    (fun y hy => ⟨(h0 y hy).1.symm, (h0 y hy).2.mono fun _ => Iff.symm⟩) hQZ
    (fun y hy => (hne y hy).imp fun j => Exists.imp fun b => And.imp_right fun h => h X (.inl rfl))
    hf one_half_pos hη (show 0 < ε / C by positivity)
  have h3 {X : WideCurve Y g} {A : ℝ}
      (hX : X.IsWide he u Z.K Z.κ A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hXZ : X.Z = ∅) :
      ∃ ρ₀ : ℝ, ∀ ρ (a : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ → IsStripTest Z.α Z.β a →
        Continuous (cutStrip η 1 a) ∧ IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 a)) ∧
          IsTestField univ (X.comode he u (1 / 2) f ρ (cutStrip η 1 a)) := by
    obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
    obtain ⟨ρ₀, h⟩ := hX.isCurveSetting.exists_pathMean_strip_le hX.isTransverseSection hL hf
      (by norm_num) hX.weight hX.mem_of_weight_pos fun j t y h0 hj => hX.le_weight t y h0 j hj
    refine ⟨ρ₀, fun ρ a hρ ha => ?_⟩
    have ha := isPlaneTest_cutStrip (a := a) (Z := X.Z) (q' := Z.q') Z.r_pos (fun j => (hη' j).1)
      (fun j => (hη' j).2.2) (τ := 1) contDiff_const (by simp [hXZ]) ha.contDiff
      ha.hasCompactSupport
    exact ⟨(contDiff_of_isPlaneTest ha).continuous, (h ρ _ hρ ha _ (.inl rfl)).1,
      (h ρ _ hρ ha _ (.inr rfl)).1⟩
  obtain ⟨ρ₂, h4⟩ := h3 hW hX.eq_empty
  obtain ⟨ρ₃, h5⟩ := h3 hW₀ hX.eq_empty'
  refine ⟨δ / 3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ρ₁, eventually_ge_atTop ρ₂, eventually_ge_atTop ρ₃,
    eventually_ge_atTop 1] with ρ r1 r2 r3 r0 A φ A₀ φ₀ k H _ _ _ ι R s s₀ hk hι hA hA₀ hφ hs hs₀
  obtain ⟨hk2, hk1⟩ := hk
  have hturn {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
      IsTestField univ fun t y => gaugePair (direction he u y) (k y) (V t y) :=
    hV.gaugePair (he := he) (c := fun p => k p.2) hS.contMDiff_field hS.field_ne_zero
      (hk2.comp contMDiff_snd) fun p => hk1 p.2
  have hι₁ (V V' : ℝ → Y → SpinorPair) (hV : IsTestField univ V) (hV' : IsTestField univ V') :
      ⟪ι fun t y => gaugePair (direction he u y) (k y) (V t y),
        ι fun t y => gaugePair (direction he u y) (k y) (V' t y)⟫ =
          ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    rw [hι _ _ (hturn hV) (hturn hV')]
    congr 1
    ext1 p
    exact LinearIsometry.inner_map_map ⟨gaugePair (direction he u p.2) (k p.2),
      norm_gaugePair hS.field_ne_zero _ (hk1 p.2)⟩ _ _
  rw [← div_mul_cancel₀ ε hC.ne']
  refine h1 (by positivity) ?_ fun a x ha hx => ?_
  · rw [← hs₀.stripTerm_eq 0]
    exact (X₀.stripTerm Z).norm_coe_le_norm 0
  have h6 := h2 ρ k r1 hk2.continuous hk1 (fun t y k1 k2 => ?_) a ha.contDiff ha.hasCompactSupport
  · have h7 {V V' : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hV' : IsTestField univ V') :
        ‖(ι fun t y => gaugePair (direction he u y) (k y) (V t y)) - ι V'‖ =
          pathMean e fun t y => V' t y - gaugePair (direction he u y) (k y) (V t y) := by
      have h8 := map_add_smul_of_inner he hι hV' (hturn hV) (-1)
      simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h8
      rw [norm_sub_rev, ← h8, norm_eq_pathMean_of_inner hι (hV'.sub (hturn hV))]
    obtain ⟨hc, m1, m2⟩ := h4 ρ a r2 ha
    obtain ⟨-, m3, m4⟩ := h5 ρ a r3 ha
    have h8 := hs.isNearCoupling.apply_eq hι₁ (hs.isPairOperator.dense_testFields hι₁) hα hβ ha hx
      hc m2
    have h9 := hs₀.isNearCoupling.apply_eq hι (hs₀.isPairOperator.dense_testFields hι) hα hβ ha hx
      hc m4
    dsimp only
    rw [sub_compLpL, sub_compLpL, h8.1, h8.2, h9.1, h9.2, h7 m1 m3, h7 m2 m4]
    exact h6
  · have h7 := (hA.norm_sub_le (t, y) (hW.mem_of_weight_pos t y k2)).2
    have h8 := (hA₀.norm_sub_le (t, y) (hW₀.mem_of_weight_pos t y k1)).2
    have h9 : ‖spinorSMul (direction he u y) (k y) (φ y) - φ₀ y‖ ≤ δ / 3 * ρ := hφ y
    dsimp only at h7 h8
    generalize √(X.μ t y) • vortexSpinor (1 / 2) f ρ X.σ X.B t y = b at *
    generalize √(X₀.μ t y) • vortexSpinor (1 / 2) f ρ X₀.σ X₀.B t y = b₀ at *
    have e1 : spinorSMul (direction he u y) (k y) (φ y - b) =
        spinorSMul (direction he u y) (k y) (φ y) - spinorSMul (direction he u y) (k y) b := by
      simp [spinorSMul, sub_mul]
    rw [← norm_spinorSMul (direction_sq_add_sq_add_sq he u (hS.field_ne_zero y)) (hk1 y), e1] at h7
    have e2 := norm_sub_le_norm_sub_add_norm_sub b₀ (φ₀ y) (spinorSMul (direction he u y) (k y) b)
    have e3 := norm_sub_le_norm_sub_add_norm_sub (φ₀ y)
      (spinorSMul (direction he u y) (k y) (φ y)) (spinorSMul (direction he u y) (k y) b)
    rw [norm_sub_rev] at h8 h9
    nlinarith

end WideCurve

end SeibergWitten.VortexSurface
