/-
Static ends of curves with the functions on their strips in other frames.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.DenseTests
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedCurves

/-!
# Static ends of turned curves

A static curve and a static pair have exact couplings, which are unique.  So the static limits of
coupled operators at a turned curve are those at the curve, composed with the change of frame.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsNearCoupling.unique`: exact couplings are unique.
* `SeibergWitten.VortexSurface.IsPairOperator.unique`: the terms of static pairs are unique.
* `SeibergWitten.VortexSurface.WideCurve.IsStaticEnd.eq_turned`: **static limits** at a turned
  curve.
-/

open Complex FloerAnalysis FloerAnalysis.Orientation Manifold MeasureTheory Set
open ContinuousLinearMap (adjoint)
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Operators on the values of paths are determined by those on the paths. -/
private theorem eq_of_compLpL_eq {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup H'] [NormedSpace ℝ H'] {n n' : H →L[ℝ] H'}
    (h : n.compLpL 2 (volume : Measure ℝ) = n'.compLpL 2 volume) : n = n' := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by simp
  have h2 := DFunLike.congr_fun h (indicatorConstLp 2 measurableSet_Icc h1 v)
  have h3 (n : H →L[ℝ] H') : ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 →
      n.compLpL 2 volume (indicatorConstLp 2 measurableSet_Icc h1 v) t = n v := by
    filter_upwards [n.coeFn_compLpL (p := 2) (indicatorConstLp 2 measurableSet_Icc h1 v),
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := h1) (c := v)]
      with t h3 h4 h5
    rw [h3, h4, indicator_of_mem h5]
  have h4 : ∃ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 := by
    rw [frequently_ae_mem_iff]
    simp
  obtain ⟨t, h5, h6, h7⟩ := (h4.and_eventually ((h3 n).and (h3 n'))).exists
  rw [← h6 h5, ← h7 h5, h2]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

section Pair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}

/-- Test fields are dense. -/
theorem IsPairOperator.dense_testField {b : ℝ →ᵇ H →L[ℝ] H} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : IsPairOperator he u ι R b A φ) (hR : DenseRange R) :
    Dense {f | ∃ V, IsTestField univ V ∧ ι V = f} := by
  refine (hR.dense_image R.continuous h.dense).mono ?_
  rintro _ ⟨f, ⟨V, hV, hf⟩, rfl⟩
  exact ⟨V, hV, hf.symm⟩

/-- The terms of static pairs are unique. -/
theorem IsPairOperator.unique {β β' : H →L[ℝ] H} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : IsPairOperator he u ι R (.const ℝ β) A φ) (h' : IsPairOperator he u ι R (.const ℝ β') A φ)
    (hR : DenseRange R) : β = β' := by
  have h1 : greenOperator R (.const ℝ β) = greenOperator R (.const ℝ β') :=
    DFunLike.coe_injective <| (greenOperator R _).continuous.ext_on h.dense
      (greenOperator R _).continuous fun f hf => by
        obtain ⟨V, hV, hf⟩ := hf
        rw [h.apply_eq hV hf, h'.apply_eq hV hf]
  refine eq_of_compLpL_eq (ContinuousLinearMap.ext fun f => hR.induction_on f
    (isClosed_eq (β.compLpL 2 volume).continuous (β'.compLpL 2 volume).continuous) fun f => ?_)
  rw [← fibreMul_const, ← fibreMul_const]
  exact add_left_cancel (DFunLike.congr_fun h1 f)

end Pair

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
  {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} {ρ : ℝ} {X : WideCurve Y g}

/-- **Exact couplings are unique.** -/
theorem WideCurve.IsNearCoupling.unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {A φ : ℝ → Y → ℍ[ℝ]}
    {N N' N₁ N₁' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
    (h : X.IsNearCoupling he u Z f η τ 0 ρ A φ ι N N')
    (h₁ : X.IsNearCoupling he u Z f η τ 0 ρ A φ ι N₁ N₁') (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hη : ∀ j, Continuous (η j)) (hτ : Continuous τ)
    (hι : Dense {f | ∃ V, IsTestField univ V ∧ ι V = f}) : N = N₁ ∧ N' = N₁' := by
  have h2 {M M' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      (hM : ∀ a x, IsStripTest Z.α Z.β a → IsPlanePath a x →
        M (dilatedPath Z.c_pos x) = M' (dilatedPath Z.c_pos x)) : M = M' := by
    have h3 := (M.continuous.comp (dilatedPath Z.c_pos).continuous).ext_on dense_stripPath
      (M'.continuous.comp (dilatedPath Z.c_pos).continuous) fun x hx => by
        obtain ⟨a, ha, hx⟩ := hx
        exact hM a x ha hx
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (dilatedPath Z.c_pos).surjective x
    exact congrFun h3 x
  refine ⟨h2 fun a x ha hx => ?_, h2 fun a x ha hx => ?_⟩
  · obtain ⟨u, u', y, e1, e2, e3, -⟩ := ha.exists_path (by linarith)
    have e4 := isPlanePath_wideOperator hα hβ (S := X.S) (m := X.m) (c := X.c) e1 e2 e3
    have e5 := h.norm_sub_le ha hx e4
    have e6 := h₁.norm_sub_le ha hx e4
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at e5 e6
    rw [e5, e6]
  · have e1 : Continuous (cutStrip η τ a) := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j => (((hη j).comp continuous_re).mul hτ).smul
        ((PiLp.continuous_apply 2 _ j).comp ha.contDiff.continuous))
    have e2 : HasCompactSupport (cutStrip η τ a) := ha.hasCompactSupport.mono fun z hz h4 => hz <|
      PiLp.ext fun j => by
        change (η j z.re * τ z) • a z j = 0
        rw [h4, PiLp.zero_apply, smul_zero]
    refine hι.eq_of_inner_right ℝ ?_
    rintro _ ⟨V, hV, rfl⟩
    have e3 := h.abs_inner_sub_le hx e1 e2 hV (hasBoundedDerivs_const he contMDiff_const)
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) fun _ _ _ => rfl
    have e4 := h₁.abs_inner_sub_le hx e1 e2 hV (hasBoundedDerivs_const he contMDiff_const)
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) fun _ _ _ => rfl
    rw [zero_mul, zero_mul, abs_nonpos_iff, sub_eq_zero] at e3 e4
    rw [e3, e4]

section Ends

variable {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
  {k c : IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β} {A φ : Y → ℍ[ℝ]} {H : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
  {s t : CoupledEnd (IntervalFunctions g Z.α Z.β) H} (ht : X.IsStaticEnd he u Z f η ρ A φ ι R t)
  (hl : IsUnitaryFrame l) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
  (hX : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X.m j (s, t) = 0 ∧ X.c j (s, t) = 0)
  (hη : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1) (hk : IsFrameTurn l k c)
include ht hl hα hβ hX hη hk

omit [CompactSpace Y] in
/-- **The static limits at a turned curve.** -/
theorem WideCurve.IsStaticEnd.turned : (X.turned l).IsStaticEnd he u Z f η ρ A φ ι R
    ⟨(X.turned l).stripTerm Z 0, t.β₂, t.n ∘L k, t.n' ∘L k⟩ where
  isStatic := ht.isStatic.turned
  stripTerm_eq r := by
    obtain ⟨e, he⟩ := ((hl.isInnerFrame hα hβ).isTurn (by linarith) hk one_pos).isInvertible
    have h1 (r : ℝ) := comp_stripTerm_turned hl hX (by linarith) hk r
    have h2 := (h1 r).trans (((ht.stripTerm_eq r).trans (ht.stripTerm_eq 0).symm ▸ h1 0).symm)
    rw [← he] at h2
    exact ContinuousLinearMap.ext fun f => e.injective (DFunLike.congr_fun h2 f)
  isPairOperator := ht.isPairOperator
  isNearCoupling := by
    have h1 (n : IntervalFunctions g Z.α Z.β →L[ℝ] H) : (n ∘L k).compLpL 2 (volume : Measure ℝ) =
        n.compLpL 2 volume ∘L k.compLpL 2 volume :=
      ContinuousLinearMap.ext fun f => (compLpL_compLpL n k f).symm
    rw [h1, h1]
    exact ht.isNearCoupling.turned le_rfl hl hX hη hα hβ hk.isFrameMul

/-- **The static limits at a turned curve** are unique. -/
theorem WideCurve.IsStaticEnd.eq_turned (hs : (X.turned l).IsStaticEnd he u Z f η ρ A φ ι R s)
    (hR : DenseRange R) (hηc : ∀ j, Continuous (η j)) :
    k ∘L s.β₁ = c + t.β₁ ∘L k ∧ s.β₂ = t.β₂ ∧ s.n = t.n ∘L k ∧ s.n' = t.n' ∘L k := by
  have h1 := ht.turned hl hα hβ hX hη hk
  obtain ⟨h2, h3⟩ := hs.isNearCoupling.unique h1.isNearCoupling hα hβ hηc continuous_one
    (hs.isPairOperator.dense_testField hR)
  refine ⟨?_, hs.isPairOperator.unique ht.isPairOperator hR, eq_of_compLpL_eq h2,
    eq_of_compLpL_eq h3⟩
  rw [← hs.stripTerm_eq 0, ← ht.stripTerm_eq 0]
  exact comp_stripTerm_turned hl hX (by linarith) hk 0

end Ends

end SeibergWitten.VortexSurface
