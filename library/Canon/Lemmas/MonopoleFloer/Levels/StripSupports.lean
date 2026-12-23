/-
The couplings of static ends over a slice have support near the strip.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CutAdjoints
import Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.StaticGreen
import Canon.Lemmas.SeibergWitten.VortexSurface.EndSupports
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeCouplings
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The support of couplings over a slice

The operator on the wide strip of a static curve is coupled to the linearised monopole equations on
a slice. The values of the couplings are nearly sections with support near the strip.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsTurned.fieldTerm_oppositePath`: multiples of
  turned variations.
* `FurtherProofs.MonopoleKnot.DataPath.exists_norm_sub_le_of_isOverStrip`: **the support of the
  couplings**, up to small errors.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold MeasureTheory MonopoleFloer Set UniformSpace
open FurtherProofs.InstantonKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Quaternion
open private isTestField_turnGauge turnGauge from
  Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns
open private denseRange_opposite from Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

set_option synthInstance.maxHeartbeats 40000 in
/-- Multiples of turned variations. -/
theorem SliceDatum.IsTurned.fieldTerm_oppositePath {D : SliceDatum} {g : D.Slice → ℂ}
    {s : D.Slice → ℝ} {v : ℝ → D.Slice → Fin 3 → ℝ} {w : D.Slice → Fin 3 → ℝ}
    (h : IsTurned D g s v w) {χ : D.Slice → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ)
    {K : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} (hK : ∀ y, K y = χ y • 1)
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    (D.fieldTerm K).compLpL 2 volume (D.oppositePath g (turnBack v w 1 V)) =
      D.oppositePath g (turnBack v w 1 fun t y => χ y • V t y) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : ℝ × D.Slice => χ p.2 • (1 : SpinorPair →L[ℝ] SpinorPair) :=
    (hχ.comp contMDiff_snd).smul contMDiff_const
  have h2 := fibreMul_squarePath (isTestField_turnGauge h.mem_gaugeGroup h.contMDiff
    h.contMDiff_static h.pos hV) (A := fun _ y => χ y • 1) h1 (E := .const ℝ K) fun _ => hK
  refine (fibreMul_const _ _).symm.trans (h2.trans (congrArg D.squarePath (funext₂ fun t y => ?_)))
  exact (map_smul (turnGauge D v w g t y) (χ y) (V t y)).symm

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- Multiplication with a smooth function is symmetric. -/
private theorem adjoint_functionTerm {χ : C(Y, ℝ)} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) (s : V) :
    adjoint (P.functionTerm χ s) = P.functionTerm χ s := by
  have h := P.adjoint_cutTerm hχ isOpen_univ (subset_univ _) (s := s) (t := s) fun _ _ _ => rfl
  rwa [P.cutTerm_self] at h

/-- Maps which do not change if they are multiplied with `χ` have values in a set `L`, if `χ` is
zero off `L`. -/
private theorem hasValuesIn_of_functionTerm {L : Set Y} {χ : C(Y, ℝ)} (hχ : ∀ y ∉ L, χ y = 0)
    {s : V} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : H →L[ℝ] Completion (SmoothSection (P.datum s).pairs)} (h : P.functionTerm χ s ∘L n = n) :
    P.HasValuesIn L s n := fun ψ hψ => by
  have h1 : ψ * χ = χ := ContinuousMap.ext fun y => by
    by_cases hy : y ∈ L
    · exact (congrArg (· * χ y) (hψ y hy)).trans (one_mul _)
    · exact (congrArg (ψ y * ·) (hχ y hy)).trans ((mul_zero _).trans (hχ y hy).symm)
  calc P.functionTerm ψ s ∘L n = (P.functionTerm ψ s ∘L P.functionTerm χ s) ∘L n :=
        (congrArg (P.functionTerm ψ s ∘L ·) h).symm
    _ = n := by rw [P.functionTerm_comp_functionTerm, h1, h]

variable [MeasurableSpace Y] [BorelSpace Y] {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
  {η : Fin g → ℝ → ℝ} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {X : WideCurve Y g}

/-- The values of the couplings of a static end are nearly sections with support in `L`, if a narrow
tube about the curve is over the strip only in a closed set in the interior of `L`. -/
private theorem exists_norm_sub_le_of_tube
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs : X.IsStatic Z.c)
    (hXZ : X.Z = ∅) (hS : ∀ t, X.stripTerm Z t = X.stripTerm Z 0) (hf : IsProfile (1 / 2) f)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {L₀ L : Set Y} (hL₀ : IsClosed L₀)
    (hL : L₀ ⊆ interior L) {d : ℝ} (hd : 0 < d) (hdX : 2 * d ≤ X.d)
    (h : ∀ t y, ‖X.σ t y‖ < d → X.IsOverStrip Z (X.foot (t, y)) → y ∈ L₀) :
    ∃ C ρ₀ : ℝ, ∀ {ρ : ℝ}, ρ₀ ≤ ρ → ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {P : DataPath Y V} {s : V} {β : (P.datum s).ZeroTerm}, β.toLinearMap.IsSymmetric →
      ((P.datum s).line (.const ℝ β)).IsInvertible →
      AreOpposite e (P.datum s).frame u (P.datum s).field 0 0 → ∀ {v w : Y → Fin 3 → ℝ},
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w →
      (∀ y, 0 < 1 + w y ⬝ᵥ v y) → ∀ {A φ : Y → ℍ[ℝ]}
      {a : CoupledEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection (P.datum s).pairs))},
      X.IsStaticEnd he u Z f η ρ A φ
        (fun V => (P.datum s).oppositePath 1 (turnBack (fun _ => v) w 1 V))
          (oppositeOperator ((P.datum s).green β)) a →
        ∃ n n', P.HasValuesIn L s n ∧ ‖a.n - n‖ ≤ C / ρ ∧ P.HasValuesIn L s n' ∧
          ‖a.n' - n'‖ ≤ C / ρ := by
  refine (exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    (isOpen_interior (s := L)).isClosed_compl hL₀ (disjoint_compl_left_iff_subset.2 hL)).elim
      fun χ h1 => ?_
  let χ' : C(Y, ℝ) := ⟨χ, χ.contMDiff.continuous⟩
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ' := χ.contMDiff
  have h2 (y : Y) (hy : y ∉ L) : χ' y = 0 := h1.1 fun h => hy (interior_subset h)
  have hs' : WideCurve.IsStatic Z.c { X with d := d } :=
    { hs with foot_eq := fun t y (h : ‖X.σ 0 y‖ < d) => hs.foot_eq t y (by linarith) }
  refine ((hX.narrow hd hdX).exists_comp_eq hXZ hf hη hα hβ).elim fun ρ₁ h3 => ?_
  refine ((hX.narrow hd hdX).exists_isStaticEnd_oppositeOperator hs' hXZ hS hf hη).elim
    fun ρ₂ h4 => ?_
  refine (hX.exists_norm_sub_narrow_le hXZ hf hη hα hβ hd hdX).elim fun C h5 => ?_
  refine h5.elim fun ρ₃ h5 => ?_
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  refine ⟨C, max ρ₁ (max ρ₂ ρ₃), ?_⟩
  intro ρ hρ V _ _ P s β hβs hβi ho v w hv hw hvw A φ a ha
  simp only [max_le_iff] at hρ
  have hg : (1 : Y → ℂ) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => norm_one⟩
  have hT : SliceDatum.IsTurned (P.datum s) 1 0 (fun _ => v) w :=
    ⟨hg, contMDiff_const, hv.comp contMDiff_snd, hw, fun _ => hvw, fun h => absurd rfl h⟩
  obtain ⟨c, hc, h6⟩ := isCompact_univ.exists_forall_le' (f := fun y => 1 + w y ⬝ᵥ v y)
    (continuous_const.add (hw.continuous.dotProduct hv.continuous)).continuousOn (a := 0)
      fun y _ => hvw y
  have hR := denseRange_opposite (((P.datum s).isStatic_green hβs hβi).denseRange one_ne_zero)
  obtain ⟨b, hb⟩ := h4 (A := 0) (φ := 0) P s hρ.2.1 hβi ho hg hv hw hc (fun y => h6 y (mem_univ y))
    contMDiff_const contMDiff_const
  have h7 := h3 hρ.1 hb hR (P.adjoint_functionTerm hχ s) hχ
    (fun U hU => hT.fieldTerm_oppositePath hχ (fun _ => rfl) hU)
      fun t y hσ hy => h1.2.1 (h t y hσ hy)
  have h8 := h5 hρ.2.2 (fun V W hV hW => hT.inner_oppositePath he ho hV hW) hR ha hb
  exact ⟨b.n, b.n', P.hasValuesIn_of_functionTerm h2 h7.1, h8.1,
    P.hasValuesIn_of_functionTerm h2 h7.2, h8.2⟩

/-- **The support of the couplings.** The values of the couplings of a static end are nearly
sections with support in `L`, if the curve is over its strip only in the interior of `L`. -/
theorem exists_norm_sub_le_of_isOverStrip
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hXZ : X.Z = ∅)
    (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    {L : Set Y} (hL : closure {y | X.σ 0 y = 0 ∧ X.IsOverStrip Z (0, y)} ⊆ interior L) :
    ∃ C ρ₀ : ℝ, ∀ {ρ : ℝ}, ρ₀ ≤ ρ → ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {P : DataPath Y V} {s : V} {β : (P.datum s).ZeroTerm}, β.toLinearMap.IsSymmetric →
      ((P.datum s).line (.const ℝ β)).IsInvertible →
      AreOpposite e (P.datum s).frame u (P.datum s).field 0 0 → ∀ {v w : Y → Fin 3 → ℝ},
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w →
      (∀ y, 0 < 1 + w y ⬝ᵥ v y) → ∀ {A φ : Y → ℍ[ℝ]}
      {a : CoupledEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection (P.datum s).pairs))},
      X.IsStaticEnd he u Z f η ρ A φ
        (fun V => (P.datum s).oppositePath 1 (turnBack (fun _ => v) w 1 V))
          (oppositeOperator ((P.datum s).green β)) a →
        ∃ n n', P.HasValuesIn L s n ∧ ‖a.n - n‖ ≤ C / ρ ∧ P.HasValuesIn L s n' ∧
          ‖a.n' - n'‖ ≤ C / ρ := by
  by_cases hs : X.IsStatic Z.c ∧ ∀ t, X.stripTerm Z t = X.stripTerm Z 0
  swap
  · refine ⟨0, 0, ?_⟩
    intro ρ _ V _ _ P s β _ _ _ v w _ _ _ A φ a ha
    exact (hs ⟨ha.isStatic, fun t => (ha.stripTerm_eq t).trans (ha.stripTerm_eq 0).symm⟩).elim
  obtain ⟨hs, hS⟩ := hs
  have hσ : Continuous (X.σ 0) := hX.isTransverseSection.contMDiff.continuous.comp
    (by fun_prop : Continuous fun y : Y => ((0 : ℝ), y))
  obtain ⟨U, hU, hLU, hUL⟩ := normal_exists_closure_subset isClosed_closure isOpen_interior hL
  obtain ⟨d, hd, hdX, h1⟩ := hs.exists_forall_mem hσ hX.isCurveSetting.isRetraction hU hLU
  exact exists_norm_sub_le_of_tube hX hs hXZ hS hf hη hα hβ isClosed_closure hUL hd hdX
    fun t y h h' => subset_closure (h1 t y h h')

end DataPath

end FurtherProofs.MonopoleKnot
