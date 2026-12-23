/-
Static limits of coupled operators in frames which change, but not near the curve.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SpinorLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.DeterminedPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.InsideCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds

/-!
# Static limits over changed metrics

Let the metric and the frame of a closed three-manifold change, but not near the zeros of a static
holomorphic curve. Then the couplings of the curve at one metric, carried to the other one, are
nearly its couplings there.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.compLpL_sliceChange_oppositePath`: fields near the curve.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_isStaticEnd_sliceChange`: **the static
  limits** of coupled operators.
-/

open FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum
open SeibergWitten.DiscSurface SeibergWitten.VortexLine Set UniformSpace
open scoped ContDiff Quaternion RealInnerProductSpace
open private isTestField_turnGauge from Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns

noncomputable section

set_option maxSynthPendingDepth 3

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

namespace FurtherProofs.MonopoleKnot.DataPath

open SeibergWitten SeibergWitten.VortexSurface
open FarTopology.InstantonClosed (FrameFields)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- Smooth sections for two metrics are the same functions. -/
private theorem sliceChange_sectionEquiv {s t : V}
    {v : FrameFields (P.datum s).isLocalFrameOn SpinorPair}
    {w : FrameFields (P.datum t).isLocalFrameOn SpinorPair} (h : ⇑v = ⇑w) :
    P.sliceChange s t ((P.datum s).sectionEquiv v) =
      ((P.datum t).sectionEquiv w : Completion (SmoothSection (P.datum t).pairs)) :=
  P.sliceChange_coe fun y => (congrFun (congrFun (P.toSection_datum t s) _) y).trans
    (congrArg (fun v => (P.datum s).toSection (extendedSection.symm v) y) h.symm)

/-- **Fields over a set** on which the turns at two metrics agree are the same paths. -/
theorem compLpL_sliceChange_oppositePath {s t : V} {U : Set Y} {v w v₁ w₁ : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w)
    (hvw : ∀ y, 0 < 1 + w y ⬝ᵥ v y) (hv₁ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v₁)
    (hw₁ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w₁) (hvw₁ : ∀ y, 0 < 1 + w₁ y ⬝ᵥ v₁ y)
    (hU : ∀ y ∈ U, v y = v₁ y ∧ w y = w₁ y) {W : ℝ → Y → SpinorPair}
    (hW : IsTestField (univ ×ˢ U) W) :
    (P.sliceChange s t).toContinuousLinearMap.compLpL 2 volume
        ((P.datum s).oppositePath 1 (turnBack (fun _ => v) w 1 W)) =
      (P.datum t).oppositePath 1 (turnBack (fun _ => v₁) w₁ 1 W) := by
  have h1 : IsTestField univ W := ⟨hW.1, hW.2.1, subset_univ _⟩
  refine SliceDatum.compLpL_squarePath (D := P.datum s) (D' := P.datum t)
    (isTestField_turnGauge (const_mem_gaugeGroup norm_one) (hv.comp contMDiff_snd) hw
      (fun _ => hvw) h1)
    (isTestField_turnGauge (const_mem_gaugeGroup norm_one) (hv₁.comp contMDiff_snd) hw₁
      (fun _ => hvw₁) h1) fun r a b ha hb => P.sliceChange_sectionEquiv (funext fun y => ?_)
  have h2 (n : Fin 3 → ℝ) (p : SpinorPair) : gaugePair n 1 p = p :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [gaugePair, SeibergWitten.spinorSMul]))
  have h3 : formMul (star (VortexSurface.turnPath (v y) (w y) 1)) (W r y) =
      formMul (star (VortexSurface.turnPath (v₁ y) (w₁ y) 1)) (W r y) := by
    by_cases hy : y ∈ U
    · rw [(hU y hy).1, (hU y hy).2]
    · have h4 : W r y = 0 := by_contra fun h => hy (hW.2.2 (subset_tsupport
        (fun p : ℝ × Y => W p.1 p.2) (a := (r, y)) h)).2
      rw [h4, map_zero, map_zero]
  exact (ha y).trans ((h2 _ _).trans ((congrArg flipPair h3).trans ((h2 _ _).symm.trans
    (hb y).symm)))

/-- Products of turned variations in the opposite frame. -/
private theorem inner_oppositePath_turnBack [MeasurableSpace Y] [BorelSpace Y] {r : V}
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (ho : AreOpposite e (P.datum r).frame u (P.datum r).field 0 0) {v w : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w)
    (hvw : ∀ y, 0 < 1 + w y ⬝ᵥ v y) (W W' : ℝ → Y → SpinorPair) (hW : IsTestField univ W)
    (hW' : IsTestField univ W') :
    ⟪(P.datum r).oppositePath 1 (turnBack (fun _ => v) w 1 W),
      (P.datum r).oppositePath 1 (turnBack (fun _ => v) w 1 W')⟫ =
        ∫ p : ℝ × Y, ⟪W p.1 p.2, W' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  exact SliceDatum.IsTurned.inner_oppositePath (D := P.datum r) (s := 0)
    ⟨const_mem_gaugeGroup norm_one, contMDiff_const, hv.comp contMDiff_snd, hw, fun _ => hvw,
      fun h => absurd rfl h⟩ he ho hW hW'

end FurtherProofs.MonopoleKnot.DataPath

namespace SeibergWitten.VortexSurface.WideCurve

variable [MeasurableSpace Y] [BorelSpace Y] {g : ℕ}
  {e e₁ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
  {u₁ : (y : Y) → TangentSpace (𝓡 3) y} {U : Set Y} {X X₁ : WideCurve Y g}

/-- **Static limits over two metrics.** The operator `b` is the term of a static pair at the second
metric. -/
theorem IsWide.exists_isStaticEnd_sliceChange {Z : StripSize g} (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hZ : X.Z = ∅) {d : ℝ}
    (hd : 0 < d) (hdX : 2 * d ≤ X.d)
    (hX₁ : X₁.IsWide he₁ u₁ Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs₁ : X₁.IsStatic Z.c)
    (hZ₁ : X₁.Z = ∅) (hS : ∀ t, X₁.stripTerm Z t = X.stripTerm Z 0) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) (hm : ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)),
      (∀ j, IsPlaneTest (stripPart Z.r ∅ Z.q' j) fun z => a z j) →
        X₁.mode he₁ u₁ (1 / 2) f ρ a = mode he u (1 / 2) f ρ { X with d := d } a ∧
        X₁.comode he₁ u₁ (1 / 2) f ρ a = comode he u (1 / 2) f ρ { X with d := d } a ∧
        tsupport (fun p : ℝ × Y => X₁.mode he₁ u₁ (1 / 2) f ρ a p.1 p.2) ⊆ univ ×ˢ U ∧
        tsupport (fun p : ℝ × Y => X₁.comode he₁ u₁ (1 / 2) f ρ a p.1 p.2) ⊆ univ ×ˢ U)
    {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η)
    (M : ℝ) : ∃ C ρ₀ : ℝ, ∀ {ρ : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (P : DataPath Y V) (s t : V) {β : (P.datum s).ZeroTerm} {β₁ : (P.datum t).ZeroTerm}
      {v w v₁ w₁ : Y → Fin 3 → ℝ} {c : ℝ} {A φ A₁ φ₁ : Y → ℍ[ℝ]}
      {a : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (P.datum s).pairs))}
      {b : Completion (SmoothSection (P.datum t).pairs) →L[ℝ]
        Completion (SmoothSection (P.datum t).pairs)}, ρ₀ ≤ ρ →
      ‖(P.sliceChange s t).toContinuousLinearMap‖ ≤ M →
      ((P.datum t).line (.const ℝ β₁)).IsInvertible →
      AreOpposite e (P.datum s).frame u (P.datum s).field 0 0 →
      AreOpposite e₁ (P.datum t).frame u₁ (P.datum t).field 0 0 →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v₁ → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w₁ → 0 < c →
      (∀ y, c ≤ 1 + w y ⬝ᵥ v y) → (∀ y, c ≤ 1 + w₁ y ⬝ᵥ v₁ y) →
      (∀ y ∈ U, v y = v₁ y ∧ w y = w₁ y) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A₁ → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ₁ →
      X.IsStaticEnd he u Z f η ρ A φ
        (fun V => (P.datum s).oppositePath 1 (turnBack (fun _ => v) w 1 V))
        (oppositeOperator ((P.datum s).green β)) a →
      IsPairOperator he₁ u₁ (fun V => (P.datum t).oppositePath 1 (turnBack (fun _ => v₁) w₁ 1 V))
        (oppositeOperator ((P.datum t).green β₁)) (.const ℝ b) (fun _ => A₁) (fun _ => φ₁) →
      ∃ a₁ : CoupledEnd (IntervalFunctions g Z.α Z.β)
          (Completion (SmoothSection (P.datum t).pairs)), a₁.β₁ = a.β₁ ∧ a₁.β₂ = b ∧
        X₁.IsStaticEnd he₁ u₁ Z f η ρ A₁ φ₁
          (fun V => (P.datum t).oppositePath 1 (turnBack (fun _ => v₁) w₁ 1 V))
          (oppositeOperator ((P.datum t).green β₁)) a₁ ∧
        ‖(P.sliceChange s t).toContinuousLinearMap ∘L a.n - a₁.n‖ ≤ C / ρ ∧
        ‖(P.sliceChange s t).toContinuousLinearMap ∘L a.n' - a₁.n'‖ ≤ C / ρ := by
  have h0 {X : WideCurve Y g} (hX : X.Z = ∅) : Disjoint (tsupport fun _ : ℂ => (1 : ℝ)) X.Z := by
    simp [hX]
  refine (hX₁.exists_isStaticEnd_oppositeOperator hs₁ hZ₁ (fun t => (hS t).trans (hS 0).symm) hf
    hη).elim fun ρ₁ h1 => ?_
  refine (IsWide.exists_norm_coupling_sub_le.{0, 0, 0} hα hβ hX hd hdX hX₁ hf
    (fun ρ a ha => hm ρ a fun j => hZ ▸ ha j) hη contDiff_const (fun _ => by simp) (h0 hZ) (h0 hZ₁)
      M).elim fun C h2 => h2.elim fun ρ₂ h2 => ?_
  refine ⟨C, max ρ₁ ρ₂, fun {ρ V _ _} P s t {β β₁ v w v₁ w₁ c A φ A₁ φ₁ a b} hρ hL hβ₁ ho ho₁ hv hw
    hv₁ hw₁ hc hvw hvw₁ hvU hA₁ hφ₁ ha hb => ?_⟩
  obtain ⟨a₁, ha₁⟩ := h1 P t ((le_max_left _ _).trans hρ) hβ₁ ho₁ (const_mem_gaugeGroup norm_one)
    hv₁ hw₁ hc hvw₁ hA₁ hφ₁
  have h4 := P.inner_oppositePath_turnBack he ho hv hw fun y => hc.trans_le (hvw y)
  have h5 := P.inner_oppositePath_turnBack he₁ ho₁ hv₁ hw₁ fun y => hc.trans_le (hvw₁ y)
  have h6 := h2 ((le_max_right _ _).trans hρ) h4 h5 (ha.isPairOperator.dense_testFields h4)
    (ha₁.isPairOperator.dense_testFields h5) (fun V hV => P.compLpL_sliceChange_oppositePath hv hw
      (fun y => hc.trans_le (hvw y)) hv₁ hw₁ (fun y => hc.trans_le (hvw₁ y)) hvU hV) hL
    ha.isNearCoupling ha₁.isNearCoupling
  refine ⟨a₁, (ha₁.stripTerm_eq 0).symm.trans ((hS 0).trans (ha.stripTerm_eq 0)),
    ha₁.isPairOperator.unique hb (hb.denseRange h5), ha₁, ?_, ?_⟩
  · rw [norm_sub_rev]
    exact h6.1
  · rw [norm_sub_rev]
    exact h6.2

end SeibergWitten.VortexSurface.WideCurve
