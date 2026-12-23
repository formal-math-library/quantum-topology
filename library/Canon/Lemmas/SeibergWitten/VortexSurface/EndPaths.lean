/-
The path of the static limits at one end of a coupled operator.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LimitParts
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeValues
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedStrips

/-!
# The limits of static ends

A static monopole near a holomorphic curve with a wide strip has an official limit of operators. We
read it backwards. Then the direction of the one-forms turns to another unit field, and at last the
equations are coupled to the functions on the strip. All these limits exist, and they are invertible
until the coupling is switched on.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_movedEnd`: **the path of the limits.**
-/

open FloerAnalysis FloerAnalysis.Orientation Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open UniformSpace
open scoped ContDiff Quaternion
open private isPath_unitaryLimit from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.UnitaryTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **Official limits** are invertible, if they are read backwards. -/
theorem Limit.isInvertible_opposite {D : SliceDatum} {β : D.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) (t : D.Limit) :
    (greenOperator (oppositeOperator (D.green β)) (.const ℝ (β - t.term))).IsInvertible := by
  have h1 := MetricBundle.isInvertible_greenOperator
    (Ψ := D.metric.cylinderEnd 1 (by norm_num)) hβ t.isInvertible_line
  rw [greenOperator_oppositeOperator (b := .const ℝ (t.term - β)) fun _ => (neg_sub _ _).symm]
  exact .comp ⟨backwardPath.toContinuousLinearEquiv, rfl⟩
    (.comp h1 ⟨backwardPath.toContinuousLinearEquiv, rfl⟩)

end FurtherProofs.MonopoleKnot.SliceDatum

namespace SeibergWitten.VortexSurface.WideCurve

section Turns

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
  {ρ : ℝ} {X : WideCurve Y g} {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {A φ : Y → ℍ[ℝ]} {H : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  {ι' : unitInterval → (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
  {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H} {k : unitInterval → (H →L[ℝ] H) × (H →L[ℝ] H)}

/-- **The limits of a static end** while isometries turn the values, and then a coupling with the
strip is switched on. -/
theorem IsStaticEnd.exists_movedEnd (h : X.IsStaticEnd he u Z f η ρ A φ ι R s)
    (hi : (greenOperator R (.const ℝ s.β₂)).IsInvertible)
    (hk : IsUnitaryPath R (fun r => .const ℝ (k r).1) (fun r => .const ℝ (k r).2) k k)
    (hι : ∀ r V, IsTestField univ V → fibreMul volume 2 (.const ℝ (k r).1) (ι' r V) = ι V)
    (hP : ∀ s V, IsTestField univ V →
      IsTestField univ (pathHessian he u s (fun _ => A) (fun _ => φ) V))
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 a)))
    (hl : IsUnitaryFrame l) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hX : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X.m j (s, t) = 0 ∧ X.c j (s, t) = 0)
    (hη : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1) :
    ∃ a : MovedEnd (IntervalFunctions g Z.α Z.β) H, a.start = s.β₂ ∧
      (∀ r, IsPairOperator he u (ι' r) R (.const ℝ (a.terms r)) (fun _ => A) fun _ => φ) ∧
      (X.turned l).IsStaticEnd he u Z f η ρ A φ (ι' 1) R a.toCoupledEnd ∧
      ∀ r, (greenOperator R (.const ℝ (a.terms r))).IsInvertible := by
  obtain ⟨b, c, hb⟩ := (hl.isInnerFrame hα hβ).exists_isFrameTurn (by linarith)
  have h1 := (h.of_isTurn (hk.isTurnPath.isTurn 1) (hk.norm_apply 1 0) (hι 1) hP hM).turned hl hα hβ
    hX hη hb
  have h2 := isPath_unitaryLimit hk hi
  have h3 (r : unitInterval) :=
    h.isPairOperator.turned (hk.isTurnPath.isTurn r) (hk.norm_apply r) (hι r) hP
  exact ⟨⟨⟨(X.turned l).stripTerm Z 0, unitaryLimit (k 1) s.β₂, _, _⟩, s.β₂,
    ⟨⟨fun r => unitaryLimit (k r) s.β₂, h2.1⟩, h2.2.1, rfl⟩⟩, rfl, h3, h1, h2.2.2⟩

end Turns

/-- The turns of the one-forms from one static direction to another. -/
private theorem exists_isUnitaryPath_const {D : SliceDatum} {β : D.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) {v w : D.Slice → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ}
    (hc : 0 < c) (h : ∀ y, c ≤ 1 + w y ⬝ᵥ v y) :
    ∃ k, IsUnitaryPath (oppositeOperator (D.green β)) (fun r => .const ℝ (k r).1)
      (fun r => .const ℝ (k r).2) k k ∧ ∀ r V, IsTestField univ V →
        fibreMul volume 2 (.const ℝ (k r).1) (D.oppositePath 1 (turnBack (fun _ => v) w r V)) =
          D.oppositePath 1 V := by
  have h1 := exists_isUnitaryPath_turnBack hβ hw hc (.const D.isLocalFrameOn hv) (fun _ => h)
    (x := v) (x' := v) (fun _ => tendsto_const_nhds) fun _ => tendsto_const_nhds
  exact h1.elim fun _ h => h.elim fun _ h => h.elim fun k h => h.elim fun _ h => ⟨k,
    h.1.limit_atBot, fun r V hV => (h.2 1 (const_mem_gaugeGroup norm_one) r V hV).2.1⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {f : ℂ → ℝ} {Z : StripSize g} {η : Fin g → ℝ → ℝ}
  {X : WideCurve Y g} (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
  (hs : X.IsStatic Z.c) (hXZ : X.Z = ∅) (hS : ∀ t, X.stripTerm Z t = X.stripTerm Z 0)
  (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η)
include hX hs hXZ hS hf hη

/-- **The path of the limits** of a static monopole near the curve `X`: it begins at the official
limit, then the one-forms turn from the direction of `v` to that of `w`, and in the end there is a
coupling with the strip in the frames `l`. -/
theorem IsWide.exists_movedEnd {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hl : IsUnitaryFrame l)
    (hα : Z.α ≤ 0) (hβ1 : 1 ≤ Z.β) : ∃ ρ₀ : ℝ, ∀ {ρ : ℝ} {V : Type} [NormedAddCommGroup V]
      [NormedSpace ℝ V] (Q : DataPath Y V) (a : V) {β : (Q.datum a).ZeroTerm}
      {v w : Y → Fin 3 → ℝ} {c : ℝ} {m : Y → Fin 3 → ℝ} {x : MonopoleFloer.Field Y}
      {t : (Q.datum a).Limit}, ρ₀ ≤ ρ → ((Q.datum a).line (.const ℝ β)).IsInvertible →
      AreOpposite e (Q.datum a).frame u (Q.datum a).field 0 0 →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w → 0 < c →
      (∀ y, c ≤ 1 + w y ⬝ᵥ v y) → (Q.datum a).IsLimitAt m (reverseField (fun _ => x) 0) t →
      ∃ s : MovedEnd (IntervalFunctions g Z.α Z.β)
          (Completion (SmoothSection (Q.datum a).pairs)), s.start = β - t.term ∧
        (∀ r : unitInterval, IsPairOperator he u
          (fun V => (Q.datum a).oppositePath 1 (turnBack (fun _ => v) w r V))
          (oppositeOperator ((Q.datum a).green β)) (.const ℝ (s.terms r)) (fun _ y => imQ (x.1 y))
            fun _ => x.2) ∧
        (X.turned l).IsStaticEnd he u Z f η ρ (fun y => imQ (x.1 y)) x.2
          (fun V => (Q.datum a).oppositePath 1 (turnBack (fun _ => v) w 1 V))
          (oppositeOperator ((Q.datum a).green β)) s.toCoupledEnd ∧
        ∀ r, (greenOperator (oppositeOperator ((Q.datum a).green β))
          (.const ℝ (s.terms r))).IsInvertible := by
  borelize Y
  refine (hX.exists_isStaticEnd_of_isPairOperator hs hXZ hS hf hη).elim fun ρ₀ h1 => ⟨max ρ₀ 1,
    fun {ρ V _ _} Q a {β v w c m x t} hρ hβ ho hv hw hc hvw ht => ?_⟩
  have hx : IsSmoothField x := by
    obtain ⟨-, hx, -⟩ := ht
    exact ⟨(neg_neg x.1 : - -x.1 = x.1) ▸ hx.1.neg, hx.2⟩
  have h2 (j : Fin g) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
      X.m j (s, t) = 0 ∧ X.c j (s, t) = 0 := by
    obtain ⟨D, m', c', h2⟩ := hX.exists_isSlowWall
    exact ((h2 j).1.isThinWall t).page hs
  have h3 (j : Fin g) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : η j s = 1 := hη.eq_one
    ⟨by linarith [(Z.le j).1, (hX.hasBarriers.left j).2.2.2, hs.1],
      by linarith [(Z.le j).2, (hX.hasBarriers.right j).1, hs.2]⟩
  have h4 (s : ℝ) (V : ℝ → Y → SpinorPair) (hV : IsTestField univ V) : IsTestField univ
      (pathHessian he u s (fun _ y => imQ (x.1 y)) (fun _ => x.2) V) :=
    hV.pathHessian hX.isCurveSetting.contMDiff_field hX.isCurveSetting.field_ne_zero
      (imQCLM.contMDiff.comp (hx.1.comp contMDiff_snd)) (hx.2.comp contMDiff_snd) s
  have h5 (b : ℂ → EuclideanSpace ℂ (Fin g)) (hb : IsStripTest Z.α Z.β b) :
      IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 b)) :=
    hX.isTestField_mode_cutStrip Z.r_pos hf one_half_pos hη contDiff_const
      (hXZ ▸ disjoint_empty _) ((le_max_right _ _).trans hρ) hb
  have h6 := const_mem_gaugeGroup (Y := Y) norm_one
  have h7 : ∃ s, s.β₂ = β - t.term ∧ X.IsStaticEnd he u Z f η ρ (fun y => imQ (x.1 y)) x.2
      ((Q.datum a).oppositePath 1) (oppositeOperator ((Q.datum a).green β)) s :=
    ((Q.datum a).exists_coeFn_oppositePath h6).elim fun ι₀ h => h1 ((le_max_left _ _).trans hρ)
      (fun V W hV hW => SliceDatum.inner_oppositePath (he := he) h6 ho hV hW) h.1 h.2
        (ht.isPairOperator rfl ho hβ)
  have h8 := exists_isUnitaryPath_const hβ hv hw hc hvw
  have h9 := t.isInvertible_opposite hβ
  exact h7.elim fun s h => h8.elim fun k hk => h.1 ▸ h.2.exists_movedEnd (h.1 ▸ h9) hk.1 hk.2 h4 h5
    hl hα hβ1 h2 h3

end SeibergWitten.VortexSurface.WideCurve
