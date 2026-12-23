/-
The opposite equations along a static curve are coupled to its strip.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DataPath
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeValues
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticCouplings

/-!
# Couplings of the opposite equations along a static curve

Let a holomorphic curve and its wide strip not move. We take any data on the three-manifold whose
frame is opposite to that of the curve, and any smooth static pair. Then the opposite operator of
the data is coupled to the functions on the strip, without errors.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_isStaticEnd_oppositeOperator`
-/

open FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum SeibergWitten.VortexLine
open Set UniformSpace
open scoped ContDiff Quaternion

open private contMDiff_turnPath isTestField_turnBack from
  Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Turned static variations are smooth. -/
private theorem contMDiff_formMul_turnPath {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {v w : Y → Fin 3 → ℝ}
    (h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => turnPath (v y) (w y) 1) {V : Y → SpinorPair}
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y =>
      formMul (star (turnPath (v y) (w y) 1)) (V y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
    ((contDiff_mul.comp_contMDiff (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV).prodMk_space
      (starQuaternionCLM.contMDiff.comp h))).prodMk_space
        ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV))

section Datum

variable {D : SliceDatum} {v w : D.Slice → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w)
include hv hw

/-- Paths of turned variations have values at each time. -/
private theorem exists_coeFn_turnBack {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : (ℝ → D.Slice → SpinorPair) → SquarePaths H} {ι₀ : (D.Slice → SpinorPair) → H}
    (h : (∀ V, IsTestField univ V → ι V =ᵐ[volume] fun t => ι₀ (V t)) ∧
      ∀ (x : ℝ) (V : D.Slice → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
        ι₀ (x • V) = x • ι₀ V) (hvw : ∀ y, 0 < 1 + w y ⬝ᵥ v y) :
    ∃ ι₁ : (D.Slice → SpinorPair) → H,
      (∀ V, IsTestField univ V → ι (turnBack (fun _ => v) w 1 V) =ᵐ[volume] fun t => ι₁ (V t)) ∧
        ∀ (x : ℝ) (V : D.Slice → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
          ι₁ (x • V) = x • ι₁ V := by
  have h1 := (contMDiff_turnPath (v := fun _ => v) (hv.comp contMDiff_snd) hw fun _ => hvw).comp
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  refine ⟨fun V => ι₀ fun y => formMul (star (turnPath (v y) (w y) 1)) (V y), fun V hV => h.1 _
    (isTestField_turnBack (v := fun _ => v) (hv.comp contMDiff_snd) hw (fun _ => hvw) hV),
      fun x V hV => ?_⟩
  exact (congrArg ι₀ (funext fun y => map_smul _ x (V y))).trans
    (h.2 x _ (contMDiff_formMul_turnPath h1 hV))

/-- Each static pair has a term in turned coordinates. -/
private theorem exists_isPairOperator_turnBack {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice)
    {a : MonopoleFloer.Field D.Slice} (ha : D.perturbation = fun _ => a) {β : D.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible)
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
    {A φ : D.Slice → ℍ[ℝ]} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) {c : ℝ} (hc : 0 < c) (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y) :
    ∃ β', IsPairOperator he u (fun V => D.oppositePath γ (turnBack (fun _ => v) w 1 V))
      (oppositeOperator (D.green β)) (.const ℝ β') (fun _ => A) fun _ => φ := by
  let z : MonopoleFloer.Field D.Slice := (fun _ => 0, fun _ => 0)
  have hz : IsSmoothField z := ⟨contMDiff_const, contMDiff_const⟩
  have h1 : IsSmoothField (gaugeField D.isLocalFrameOn D.field γ (oppositeField z)) :=
    isSmoothField_gaugeField (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
      D.field_ne_zero) hγ ⟨hz.1.neg, hz.2⟩
  have h2 := isPairOperator_opposite (he := he) hγ ho (z := fun _ => z)
    ⟨contMDiff_const, contMDiff_const⟩ ⟨h1.1.comp contMDiff_snd, h1.2.comp contMDiff_snd⟩ ha hβ
    (b := .const ℝ (β - D.limitTerm h1)) fun _ => rfl
  exact IsPairOperator.exists_turnBack ho hγ (A := fun _ => imQ 0) (φ := fun _ => 0) contMDiff_const
    contMDiff_const hA hφ hβ hv hw hc hvw h2 1

end Datum

namespace WideCurve

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {X : WideCurve Y g}

/-- **The opposite operators of all data** are coupled to the strip of a curve that does not move,
at all late scales and at all smooth static pairs. The one-forms are turned from `v` to `w`. -/
theorem IsWide.exists_isStaticEnd_oppositeOperator {Z : StripSize g}
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs : X.IsStatic Z.c)
    (hXZ : X.Z = ∅) (hS : ∀ t, X.stripTerm Z t = X.stripTerm Z 0) (hf : IsProfile (1 / 2) f)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) :
    ∃ ρ₀ : ℝ, ∀ {ρ : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)
      (a : V), let D := P.datum a
      ∀ {β : D.ZeroTerm} {γ : Y → ℂ} {v w : Y → Fin 3 → ℝ} {c : ℝ} {A φ : Y → ℍ[ℝ]}, ρ₀ ≤ ρ →
        (D.line (.const ℝ β)).IsInvertible → AreOpposite e D.frame u D.field 0 0 →
        γ ∈ gaugeGroup Y → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v →
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w → 0 < c → (∀ y, c ≤ 1 + w y ⬝ᵥ v y) →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
        ∃ s : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs)),
          X.IsStaticEnd he u Z f η ρ A φ
            (fun V => D.oppositePath γ (turnBack (fun _ => v) w 1 V))
            (oppositeOperator (D.green β)) s := by
  obtain ⟨ρ₀, h1⟩ := hX.exists_isStaticEnd_of_isPairOperator hs hXZ hS hf hη
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  refine ⟨ρ₀, fun {ρ V _ _} P a => ?_⟩
  intro D β γ v w c A φ hρ hβ ho hγ hv hw hc hvw hA hφ
  have h2 (y : Y) : 0 < 1 + w y ⬝ᵥ v y := hc.trans_le (hvw y)
  obtain ⟨ι₀, h3, h4⟩ : ∃ ι₀ : (Y → SpinorPair) → Completion (SmoothSection D.pairs), _ :=
    (exists_coeFn_oppositePath hγ).elim fun _ h => exists_coeFn_turnBack (D := D) hv hw h h2
  obtain ⟨β', h5⟩ := exists_isPairOperator_turnBack (D := D) hv hw hγ (a := (P.form a, 0)) rfl hβ ho
    (he := he) hA hφ hc hvw
  have h6 : IsTurned D γ 0 (fun _ => v) w :=
    ⟨hγ, contMDiff_const, hv.comp contMDiff_snd, hw, fun _ => h2, fun h => absurd rfl h⟩
  obtain ⟨s, -, hs⟩ := h1 hρ (fun V W hV hW => h6.inner_oppositePath he ho hV hW) h3 h4 h5
  exact ⟨s, hs⟩

end WideCurve

end SeibergWitten.VortexSurface
