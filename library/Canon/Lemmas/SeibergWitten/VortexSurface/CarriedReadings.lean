/-
Readings of variations and couplings of curves in the frames to which an isometry carries them.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitPath
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations

/-!
# Carried readings and static limits

Variations of pairs are read as paths of values, in any gauge. An isometry between two frames of a
three-manifold may carry the readings in one frame to those in the other one. Then this is so in all
gauges, if the gauge in the second frame has the phase of the isometry. The static limits of coupled
operators at a curve and at the carried curve are nearly the same.

## Main results

* `SeibergWitten.VortexSurface.oppositePath_turnBack_gauge`: turned variations in a gauge.
* `SeibergWitten.VortexSurface.FrameTurn.Carries.pair_gaugePair`: carried variations in a gauge.
* `SeibergWitten.VortexSurface.FrameTurn.Carries.compLpL_eq`: **readings in other gauges.**
* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_norm_static_sub_le`: **static limits.**
-/

open Complex FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace
open private oppositePath_mul from Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitPath

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Datum

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
include ho

/-- Turned variations in another gauge. -/
theorem oppositePath_turnBack_gauge (γ : D.Slice → ℂ) (v : ℝ → D.Slice → Fin 3 → ℝ)
    (w : D.Slice → Fin 3 → ℝ) (r : ℝ) (V : ℝ → D.Slice → SpinorPair) :
    D.oppositePath γ (turnBack v w r V) = D.oppositePath 1
      (turnBack v w r fun t y => gaugePair (direction he u y) (γ y) (V t y)) := by
  have h1 := oppositePath_mul (he := he) ho 1 γ (turnBack v w r V)
  simp only [Pi.one_apply, mul_one] at h1
  exact h1

end Datum

section Pair

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {T : FrameTurn Y}

/-- Variations in another gauge, in the frame to which an isometry with a phase carries them. -/
theorem FrameTurn.Carries.pair_gaugePair (hT : T.Carries he u he' u') (hu0' : ∀ y, u' y ≠ 0)
    (θ : Y → ℝ) (b : Y → Fin 3 → ℝ) (γ : Y → ℂ) (V : ℝ → Y → SpinorPair) :
    let T' : FrameTurn Y := { T with
      unit := fun y => spinorSMul (direction he' u' y) (exp (θ y * I)) (T.unit y)
      base := b }
    T.pair (fun t y => gaugePair (direction he u y) (γ y) (V t y)) = fun t y =>
      gaugePair (direction he' u' y) (γ (T.map y) * exp (-(θ y * I))) (T'.pair V t y) := by
  intro T'
  funext t y
  refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
  have h1 (p : ℍ[ℝ]) : T'.turn y p = spinorSMul (direction he' u' y) (exp (θ y * I)) (T.turn y p) :=
    (mul_assoc _ _ _).symm
  have h2 (c : ℂ) (p : ℍ[ℝ]) : T.turn y (spinorSMul (direction he u (T.map y)) c p) =
      spinorSMul (direction he' u' y) c (T.turn y p) := by
    have h3 (r : ℝ) : (r : ℍ[ℝ]) = r • 1 := by ext <;> simp
    simp only [spinorSMul, mul_sub, map_sub, mul_smul_comm, map_smul, hT.turn_mul_direction, h3,
      mul_one]
  have h3 (p : ℍ[ℝ]) : spinorSMul (direction he' u' y) (γ (T.map y) * exp (-(θ y * I)))
      (T'.turn y p) = spinorSMul (direction he' u' y) (γ (T.map y)) (T.turn y p) := by
    rw [h1, spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he' u' (hu0' y)), mul_left_comm,
      ← exp_add, add_neg_cancel, exp_zero, mul_one]
  exact (h2 _ _).trans (h3 _).symm

/-- **Readings of variations** in two frames are carried to each other in other gauges, too. -/
theorem FrameTurn.Carries.compLpL_eq (hT : T.Carries he u he' u')
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hu0' : ∀ x, u' x ≠ 0)
    (θ : Y → ℝ) (b : Y → Fin 3 → ℝ) {γ : Y → ℂ} (hγ : γ ∈ gaugeGroup Y) {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {ι κ : (ℝ → Y → SpinorPair) → SquarePaths H} {ι' κ' : (ℝ → Y → SpinorPair) → SquarePaths H'}
    {L : H →L[ℝ] H'}
    (hκ : ∀ V, κ V = ι fun t y => gaugePair (direction he u y) (γ y) (V t y))
    (hκ' : ∀ V, κ' V = ι' fun t y =>
      gaugePair (direction he' u' y) (γ (T.map y) * exp (-(θ y * I))) (V t y))
    (hL : ∀ V, IsTestField univ V → L.compLpL 2 volume (ι V) = ι' (T.pair V))
    {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
    let T' : FrameTurn Y := { T with
      unit := fun y => spinorSMul (direction he' u' y) (exp (θ y * I)) (T.unit y)
      base := b }
    L.compLpL 2 volume (κ V) = κ' (T'.pair V) := by
  intro T'
  rw [hκ, hκ', ← hT.pair_gaugePair hu0' θ b γ V]
  exact hL _ (hV.gaugePair (c := fun p => γ p.2) hu hu0 (hγ.1.comp contMDiff_snd) fun p => hγ.2 p.2)

end Pair

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {T : FrameTurn Y} {g : ℕ} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
  {X : WideCurve Y g}

/-- **Static limits of coupled operators** at a curve and at the carried curve. -/
theorem FrameTurn.Carries.exists_norm_static_sub_le {Z : StripSize g} (hT : T.Carries he u he' u')
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hXZ : X.Z = ∅) {d : ℝ}
    (hd : 0 < d) (hdX : 2 * d ≤ X.d)
    (hX' : (T.curve { X with d := d }).IsWide he' u' Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η) : ∃ C ρ₀ : ℝ,
    ∀ {ρ : ℝ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'}
      {R : PathOperator H} {R' : PathOperator H'} {A φ A' φ' : Y → ℍ[ℝ]} {L : H →L[ℝ] H'}
      {b : H →L[ℝ] H} {b' : H' →L[ℝ] H'} {n m : IntervalFunctions g Z.α Z.β →L[ℝ] H}
      {n' m' : IntervalFunctions g Z.α Z.β →L[ℝ] H'}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι' V, ι' W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e'))) →
      (∀ V, IsTestField univ V → L.compLpL 2 volume (ι V) = ι' (T.pair V)) →
      IsPairOperator he u ι R (.const ℝ b) (fun _ => A) (fun _ => φ) →
      X.IsNearCoupling he u Z f η 1 0 ρ (fun _ => A) (fun _ => φ) ι
        (n.compLpL 2 volume) (m.compLpL 2 volume) →
      IsPairOperator he' u' ι' R' (.const ℝ b') (fun _ => A') (fun _ => φ') →
      (T.curve { X with d := d }).IsNearCoupling he' u' Z f η 1 0 ρ (fun _ => A') (fun _ => φ') ι'
        (n'.compLpL 2 volume) (m'.compLpL 2 volume) →
      ‖n' - L ∘L n‖ ≤ C / ρ ∧ ‖m' - L ∘L m‖ ≤ C / ρ := by
  have h0 : Disjoint (tsupport (1 : ℂ → ℝ)) X.Z := hXZ ▸ disjoint_bot_right
  have h2 (z : ℂ) : (1 : ℂ → ℝ) z ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨C, ρ₀, h1⟩ := hT.exists_norm_coupling_sub_le hα hβ hX hd hdX hX' hf hη (τ := 1)
    (contDiff_const (c := (1 : ℝ))) h2 h0
  exact ⟨C, ρ₀, fun hρ hι hι' hL hs hn hs' hn' => h1 hρ hι hι'
    (hs.dense_testFields hι) (hs'.dense_testFields hι') hL hn hn'⟩

end SeibergWitten.VortexSurface
