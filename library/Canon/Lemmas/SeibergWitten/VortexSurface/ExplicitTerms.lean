/-
Terms of order zero at static pairs in turned coordinates.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PairPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedStrips

/-!
# Terms at static pairs

The linearised Seiberg-Witten equations at a static pair are `1 + β R` in the coordinates of the
opposite frame.  Then this is so for each static pair, with another term, and also if the one-forms
are turned from one direction to another one.

## Main result

* `SeibergWitten.VortexSurface.IsPairOperator.exists_turnBack`: **terms in turned coordinates.**
-/

open FloerAnalysis (fibreMul)
open Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot Set
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum UniformSpace
open scoped BoundedContinuousFunction ContDiff Quaternion

open private exists_continuous_fieldTerm exists_oppositeTerm from
  Canon.Lemmas.SeibergWitten.VortexSurface.PairPaths
open private WideCurve.unitaryTerm_const from Canon.Lemmas.SeibergWitten.VortexSurface.TurnedStrips

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Static terms in turned coordinates. -/
private theorem IsPairOperator.turned_const {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ι ι' : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
    {β : H →L[ℝ] H} {A φ : ℝ → Y → ℍ[ℝ]} (h : IsPairOperator he u ι R (.const ℝ β) A φ)
    {k : (H →L[ℝ] H) × (H →L[ℝ] H)} (hk : IsTurn R (.const ℝ k.1) (.const ℝ k.2))
    (hk1 : ∀ t x, ‖(.const ℝ k.1 : ℝ →ᵇ H →L[ℝ] H) t x‖ = ‖x‖)
    (hι : ∀ V, IsTestField univ V → fibreMul volume 2 (.const ℝ k.1) (ι' V) = ι V)
    (hP : ∀ s V, IsTestField univ V → IsTestField univ (pathHessian he u s A φ V)) :
    IsPairOperator he u ι' R (.const ℝ (unitaryLimit k β)) A φ := by
  have h1 := h.turned hk hk1 hι hP
  rwa [WideCurve.unitaryTerm_const] at h1

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
  {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) {A φ A' φ' : D.Slice → ℍ[ℝ]}
  (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
  (hA' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A') (hφ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ')
include ho hg hA hφ hA' hφ'

/-- Each static pair has a term. -/
private theorem IsPairOperator.exists_const {R : PathOperator (Completion (SmoothSection D.pairs))}
    {β : D.ZeroTerm}
    (h : IsPairOperator he u (D.oppositePath g) R (.const ℝ β) (fun _ => A) fun _ => φ) :
    ∃ β', IsPairOperator he u (D.oppositePath g) R (.const ℝ β') (fun _ => A') fun _ => φ' := by
  obtain ⟨hu, hu0⟩ := contMDiff_of_areOpposite ho
  have hn := (contMDiff_direction he u hu hu0).continuous
  obtain ⟨L, hL, hL'⟩ := exists_continuous_fieldTerm
  obtain ⟨N, hN⟩ := exists_oppositeTerm hg
  let E : C(D.Slice, SpinorPair →L[ℝ] SpinorPair) :=
    ⟨fun y => L (direction he u y, A' y - A y, φ' y - φ y), hL.comp (hn.prodMk
      ((hA'.continuous.sub hA.continuous).prodMk (hφ'.continuous.sub hφ.continuous)))⟩
  refine ⟨β + N E, ?_⟩
  refine h.add (c := .const ℝ (N E)) (fun V V' => inner_oppositePath (he := he) hg ho) hu hu0
    (hA.comp contMDiff_snd) (hφ.comp contMDiff_snd) (fun V V' => oppositePath_add hg)
    (dense_oppositePath hg) (hA'.comp contMDiff_snd) (hφ'.comp contMDiff_snd) fun V hV => ?_
  have h1 := contMDiff_fieldTerm (he := he) hu hu0 (A := fun _ y => A' y - A y)
    (φ := fun _ y => φ' y - φ y) ((hA'.sub hA).comp contMDiff_snd)
    ((hφ'.sub hφ).comp contMDiff_snd) hV.1 1
  exact hN (E := .const ℝ E) hV
    (hV.of_eq_zero h1 fun t y h => by simp [VortexSurface.fieldTerm, h]) fun t y => hL' _ _ _ _

/-- **Each static pair has a term in the turned coordinates.** The one-forms are turned from `v` to
`w`. -/
theorem IsPairOperator.exists_turnBack {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
    {v w : D.Slice → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c)
    (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y) {γ : D.ZeroTerm}
    (h : IsPairOperator he u (D.oppositePath g) (oppositeOperator (D.green β)) (.const ℝ γ)
      (fun _ => A) fun _ => φ) (r : unitInterval) :
    ∃ γ', IsPairOperator he u (fun V => D.oppositePath g (turnBack (fun _ => v) w r V))
      (oppositeOperator (D.green β)) (.const ℝ γ') (fun _ => A') fun _ => φ' := by
  obtain ⟨hu, hu0⟩ := contMDiff_of_areOpposite ho
  refine (h.exists_const ho hg hA hφ hA' hφ').elim fun γ₁ h1 => ?_
  refine (exists_isUnitaryPath_turnBack hβ hw hc (.const D.isLocalFrameOn hv) (fun _ => hvw)
    (fun _ => tendsto_const_nhds) fun _ => tendsto_const_nhds).elim fun _ h2 => h2.elim fun _ h2 =>
      h2.elim fun k h2 => h2.elim fun _ h2 => ⟨unitaryLimit (k r) γ₁, ?_⟩
  exact h1.turned_const (h2.1.isTurnPath_atBot.isTurn r) (h2.1.limit_atBot.norm_apply r)
    (fun V hV => (h2.2 g hg r V hV).2.1) fun s V hV =>
      hV.pathHessian hu hu0 (hA'.comp contMDiff_snd) (hφ'.comp contMDiff_snd) s

end SeibergWitten.VortexSurface
