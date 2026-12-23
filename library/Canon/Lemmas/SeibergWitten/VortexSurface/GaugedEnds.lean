/-
Static limits in coordinates which a gauge transformation of the slice changes.
-/
import Canon.Lemmas.MonopoleFloer.Signs.CarriedTerms
import Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedStrips

/-!
# Static limits and gauge transformations

Variations of pairs are read as paths of values. A gauge transformation of the slice acts on the
values, and this is another way to read the variations. The linearised Seiberg-Witten equations at a
static pair are then given by the transformed term. So are the static limits of coupled operators.

## Main results

* `SeibergWitten.VortexSurface.IsPairOperator.of_carriesOpposite`: **the equations at a static
  pair** after a gauge transformation of the values.
* `SeibergWitten.VortexSurface.WideCurve.IsStaticEnd.of_carriesOpposite`: **static limits of coupled
  operators** after a gauge transformation of the values.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set UniformSpace
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open scoped BoundedContinuousFunction ContDiff Quaternion
open private unitaryTerm_const from Canon.Lemmas.SeibergWitten.VortexSurface.TurnedStrips

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Isometries

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {U V c b b' : H →L[ℝ] H} (hVU : V ∘L U = .id ℝ H)

include hVU in
private theorem fibreMul_const_compLpL (f : SquarePaths H) :
    fibreMul volume 2 (.const ℝ V) (U.compLpL 2 volume f) = f := by
  rw [fibreMul_const, compLpL_compLpL, hVU]
  exact Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL f)

variable [CompleteSpace H] (hV : ∀ x, ‖V x‖ = ‖x‖) (hb : V ∘L b' = c + b ∘L V)
include hV

private theorem adjoint_comp_comp (n : H →L[ℝ] H) : adjoint V ∘L V ∘L n = n :=
  congrArg (· ∘L n) (V.norm_map_iff_adjoint_comp_self.1 hV)

include hb in
private theorem unitaryLimit_eq : unitaryLimit (V, c) b = b' :=
  (congrArg (adjoint V ∘L ·) hb.symm).trans (adjoint_comp_comp hV b')

include hVU in
private theorem adjoint_eq : adjoint V = U := by
  have h := adjoint_comp_comp hV U
  rwa [hVU, ContinuousLinearMap.comp_id] at h

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {ι ι' : (ℝ → Y → SpinorPair) → SquarePaths H}
  (hc : IsTurn R (.const ℝ V) (.const ℝ c))
  (hι : ∀ W, IsTestField univ W → ι' W = U.compLpL 2 volume (ι W)) {A φ : Y → ℍ[ℝ]}
  (hP : ∀ s W, IsTestField univ W →
    IsTestField univ (pathHessian he u s (fun _ => A) (fun _ => φ) W))
include hVU hc hι hP

include hb in
/-- Equations after an isometry of the values. -/
private theorem isPairOperator_of_isometry
    (h : IsPairOperator he u ι R (.const ℝ b) (fun _ => A) fun _ => φ) :
    IsPairOperator he u ι' R (.const ℝ b') (fun _ => A) fun _ => φ := by
  have h1 := h.turned (ι' := ι') hc (fun _ => hV)
    (fun W hW => hι W hW ▸ fibreMul_const_compLpL hVU (ι W)) hP
  rwa [unitaryTerm_const (V, c), unitaryLimit_eq hV hb] at h1

/-- Static limits after an isometry of the values. -/
private theorem isStaticEnd_of_isometry [MeasurableSpace Y] [BorelSpace Y] {g : ℕ} {Z : StripSize g}
    {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {ρ : ℝ} {X : WideCurve Y g}
    {s s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 a)))
    (hs : s'.β₁ = s.β₁) (hb : V ∘L s'.β₂ = c + s.β₂ ∘L V) (hn : s'.n = U ∘L s.n)
    (hn' : s'.n' = U ∘L s.n') (h : X.IsStaticEnd he u Z f η ρ A φ ι R s) :
    X.IsStaticEnd he u Z f η ρ A φ ι' R s' := by
  have h1 : s.turned (V, c) = s' := by
    obtain ⟨_, _, _, _⟩ := s'
    obtain rfl := hs
    obtain rfl := hn
    obtain rfl := hn'
    exact congr (congr (congrArg _ (unitaryLimit_eq hV hb))
      (congrArg (· ∘L s.n) (adjoint_eq hVU hV))) (congrArg (· ∘L s.n') (adjoint_eq hVU hV))
  exact h1 ▸ h.of_isTurn (k := (V, c)) hc hV
    (fun W hW => hι W hW ▸ fibreMul_const_compLpL hVU (ι W)) hP hM

end Isometries

variable {D : SliceDatum}

private theorem turnValues_inv_comp (k : D.turns) :
    turnValues k⁻¹ ∘L turnValues k = .id ℝ (Completion (SmoothSection D.pairs)) :=
  ContinuousLinearMap.ext fun x => by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_id
    | ih v =>
      refine (congrArg (turnValues k⁻¹) (completionCongr_coe (D.turnSection k) v)).trans
        ((completionCongr_coe (D.turnSection k⁻¹) _).trans (congrArg _ ?_))
      have h := DFunLike.congr_fun (map_mul D.turnSection k⁻¹ k) v
      rw [inv_mul_cancel, map_one] at h
      exact h.symm

variable {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
  {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) D.Slice))) (hu0 : ∀ x, u x ≠ 0)
  {A φ : D.Slice → ℍ[ℝ]} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A)
  (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
  {ι ι' : (ℝ → D.Slice → SpinorPair) → SquarePaths (Completion (SmoothSection D.pairs))}
  {k : D.turns} (hι : ∀ V, IsTestField univ V → ι' V = (turnValues k).compLpL 2 volume (ι V))
include hβ hu hu0 hA hφ hι

/-- **The equations at a static pair after a gauge transformation of the values.** -/
theorem IsPairOperator.of_carriesOpposite {b b' : D.ZeroTerm}
    (h : IsPairOperator he u ι (oppositeOperator (D.green β)) (.const ℝ b) (fun _ => A) fun _ => φ)
    (hb : CarriesOpposite β k b b') :
    IsPairOperator he u ι' (oppositeOperator (D.green β)) (.const ℝ b') (fun _ => A) fun _ => φ :=
  isPairOperator_of_isometry (H := Completion (SmoothSection D.pairs)) (turnValues_inv_comp k)
    (completionCongr (D.turnSection k⁻¹)).norm_map hb.inv (isTurn_opposite hβ k⁻¹) hι
    (fun s _ hV => hV.pathHessian hu hu0 (hA.comp contMDiff_snd) (hφ.comp contMDiff_snd) s) h

/-- **Static limits of coupled operators after a gauge transformation of the values.** -/
theorem WideCurve.IsStaticEnd.of_carriesOpposite {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
    {η : Fin g → ℝ → ℝ} {ρ : ℝ} {X : WideCurve D.Slice g}
    {s s' : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    (h : X.IsStaticEnd he u Z f η ρ A φ ι (oppositeOperator (D.green β)) s)
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 a)))
    (hs : s'.β₁ = s.β₁) (hb : CarriesOpposite β k s.β₂ s'.β₂) (hn : s'.n = turnValues k ∘L s.n)
    (hn' : s'.n' = turnValues k ∘L s.n') :
    X.IsStaticEnd he u Z f η ρ A φ ι' (oppositeOperator (D.green β)) s' :=
  isStaticEnd_of_isometry (H := Completion (SmoothSection D.pairs)) (turnValues_inv_comp k)
    (completionCongr (D.turnSection k⁻¹)).norm_map (isTurn_opposite hβ k⁻¹) hι
    (fun s _ hV => hV.pathHessian hu hu0 (hA.comp contMDiff_snd) (hφ.comp contMDiff_snd) s) hM hs
    hb.inv hn hn' h

end SeibergWitten.VortexSurface
