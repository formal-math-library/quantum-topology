/-
Explicit approximate solutions near the solutions along a solvable surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines
import Canon.Lemmas.SeibergWitten.VortexEnd.LinePairs

/-!
# The explicit pairs near solutions along solvable surfaces

The solutions of the Seiberg-Witten equations along a solvable surface are found near explicit
pairs. These pairs come to rest, and there they are the pairs of the generators at the ends.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.LineStart`: the explicit pairs.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.eventually_perturbation_eq`: the
  perturbation at the ends.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.eventually_exists_isMovingStart`: the
  pairs at early times.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

namespace AlignedField.SolvableSurface

/-- **The perturbation at the ends** is that of the limits of the moving field. -/
theorem eventually_perturbation_eq (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) {τ : ℝ}
    (hτ : 0 < τ) : ∀ᶠ ρ in atTop, R.perturbation (ρ ^ 2) (-ρ ^ τ) = ρ ^ 2 • G₁.field ∧
      R.perturbation (ρ ^ 2) (ρ ^ τ) = ρ ^ 2 • G₂.field := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 hτ).bound (c := 1 / 8) (by norm_num),
    (tendsto_rpow_atTop hτ).eventually_ge_atTop 2, eventually_gt_atTop 0] with ρ h1 h2 hρ
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _)] at h1
  have h3 : Real.log (ρ ^ 2) ^ 2 + 1 ≤ ρ ^ τ := by
    rw [Real.log_pow]
    push_cast
    linarith
  have h4 := stoppedField_of_le (F := R.field) (G := G₁) (G' := G₂) (sq_nonneg _) h3
  exact ⟨congrArg (ρ ^ 2 • ·) h4.1, congrArg (ρ ^ 2 • ·) h4.2⟩

variable [T2Space M] [CompactSpace M] (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)

/-- The explicit pairs near the solutions `z` along the surface. -/
abbrev LineStart (f : ℂ → ℝ) (ε : ℝ) (x₁ x₂ : ℝ → MonopoleFloer.Field M)
    (z : ℝ → ℝ → MonopoleFloer.Field M) : Type _ :=
  R.still.LineStart f ε R.unit R.length (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
    (fun _ => m) (fun _ => F.short.rotation 0) (fun _ _ _ => 0) (fun _ => R.sheet) R.σ R.weight
    R.test R.perturbation x₁ x₂ z

variable {R}

/-- **The pairs at early times** are explicit pairs for the field at this end, and the solution at
this end is near them. -/
theorem eventually_exists_isMovingStart {f : ℂ → ℝ} {ε₀ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M}
    {z : ℝ → ℝ → MonopoleFloer.Field M} (s : R.LineStart f ε₀ x₁ x₂ z) : ∀ᶠ r in atTop,
    ∃ (v n' : M → Fin 3 → ℝ) (A' φ : M → ℍ[ℝ]) (V : M → SpinorPair),
      IsMovingStart he u (fun _ => r • G₁.field) (fun _ => v) (fun _ => n') s.K s.τ √r
        (fun _ _ => 1) ![] (fun _ => A') (fun _ => φ) ∧
      IsNearbyEnd e (1 / 16) √r A' φ V (x₁ r) := by
  have hsq : Tendsto (fun r : ℝ => √r) atTop atTop := Real.tendsto_sqrt_atTop
  filter_upwards [hsq.eventually s.eventually_isNearbyEnd,
    hsq.eventually (R.eventually_perturbation_eq s.τ_pos), hsq.eventually_ge_atTop 1,
    eventually_ge_atTop 0] with r h1 ⟨h2, _⟩ hρ hr
  obtain ⟨-, h3, h4⟩ := h1 _ (.inl rfl)
  rw [Real.sq_sqrt hr] at h2 h3 h4
  refine ⟨_, _, _, _, _, h2 ▸ h3, { h4 with
    norm_le := fun y => (h4.norm_le y).trans
      (Real.rpow_le_rpow_of_exponent_le hρ (by linarith [s.τ'_le]))
    windowMean_le := h4.windowMean_le.trans
      (Real.rpow_le_rpow_of_exponent_le hρ (by linarith [s.τ'_le])) }⟩

end AlignedField.SolvableSurface

end SeibergWitten.HeegaardPlug
