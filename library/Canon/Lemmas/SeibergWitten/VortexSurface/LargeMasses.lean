/-
Large masses of the linearised equations at pairs with large spinors, along a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ChangedCouplings
import Canon.Lemmas.MonopoleFloer.Levels.Line
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveOperators

/-!
# Large masses along a path of data

Where the spinor of a pair is large and nearly parallel, the linearised monopole equations at this
pair have a large mass.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_hasLargeMass`: **one bound for a path of
  data**, and for all ways through other data on which the data are those of the path.
-/

open Manifold MonopoleFloer SeibergWitten SeibergWitten.VortexSurface Set
open scoped ContDiff Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- **The mass at a pair** whose spinor is large and nearly parallel, for data `Q` which agree with
those of the path `P` along a way. -/
theorem exists_forall_hasLargeMass (P : DataPath Y)
    (hP : ∀ y, P.direction y ⬝ᵥ P.direction y = 1) {S : Set ℝ} (hS : IsCompact S) {θ : C(Y, ℝ)}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {Q : DataPath Y V} {γ : W → V} {ψ : W → ℝ}
      (hγ : ContDiff ℝ ∞ γ) (hψ : ContDiff ℝ ∞ ψ), Q.comp hγ = P.comp hψ → ∀ {w : W}, ψ w ∈ S →
      ∀ {β : (Q.datum (γ w)).ZeroTerm}, ((Q.datum (γ w)).line (.const ℝ β)).IsInvertible →
      ∀ {x : MonopoleFloer.Field Y} (hx : IsSmoothField x), (∀ y ∈ tsupport θ, ‖x.2 y‖ ≤ K * ρ ∧
        c * ρ ^ 2 + ∑ k, ‖spinorDeriv (Q.isLocalFrameOn (γ w)) (Q.datum (γ w)).field
          (fun _ y => imQ (x.1 y)) (fun _ => x.2) 0 y (unit k)‖ ≤ ‖x.2 y‖ ^ 2) →
      Q.HasLargeMass θ (C / ρ) β (β - (Q.datum (γ w)).limitTerm hx) := by
  refine (P.exists_norm_functionTerm_green_le hP hS hθ K hc).imp fun C h1 =>
    h1.imp fun ρ₀ h1 ρ hρ V W _ _ _ _ Q γ ψ hγ hψ h w hw => ?_
  suffices h2 : ∀ R : DataPath Y W, R = P.comp hψ → ∀ {β : (R.datum w).ZeroTerm},
      ((R.datum w).line (.const ℝ β)).IsInvertible →
      ∀ {x : MonopoleFloer.Field Y} (hx : IsSmoothField x), (∀ y ∈ tsupport θ, ‖x.2 y‖ ≤ K * ρ ∧
        c * ρ ^ 2 + ∑ k, ‖spinorDeriv (R.isLocalFrameOn w) (R.datum w).field
          (fun _ y => imQ (x.1 y)) (fun _ => x.2) 0 y (unit k)‖ ≤ ‖x.2 y‖ ^ 2) →
      R.HasLargeMass θ (C / ρ) β (β - (R.datum w).limitTerm hx) from
        fun {β} => h2 (Q.comp hγ) h (β := β)
  rintro _ rfl
  exact h1 ρ hρ (ψ w) hw

end FurtherProofs.MonopoleKnot.DataPath
