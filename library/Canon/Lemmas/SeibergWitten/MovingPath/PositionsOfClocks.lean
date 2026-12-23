/-
The zeros of two solutions with the same clocks, near a surface.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ClockOfDisplacement
import Canon.Lemmas.SeibergWitten.MovingPath.SurfacePositions

/-!
# Solutions with the same clocks

The zeros of one solution are near a surface. If a second solution has the same clocks, and if the
surface cannot move for given values of the clocks, then its zeros are also near the surface.

## Main result

* `SeibergWitten.MovingPath.IsSteadySurface.eventually_isNearOver_of_clock`
-/

open Complex Filter Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {ι : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {d : ℝ → Y → Fin 3 → ℝ} {S : Set (ℝ × Y)}
  {O : Set Y} {z : ι → ℕ → ℝ → MonopoleFloer.Field Y} (hr : Tendsto r atTop atTop)
  (hz : HaveBoundsOver he u r W d O z)

include hdir hn hκ hr hz

/-- **The positions of the zeros** of two solutions with the same clocks: if the zeros of one of
them are near the surface, so are those of the other. -/
theorem IsSteadySurface.eventually_isNearOver_of_clock {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y}
    (hS : IsSteadySurface he d S O d' L) {i j : ι} (hi : CountsOneOver he u r W d S O (z i))
    (hj : CountsOneOver he u r W d S O (z j)) (h0 : ∀ A, IsCompact A → A ⊆ O → ∀ η > 0,
      ∀ᶠ n in atTop, IsNearOver κ A (η / √(r n)) (zeroSet he u (W n) (z i n)) S ∧
        IsNearOver κ A η (zeroSet he u (W n) (z j n)) S)
    {A₀ : Set Y} (hA₀ : IsCompact A₀) (hA₀O : A₀ ⊆ O) {C : ℝ}
    (h1 : ∀ A, IsCompact A → A ⊆ O → ∀ η > 0, ∃ H₀ > 0, ∀ᶠ n in atTop, ∀ H, 0 ≤ H → H ≤ H₀ →
      IsNearOver κ A₀ H (zeroSet he u (W n) (z j n)) S →
        IsNearOver κ A (C * H + η / √(r n)) (zeroSet he u (W n) (z j n)) S)
    {m : ℕ} {b : Fin m → ℝ → ℝ} {η : Fin m → Y → Fin 3 → ℝ} {K : ℝ} {Ψ : Fin m → ℂ × ℂ → ℝ × Y}
    {J : Fin m → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hb : ∀ k, ContDiff ℝ ∞ (b k) ∧ HasCompactSupport (b k) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η k) ∧ tsupport (b k) ×ˢ tsupport (η k) ⊆ Ψ k '' ball 0 1)
    (hΨ : ∀ k, IsAxisChart he d K S (Ψ k) (J k) ∧
      (∀ p ∈ ball (0 : ℂ × ℂ) 2, (Ψ k p).2 ∈ O ∧ ∀ x, ‖J k p x - I • x‖ ≤ ‖x‖ / 16) ∧
      ∀ᶠ n in atTop, ∃ q, IsUnitSection he u (W n) (Ψ k) q)
    (hclock : ∀ k, ∀ᶠ n in atTop,
      curvatureMean he u (b k) (η k) (z i n) = curvatureMean he u (b k) (η k) (z j n))
    (h2 : ∀ ς V, (∃ M, ∀ p, ‖V p‖ ≤ M) →
      IsNormalSolutionOver he (fun _ => d' ς) (univ ×ˢ L ς) O V →
        IsTangentOver he (fun _ => d' ς) (univ ×ˢ L ς) O V)
    (h3 : ∀ V, (∃ M, ∀ p, ‖V p‖ ≤ M) → IsNormalSolutionOver he d S O V →
      (∀ k, clockVariation he d (b k) (η k) (Ψ k) V = 0) → IsTangentOver he d S O V)
    {A : Set Y} (hA : IsCompact A) (hAO : A ⊆ O) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
      IsNearOver κ A (ε / √(r n)) (zeroSet he u (W n) (z j n)) S := by
  refine hS.eventually_isNearOver hdir hn hκ hr hz j hj hA₀ hA₀O
    (fun η hη => (h0 A₀ hA₀ hA₀O η hη).mono fun _ h => h.2) h1 h2
    (fun φ δ V E hφ hδ hE hM hV => h3 V hM hV.isNormalSolutionOver fun k => ?_) hA hAO hε
  have hφ' := hφ.tendsto_atTop
  refine hV.clockVariation_eq_zero (r := fun n => r (φ n)) (W := fun n => W (φ n))
    (z := fun i n => z i (φ n)) (i := i) (j := j) hdir hn (hr.comp hφ') (fun A hA hAO => ?_)
    hκ (fun A K hA hAO => hφ'.eventually (hi A K hA hAO))
    (fun A K hA hAO => hφ'.eventually (hj A K hA hAO))
    (fun A hA hAO η hη => hφ'.eventually (h0 A hA hAO η hη)) hδ hE (hb k).1 (hb k).2.1 (hb k).2.2.1
    (hΨ k).1 (hΨ k).2.1 (hφ'.eventually (hΨ k).2.2) (hb k).2.2.2 (hφ'.eventually (hclock k))
  obtain ⟨κ', h⟩ := hz A hA hAO
  exact ⟨κ', hφ'.eventually h⟩

end SeibergWitten.MovingPath
