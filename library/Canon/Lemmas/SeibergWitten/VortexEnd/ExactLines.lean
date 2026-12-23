/-
Exact solutions of the Seiberg-Witten equations near surfaces.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.NearLimit
import Canon.Lemmas.SeibergWitten.VortexEnd.MovingSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.Columns
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.PathColumns
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroLimit

/-!
# Exact solutions near surfaces

For large perturbations of the Seiberg-Witten equations there are solutions near a given surface. We
collect the properties that they have in common.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.AreLines`: these solutions.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- For large `r` the path `z r` is an exact solution for the perturbation `w r`, with the ends
`x r` and `y r`. Its energy is at most a multiple of `r`, and its zeros tend to the set `Z₀`. Off
the zeros of the field and the cores of the tubes they are very near the surface `Z`. The clocks
control its linearised equation, which has at least as many solutions as there are clocks, and near
it there is no other solution with the same values of the clocks. -/
structure StillSet.AreLines {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {n : ℕ} (N : StillSet he u J)
    (v : ℝ → Y → Fin 3 → ℝ) (T : ι → VortexLine.LinearTube e) (V : Set Y) (Z Z₀ : Set (ℝ × Y))
    (b : Fin n → ℝ → ℝ) (η : Fin n → Y → Fin 3 → ℝ) (w : ℝ → ℝ → Y → Fin 3 → ℝ)
    (x y : ℝ → MonopoleFloer.Field Y) (z : ℝ → ℝ → MonopoleFloer.Field Y) : Prop where
  eventually_isMovingLine : ∀ᶠ r in atTop,
    HasMonopoleEnds he u (w r) (x r) (y r) ∧ IsMovingLine he u (w r) (x r) (y r) (z r)
  eventually_isRigidWith : ∀ᶠ r in atTop,
    IsRigidWith he u (fun i => clockField he (b i) (η i)) (z r)
  eventually_hasColumns : ∀ᶠ r in atTop,
    HasColumns he u n (fun t q => imQ ((z r t).1 q)) fun t => (z r t).2
  exists_hasZeroLimit : ∃ E, ∀ s : ℝ → Y → ℍ[ℝ], HasBoundedDerivs e s →
    (∀ p ∈ Z₀, s p.1 p.2 = 0) → ∀ r : ℕ → ℝ, Tendsto r atTop atTop →
      HasZeroLimit he u E r (fun i => w (r i)) s fun i => z (r i)
  eventually_isNearOver {j : ℕ} {τ : Y → EuclideanSpace ℝ (Fin j)}
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) ∞ τ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hz : HaveBoundsOver he u r (fun i => w (r i)) (N.unitField v)
      {y | y ∈ N.domain → N.field y ≠ 0} fun (_ : Unit) i => z (r i)) (Q : Set Y)
    (hQ : IsCompact Q) (hQN : Q ⊆ N.offZeros T) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop,
      IsNearOver τ Q (ε / √(r i)) (zeroSet he u (w (r i)) (z (r i))) (N.surface V Z)
  exists_eq_gaugeField : ∃ ε > 0, ∀ᶠ r in atTop, ∀ x' y' z', IsMovingLine he u (w r) x' y' z' →
    (∀ i, curvatureMean he u (b i) (η i) z' = curvatureMean he u (b i) (η i) (z r)) →
    IsNearWithin he u (fun t p => ε * localScale (w r) r t p) z' (z r) →
      ∃ γ ∈ gaugeGroup Y, ∀ t, gaugeField he u γ (z' t) = z r t

end SeibergWitten.VortexEnd
