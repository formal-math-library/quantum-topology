/-
The direction of a half-line at a broken pair by two phases.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryModuli

/-!
# Directions of half-lines of trajectories of index two

Along a half-line at a broken pair the phase of the second piece grows and that of the first
stays.  Their combination by the phases of the velocity is blind to translations, and along a
curve in the positive direction its derivative is the determinant of the phases of the velocity
and the tangent, which has the product of the signs of the pieces.

* `FarTopology.InstantonClosed.eventually_pairPhase_direction`: the two clauses on the combination
  that readings of the moduli spaces take.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **The direction of a half-line by two phases.**  Let `p T t W` be the products of paths of pairs
`W` with the field `V T` about the times `t`, the derivatives of the phases.  If along `E` the
phase at `b T` grows at a positive rate, the phase at `a T` moves arbitrarily slowly, the
products of the velocities `v T` with the field are positive about `a T` and bounded about `b T`,
and the positive tangents have the sign `s` on the determinant, then the combination grows along
the half-line and its derivative along positive curves has the sign `s`. -/
theorem eventually_pairPhase_direction {d : OrientationData P π} {η : ℝ}
    {a₀ c₀ : IrreducibleCriticalClass P π}
    (G : trajectoryModuli d η a₀ c₀ → ℝ → trajectoryModuli d η a₀ c₀)
    (E : ℝ → trajectoryModuli d η a₀ c₀) {ρ : ℝ → ℝ} {V : ℝ → ℝ → Form M} {a b : ℝ → ℝ}
    {v : ℝ → PairPath M} {s : ℤ} (hs : s = 1 ∨ s = -1) (p : ℝ → ℝ → PairPath M → ℝ)
    {c C k : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hv : ∀ᶠ T in atTop, c ≤ p T (a T) (v T) ∧ |p T (b T) (v T)| ≤ C)
    (hlate : ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, k * (T' - T) ≤
      neckPhase e ρ 1 (fun _ => V T) (b T) (E T').1 - neckPhase e ρ 1 (fun _ => V T) (b T) (E T).1)
    (hearly : ∀ ε > 0, ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      |neckPhase e ρ 1 (fun _ => V T) (a T) (E T').1 -
        neckPhase e ρ 1 (fun _ => V T) (a T) (E T).1| ≤ ε * (T' - T))
    (hderiv : ∀ᶠ T in atTop, ∃ u, IsPositiveTangent d a₀ c₀ (E T).1 u ∧
      ∀ t ∈ ({a T, b T} : Set ℝ),
        HasDerivAt (fun r => neckPhase e ρ 1 (fun _ => V T) t (G (E T) r).1) (-p T t u) 0)
    (hsign : ∀ᶠ T in atTop, ∀ u, IsPositiveTangent d a₀ c₀ (E T).1 u →
      0 < (s : ℝ) * (p T (b T) (v T) * p T (a T) u - p T (a T) (v T) * p T (b T) u)) :
    ∃ ℓ : ℝ → trajectoryModuli d η a₀ c₀ → ℝ,
      (∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, ℓ T (E T) < ℓ T (E T')) ∧
      ∀ᶠ T in atTop, ∃ q, HasDerivAt (fun r => ℓ T (G (E T) r)) q 0 ∧
        (s = 1 ∧ 0 < q ∨ s = -1 ∧ q < 0) := by
  refine ⟨fun T F => p T (a T) (v T) * neckPhase e ρ 1 (fun _ => V T) (b T) F.1 -
    p T (b T) (v T) * neckPhase e ρ 1 (fun _ => V T) (a T) F.1, ?_, ?_⟩
  · have hε : 0 < c * k / (2 * (|C| + 1)) := by positivity
    filter_upwards [hv, hlate, hearly _ hε] with T hT hl he
    filter_upwards [hl, he, self_mem_nhdsWithin] with T' hl he (hlt : T < T')
    have hΔ : 0 < T' - T := sub_pos.2 hlt
    have hC : |p T (b T) (v T)| ≤ |C| + 1 := hT.2.trans (by linarith [le_abs_self C])
    have h1 : p T (b T) (v T) * (neckPhase e ρ 1 (fun _ => V T) (a T) (E T').1 -
        neckPhase e ρ 1 (fun _ => V T) (a T) (E T).1) ≤
        (|C| + 1) * (c * k / (2 * (|C| + 1)) * (T' - T)) :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul hC he (abs_nonneg _) (by positivity)))
    have h2 : c * (k * (T' - T)) ≤ p T (a T) (v T) * (neckPhase e ρ 1 (fun _ => V T) (b T)
        (E T').1 - neckPhase e ρ 1 (fun _ => V T) (b T) (E T).1) :=
      mul_le_mul hT.1 hl (by positivity) (hc.le.trans hT.1)
    have h3 : (|C| + 1) * (c * k / (2 * (|C| + 1)) * (T' - T)) = c * k / 2 * (T' - T) := by
      field_simp
    nlinarith [mul_pos (mul_pos hc hk) hΔ]
  · filter_upwards [hderiv, hsign] with T ⟨u, hu, hd⟩ hT
    refine ⟨p T (b T) (v T) * p T (a T) u - p T (a T) (v T) * p T (b T) u, ?_, ?_⟩
    · have h := ((hd (b T) (.inr rfl)).const_mul (p T (a T) (v T))).sub
        ((hd (a T) (.inl rfl)).const_mul (p T (b T) (v T)))
      exact h.congr_deriv (by ring)
    · rcases hs with rfl | rfl <;> have h := hT u hu <;> norm_num at h ⊢ <;> linarith

end FarTopology.InstantonClosed

end
