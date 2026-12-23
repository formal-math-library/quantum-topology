/-
The normalisation of Kirby and Melvin on the empty diagram and on the circle with framing `0`.
-/
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.WRT.WittenValue
import Canon.WRT.KirbyMelvin

/-!
# The values of the 3-sphere and of `S¹ × S²` in the normalisation of Kirby and Melvin

The surgery formula in the normalisation of Kirby and Melvin gives `1` on the empty diagram, a
surgery diagram of the 3-sphere, and `1 / (√(2/r) sin(π/r))` on the circle with framing `0`, a
surgery diagram of `S¹ × S²`.

## Main results

* `WRT.sqrt_mul_sin_pos`: the number `√(2/r) sin(π/r)` is positive for `r ≥ 2`.
* `WRT.IsKirbyMelvinValue.diagramValue_of_loops_eq_zero`: the empty diagram gives `1`.
* `WRT.IsKirbyMelvinValue.diagramValue_zero_of_loops_eq_one`: the circle with framing `0` gives
  `1 / (√(2/r) sin(π/r))`.
* `WRT.isKirbyMelvinValue_inv_circle_prod_sphere`: this number is a value of `S¹ × S²`, with any
  orientation.
-/

open Metric
open scoped Manifold Real

namespace WRT

/-- The number `√(2/r) sin(π/r)` is positive for `r ≥ 2`. -/
theorem sqrt_mul_sin_pos {r : ℕ} (hr : 2 ≤ r) : 0 < √(2 / (r : ℝ)) * Real.sin (π / r) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  refine mul_pos (Real.sqrt_pos.mpr (by positivity))
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  rw [div_lt_iff₀ hr0]
  nlinarith [Real.pi_pos]

/-- The diagram without crossings and without circles gives `1` in the normalisation of Kirby and
Melvin. -/
theorem IsKirbyMelvinValue.diagramValue_of_loops_eq_zero (r : ℕ) (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 0) :
    IsKirbyMelvinValue.diagramValue r D o f = 1 := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_of_loops_eq_zero _ r D o f h hl, hc]
  simp

/-- The circle without crossings with the framing `0` gives `1 / (√(2/r) sin(π/r))` in the
normalisation of Kirby and Melvin, for every `r ≥ 2`. -/
theorem IsKirbyMelvinValue.diagramValue_zero_of_loops_eq_one {r : ℕ} (hr : 2 ≤ r)
    (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0)
    (hl : D.loops = 1) (hf : ∀ c, f c = 0) :
    IsKirbyMelvinValue.diagramValue r D o f = (((√(2 / r) * Real.sin (π / r))⁻¹ : ℝ) : ℂ) := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_circle_zero _ r D o f h hl hf (by omega),
    rank_framedLinkingMatrix_of_loops_eq_one D o f h hl 0 hf, hc]
  have key := sq_sqrt_mul_sin_mul_colouredStabilizer_zero (wittenRoot r) hr
    (isPrimitiveRoot_neg_exp (by omega)) (neg_exp_sq r)
  rw [Complex.ofReal_inv]
  apply eq_inv_of_mul_eq_one_left
  rw [← key]
  simp only [if_true, Nat.sub_zero, pow_one]
  ring

/-- The manifold `S¹ × S²`, with any orientation, is obtained by surgery on the unknot with
framing `0`: the number `1 / (√(2/r) sin(π/r))` is a value of its quantum invariant of level
`r ≥ 3` in the normalisation of Kirby and Melvin. -/
theorem isKirbyMelvinValue_inv_circle_prod_sphere {r : ℕ} (hr : 3 ≤ r)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsKirbyMelvinValue r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o
      (((√(2 / r) * Real.sin (π / r))⁻¹ : ℝ) : ℂ) := by
  obtain ⟨o'⟩ := Diagram.PD.nonempty_orientation
    (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, 1⟩ : Diagram.PD)
  exact ⟨hr, _, o', fun _ => 0,
    ⟨1, _, Diagram.PD.isFramedDiagramOfSphere_unknot 0 o',
      Kirby.isSurgery_unlink_one_toSphere_zero o⟩,
    (IsKirbyMelvinValue.diagramValue_zero_of_loops_eq_one (Nat.le_of_succ_le hr) _ o' _ rfl rfl
      fun _ => rfl).symm⟩

end WRT
