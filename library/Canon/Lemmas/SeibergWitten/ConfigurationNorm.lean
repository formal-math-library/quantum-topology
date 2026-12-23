/-
The norm of the configuration space of the frame model and the Hilbert norm of `L²_1`.
-/
import Canon.SeibergWitten.Monopole

/-!
# The norm of the configuration space

A configuration of the frame model is a class of jets `((ψ, a), (∂ψ, ∂a))` with values in the
space `(ℍ × ℝ³) × (ℍ × ℝ³)³`, which carries the maximum of the norms of its sixteen components:
the quaternions `ψ` and `∂_i ψ` and the real numbers `a j` and `∂_i a j`.  The norm of the
configuration space is the `L²` norm of the jet for this norm.  It is compared here with the sum
of the squares of the components, the integrand of the Hilbert norm of `L²_1`.

## Main results

* `SeibergWitten.configuration_norm_sq`: the square of the norm of a configuration is the
  integral of the square of the norm of its jet.
* `SeibergWitten.norm_sq_le_sum_sq_jet`, `SeibergWitten.sum_sq_jet_le_norm_sq`: the square of
  the norm of a jet is at most the sum of the squares of its components, which is at most
  sixteen times it.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The square of the norm of a configuration is the integral of the square of the norm of its
jet: the configuration space is normed as a subspace of the space `L²` of jets. -/
theorem configuration_norm_sq {he : IsLocalFrameOn I E ∞ e univ} (c : Configuration he) :
    ‖c‖ ^ 2 = ∫ x, ‖c.1 x‖ ^ 2 ∂frameVolume e := by
  have hmem : MemLp (fun x => c.1 x) 2 (frameVolume e) := Lp.memLp c.1
  have h0 : 0 ≤ ∫ x, ‖c.1 x‖ ^ (2 : ℝ) ∂frameVolume e :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have h1 : ‖c‖ = (∫ x, ‖c.1 x‖ ^ (2 : ℝ) ∂frameVolume e) ^ (2 : ℝ)⁻¹ := by
    change ‖c.1‖ = _
    rw [Lp.norm_def, hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _)]
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- The square of the norm of a jet `((ψ, a), (∂ψ, ∂a))`, the maximum of the norms of its
components, is at most the sum of the squares of the components. -/
theorem norm_sq_le_sum_sq_jet (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    ‖J‖ ^ 2 ≤
      ‖J.1.1‖ ^ 2 + ∑ j, J.1.2 j ^ 2 + ∑ i, (‖(J.2 i).1‖ ^ 2 + ∑ j, (J.2 i).2 j ^ 2) := by
  set Q := ‖J.1.1‖ ^ 2 + ∑ j, J.1.2 j ^ 2 + ∑ i, (‖(J.2 i).1‖ ^ 2 + ∑ j, (J.2 i).2 j ^ 2)
    with hQ
  have ha : 0 ≤ ∑ j, J.1.2 j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hb : ∀ i, 0 ≤ ‖(J.2 i).1‖ ^ 2 + ∑ j, (J.2 i).2 j ^ 2 := fun i =>
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hB : 0 ≤ ∑ i, (‖(J.2 i).1‖ ^ 2 + ∑ j, (J.2 i).2 j ^ 2) :=
    Finset.sum_nonneg fun i _ => hb i
  have hQ0 : 0 ≤ Q := add_nonneg (add_nonneg (sq_nonneg _) ha) hB
  have key : ‖J‖ ≤ Real.sqrt Q := by
    have h1 : ‖J.1.1‖ ≤ Real.sqrt Q :=
      Real.le_sqrt_of_sq_le (by rw [hQ]; linarith [sq_nonneg ‖J.1.1‖])
    have h2 : ‖J.1.2‖ ≤ Real.sqrt Q := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
      refine Real.le_sqrt_of_sq_le ?_
      rw [Real.norm_eq_abs, sq_abs]
      have := Finset.single_le_sum (fun k _ => sq_nonneg (J.1.2 k)) (Finset.mem_univ j)
      rw [hQ]
      linarith [sq_nonneg ‖J.1.1‖]
    have h3 : ‖J.2‖ ≤ Real.sqrt Q := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
      have hi := Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ i)
      refine max_le ?_ ?_
      · refine Real.le_sqrt_of_sq_le ?_
        have h := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ((J.2 i).2 j)
        rw [hQ]
        linarith [sq_nonneg ‖J.1.1‖]
      · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
        refine Real.le_sqrt_of_sq_le ?_
        rw [Real.norm_eq_abs, sq_abs]
        have := Finset.single_le_sum (fun k _ => sq_nonneg ((J.2 i).2 k)) (Finset.mem_univ j)
        rw [hQ]
        linarith [sq_nonneg ‖J.1.1‖, sq_nonneg ‖(J.2 i).1‖]
    exact max_le (max_le h1 h2) h3
  calc ‖J‖ ^ 2 ≤ Real.sqrt Q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) key 2
    _ = Q := Real.sq_sqrt hQ0

/-- The sum of the squares of the sixteen components of a jet `((ψ, a), (∂ψ, ∂a))` is at most
sixteen times the square of its norm, the maximum of the norms of the components. -/
theorem sum_sq_jet_le_norm_sq (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    ‖J.1.1‖ ^ 2 + ∑ j, J.1.2 j ^ 2 + ∑ i, (‖(J.2 i).1‖ ^ 2 + ∑ j, (J.2 i).2 j ^ 2) ≤
      16 * ‖J‖ ^ 2 := by
  have h1 : ‖J.1.1‖ ^ 2 ≤ ‖J‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le J.1).trans (norm_fst_le J)) 2
  have h2 : ∀ j, J.1.2 j ^ 2 ≤ ‖J‖ ^ 2 := fun j => by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm J.1.2 j).trans ((norm_snd_le J.1).trans (norm_fst_le J))) 2
  have h3 : ∀ i, ‖(J.2 i).1‖ ^ 2 ≤ ‖J‖ ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _)
      ((norm_fst_le (J.2 i)).trans ((norm_le_pi_norm J.2 i).trans (norm_snd_le J))) 2
  have h4 : ∀ i j, (J.2 i).2 j ^ 2 ≤ ‖J‖ ^ 2 := fun i j => by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm (J.2 i).2 j).trans ((norm_snd_le (J.2 i)).trans
        ((norm_le_pi_norm J.2 i).trans (norm_snd_le J)))) 2
  simp only [Fin.sum_univ_three]
  linarith [h2 0, h2 1, h2 2, h3 0, h3 1, h3 2, h4 0 0, h4 0 1, h4 0 2, h4 1 0, h4 1 1, h4 1 2,
    h4 2 0, h4 2 1, h4 2 2]

end SeibergWitten
