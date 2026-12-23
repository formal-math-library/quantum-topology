/-
Finitely many monopoles below a level from compactness for one field.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Closed
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Structures

/-!
# Finitely many monopoles below a level, from one field

On a piece with ends infinitely many monopoles below a level would have infinitely many
representatives in one field, with one rate along the ends and one-forms at a bounded distance
from the reference.  So there are finitely many once among such representatives two are
conjugate.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.finite_relClass_le_of_forall_exists_isConjugate`:
  the reduction.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- **Below each level a piece with ends has finitely many monopoles** if of the monopoles of one
field with one rate along the ends and one-forms at a bounded distance from the reference two are
conjugate. -/
theorem finite_relClass_le_of_forall_exists_isConjugate (hE : P.numEnds ≠ 0)
    (hone : ∀ (v : P.Field) (w : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)) (T : ℝ) (tail : ℕ → ℝ≥0∞)
      (t : ℕ → ℝ) (c : ℝ) (C : ℝ≥0), IsEndField d.isFrame d.endField v →
      (∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x) →
      ∑ j, d.periods j * d.degree v j ≤ c →
      Tendsto tail atTop (𝓝 0) → Tendsto t atTop (𝓝 0) →
      (∀ k, IsEndMonopole d.isFrame v (d.form v) d.reference (w k) ∧
        eLpNorm (fun x => (w k x).2 - (d.reference x).2) 2 (frameVolume d.frame) ≤ C ∧
        ∀ m : ℕ,
          eLpNorm (fun x => w k x - d.reference x) 2
            ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m ∧
          (∀ i, eLpNorm (fun x => frameDeriv d.frame i (w k) x -
              frameDeriv d.frame i d.reference x)
            2 ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m) ∧
          ∀ x, T + m < d.exhaustion x → ‖w k x - d.reference x‖ ≤ t m) →
      ∃ i j, i ≠ j ∧ IsConjugate d.isFrame (v, w i) (v, w j))
    (m₀ : P.H) (k₀ : ℝ) :
    {z : d.Zero | b.constr ℤ d.periods (d.relClass m₀ z) ≤ k₀}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  set z : ℕ → d.Zero := fun i => (e i).1
  set c : ℝ := k₀ + ∑ j, (|d.periods j| / 2 + d.periods j * ((b.coord j m₀ : ℝ) / 2))
  have hc : ∀ i, ∑ j, d.periods j * d.degree (d.zeroField (z i)) j ≤ c := fun i =>
    (d.sum_periods_mul_degree_le m₀ _).trans (add_le_add (e i).2 le_rfl)
  obtain ⟨S, v, w, T, tail, t, C, hS, hv, hdir, hlev, htail, ht, hw⟩ :=
    d.exists_infinite_isConjugate_field hE c (u := fun i => d.zeroField (z i))
      (f := fun i => (Quot.out (z i)).1.2) (fun i => (Quot.out (z i)).2.1)
      (fun i => d.isEndMonopole_out (z i)) hc
  set s := hS.natEmbedding S
  obtain ⟨i, j, hij, hconj⟩ := hone v (fun i => w (s i)) T tail t c C hv hdir hlev htail ht
    fun i => (hw _ (s i).2).2
  refine hij (s.injective (Subtype.ext (e.injective (Subtype.ext ?_))))
  show z (s i) = z (s j)
  rw [← Quot.out_eq (z (s i)), ← Quot.out_eq (z (s j))]
  exact Quot.sound (((hw _ (s i).2).1.trans hconj).trans (hw _ (s j).2).1.symm)

end SeibergWitten.TorsionSide.TorusManifold.Data
