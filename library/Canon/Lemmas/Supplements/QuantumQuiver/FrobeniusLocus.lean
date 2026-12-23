/-
The laws of quantum Frobenius on the functions of the open locus of a quiver.
-/
import Canon.QuantumGroup.QuantumQuiver.Reduction.LocusFrobenius

/-!
# The laws of quantum Frobenius on `O(M_fr(Q, d)°)`

Quantum Frobenius is a central embedding of `O(M_fr(Q, d)°)` in `D_q(Mat(Q, d))°`, which takes the
ideal of the fibre of the moment map over `ξ ^ ℓ` into the quantum moment ideal at `ξ`.

## Main results

* `Supplements.locusFrobenius_eq`: it is the Frobenius embedding of the centre after the chart.
* `Supplements.locusFrobenius_comm`, `Supplements.locusFrobenius_injective`: it is a central
  embedding.
* `Supplements.locusFrobenius_mem_momentIdeal`: the fibre over `ξ ^ ℓ` goes into `I_q`.
-/

universe u v

open QuantumGroup SourceTargetQuiver ShortProofs.QuiverReduction

namespace Supplements

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- Quantum Frobenius is the Frobenius embedding of the centre after the chart. -/
theorem locusFrobenius_eq : locusFrobenius Q d hℓ hℓ1 hq =
    (frobeniusEmbedding Q d hℓ hℓ1 hq).comp (momentChart Q d) :=
  (isLocusFrobenius_locusFrobenius hℓ hℓ1 hq).eq fun _ =>
    ⟨frobeniusComp_arrow hℓ hℓ1 hq, exists_frobeniusComp_loop hℓ hℓ1 hq⟩

/-- Its values are central. -/
theorem locusFrobenius_comm (z : FramedLocusRing ℂ Q d)
    (a : DetLocalizedQuantumQuiverAlgebra q Q d) :
    locusFrobenius Q d hℓ hℓ1 hq z * a = a * locusFrobenius Q d hℓ hℓ1 hq z :=
  locusFrobenius_eq (Q := Q) (d := d) hℓ hℓ1 hq ▸ frobeniusComp_comm hℓ hℓ1 hq z a

/-- It is injective. -/
theorem locusFrobenius_injective : Function.Injective (locusFrobenius Q d hℓ hℓ1 hq) :=
  locusFrobenius_eq (Q := Q) (d := d) hℓ hℓ1 hq ▸ frobeniusComp_injective hℓ hℓ1 hq

/-- At an arrow between different vertices it takes the coordinates to the `ℓ`-th powers of the
generators, up to a scalar. -/
theorem locusFrobenius_arrow {e : Q.I₁} (he : Q.s e ≠ Q.t e) (i : Fin (d (Q.s e)))
    (j : Fin (d (Q.t e))) :
    locusFrobenius Q d hℓ hℓ1 hq (FramedLocusRing.gen ℂ Q d (.inl e) i j) =
      ((q : ℂ) - ↑q⁻¹) ^ ℓ • DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e) i j ^ ℓ :=
  congrFun (congrFun ((isLocusFrobenius_locusFrobenius hℓ hℓ1 hq e).1 he).1 i) j

/-- On `O(GL_d) ⊆ O_q(GL_d)` the quantum moment map is the classical one followed by quantum
Frobenius. -/
theorem exists_momentMap_locusFrobenius (v : Q.I₀) :
    ∃ μ : QuiverFrobenius.ReflectionAlgebra q (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
      (QuiverFrobenius.reflGen q (d v)).map μ = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v ∧
        (glGen (d v)).map (μ.comp (reflectionFrobenius hℓ hℓ1 hq (d v))) =
          (FramedLocusRing.momentMap ℂ Q d v).map (locusFrobenius Q d hℓ hℓ1 hq) :=
  locusFrobenius_eq (Q := Q) (d := d) hℓ hℓ1 hq ▸ exists_frobeniusComp_momentMap hℓ hℓ1 hq v

/-- **Quantum Frobenius takes the ideal of the fibre over `ξ ^ ℓ` into the quantum moment ideal at
`ξ`.** -/
theorem locusFrobenius_mem_momentIdeal (ξ : Q.I₀ → ℂˣ) {z : FramedLocusRing ℂ Q d}
    (hz : z ∈ FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) :
    locusFrobenius Q d hℓ hℓ1 hq z ∈
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d fun v => (ξ v : ℂ) := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨v, i, j, rfl⟩ := ha
    obtain ⟨μ, hμ, hC⟩ := exists_momentMap_locusFrobenius (Q := Q) (d := d) hℓ hℓ1 hq v
    convert ShortProofs.QuiverMoment.map_reflectionCoeff_sub_mem_momentIdeal hℓ hℓ1 hq ξ hμ i j
      using 1
    rw [← (isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq (d v)).eq_reflectionCoeff hℓ1,
      ← map_algHom_comp, hC, Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.map_apply]
    by_cases h : i = j <;> simp [h, Matrix.smul_apply]

end Supplements
