import Canon.Kontsevich.LoopExpansion
import Canon.Lemmas.Jacobi.OneLoop.GroupLike
import Canon.Lemmas.Jacobi.Wheeling.Bijective
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.Associator
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.BaseChange

/-!
# Rational series behind the open integral

Every series on a circle with rational coefficients comes from open diagrams with rational
coefficients, and rational series at `e ^ x` and fractions of them go to the corresponding ones
with complex coefficients.

## Main results

* `SkeinStructure.LoopExpansion.map_rational_laurentExp`: the rational series of a Laurent
  polynomial at `e ^ x`.
* `SkeinStructure.LoopExpansion.map_mem_fractionMarks`: fractions go to fractions.
* `SkeinStructure.LoopExpansion.exists_symmetrizationAt_eq`: rational series on a circle come from
  open diagrams.
-/

open scoped Manifold
open Jacobi Kontsevich StrandChord StrandChord.CompletedChordAlgebra GradedCompletion

noncomputable section

namespace SkeinStructure.LoopExpansion

/-- The series `p (e ^ x)` over the rational numbers is sent to the one over the complex
numbers. -/
theorem map_rational_laurentExp (p : LaurentPolynomial ℚ) :
    PowerSeries.map (algebraMap ℚ ℂ)
        (LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℚ))
          (PowerSeries.isUnit_exp ℚ).unit p) = laurentExp p := by
  have hu : Units.map (PowerSeries.map (algebraMap ℚ ℂ)).toMonoidHom
      (PowerSeries.isUnit_exp ℚ).unit = (PowerSeries.isUnit_exp ℂ).unit := by
    refine Units.ext ?_
    rw [Units.coe_map, IsUnit.unit_spec, IsUnit.unit_spec]
    exact PowerSeries.map_exp (algebraMap ℚ ℂ)
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T j a =>
    rw [laurentExp, map_mul, map_mul, map_mul, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, ← hu,
      ← map_zpow, Units.coe_map]
    refine congrArg₂ (· * ·) ?_ rfl
    rw [← RingHom.comp_apply]
    exact RingHom.congr_fun (Subsingleton.elim _ _) a

/-- A fraction over the rational numbers gives a mark with the image of its denominator. -/
theorem map_mem_fractionMarks {s a : PowerSeries ℚ}
    (h : ∃ p : LaurentPolynomial ℚ, s * a = LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℚ))
      (PowerSeries.isUnit_exp ℚ).unit p) :
    PowerSeries.map (algebraMap ℚ ℂ) s ∈
      fractionMarks (PowerSeries.map (algebraMap ℚ ℂ) a) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, by rw [← map_mul, hp, map_rational_laurentExp]⟩

/-- Every rational series on a circle comes from open diagrams. -/
theorem exists_symmetrizationAt_eq (x : ℕ → ClosedSpace ℚ) :
    ∃ g : ℕ → OpenSpace ℚ, ∀ d, symmetrizationAt ℚ () (fun _ : Unit => SiteKind.asterisk)
      (fun _ : Unit => SiteKind.circle) (Or.inr ⟨Or.inl rfl, rfl⟩)
      (fun t ht => absurd (Subsingleton.elim t ()) ht) (g d) = x d := by
  have hb := symmetrizationAt_bijective_of_circle (k := ℚ) (s := ())
    (κ := fun _ : Unit => SiteKind.asterisk) (κ' := fun _ : Unit => SiteKind.circle)
    ⟨Or.inl rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
  choose g hg using fun d => hb.2 (x d)
  exact ⟨g, hg⟩

end SkeinStructure.LoopExpansion

end
