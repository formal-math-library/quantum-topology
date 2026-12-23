/-
The plat closure of a braid word is rational.
-/
import Canon.Lemmas.StrandChord.ClosuresRational
import Canon.Lemmas.StrandChord.PlatAssociator

/-!
# The plat closure of a braid word is rational

The closing map of a plat sends the class of a chord diagram on the strands to the class of a
chord diagram on the closed curves, up to sign, or to zero. Hence it carries rational formal sums
of chord diagrams on the strands to rational series of unframed chord diagrams on the circles
(`StrandChord.Plat.isRational_kappaC`). The braid group representation of a rational associator
is rational, so the plat closure of a braid word for a rational associator is rational
(`StrandChord.Plat.isRational_comb`); as the plat closure does not depend on the associator
(`StrandChord.Plat.comb_eq`), it is rational for every associator as soon as there is a rational
associator (`StrandChord.Plat.isRational_comb_of_exists`).
-/

namespace StrandChord

namespace Plat

open ChordDiagram CompletedChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n k : ℕ}

/-- The closing map of a plat carries rational formal sums of chord diagrams on the strands to
rational series of unframed chord diagrams on the closed curves. -/
theorem isRational_kappaC (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n)
    {X : CompletedChordAlgebra R (Fin (2 * n))} (hX : IsRational R X) :
    (kappaC R τ f X).IsRational := by
  rw [Completed.isRational_iff]
  intro d
  rw [kappaC_apply]
  by_cases hf : IsBase τ f
  · rw [kappa_of_isBase R hf]
    exact hX.toReduced_closures_glue_component_mem_ratDegree _ _ _ _ d
  · rw [kappa_of_not_isBase R hf, LinearMap.zero_apply]
    exact zero_mem _

variable {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The plat closure of a braid word for a rational associator is rational. -/
theorem isRational_comb (hΦ : IsAssociator R Φ) (hQ : IsRational R Φ)
    (W : List (Fin (2 * n - 1) × Bool)) (f : Fin k → Fin n) : (comb hΦ W f).IsRational :=
  isRational_kappaC _ f (isRational_left_braidRep hΦ hQ (2 * n) _)

/-- If there is a rational associator, the plat closure of a braid word is rational for every
associator. -/
theorem isRational_comb_of_exists (hΦ : IsAssociator R Φ)
    (hQ : ∃ Ψ : CompletedChordAlgebra R (Fin 3), IsRational R Ψ ∧ IsAssociator R Ψ)
    (W : List (Fin (2 * n - 1) × Bool)) (f : Fin k → Fin n) : (comb hΦ W f).IsRational := by
  obtain ⟨Ψ, hrat, hΨ⟩ := hQ
  rw [comb_eq hΨ hΦ W f]
  exact isRational_comb hΨ hrat W f

end Plat

end StrandChord
