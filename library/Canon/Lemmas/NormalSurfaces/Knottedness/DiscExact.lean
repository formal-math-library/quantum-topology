/-
Discs are exact.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.Potentials
import Canon.Lemmas.NormalSurfaces.Knottedness.PatternGraph
import Canon.Lemmas.NormalSurfaces.Knottedness.Disc
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Canon.Lemmas.NormalSurfaces.Knottedness.SurfaceExact
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent

/-!
# Discs are exact

On a disc every closed cochain on the sides is the change of values at the points.

## Main results

* `PatternedComplex.Pattern.IsDisc.isExact`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern}

/-- **A disc is exact.** -/
theorem IsDisc.isExact (hP : P.IsDisc) : P.IsExact := by
  intro z hz
  obtain ⟨H, hH, hHz⟩ := hz.exists_polygonPotential
  obtain ⟨φ, hφF, hφG, hφA⟩ := P.isBorderedSurface.exists_potential hP.1.flags
    hP.2.1 (hP.2.2.imp fun p hp => P.gluePoint_eq_self (by rw [hp]; decide))
    (ψ := fun p => Multiplicative.ofAdd (H p)) (fun p => by rw [hH p]) fun p => by
      have h₁ := hHz p
      have h₂ := hHz (P.gluePoint p)
      rw [hz.glue] at h₂
      rw [P.arc_gluePoint] at h₂ ⊢
      rw [← ofAdd_neg, ← ofAdd_add, ← ofAdd_neg, ← ofAdd_add]
      congr 1
      simp only [CharTwo.neg_eq]
      exact h₂.trans h₁.symm
  refine ⟨fun p => Multiplicative.toAdd (φ p), fun p => congrArg Multiplicative.toAdd (hφF p),
    fun p => congrArg Multiplicative.toAdd (hφG p), fun p => ?_⟩
  have e := congrArg Multiplicative.toAdd (hφA p)
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, CharTwo.neg_eq] at e
  rw [← hHz p]
  exact e.symm

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
