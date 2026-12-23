/-
The maps of a dotted annulus between the homologies of two cables.
-/
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler
import Canon.StatementNotions.PairInsertion

/-!
# The maps of a dotted annulus

A dotted annulus raises the quantum degree by `2 (N - 1)`, so it acts by maps of every bidegree.

## Main results

* `StatementNotions.IsPairInsertion.exists_inTheory`.
-/

noncomputable section

open scoped Manifold DirectSum
open Metric Lasagna

namespace StatementNotions.IsPairInsertion

universe v w

attribute [local instance] optionOrder

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {R : Type w} [CommRing R] {N : ℕ}
  {A : Theory.{v} R N} {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T c)
    (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1))}

/-- An annulus with `N - 1` dots raises the quantum degree by `2 (N - 1)`. -/
theorem degree_dottedAnnulus (hE : E.IsDottedAnnulus T i) (d : ℤ × ℤ) :
    (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d) =
      d + (0, 2 * ((N : ℤ) - 1)) := by
  simp only [Surface.degree, hE.eulerCharacteristic_eq, Fintype.sum_option, Finset.univ_unique,
    Finset.sum_singleton, Option.elim]
  refine Prod.ext (by simp) ?_
  simp
  ring

/-- Every dotted annulus acts by some maps. -/
theorem exists_inTheory {x : A.space roundUnknot (0, (N : ℤ) - 1)}
    (h : A.IsDot x ∧ E.IsDottedAnnulus T i) : ∃ φ, InTheory A T i φ ∧
      ∀ d (v : A.space (cable T c) d),
        DirectSum.of (fun p => A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) p)
            (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
            (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
              fun b => match b with
              | none => x
              | some () => v) =
          DirectSum.of (fun p => A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) p)
            (d + (0, 2 * ((N : ℤ) - 1))) (φ d v) := by
  have key : ∀ d : ℤ × ℤ, ∃ g : A.space (cable T c) d →ₗ[R]
      A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) (d + (0, 2 * ((N : ℤ) - 1))),
      ∀ v : A.space (cable T c) d,
        DirectSum.of (fun p => A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) p)
            (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
            (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
              fun b => match b with
              | none => x
              | some () => v) =
          DirectSum.of (fun p => A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) p)
            (d + (0, 2 * ((N : ℤ) - 1))) (g v) := by
    intro d
    rw [← degree_dottedAnnulus h.2 d]
    refine ⟨(A.evaluate E fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d).toLinearMap
      (fun b => match b with
        | none => x
        | some () => 0) (some ()), fun v => congrArg _ (congrArg (A.evaluate E _) ?_)⟩
    funext b
    rcases b with _ | _
    · exact Eq.symm (Function.update_of_ne (Option.some_ne_none ()).symm _ _)
    · exact Eq.symm (Function.update_self _ _ _)
  choose φ hφ using key
  exact ⟨φ, ⟨E, x, h, hφ⟩, hφ⟩

end StatementNotions.IsPairInsertion

end
