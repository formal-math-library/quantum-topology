/-
The twisted Alexander polynomials of a knot are symmetric.
-/
import Canon.Lemmas.StandardForms.Torres.LastRelator
import Canon.Lemmas.TwistedAlexander.Detection.BraidSymmetry
import Canon.Lemmas.TwistedAlexander.Detection.DeficiencyOneRegular
import Canon.Lemmas.TwistedAlexander.Detection.KnotBraidPresentation

/-!
# Symmetry of the twisted Alexander polynomials of knots

The group of a knot exterior is presented by the Artin relators of a braid, one of which follows
from the others.  The Fox minor of these relators in the regular representation of a finite group
is symmetric, and with it every twisted Alexander polynomial of the knot for a finite group.

## Main results

* `TwistedAlexanderB.associated_invert_of_knot`: the symmetry.
-/

noncomputable section

open Set Metric Gauge.SplittingTorsion
open scoped Manifold LaurentPolynomial

namespace TwistedAlexanderB

open Detection

/-- **Symmetry.**  A twisted Alexander polynomial of a knot exterior for a surjection onto a
finite group is symmetric up to a unit. -/
theorem associated_invert_of_knot
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (x₀ : T.exterior) (φ : FundamentalGroup T.exterior x₀ →* Multiplicative ℤ)
    (hφ : Subgroup.zpowers φ = ⊤) (G : Type) [Group G] [Finite G]
    (α : FundamentalGroup T.exterior x₀ →* G) (hα : Function.Surjective α)
    {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ) :
    Associated (LaurentPolynomial.invert Δ) Δ := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨m, w, q, ε, hq, hker, hε, hval⟩ := exists_artinRelator_presentation T x₀ φ hφ
  have hker' : q.ker = Subgroup.normalClosure
      (Set.range fun k : Fin m => Braid.artinRelator (n := m + 1) w k.castSucc) := by
    rw [hker]
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_mono ?_)
    · rintro _ ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => exact StandardForms.Torres.artinRelator_last_mem w
      | cast i => exact Subgroup.subset_normalClosure ⟨i, rfl⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨k.castSucc, rfl⟩
  refine associated_invert_of_isModuleOrder φ α hα q hq _ hker' ?_
    (associated_invert_det_artinRelator φ α w q ε hε (fun k => ?_) hval) hΔ
  · rw [hval]
    rcases hε with rfl | rfl <;> decide
  · exact MonoidHom.mem_ker.1 (hker.ge (Subgroup.subset_normalClosure ⟨k, rfl⟩))

end TwistedAlexanderB
