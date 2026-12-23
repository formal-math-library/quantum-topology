import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.CircleObject
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.EdgeHomology
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.Existence
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.StandardTower
import Canon.Lemmas.StableMappingClass.UpperBound.Proofs.MemberBound

/-!
# The upper bound in Mumford's conjecture

For a surface of genus `g` with one boundary circle the rational cohomology of the mapping class
group in a degree `d` with `3 d + 3 ≤ g` has at most as many dimensions as there are monomials of
weight `d` in variables of weights `2, 4, 6, …`.

## Main results

* `StableMappingClass.UpperBound.rank_groupCohomology_mod_le`
-/

open CategoryTheory Simplicial Opposite Set
open HigherBord CobordismProgram CobordismProgram.LongManifold CobordismProgram.Bisimplicial
open StableMappingClass.GroupCompletion StableMappingClass.TimeBounded StableMappingClass.Trace
open StableMappingClass.PositiveBoundary (slice IsPositiveBordism)
open StableMappingClass.Classifying (Marking)
open StableMappingClass.HomSpaces
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.UpperBound

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The upper bound.** -/
theorem rank_groupCohomology_mod_le
    (o : Manifold.Orientation (𝓡∂ 2) S) {g d : ℕ} (hS : Surface.IsOfType S g 1 0)
    (hd : 3 * d + 3 ≤ g) :
    Module.rank ℚ (groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) d) ≤
      (RationalLoop.monomialCount d : Cardinal) := by
  obtain ⟨T, hinc, hdiv, hconn, hedgeW⟩ := exists_standardTower exists_circleObj
    fun A B h _ hB => by
      obtain ⟨W, hW, S', i₁, i₂, i₃, i₄, i₅, K, n, hK, hS'⟩ :=
        exists_positiveBordism A B h (hB _).nonempty 1
      exact ⟨W, hW, S', i₁, i₂, i₃, i₄, i₅, K, 1, n, hK, le_rfl, hS'⟩
  refine rank_groupCohomology_mod_le_of_circles hinc hdiv hconn
    (fun i W hW => (hedgeW i W hW).1) (fun f => ?_)
    (fun A B g h hB => exists_positiveBordism A B h (hB _).nonempty g) o hS hd
  exact isHomologyIso_atSource hasExtensions_complexNerve f hinc hdiv hconn hedgeW
    fun A => ⟨0, fun i h g _ => exists_positiveBordism A _ h (hconn i _).nonempty g⟩

end StableMappingClass.UpperBound
