/-
The framing numbers of a family of Y-graphs.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.MemberPeriods
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.Sum

/-!
# The framing numbers of a family of Y-graphs

The framings of the manifolds of an alternating sum of a family of Y-graphs, turned near the
members, have asymptotic numbers, and for at least two members their alternating sum vanishes.

## Main results

* `Manifold3.KKT.GluedFamily.exists_asymptoticNumber_of_isYGraph`.

This file contains lemmas and auxiliary definitions only.
-/

open Clasper
open scoped Manifold ContDiff
open Manifold (IsStandardAtInfinity IsAsymptoticFramingNumber)

noncomputable section

namespace Manifold3.KKT.GluedFamily

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {U O : Fin d → Set M.carrier}

/-- **The numbers of the framings of a family of Y-graphs**: they exist, and for two or more
members their alternating sum vanishes. -/
theorem exists_asymptoticNumber_of_isYGraph (P : GluedFamily κ O)
    {τ : (p : M.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (D : MemberTurns κ U τ)
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (hD : D.support = P.support)
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hsurg : ∀ s : Finset (Fin d), IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (P.manifold s).orientation)
    {e : E₃ → M.carrier} {r : ℝ} (hτ : IsStandardAtInfinity M.orientation e r τ)
    (he : ∀ i, ∀ w ∈ Metric.ball (0 : E₃) 1, e w ∉ P.support i) :
    ∃ p : Finset (Fin d) → ℝ,
      (∀ s, IsAsymptoticFramingNumber (P.manifold s).orientation ((P.gluing s).map ∘ e) r
        (D.framing (P.gluing s)) (p s)) ∧
      (2 ≤ d → ∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card * p s = 0) :=
  exists_asymptoticNumber_sum_eq_zero P D hU hD hsurg
    (fun s => hasSignatureDifference_memberSet hS hU (hsurg s) (P.gluing s)) hτ he

end Manifold3.KKT.GluedFamily

end
