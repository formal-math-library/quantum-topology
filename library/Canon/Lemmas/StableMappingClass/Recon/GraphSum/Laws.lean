/-
The gluing laws of the sums over graphs.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.GlueNonsep
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.GlueSep

/-!
# The gluing laws of the sums over graphs

If the classes of the vertices satisfy the laws of the two gluings with the matrix `P` at the node,
the sums over graphs satisfy them with `P` less the normal class times the matrix of the edges,
for every number of edges.

Route: induction on the number of edges along the recursion.

## Main results

* `hasLoopLaw_and_hasPairLaw`: the two laws.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {r : ℕ} {E P : ℕ × Fin r → ℕ × Fin r → ℂ}
  {c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)}

/-- **The laws of the two gluings with any number of edges**, from those of the vertices. -/
theorem hasLoopLaw_and_hasPairLaw (C : GluingCalculus M) (H : IntersectionFacts M)
    (hc : IsVertexClass c) (hE : ∀ x y, E x y = E y x) (h0 : HasLoopLaw M E c P 0)
    (h0s : HasPairLaw M E c P 0) (N : ℕ) : HasLoopLaw M E c P N ∧ HasPairLaw M E c P N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | N
    · exact ⟨h0, h0s⟩
    · exact ⟨HasLoopLaw.succ C H hc hE (fun a ha => (ih a (Nat.lt_succ_of_le ha)).1)
        (ih N (Nat.lt_succ_self N)).2,
        HasPairLaw.succ C H hc hE fun a ha => (ih a (Nat.lt_succ_of_le ha)).2⟩

end StableMappingClass.Recon
