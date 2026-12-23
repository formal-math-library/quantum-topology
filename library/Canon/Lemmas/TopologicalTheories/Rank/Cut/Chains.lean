/-
The relative homotopy of a collapse on chains.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.TopologicalTheories.Rank.Cut.Collapse

/-!
# Chains along a collapse

In `P` the end of the deformation of a collapse that keeps `P` in itself moves a relative cycle
only by a boundary and a chain of `A ∩ P`.

## Main results

* `FarTopology.Rank.exists_push_sub_eq`: the relative homotopy in `P`.
-/

open CategoryTheory Simplicial Opposite Set
open AlgebraicTopology TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [TopologicalSpace X] {A P : Set X}

/-- The deformation of a collapse, in the time interval. -/
def collapseHomotopy (c : Collapse A P) : C(unitInterval × X, X) :=
  c.H.comp ⟨fun p => ((p.1 : ℝ), p.2), by fun_prop⟩

/-- The push forward along the end of a collapse. -/
abbrev collapsePush (c : Collapse A P) (n : ℕ) : singularChain X n →ₗ[ℤ] singularChain X n :=
  singularChainPush n (deformationEnd c.H)

/-- The boundary of a prism of a collapse. -/
theorem boundary_prism_collapseHomotopy (c : Collapse A P) (n : ℕ)
    (z : singularChain X (n + 1)) :
    singularChainBoundary X (n + 2) (prismOperator (collapseHomotopy c) (n + 1) z) =
      collapsePush c (n + 1) z - z -
        prismOperator (collapseHomotopy c) n (singularChainBoundary X (n + 1) z) := by
  have h0 : homotopySlice (collapseHomotopy c) 0 = ContinuousMap.id X :=
    ContinuousMap.ext fun x => c.zero x
  have h1 : homotopySlice (collapseHomotopy c) 1 = deformationEnd c.H :=
    ContinuousMap.ext fun x => rfl
  have hid : singularChainPush (n + 1) (ContinuousMap.id X) z = z := Finsupp.mapDomain_id
  rw [singularChainBoundary_prismOperator_succ, h0, h1, hid]

/-- **In `P` the collapse is a relative homotopy.** -/
theorem exists_push_sub_eq (c : Collapse A P) (hP : ∀ t, ∀ x ∈ P, c.H (t, x) ∈ P) {n : ℕ}
    {z : singularChain X (n + 1)} (hz : z ∈ singularChainsIn X P (n + 1))
    (hdz : singularChainBoundary X (n + 1) z ∈ singularChainsIn X (A ∩ P) n) :
    ∃ w ∈ singularChainsIn X P (n + 2), ∃ u ∈ singularChainsIn X (A ∩ P) (n + 1),
      collapsePush c (n + 1) z - z - u = singularChainBoundary X (n + 2) w :=
  ⟨_, prismOperator_mem_singularChainsIn (collapseHomotopy c) (n + 1)
      (fun x hx t => hP t x hx) hz, _,
    prismOperator_mem_singularChainsIn (collapseHomotopy c) n (fun x hx t => by
      show c.H ((t : ℝ), x) ∈ A ∩ P
      rw [c.fixed x hx.1]; exact hx) hdz,
    by rw [boundary_prism_collapseHomotopy]⟩

end FarTopology.Rank

end
