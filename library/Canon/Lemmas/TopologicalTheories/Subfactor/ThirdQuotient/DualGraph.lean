/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.InducedTable
import Canon.Lemmas.TopologicalTheories.Subfactor.ThirdQuotient.PrincipalGraph

/-!
# The dual principal graph of the crossed 2D2 category

Inducing the twelve even bimodules to bimodules over `M` and `N` gives six simple bimodules:
those of the unit, `S E`, `S T`, `E` and `S`, and the complement of the first in that of `T`.
After tensoring with `M` their numbers of maps are those of the paths of length two between the
odd vertices of the graph of twelve vertices, so this is the dual principal graph.

## Main statements

* `FarTopology.Subfactor.ThirdQuotient.isDualPrincipalGraph_dualPointed`.
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module ModuleCat.Algebra
  Subfactor SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor.ThirdQuotient

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {Ex : M →ₗ[ℂ] M} (hEN : ∀ x, Ex x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, Ex (n * x) = n * Ex x) (hEr : ∀ n ∈ N, ∀ x, Ex (x * n) = Ex x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * Ex (bs j * x) = x)
  (hbs : ∀ x, ∑ j, Ex (x * b j) * bs j = x)
  {K' : ObjectProperty (BimodCatB ℂ ↥N)} {T S E : BimodCatB ℂ ↥N}

/-- The odd vertices of the dual graph at the six bimodules. -/
def inducedVertex : Fin 6 → DualOddVertex :=
  ![⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩,
    ⟨11, by decide⟩]

/-- The paths of length two between the odd vertices of the dual graph. -/
def oddTable (i j : Fin 6) : ℕ :=
  ∑ x, dualPointed.adj (inducedVertex i).1 x * dualPointed.adj (inducedVertex j).1 x

/-- The induced bimodule that each of the six is, or is a complement in. -/
def inducedFrom : Fin 6 → Fin 6 × Bool :=
  ![(0, false), (2, false), (5, true), (4, false), (0, true), (5, false)]

include hEN hEl hEr hb hbs

/-- **The dual principal graph of the twelve bimodules.** -/
theorem isDualPrincipalGraph_dualPointed
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (h : Rules (inclusionBimodule N) T S E) (hT : K' T) (hS : K' S) (hE : K' E)
    (horth : ∀ p q, finrank ℂ (family T S E p ⟶ family T S E q) = if p = q then 1 else 0) :
    IsDualPrincipalGraph N dualPointed := by
  refine isDualPrincipalGraph_of_induced_table hEN hEl hEr b bs hb hbs hTN hTT hZ hK'
    (isEvenBimodule_family hK' h hT hS hE horth) horth
    (h.hasMultiplicity_tensor_gen hK' hT hS hE) (h.hasMultiplicity_gen_tensor hK' hT hS hE)
    inducedFrom 1 (0, false) (by decide) (by decide) dualPointed (fun w => 6 ≤ (w : ℕ))
    (Equiv.ofBijective inducedVertex (by decide)) 0 (by decide) ⟨Iso.refl _⟩
    ?_ ?_ ?_ dualPointed_bipartite dualPointed_rigid exists_symm_of_adj_eq_zero
  · decide +kernel
  · change ∀ i j, _ = ((oddTable i j : ℕ) : ℤ)
    decide +kernel
  · change ∀ i, _ = ((∑ j, oddTable i j ^ 2 : ℕ) : ℤ)
    decide +kernel

end FarTopology.Subfactor.ThirdQuotient
