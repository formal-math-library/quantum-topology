/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.InducedTable
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.PrincipalGraph

/-!
# The smaller 2D2 graph as a dual principal graph

Inducing the six even bimodules of 2D2 to bimodules over `M` and `N` gives four simple
bimodules: those of the unit, of `T` and of `S`, and the complement of the second in that of
`T S`. After tensoring with `M` their numbers of maps are those of the paths of length two
between the odd vertices of the smaller graph, so this is the dual principal graph.

## Main statements

* `FarTopology.Subfactor.TwoDTwo.isDualPrincipalGraph_smallPointed`.
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module ModuleCat.Algebra
  Subfactor SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor.TwoDTwo

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {K' : ObjectProperty (BimodCatB ℂ ↥N)} {T S : BimodCatB ℂ ↥N}

/-- The odd vertices of the smaller graph at the four bimodules. -/
def inducedVertex : Fin 4 → SmallOddVertex :=
  ![⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]

/-- The paths of length two between the odd vertices of the smaller graph. -/
def oddTable (i j : Fin 4) : ℕ :=
  ∑ x, smallPointed.adj (inducedVertex i).1 x * smallPointed.adj (inducedVertex j).1 x

/-- Morphisms between two induced bimodules, as a table. -/
def leftTable (a a' : Fin 6) : ℕ :=
  rightTable (swap a) (swap a')

/-- The six objects that the four induced bimodules are, or are complements in. -/
def inducedFrom : Fin 4 → Fin 6 :=
  ![0, 2, 5, 3]

include hEN hEl hEr hb hbs

/-- **The smaller 2D2 graph as the dual principal graph of the six bimodules.** -/
theorem isDualPrincipalGraph_smallPointed
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (h : Rules (inclusionBimodule N) T S) (hT : K' T) (hS : K' S)
    (horth : ∀ i j, finrank ℂ (family T S i ⟶ family T S j) = if i = j then 1 else 0) :
    IsDualPrincipalGraph N smallPointed := by
  refine isDualPrincipalGraph_of_induced_table hEN hEl hEr b bs hb hbs hTN hTT hZ hK'
    (isEvenBimodule_family hK' h hT hS horth) horth (L := leftTable)
    (h.hasMultiplicity_tensor_gen hK' hT hS) (h.hasMultiplicity_gen_tensor hK' hT hS)
    inducedFrom 3 2 (by decide) (by decide) smallPointed (fun w => smallEven w = false)
    (Equiv.ofBijective inducedVertex (by decide)) 0 (by decide) ⟨Iso.refl _⟩
    ?_ ?_ ?_ smallPointed_bipartite smallPointed_rigid fun w hw hz => ?_
  · decide +kernel
  · change ∀ i j, _ = ((oddTable i j : ℕ) : ℤ)
    decide +kernel
  · change ∀ i, _ = ((∑ j, oddTable i j ^ 2 : ℕ) : ℤ)
    decide +kernel
  · have key : ∀ w : Fin 8, ¬ smallEven w = false → smallPointed.adj w 5 = 0 →
        smallPointed.adj w 6 = 0 → smallPointed.adj w 7 = 0 → w = smallPointed.base := by
      decide
    exact ⟨Equiv.refl _, (key w hw (hz ⟨5, by decide⟩ (by decide)) (hz ⟨6, by decide⟩ (by decide))
      (hz ⟨7, by decide⟩ (by decide))).symm, fun _ _ => rfl⟩

end FarTopology.Subfactor.TwoDTwo
