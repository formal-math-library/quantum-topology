/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Fusion
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Pointed
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Bimodules
import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraphOfTable

/-!
# The larger 2D2 graph as a principal graph

Let `N` be a subalgebra of `M` with the algebraic data of a subfactor of finite index, and let two
bimodules over `N` satisfy the fusion rules of 2D2 with `M` as generator, their six products being
orthonormal. These six are even and make the larger 2D2 graph the principal graph.

## Main statements

* `FarTopology.Subfactor.TwoDTwo.isEvenBimodule_family`
* `FarTopology.Subfactor.TwoDTwo.isPrincipalGraph_bigPointed`
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module Subfactor
  SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor.TwoDTwo

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {K' : ObjectProperty (BimodCatB ℂ ↥N)} {T S : BimodCatB ℂ ↥N}

/-- The vertices of the larger graph at the six objects. -/
def familyVertex : Fin 6 → BigEvenVertex :=
  ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩,
    ⟨5, by decide⟩]

omit [Fintype ι] in
/-- The six bimodules are even. -/
theorem isEvenBimodule_family (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (h : Rules (inclusionBimodule N) T S) (hT : K' T) (hS : K' S)
    (horth : ∀ i j, finrank ℂ (family T S i ⟶ family T S j) = if i = j then 1 else 0)
    (a : Fin 6) : IsEvenBimodule N (family T S a) := by
  have hK := prop_family hK' hT hS
  have hright := h.hasMultiplicity_tensor_gen hK' hT hS
  have step : ∀ a b, rightTable a b ≠ 0 → IsEvenBimodule N (family T S a) →
      IsEvenBimodule N (family T S b) := by
    intro a b hab ha
    obtain ⟨Z, -, ⟨e⟩⟩ := hK'.exists_iso_biprod (hK b) (hright a).1
      (by rw [horth, if_pos rfl])
      (by rw [(hright a).finrank_hom_left hK'.toIsSchurClass hK horth b]; exact hab)
    exact (ha.tensor (isEvenBimodule_inclusionBimodule N)).of_retract
      ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  have h0 : IsEvenBimodule N (family T S 0) := isEvenBimodule_unit N
  have h1 := step 0 1 (by decide) h0
  exact match a with
    | 0 => h0
    | 1 => h1
    | 2 => step 1 2 (by decide) h1
    | 3 => step 1 3 (by decide) h1
    | 4 => step 1 4 (by decide) h1
    | 5 => step 1 5 (by decide) h1

include hEN hEl hEr hb hbs

/-- **The larger 2D2 graph as the principal graph of the six bimodules.** -/
theorem isPrincipalGraph_bigPointed
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (h : Rules (inclusionBimodule N) T S) (hT : K' T) (hS : K' S)
    (horth : ∀ i j, finrank ℂ (family T S i ⟶ family T S j) = if i = j then 1 else 0) :
    IsPrincipalGraph N bigPointed := by
  let v : Fin 6 ≃ BigEvenVertex := Equiv.ofBijective familyVertex (by decide)
  have htable : ∀ a a', rightTable a a' =
      ∑ x, bigPointed.adj (v a).1 x * bigPointed.adj (v a').1 x := by
    change ∀ a a', rightTable a a' =
      ∑ x, bigPointed.adj (familyVertex a).1 x * bigPointed.adj (familyVertex a').1 x
    decide +kernel
  refine isPrincipalGraph_of_table hEN hEl hEr b bs hb hbs hNN hNT hK' bigPointed
    (fun w => bigEven w = true) (by decide) v (isEvenBimodule_family hK' h hT hS horth) horth ?_
    (fun a => ?_) bigPointed_bipartite bigPointed_rigid
  · have h0 : v.symm ⟨bigPointed.base, by decide⟩ = 0 :=
      (Equiv.symm_apply_eq v).2 (Subtype.ext rfl)
    rw [h0]
    exact ⟨Iso.refl _⟩
  · simp only [← htable a]
    exact h.hasMultiplicity_tensor_gen hK' hT hS a

end FarTopology.Subfactor.TwoDTwo
