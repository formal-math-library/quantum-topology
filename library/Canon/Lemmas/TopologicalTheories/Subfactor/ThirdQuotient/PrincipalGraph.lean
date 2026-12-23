/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.ThirdQuotient.Fusion
import Canon.Lemmas.TopologicalTheories.Subfactor.ThirdQuotient.Pointed
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Bimodules
import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraphOfTable

/-!
# The principal graph of the crossed 2D2 category

Let `N` be a subalgebra of `M` with the algebraic data of a subfactor of finite index, and let
bimodules `T`, `S`, `E` over `N` satisfy the crossed 2D2 rules with `M` as generator, their
twelve products being orthonormal. These twelve are even and make the graph of eighteen vertices
the principal graph.

## Main statements

* `FarTopology.Subfactor.ThirdQuotient.isEvenBimodule_family`
* `FarTopology.Subfactor.ThirdQuotient.isPrincipalGraph_principalPointed`
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module Subfactor
  SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor.ThirdQuotient

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {Ex : M →ₗ[ℂ] M} (hEN : ∀ x, Ex x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, Ex (n * x) = n * Ex x) (hEr : ∀ n ∈ N, ∀ x, Ex (x * n) = Ex x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * Ex (bs j * x) = x)
  (hbs : ∀ x, ∑ j, Ex (x * b j) * bs j = x)
  {K' : ObjectProperty (BimodCatB ℂ ↥N)} {T S E : BimodCatB ℂ ↥N}

/-- The vertices of the principal graph at the twelve objects. -/
def familyVertex (p : Fin 6 × Bool) : EvenVertex :=
  ⟨⟨(bif p.2 then 6 else 0) + (p.1 : ℕ), by cases p.2 <;> simp <;> omega⟩,
    by cases p.2 <;> simp <;> omega⟩

omit [Fintype ι] in
/-- The twelve bimodules are even. -/
theorem isEvenBimodule_family (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (h : Rules (inclusionBimodule N) T S E) (hT : K' T) (hS : K' S) (hE : K' E)
    (horth : ∀ p q, finrank ℂ (family T S E p ⟶ family T S E q) = if p = q then 1 else 0)
    (p : Fin 6 × Bool) : IsEvenBimodule N (family T S E p) := by
  have hK := prop_family hK' hT hS hE
  have hright := h.hasMultiplicity_tensor_gen hK' hT hS hE
  have step : ∀ p q, rightTable p q ≠ 0 → IsEvenBimodule N (family T S E p) →
      IsEvenBimodule N (family T S E q) := by
    intro p q hpq hp
    obtain ⟨Z, -, ⟨e⟩⟩ := hK'.exists_iso_biprod (hK q) (hright p).1
      (by rw [horth, if_pos rfl])
      (by rw [(hright p).finrank_hom_left hK'.toIsSchurClass hK horth q]; exact hpq)
    exact (hp.tensor (isEvenBimodule_inclusionBimodule N)).of_retract
      ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  have h0 : IsEvenBimodule N (family T S E (0, false)) := isEvenBimodule_unit N
  have h2 := step _ (2, false) (by decide) h0
  have h9 := step _ (3, true) (by decide) h0
  have h11 := step _ (5, true) (by decide) h2
  have h1 := step _ (1, false) (by decide) h9
  have h4 := step _ (4, false) (by decide) h11
  exact match p with
    | (0, false) => h0
    | (1, false) => h1
    | (2, false) => h2
    | (3, false) => step _ _ (by decide) h1
    | (4, false) => h4
    | (5, false) => step _ _ (by decide) h4
    | (0, true) => step _ _ (by decide) h11
    | (1, true) => step _ _ (by decide) h1
    | (2, true) => step _ _ (by decide) h9
    | (3, true) => h9
    | (4, true) => step _ _ (by decide) h1
    | (5, true) => h11

include hEN hEl hEr hb hbs

/-- **The principal graph of the twelve bimodules.** -/
theorem isPrincipalGraph_principalPointed
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (h : Rules (inclusionBimodule N) T S E) (hT : K' T) (hS : K' S) (hE : K' E)
    (horth : ∀ p q, finrank ℂ (family T S E p ⟶ family T S E q) = if p = q then 1 else 0) :
    IsPrincipalGraph N principalPointed := by
  let v : Fin 6 × Bool ≃ EvenVertex := Equiv.ofBijective familyVertex (by decide)
  have htable : ∀ p q, rightTable p q =
      ∑ x, principalPointed.adj (v p).1 x * principalPointed.adj (v q).1 x := by
    change ∀ p q, rightTable p q =
      ∑ x, principalPointed.adj (familyVertex p).1 x * principalPointed.adj (familyVertex q).1 x
    decide +kernel
  refine isPrincipalGraph_of_table hEN hEl hEr b bs hb hbs hNN hNT hK' principalPointed
    (fun w => (w : ℕ) < 12) (by decide) v (isEvenBimodule_family hK' h hT hS hE horth) horth ?_
    (fun p => ?_) principalPointed_bipartite principalPointed_rigid
  · have h0 : v.symm ⟨principalPointed.base, by decide⟩ = (0, false) :=
      (Equiv.symm_apply_eq v).2 (Subtype.ext rfl)
    rw [h0]
    exact ⟨Iso.refl _⟩
  · simp only [← htable p]
    exact h.hasMultiplicity_tensor_gen hK' hT hS hE p

end FarTopology.Subfactor.ThirdQuotient
