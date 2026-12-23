/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.Structure.Primitive
import Canon.Lemmas.WFoam.Translate.Vertex

/-!
# Primitive series of arrow diagrams on strands

A series of arrow diagrams on strands has primitive terms exactly when it is a sum of trees and of
wheels, and then the trees and the wheels are determined.

## Main results

* `WFoamB.ArrowAlgebra.component_wheelSum_word`: a cyclic word goes to its wheel, cut at any spoke.
* `WFoamB.ArrowAlgebra.wheelSum_injective`: a sum of wheels determines its class.
* `WFoamB.ArrowAlgebra.primitive_iff_existsUnique`: trees and wheels are all primitive series.
-/

open GradedCompletion (component)
open scoped TensorProduct

namespace WFoamB

namespace ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- **A cyclic word goes to its wheel**, in the degree of its length; every spoke of the wheel may
be used to expand it into arrow diagrams. -/
theorem component_wheelSum_word (v : List (Fin n)) (r d : ℕ) :
    component (degreePart K n) d
      (wheelSum (Submodule.Quotient.mk (KV.tr.mk (v.map KV.Ass.gen).prod))) =
    if d = v.length then
      ((StrandDiagram.wheelTerms (v.rotate r)).map fun t => (t.1 : K) • of K t.2).sum else 0 := by
  rw [wheelSum_mk, StrandWords.component_wheelSum,
    StrandWords.map_eq_sum_repr _ (GradedCompletion.component_mem d _)]
  have hc (w : Fin d → Fin n) : (FreeAlgebra.basisFreeMonoid K (Fin n)).repr
      (component (FreeAlgebra.gradedPart K (Fin n)) d (v.map KV.Ass.gen).prod)
        (FreeMonoid.ofList (List.ofFn w)) = if List.ofFn w = v then 1 else 0 := by
    have := KV.Ass.coeff_eq_repr_component (List.ofFn w)
      ((v.map KV.Ass.gen).prod : KV.Ass K (Fin n))
    rwa [List.length_ofFn, KV.Ass.coeff_prod_map_gen, eq_comm] at this
  simp only [hc, StrandWords.wheelMap_basis, ite_smul, one_smul, zero_smul]
  split_ifs with hd
  · subst hd
    rw [Finset.sum_eq_single v.get, if_pos (List.ofFn_get v), List.ofFn_get]
    · exact (StrandWords.wheelClass_rotate v r).symm
    · exact fun w _ hw => if_neg fun h => hw (List.ofFn_injective (h.trans (List.ofFn_get v).symm))
    · exact fun h => absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun w _ => if_neg fun h => hd (by rw [← h, List.length_ofFn])

/-- **A sum of wheels determines its class** modulo the words of length one. -/
theorem wheelSum_injective : Function.Injective (wheelSum (K := K) (n := n)) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective x
  rw [wheelSum_mk, wheelSum_mk_eq_zero_iff] at hb
  have hs : KV.tr.mk f = KV.tr.mk (∑ k, KV.Ass.coeff [k] f • KV.Ass.gen k) := by
    rw [← sub_eq_zero, ← map_sub, KV.tr.mk_eq_zero_iff_sum_coeff_rotate]
    intro w hw
    simp only [map_sub, map_sum, map_smul, KV.Ass.coeff_gen, smul_eq_mul, Finset.sum_sub_distrib]
    match w, hw with
    | [a], _ => simp
    | a :: b :: w, _ =>
      rw [hb _ (by simp), zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg fun h => ?_, mul_zero]
      simpa using congrArg List.length h
  rw [Submodule.Quotient.mk_eq_zero, hs, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[k], rfl, by simp⟩)

/-- **Trees and wheels are all primitive series.** The terms of a series of arrow diagrams on
strands are primitive if and only if it is the sum of trees `u(D, α)` and wheels `ι(b)`, and then
`D`, `α` and `b` are unique. -/
theorem primitive_iff_existsUnique (ℓ : GradedCompletion (degreePart K n)) :
    (∀ d, StrandWords.comul K n (component (degreePart K n) d ℓ) =
      component (degreePart K n) d ℓ ⊗ₜ 1 + 1 ⊗ₜ component (degreePart K n) d ℓ) ↔
    ∃! p : (KV.tder K n × (Fin n → K)) × (KV.tr K (Fin n) ⧸ KV.tr.degreePart K (Fin n) 1),
      ℓ = upper p.1.1 p.1.2 + wheelSum p.2 := by
  constructor
  · intro h
    obtain ⟨D, α, b, rfl⟩ := StrandWords.exists_upper_add_wheelSum fun d =>
      StrandWords.mem_connected_iff_comul.2 ⟨GradedCompletion.component_mem d ℓ, h d⟩
    refine ⟨((D, α), Submodule.Quotient.mk b), rfl, ?_⟩
    rintro ⟨⟨D', α'⟩, b'⟩ h'
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b'
    obtain ⟨f, rfl⟩ := KV.tr.mk_surjective x
    obtain ⟨g, rfl⟩ := KV.tr.mk_surjective b
    obtain ⟨rfl, rfl, -⟩ := eq_of_upper_add_wheelSum_eq h'
    exact Prod.ext rfl (wheelSum_injective (add_left_cancel h')).symm
  · rintro ⟨⟨⟨D, α⟩, b⟩, rfl, -⟩ d
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact StrandWords.comul_of_mem_connected
      (StrandWords.component_upper_add_wheelSum_mem_connected D α f d)

end ArrowAlgebra

end WFoamB
