/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.GabberKac.Defs
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.SmallRank
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Prod

/-!
# The components of a Cartan datum

A Cartan datum on a finite index type is the orthogonal sum of indecomposable ones: its indices
fall into the connected components of its Dynkin graph.  The roots of an orthogonal sum are the
roots of the summands.

## Main results

* `QuantumGroup.CartanDatum.exists_sigma_isIndecomposable`: the decomposition.
* `QuantumGroup.CartanDatum.roots_sigma`: the roots of an orthogonal sum.
-/

namespace QuantumGroup

namespace CartanDatum

open Function

variable {I J : Type*} {C : CartanDatum I}

/-- A datum inside one of finite type is of finite type. -/
theorem IsFiniteType.comap [Fintype I] [Fintype J] (hC : C.IsFiniteType) (f : J → I)
    (hf : Injective f) : (C.comap f hf).IsFiniteType := fun β hβ => by
  classical
  have h0 : extend f β 0 ≠ 0 := fun h => hβ (funext fun j => by
    simpa [hf.extend_apply] using congrFun h (f j))
  refine lt_of_lt_of_eq (hC _ h0) ?_
  have hw : ∀ i, C.toWeight (extend f β 0) (f i) = (C.comap f hf).toWeight β i := fun i => by
    rw [toWeight_apply, toWeight_apply]
    refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun j => ?_).symm
    · simp [extend_apply' _ _ _ fun ⟨j, hj⟩ => hx ⟨j, hj⟩]
    · simp [hf.extend_apply, CartanDatum.comap]
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun j => ?_).symm
  · simp [extend_apply' _ _ _ fun ⟨j, hj⟩ => hx ⟨j, hj⟩]
  · simp only [hf.extend_apply, hw, CartanDatum.comap]

variable (C)

/-- A Cartan datum on a finite index type is an orthogonal sum of indecomposable data. -/
theorem exists_sigma_isIndecomposable [Fintype I] :
    ∃ (r : ℕ) (N : Fin r → ℕ) (e : (Σ j, Fin (N j)) ≃ I),
      (∀ j, (C.comap (fun i => e ⟨j, i⟩) (e.injective.comp sigma_mk_injective)).IsIndecomposable) ∧
        ∀ j j' i i', j ≠ j' → C.cartan (e ⟨j, i⟩) (e ⟨j', i'⟩) = 0 := by
  classical
  let Γ : SimpleGraph I := SimpleGraph.fromRel fun i j => C.cartan i j ≠ 0
  let q := Finite.equivFin Γ.ConnectedComponent
  let κ : I → Fin (Nat.card Γ.ConnectedComponent) := fun i => q (Γ.connectedComponentMk i)
  have hκ : Surjective κ := fun j => by
    obtain ⟨i, hi⟩ := (q.symm j).exists_rep
    exact ⟨i, show q (Γ.connectedComponentMk i) = j by
      rw [show Γ.connectedComponentMk i = q.symm j from hi, q.apply_symm_apply]⟩
  have hadj : ∀ {x y}, Γ.Adj x y → κ x = κ y := fun h =>
    congrArg q (SimpleGraph.ConnectedComponent.eq.2 h.reachable)
  let e : (Σ j, Fin (Nat.card {i // κ i = j})) ≃ I :=
    (Equiv.sigmaCongrRight fun j => (Finite.equivFin {i // κ i = j}).symm).trans
      (Equiv.sigmaFiberEquiv κ)
  have hfib : ∀ j (i : Fin (Nat.card {i // κ i = j})), κ (e ⟨j, i⟩) = j := fun j i =>
    ((Finite.equivFin {i // κ i = j}).symm i).2
  have hex : ∀ j x, κ x = j → ∃ i, e ⟨j, i⟩ = x := fun j x hx =>
    ⟨Finite.equivFin {i // κ i = j} ⟨x, hx⟩, by simp [e]⟩
  refine ⟨_, _, e, fun j => ⟨?_, fun S hS hclosed => ?_⟩, fun j j' i i' hne => ?_⟩
  · obtain ⟨x, hx⟩ := hκ j
    exact ⟨(hex j x hx).choose⟩
  · obtain ⟨i₀, hi₀⟩ := hS
    refine Finset.eq_univ_of_forall fun k => ?_
    have hreach : Γ.Reachable (e ⟨j, i₀⟩) (e ⟨j, k⟩) := SimpleGraph.ConnectedComponent.eq.1
      (q.injective ((hfib j i₀).trans (hfib j k).symm))
    have key : ∀ y, Relation.ReflTransGen Γ.Adj (e ⟨j, i₀⟩) y → ∃ i ∈ S, e ⟨j, i⟩ = y := by
      intro y hy
      induction hy with
      | refl => exact ⟨i₀, hi₀, rfl⟩
      | @tail y z _ hyz ih =>
        obtain ⟨i, hi, rfl⟩ := ih
        obtain ⟨i', rfl⟩ := hex j z ((hadj hyz).symm.trans (hfib j i))
        refine ⟨i', by_contra fun hi' => ?_, rfl⟩
        have h0 : C.cartan (e ⟨j, i⟩) (e ⟨j, i'⟩) = 0 := hclosed i hi i' hi'
        obtain ⟨-, h1 | h1⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hyz
        · exact h1 h0
        · exact h1 ((mul_eq_zero.1 (show (C.d (e ⟨j, i'⟩) : ℤ) * C.cartan (e ⟨j, i'⟩) (e ⟨j, i⟩) = 0
            by rw [C.symm, h0, mul_zero])).resolve_left (by exact_mod_cast (C.d_pos _).ne'))
    obtain ⟨i, hi, hik⟩ := key _ ((Γ.reachable_iff_reflTransGen _ _).1 hreach)
    obtain rfl : i = k := eq_of_heq (Sigma.mk.inj_iff.1 (e.injective hik)).2
    exact hi
  · by_contra h
    exact hne ((hfib j i).symm.trans ((hadj ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨fun h' => hne (congrArg Sigma.fst (e.injective h')), Or.inl h⟩)).trans (hfib j' i')))

section Sum

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
  (C : CartanDatum (Σ j, I j)) (D : ∀ j, CartanDatum (I j))
  (hsame : ∀ j i i', C.cartan ⟨j, i⟩ ⟨j, i'⟩ = (D j).cartan i i')
  (hother : ∀ j j' i i', j ≠ j' → C.cartan ⟨j, i⟩ ⟨j', i'⟩ = 0)

include hsame hother

/-- The weight of an element of the root lattice of a summand, extended by zero. -/
theorem toWeight_extend_sigmaMk (j : J) (β : I j → ℤ) :
    C.toWeight (extend (Sigma.mk j) β 0) = extend (Sigma.mk j) ((D j).toWeight β) 0 := by
  classical
  funext x
  obtain ⟨j', i⟩ := x
  rw [toWeight_apply, ← Fintype.sum_of_injective (Sigma.mk j) sigma_mk_injective
    (fun i' => β i' * C.cartan ⟨j', i⟩ ⟨j, i'⟩) _
    (fun y hy => by simp [extend_apply' _ _ _ fun ⟨i', h⟩ => hy ⟨i', h⟩])
    fun i' => by rw [sigma_mk_injective.extend_apply]]
  by_cases h : j' = j
  · subst h
    simp [sigma_mk_injective.extend_apply, toWeight_apply, hsame]
  · rw [extend_apply' _ _ _ fun ⟨i', hi'⟩ => h (congrArg Sigma.fst hi').symm]
    simp [hother j' j i _ h]

/-- **The roots of an orthogonal sum** are those of the summands. -/
theorem roots_sigma :
    C.roots = ⋃ j, (fun β : I j → ℤ => extend (Sigma.mk j) β 0) '' (D j).roots := by
  classical
  have hsingle : ∀ j i, extend (Sigma.mk j) (Pi.single i 1) 0 =
      (Pi.single ⟨j, i⟩ 1 : (Σ j, I j) → ℤ) := fun j i => funext fun x => by
    obtain ⟨j', i'⟩ := x
    by_cases h : j' = j
    · subst h
      simp [sigma_mk_injective.extend_apply, Pi.single_apply]
    · rw [extend_apply' _ _ _ fun ⟨i'', hi⟩ => h (congrArg Sigma.fst hi).symm,
        Pi.single_eq_of_ne fun hi => h (congrArg Sigma.fst hi), Pi.zero_apply]
  have hrefl : ∀ j i β, C.rootReflection ⟨j, i⟩ (extend (Sigma.mk j) β 0) =
      extend (Sigma.mk j) ((D j).rootReflection i β) 0 := fun j i β => by
    rw [rootReflection, rootReflection, toWeight_extend_sigmaMk C D hsame hother,
      sigma_mk_injective.extend_apply, ← hsingle]
    funext x
    by_cases hx : ∃ i', Sigma.mk j i' = x
    · obtain ⟨i', rfl⟩ := hx
      simp [sigma_mk_injective.extend_apply]
    · simp [extend_apply' _ _ _ hx]
  refine Set.Subset.antisymm (C.roots_subset_of_stable ?_ ?_) ?_
  · rintro ⟨j, i⟩
    exact Set.mem_iUnion.2 ⟨j, _, (D j).single_mem_roots i, hsingle j i⟩
  · rintro ⟨j', i⟩ x hx
    obtain ⟨j, β, hβ, rfl⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    by_cases h : j' = j
    · subst h
      exact ⟨_, (D j').rootReflection_mem_roots i hβ, (hrefl j' i β).symm⟩
    · refine ⟨β, hβ, ?_⟩
      rw [rootReflection, toWeight_extend_sigmaMk C D hsame hother,
        extend_apply' _ _ _ fun ⟨i', hi'⟩ => h (congrArg Sigma.fst hi').symm]
      simp
  · simp only [Set.iUnion_subset_iff, Set.image_subset_iff]
    intro j β hβ
    exact (D j).roots_induction (P := fun β => extend (Sigma.mk j) β 0 ∈ C.roots)
      (fun i => by rw [hsingle]; exact C.single_mem_roots _)
      (fun i β _ h => by rw [← hrefl]; exact C.rootReflection_mem_roots _ h) hβ

end Sum

end CartanDatum

end QuantumGroup
