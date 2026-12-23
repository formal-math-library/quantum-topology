import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Integer dual systems adapted to a rational subspace

Let `W` be a subspace of `ℚ ^ ι` and `u` a nonzero lattice vector in `W`.  There are integer
vectors `γ k` and `ν k`, indexed by a finite set `κ` with as many elements as `ι`, a subset `G`
of `κ`, an index `k₀` outside `G` and a positive integer `D` such that `γ k₀ = u`,
`ν k ⬝ γ l = D` for `k = l` and `0` otherwise, the `γ l` with `l` outside `G` lie in `W`, and a
lattice vector lies in `W` exactly when the `ν k`, `k ∈ G`, vanish on it: the `γ k` are the
members, cleared of denominators, of a basis of `ℚ ^ ι` that extends a basis of `W` through `u`,
and the `ν k` are the members of the dual basis multiplied by a common denominator.

* `QHolonomic.Orthant.exists_nat_mul_eq_intCast`: common denominators.
* `QHolonomic.Orthant.exists_adapted_dual`: the dual system.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Finset Module

namespace QHolonomic.Orthant

/-- A finite family `x` of rational numbers has a common denominator: a positive integer `d`
with all `d * x a` integers.  If the `x a` are integers, one can take `d = 1`. -/
theorem exists_nat_mul_eq_intCast {α : Type*} [Fintype α] (x : α → ℚ) :
    ∃ (d : ℕ) (y : α → ℤ), 0 < d ∧ (∀ a, (y a : ℚ) = d * x a) ∧
      ∀ z : α → ℤ, (∀ a, (z a : ℚ) = x a) → d = 1 ∧ y = z := by
  classical
  refine ⟨∏ a, (x a).den, fun a => (x a).num * ∏ b ∈ univ.erase a, ((x b).den : ℤ),
    Finset.prod_pos fun a _ => (x a).den_pos, fun a => ?_, fun z hz => ?_⟩
  · rw [← Finset.mul_prod_erase univ (fun b => (x b).den) (mem_univ a)]
    push_cast
    rw [mul_right_comm, Rat.den_mul_eq_num]
  · have hden : ∀ a, (x a).den = 1 := fun a => by rw [← hz a, Rat.den_intCast]
    refine ⟨Finset.prod_eq_one fun a _ => hden a, funext fun a => ?_⟩
    rw [Finset.prod_eq_one fun b _ => by rw [hden b, Nat.cast_one], mul_one, ← hz a,
      Rat.num_intCast]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integer dual systems adapted to a subspace `W` of `ℚ ^ ι` and a nonzero lattice vector `u` of
`W`: integer vectors `γ k`, `ν k` with `ν k ⬝ γ l = D δ_(k l)`, `D > 0`, such that `γ k₀ = u`,
the `γ l` with `l ∉ G` lie in `W`, and `W` is cut out on the lattice by the `ν k`, `k ∈ G`. -/
theorem exists_adapted_dual (W : Submodule ℚ (ι → ℚ)) (u : ι → ℤ)
    (hu : (fun i => (u i : ℚ)) ∈ W) (hu0 : u ≠ 0) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (G : Finset κ) (k₀ : κ)
      (γ ν : κ → ι → ℤ) (D : ℕ),
      Fintype.card κ = Fintype.card ι ∧ k₀ ∉ G ∧ 0 < D ∧ γ k₀ = u ∧
      (∀ k l, ∑ i, ν k i * γ l i = if k = l then (D : ℤ) else 0) ∧
      (∀ l, l ∉ G → (fun i => (γ l i : ℚ)) ∈ W) ∧
      (∀ n : ι → ℤ, (fun i => (n i : ℚ)) ∈ W ↔ ∀ k ∈ G, ∑ i, ν k i * n i = 0) := by
  classical
  have hu'0 : (fun i => (u i : ℚ)) ≠ 0 := fun h => hu0 (funext fun i => by
    have h1 : (u i : ℚ) = 0 := congrFun h i
    exact_mod_cast h1)
  -- a basis of `W` through `u`, extended to a basis of the whole space
  have hs : LinearIndepOn ℚ id ({fun i => (u i : ℚ)} : Set (ι → ℚ)) :=
    (linearIndepOn_singleton_iff ℚ).mpr hu'0
  have hsW : ({fun i => (u i : ℚ)} : Set (ι → ℚ)) ⊆ W := Set.singleton_subset_iff.mpr hu
  have ht₁W : hs.extend hsW ⊆ W := hs.extend_subset hsW
  have hWt₁ : (W : Set (ι → ℚ)) ⊆ Submodule.span ℚ (hs.extend hsW) := hs.subset_span_extend hsW
  have hli : LinearIndepOn ℚ id (hs.extend hsW) := hs.linearIndepOn_extend hsW
  have hu't₁ : (fun i => (u i : ℚ)) ∈ hs.extend hsW := hs.subset_extend hsW rfl
  have ht₁₂ : hs.extend hsW ⊆ hli.extend (Set.subset_univ _) := hli.subset_extend _
  have hb₀ : ∀ x : hli.extend (Set.subset_univ _), Basis.extend hli x = x :=
    Basis.extend_apply_self hli
  -- the index set `Fin (card ι)`
  have : Fintype (hli.extend (Set.subset_univ _)) :=
    FiniteDimensional.fintypeBasisIndex (Basis.extend hli)
  have hcard : Fintype.card (hli.extend (Set.subset_univ _)) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis (Basis.extend hli), Module.finrank_fintype_fun_eq_card]
  obtain ⟨e⟩ : Nonempty (hli.extend (Set.subset_univ _) ≃ Fin (Fintype.card ι)) :=
    ⟨Fintype.equivFinOfCardEq hcard⟩
  have hb : ∀ k, (Basis.extend hli).reindex e k = (e.symm k : ι → ℚ) := fun k => by
    rw [Basis.reindex_apply, hb₀]
  -- the members of the basis, cleared of denominators
  choose d γ hd hγ hint using fun k : Fin (Fintype.card ι) =>
    exists_nat_mul_eq_intCast ((Basis.extend hli).reindex e k)
  have hc : ∀ k, ((Basis.extend hli).reindex e).unitsSMul
      (fun k => Units.mk0 (d k : ℚ) (Nat.cast_ne_zero.mpr (hd k).ne')) k =
        fun i => (γ k i : ℚ) := fun k => by
    rw [Basis.unitsSMul_apply]
    funext i
    rw [hγ k i]
    rfl
  -- the coordinates in that basis, cleared of denominators
  obtain ⟨D, ν, hD, hν, -⟩ := exists_nat_mul_eq_intCast
    fun p : Fin (Fintype.card ι) × ι => (((Basis.extend hli).reindex e).unitsSMul
      (fun k => Units.mk0 (d k : ℚ) (Nat.cast_ne_zero.mpr (hd k).ne'))).coord p.1 (Pi.single p.2 1)
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hcoord : ∀ (k : Fin (Fintype.card ι)) (x : ι → ℚ), ∑ i, (ν (k, i) : ℚ) * x i =
      D * (((Basis.extend hli).reindex e).unitsSMul
        (fun k => Units.mk0 (d k : ℚ) (Nat.cast_ne_zero.mpr (hd k).ne'))).coord k x := by
    intro k x
    rw [LinearMap.pi_apply_eq_sum_univ _ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsingle : (fun j => if i = j then (1 : ℚ) else 0) = Pi.single i 1 := by
      funext j
      rw [Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [hν (k, i), hsingle, smul_eq_mul]
    ring
  have hself : ∀ k l : Fin (Fintype.card ι), (((Basis.extend hli).reindex e).unitsSMul
      (fun k => Units.mk0 (d k : ℚ) (Nat.cast_ne_zero.mpr (hd k).ne'))).coord k
        (fun i => (γ l i : ℚ)) = if k = l then 1 else 0 := by
    intro k l
    rw [← hc l, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have hmemW : ∀ l : Fin (Fintype.card ι), ((e.symm l : ι → ℚ) ∈ hs.extend hsW) →
      (fun i => (γ l i : ℚ)) ∈ W := by
    intro l hl
    rw [← hc l, Basis.unitsSMul_apply, hb]
    exact W.smul_mem _ (ht₁W hl)
  refine ⟨Fin (Fintype.card ι), inferInstance, inferInstance,
    univ.filter fun k => (e.symm k : ι → ℚ) ∉ hs.extend hsW,
    e ⟨fun i => (u i : ℚ), ht₁₂ hu't₁⟩, γ, fun k i => ν (k, i), D, Fintype.card_fin _, ?_, hD, ?_,
    ?_, ?_, ?_⟩
  · rw [mem_filter, Equiv.symm_apply_apply]
    exact fun h => h.2 hu't₁
  · refine (hint _ u fun i => ?_).2
    rw [hb, Equiv.symm_apply_apply]
  · intro k l
    have h := hcoord k fun i => (γ l i : ℚ)
    rw [hself] at h
    have h' : ((∑ i, ν (k, i) * γ l i : ℤ) : ℚ) = ((if k = l then (D : ℤ) else 0 : ℤ) : ℚ) := by
      push_cast
      rw [h]
      split_ifs <;> simp
    exact_mod_cast h'
  · intro l hl
    refine hmemW l ?_
    by_contra h
    exact hl (mem_filter.mpr ⟨mem_univ l, h⟩)
  · intro n
    have hiff : ∀ k : Fin (Fintype.card ι), ∑ i, ν (k, i) * n i = 0 ↔
        (((Basis.extend hli).reindex e).unitsSMul
          (fun k => Units.mk0 (d k : ℚ) (Nat.cast_ne_zero.mpr (hd k).ne'))).coord k
            (fun i => (n i : ℚ)) = 0 := by
      intro k
      have h := hcoord k fun i => (n i : ℚ)
      constructor
      · intro h0
        have h1 : ((∑ i, ν (k, i) * n i : ℤ) : ℚ) = 0 := by rw [h0, Int.cast_zero]
        push_cast at h1
        rw [h] at h1
        exact (mul_eq_zero.mp h1).resolve_left hDne
      · intro h0
        rw [h0, mul_zero] at h
        exact_mod_cast h
    constructor
    · intro hn k hk
      rw [hiff]
      have hk' : (e.symm k : ι → ℚ) ∉ hs.extend hsW := (mem_filter.mp hk).2
      have hspan := hWt₁ hn
      generalize (fun i => (n i : ℚ)) = x at hspan
      induction hspan using Submodule.span_induction with
      | mem x hx =>
        have hx' : x = (d (e ⟨x, ht₁₂ hx⟩) : ℚ)⁻¹ • fun i => (γ (e ⟨x, ht₁₂ hx⟩) i : ℚ) := by
          rw [← hc, Basis.unitsSMul_apply, hb, Equiv.symm_apply_apply, Units.smul_mk0, smul_smul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hd _).ne'), one_smul]
        rw [hx', map_smul, hself, if_neg, smul_zero]
        rintro rfl
        rw [Equiv.symm_apply_apply] at hk'
        exact hk' hx
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, hx, smul_zero]
    · intro hn
      rw [← Basis.sum_repr (((Basis.extend hli).reindex e).unitsSMul
        (fun k => Units.mk0 (d k : ℚ) (Nat.cast_ne_zero.mpr (hd k).ne'))) fun i => (n i : ℚ)]
      refine W.sum_mem fun l _ => ?_
      by_cases hl : (e.symm l : ι → ℚ) ∈ hs.extend hsW
      · rw [hc]
        exact W.smul_mem _ (hmemW l hl)
      · have h0 := (hiff l).mp (hn l (mem_filter.mpr ⟨mem_univ l, hl⟩))
        rw [Basis.coord_apply] at h0
        rw [h0, zero_smul]
        exact W.zero_mem

end QHolonomic.Orthant
