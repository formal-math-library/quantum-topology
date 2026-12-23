import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Mathlib.GroupTheory.Perm.Fin

/-!
# The faces of an ordered simplex opposite to its vertices

Let `K` be a simplicial complex with a total order on its vertices and let `v₀ < … < vₙ₊₁` be the
vertices of an `(n + 1)`-simplex `μ`. The face of `μ` opposite to `vᵢ` is
`K.orderedFace (Fin.succAboveOrderEmb i) μ`. This file collects what the signs of such faces
need: the vertices of these faces, that every `n`-simplex contained in `μ` is one of them, the
value of an orientation on a list whose `i`-th entry is moved to the front, and the sign of a
permutation in terms of the permutation that it induces on the entries other than one.
-/

universe u

open Geometry

namespace Geometry.SimplicialComplex

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] {n : ℕ}

/-- The increasing list of the vertices of a simplex is an ordered face of the complex. -/
theorem Simplices.isOrderedFace_orderEmbOfFin [DecidableEq E] (μ : K.Simplices n) :
    K.IsOrderedFace fun i => (μ.1.orderEmbOfFin μ.2.2 i : E) := by
  refine ⟨Subtype.val_injective.comp (μ.1.orderEmbOfFin μ.2.2).injective, ?_⟩
  have hface := μ.2.1
  rw [← Finset.map_orderEmbOfFin_univ μ.1 μ.2.2, Finset.map_map, Finset.map_eq_image] at hface
  exact hface

/-- The vertices of an ordered face of a simplex are vertices of the simplex. -/
theorem orderedFace_subset {k : ℕ} (j : Fin (k + 1) ↪o Fin (n + 1)) (τ : K.Simplices n) :
    (K.orderedFace j τ).1 ⊆ τ.1 := fun v hv => by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
  exact Finset.orderEmbOfFin_mem τ.1 τ.2.2 (j i)

/-- The `i`-th vertex of the ordered face `∂_j τ`, in increasing order, is the `j i`-th vertex
of `τ`. -/
theorem orderEmbOfFin_orderedFace {k : ℕ} (j : Fin (k + 1) ↪o Fin (n + 1)) (τ : K.Simplices n)
    (i : Fin (k + 1)) :
    (K.orderedFace j τ).1.orderEmbOfFin (K.orderedFace j τ).2.2 i =
      τ.1.orderEmbOfFin τ.2.2 (j i) := by
  have he : j.trans (τ.1.orderEmbOfFin τ.2.2) =
      (K.orderedFace j τ).1.orderEmbOfFin (K.orderedFace j τ).2.2 :=
    Finset.orderEmbOfFin_unique' _ fun x => Finset.mem_map_of_mem _ (Finset.mem_univ x)
  rw [← he]
  rfl

/-- The `j`-th vertex of a simplex `μ` lies in the face of `μ` opposite to its `i`-th vertex
exactly when `j ≠ i`. -/
theorem orderEmbOfFin_mem_orderedFace_succAbove (μ : K.Simplices (n + 1)) (i j : Fin (n + 2)) :
    μ.1.orderEmbOfFin μ.2.2 j ∈ (K.orderedFace (Fin.succAboveOrderEmb i) μ).1 ↔ j ≠ i := by
  constructor
  · intro hj
    obtain ⟨l, -, hl⟩ := Finset.mem_map.1 hj
    have hl' : i.succAbove l = j := (μ.1.orderEmbOfFin μ.2.2).injective hl
    rw [← hl']
    exact Fin.succAbove_ne i l
  · intro hj
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hj
    rw [← hl]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ l)

/-- Every `n`-simplex contained in an `(n + 1)`-simplex `μ` is the face of `μ` opposite to one
of its vertices. -/
theorem exists_eq_orderedFace_succAbove {μ : K.Simplices (n + 1)} {κ : K.Simplices n}
    (h : κ.1 ⊆ μ.1) : ∃ i, κ = K.orderedFace (Fin.succAboveOrderEmb i) μ := by
  have hne : ∃ v ∈ μ.1, v ∉ κ.1 := by
    by_contra hcon
    have hsub : μ.1 ⊆ κ.1 := fun v hv => not_not.1 fun hv' => hcon ⟨v, hv, hv'⟩
    have hc := Finset.card_le_card hsub
    rw [μ.2.2, κ.2.2] at hc
    exact absurd hc (Nat.not_succ_le_self _)
  obtain ⟨v, hvμ, hvκ⟩ := hne
  have hv : v ∈ Set.range (μ.1.orderEmbOfFin μ.2.2) := by
    rw [Finset.range_orderEmbOfFin]
    exact hvμ
  obtain ⟨i, rfl⟩ := hv
  refine ⟨i, Subtype.ext (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_)⟩
  · have hw' : w ∈ Set.range (μ.1.orderEmbOfFin μ.2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact h hw
    obtain ⟨j, rfl⟩ := hw'
    refine (orderEmbOfFin_mem_orderedFace_succAbove μ i j).2 ?_
    rintro rfl
    exact hvκ hw
  · rw [κ.2.2, (K.orderedFace (Fin.succAboveOrderEmb i) μ).2.2]

/-- A vertex of an `(n + 1)`-simplex `μ` that is not in the face of `μ` opposite to its `i`-th
vertex is the `i`-th vertex. -/
theorem eq_orderEmbOfFin_of_notMem_orderedFace_succAbove {μ : K.Simplices (n + 1)}
    {i : Fin (n + 2)} {v : K.vertices} (hv : v ∈ μ.1)
    (hvκ : v ∉ (K.orderedFace (Fin.succAboveOrderEmb i) μ).1) : v = μ.1.orderEmbOfFin μ.2.2 i := by
  have hv' : v ∈ Set.range (μ.1.orderEmbOfFin μ.2.2) := by
    rw [Finset.range_orderEmbOfFin]
    exact hv
  obtain ⟨j, rfl⟩ := hv'
  by_contra hne
  exact hvκ ((orderEmbOfFin_mem_orderedFace_succAbove μ i j).2 fun hji => hne (by rw [hji]))

/-- A sum over the vertices `vⱼ` of a simplex `μ` of terms that are taken only when the face of
`μ` opposite to `vᵢ` is contained in `μ` and does not contain `vⱼ` has the single term of
`j = i`. -/
theorem sum_ite_orderedFace_succAbove (μ : K.Simplices (n + 1)) (i : Fin (n + 2))
    (c : Fin (n + 2) → ℤ)
    [∀ j, Decidable ((K.orderedFace (Fin.succAboveOrderEmb i) μ).1 ⊆ μ.1 ∧
      μ.1.orderEmbOfFin μ.2.2 j ∉ (K.orderedFace (Fin.succAboveOrderEmb i) μ).1)] :
    (∑ j : Fin (n + 2), if (K.orderedFace (Fin.succAboveOrderEmb i) μ).1 ⊆ μ.1 ∧
      μ.1.orderEmbOfFin μ.2.2 j ∉ (K.orderedFace (Fin.succAboveOrderEmb i) μ).1 then c j
        else 0) = c i := by
  rw [Finset.sum_eq_single i]
  · exact if_pos ⟨orderedFace_subset _ μ,
      fun h => (orderEmbOfFin_mem_orderedFace_succAbove μ i i).1 h rfl⟩
  · intro j _ hj
    exact if_neg fun h => h.2 ((orderEmbOfFin_mem_orderedFace_succAbove μ i j).2 hj)
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [LinearOrder K.vertices] in
/-- An orientation on a list whose `i`-th entry is moved to the front: the value is multiplied
by `(-1) ^ i`. -/
theorem Orientation.toFun_cons_succAbove [DecidableEq E] (ω : K.Orientation (n + 1))
    (f : Fin (n + 2) → E) (i : Fin (n + 2)) :
    ω.toFun (Fin.cons (f i) fun l => f (i.succAbove l) : Fin (n + 2) → E) =
      (-1) ^ (i : ℕ) * ω.toFun f := by
  have hcomp : (Fin.cons (f i) fun l => f (i.succAbove l) : Fin (n + 2) → E) =
      f ∘ Equiv.symm i.cycleRange := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [Fin.cons_zero, Function.comp_apply, Fin.cycleRange_symm_zero]
    · rw [Fin.cons_succ, Function.comp_apply, Fin.cycleRange_symm_succ]
  rw [hcomp, ω.toFun_comp_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

omit [LinearOrder K.vertices] in
/-- Being an ordered face does not depend on the order of the list. -/
theorem isOrderedFace_comp_perm [DecidableEq E] (f : Fin (n + 1) → E)
    (σ : Equiv.Perm (Fin (n + 1))) : K.IsOrderedFace (f ∘ σ) ↔ K.IsOrderedFace f := by
  unfold IsOrderedFace
  rw [Equiv.injective_comp, ← Finset.image_image, Finset.image_univ_equiv]

/-- The list that starts with the `i`-th vertex of a simplex and goes on with the other
vertices in increasing order is an ordered face of the complex. -/
theorem Simplices.isOrderedFace_cons_succAbove [DecidableEq E] (μ : K.Simplices (n + 1))
    (i : Fin (n + 2)) :
    K.IsOrderedFace (Fin.cons (μ.1.orderEmbOfFin μ.2.2 i : E)
      fun l => (μ.1.orderEmbOfFin μ.2.2 (i.succAbove l) : E) : Fin (n + 2) → E) := by
  have hcomp : (Fin.cons (μ.1.orderEmbOfFin μ.2.2 i : E)
      fun l => (μ.1.orderEmbOfFin μ.2.2 (i.succAbove l) : E) : Fin (n + 2) → E) =
        (fun j => (μ.1.orderEmbOfFin μ.2.2 j : E)) ∘ Equiv.symm i.cycleRange := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [Fin.cons_zero, Function.comp_apply, Fin.cycleRange_symm_zero]
    · rw [Fin.cons_succ, Function.comp_apply, Fin.cycleRange_symm_succ]
  rw [hcomp, isOrderedFace_comp_perm]
  exact μ.isOrderedFace_orderEmbOfFin

end Geometry.SimplicialComplex

/-- The sign of a permutation `ρ` of `n + 2` entries in terms of the permutation `τ` that it
induces on the entries other than the `i`-th, which `ρ` carries to the entries other than the
`ρ i`-th: `sign ρ = (-1) ^ i * (-1) ^ ρ i * sign τ`. -/
theorem Equiv.Perm.sign_eq_of_succAbove {n : ℕ} (ρ : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) (h : ∀ l, ρ (i.succAbove l) = (ρ i).succAbove (τ l)) :
    (Equiv.Perm.sign ρ : ℤ) =
      (-1) ^ (i : ℕ) * (-1) ^ ((ρ i : Fin (n + 2)) : ℕ) * (Equiv.Perm.sign τ : ℤ) := by
  have hperm : ρ * Equiv.symm i.cycleRange =
      Equiv.symm (ρ i).cycleRange * Equiv.Perm.decomposeFin.symm (0, τ) := by
    refine Equiv.ext fun j => ?_
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Fin.cycleRange_symm_zero,
        Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cycleRange_symm_zero]
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Fin.cycleRange_symm_succ,
        Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
        Fin.cycleRange_symm_succ, h]
  have hsign := congrArg (fun π => ((Equiv.Perm.sign π : ℤˣ) : ℤ)) hperm
  simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_symm, Fin.sign_cycleRange,
    Equiv.Perm.decomposeFin.symm_sign, if_pos, one_mul, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hsign
  have hsq : ((-1 : ℤ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (Equiv.Perm.sign ρ : ℤ)
      = (Equiv.Perm.sign ρ : ℤ) * (-1) ^ (i : ℕ) * (-1) ^ (i : ℕ) := by
        rw [mul_assoc, hsq, mul_one]
    _ = (-1) ^ (i : ℕ) * (-1) ^ ((ρ i : Fin (n + 2)) : ℕ) * (Equiv.Perm.sign τ : ℤ) := by
        rw [hsign]
        ring
