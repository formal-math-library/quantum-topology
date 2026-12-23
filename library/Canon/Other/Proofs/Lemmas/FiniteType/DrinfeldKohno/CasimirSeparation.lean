import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Casimir
import Mathlib.Algebra.Polynomial.Roots

/-!
# Separation by Casimir values

Deep in the dominant cone there are weights `l` at which the difference of the Casimir values of
`l + μ` and `l + ν`, for finitely many weights `μ`, `ν`, depends injectively on `μ - ν`. In
particular it separates the weights.

## Main results

* `Canon.CartanDatum.exists_casimirValue_sub_injective`
-/

noncomputable section

open Polynomial

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

/-- The Casimir value of a sum. -/
theorem casimirValue_add (μ ν : I → ℤ) : D.casimirValue (μ + ν) =
    D.casimirValue μ + D.casimirValue ν + 2 * (D.symmetriserGcd * D.weightForm μ ν) := by
  simp only [casimirValue, weightForm_add_left, weightForm_add_right, weightForm_comm ν μ]
  ring

/-- In finite type a weight orthogonal to every weight is zero. -/
theorem eq_zero_of_weightForm_eq_zero (hD : D.IsFiniteType) {δ : I → ℤ}
    (h : ∀ l, D.weightForm δ l = 0) : δ = 0 := by
  funext j
  have hg : (D.symmetriserGcd : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (haveI : Nonempty I := ⟨j⟩; D.symmetriserGcd_pos))
  have e := h (D.weightLattice.root j)
  rw [hD.weightForm_root, div_eq_zero_iff] at e
  have := (mul_eq_zero.1 (e.resolve_right hg)).resolve_left (Nat.cast_ne_zero.2 (D.d_pos j).ne')
  exact_mod_cast this

/-- Finitely many non-trivial affine functions of a weight have a common non-zero deep in the
dominant cone. -/
theorem exists_forall_weightForm_ne (hD : D.IsFiniteType) (s : Finset ((I → ℤ) × ℚ))
    (hs : ∀ p ∈ s, p.1 ≠ 0) (N : ℤ) :
    ∃ l : I → ℤ, (∀ i, N ≤ l i) ∧ ∀ p ∈ s, D.weightForm p.1 l ≠ p.2 := by
  classical
  let e := Fintype.equivFin I
  let coef : (I → ℤ) → I → ℚ := fun δ i => D.weightForm δ (Pi.single i 1)
  let P : (I → ℤ) × ℚ → ℚ[X] := fun p =>
    C (D.weightForm p.1 (fun _ => N) - p.2) + ∑ i, C (coef p.1 i) * X ^ ((e i : ℕ) + 1)
  have hval : ∀ (p : (I → ℤ) × ℚ) (T : ℕ),
      (P p).eval (T : ℚ) = D.weightForm p.1 (fun i => N + (T : ℤ) ^ ((e i : ℕ) + 1)) - p.2 := by
    intro p T
    let f : (I → ℤ) →+ ℚ := AddMonoidHom.mk' (D.weightForm p.1) (weightForm_add_right p.1)
    have h : (fun i => N + (T : ℤ) ^ ((e i : ℕ) + 1)) = (fun _ => N) +
        ∑ i, ((T : ℤ) ^ ((e i : ℕ) + 1)) • (Pi.single i 1 : I → ℤ) := funext fun j => by
      simp [Finset.sum_apply, Pi.single_apply]
    change _ = f (fun i => N + (T : ℤ) ^ ((e i : ℕ) + 1)) - p.2
    rw [h, map_add, map_sum]
    simp_rw [map_zsmul]
    simp only [f, AddMonoidHom.mk'_apply, P, coef, eval_add, eval_C, eval_finsetSum, eval_mul,
      eval_pow, eval_X, zsmul_eq_mul]
    push_cast
    simp only [mul_comm]
    ring
  have hne : ∀ p ∈ s, P p ≠ 0 := fun p hp h => hs p hp <| eq_zero_of_weightForm_eq_zero hD
      fun l => by
    have hc : ∀ i, coef p.1 i = 0 := fun i => by
      have hi := congrArg (fun Q : ℚ[X] => Q.coeff ((e i : ℕ) + 1)) h
      simpa [P, coeff_C, coeff_X_pow, Fin.val_inj, e.injective.eq_iff] using hi
    let f : (I → ℤ) →+ ℚ := AddMonoidHom.mk' (D.weightForm p.1) (weightForm_add_right p.1)
    have hl : l = ∑ i, l i • (Pi.single i 1 : I → ℤ) := funext fun j => by
      simp [Finset.sum_apply, Pi.single_apply]
    change f l = 0
    rw [hl, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul]; simp [f, coef] at hc ⊢; simp [hc i]
  obtain ⟨T, hT⟩ := Infinite.exists_notMem_finset
    (s.biUnion fun p => (P p).roots.toFinset.preimage (fun T : ℕ => (T : ℚ))
      Nat.cast_injective.injOn)
  refine ⟨fun i => N + (T : ℤ) ^ ((e i : ℕ) + 1),
    fun i => le_add_of_nonneg_right (pow_nonneg (Int.natCast_nonneg T) _), fun p hp h0 => hT ?_⟩
  refine Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_preimage.2 ?_⟩
  rw [Multiset.mem_toFinset, mem_roots (hne p hp), IsRoot.def, hval, h0, sub_self]

/-- Deep in the dominant cone the differences of the Casimir values at finitely many weights
determine the differences of the weights. -/
theorem exists_casimirValue_sub_injective (hD : D.IsFiniteType) (s : Finset (I → ℤ)) (N : ℤ) :
    ∃ l : I → ℤ, (∀ i, N ≤ l i) ∧ ∀ μ ∈ s, ∀ μ' ∈ s, ∀ ν ∈ s, ∀ ν' ∈ s,
      D.casimirValue (l + μ) - D.casimirValue (l + μ') =
          D.casimirValue (l + ν) - D.casimirValue (l + ν') → μ - μ' = ν - ν' := by
  classical
  let pairs := (s ×ˢ s) ×ˢ (s ×ˢ s)
  let aff : ((I → ℤ) × (I → ℤ)) × ((I → ℤ) × (I → ℤ)) → (I → ℤ) × ℚ := fun p =>
    ((p.1.1 - p.1.2) - (p.2.1 - p.2.2),
      -(D.casimirValue p.1.1 - D.casimirValue p.1.2 -
        (D.casimirValue p.2.1 - D.casimirValue p.2.2)) / (2 * D.symmetriserGcd))
  obtain ⟨l, hl, hne⟩ := exists_forall_weightForm_ne hD
    ((pairs.image aff).filter fun p => p.1 ≠ 0) (fun p hp => (Finset.mem_filter.1 hp).2) N
  refine ⟨l, hl, fun μ hμ μ' hμ' ν hν ν' hν' h => by_contra fun hd => ?_⟩
  have hd' : (μ - μ') - (ν - ν') ≠ 0 := sub_ne_zero.2 hd
  obtain ⟨j, -⟩ := Function.ne_iff.1 hd'
  have hg : (D.symmetriserGcd : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (haveI : Nonempty I := ⟨j⟩; D.symmetriserGcd_pos).ne'
  refine hne (aff ((μ, μ'), (ν, ν'))) (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _
    (Finset.mk_mem_product (Finset.mk_mem_product hμ hμ') (Finset.mk_mem_product hν hν')), hd'⟩) ?_
  have hsub : ∀ a b, D.weightForm (a - b) l = D.weightForm a l - D.weightForm b l := fun a b => by
    rw [eq_sub_iff_add_eq, ← weightForm_add_left, sub_add_cancel]
  simp only [casimirValue_add, weightForm_comm l] at h
  simp only [aff, hsub]
  field_simp
  linear_combination h

end Canon.CartanDatum

end
