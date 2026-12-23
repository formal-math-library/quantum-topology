import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.RowJones

/-!
# The reflection of a level of a standard λ-lattice

In a standard λ-lattice the `k`-step Jones projection `f` identifies `A 0 k` with `A k (2 k)`: for
`x` in `A 0 k` there is exactly one `y` in `A k (2 k)` with `y * f = x * f`. This is the
reflection about `k`, the map `x ↦ J x⋆ J` of the basic construction of the `k`-step inclusion:
a trace-preserving star anti-isomorphism. It sends `e (k - 1)` to `e (k + 1)`, restricts on
`A 1 (k + 1)` to the reflection of the dual lattice, and on `A 0 k` the reflection about `k + 1`
is the 2-shift of that about `k`.

## Main results

* `SmallIndexSubfactors.reflect`, `SmallIndexSubfactors.reflect_mul_multiJones`: the reflection.
* `SmallIndexSubfactors.reflect_mul`, `reflect_star`, `tr_reflect`: an anti-homomorphism of
  star-algebras that preserves the trace.
* `SmallIndexSubfactors.reflect_succ`: the reflection one step up is the shift of the reflection.
* `SmallIndexSubfactors.reflect_succ_of_mem_one`: on `A 1 (k + 1)` it is that of the dual.
-/

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (L) in
/-- The reflection of `A 0 k` onto `A k (2 k)`: `d ^ (2 k)` times the expectation of `x * f k`. -/
noncomputable def reflect (k : ℕ) : 𝔄 →ₗ[ℂ] 𝔄 :=
  ((L.modulus : ℂ) ^ 2) ^ k • (L.cond k (2 * k)).comp (LinearMap.mulRight ℂ (L.multiJones k))

/-- The reflection of an element, spelled out. -/
theorem reflect_apply (k : ℕ) (x : 𝔄) :
    reflect L k x = ((L.modulus : ℂ) ^ 2) ^ k • L.cond k (2 * k) (x * L.multiJones k) :=
  rfl

/-- The reflection lands in `A k (2 k)`. -/
theorem reflect_mem (k : ℕ) (x : 𝔄) : reflect L k x ∈ L.alg k (2 * k) :=
  (L.alg k (2 * k)).smul_mem (L.cond_mem _ _ _) _

/-- The expectation of the `k`-step Jones projection onto `A k (2 k)` is `λ ^ k`. -/
theorem cond_multiJones (k : ℕ) :
    L.cond k (2 * k) (L.multiJones k) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k • 1 :=
  L.cond_eq_of_tr_mul_eq ((L.alg k (2 * k)).smul_mem (one_mem _) _) fun z hz => by
    rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul, L.tr_multiJones_mul hz]

/-- Right multiplication by the `k`-step Jones projection is injective on `A k (2 k)`. -/
theorem eq_of_mul_multiJones_eq {k : ℕ} {v w : 𝔄} (hv : v ∈ L.alg k (2 * k))
    (hw : w ∈ L.alg k (2 * k)) (h : v * L.multiJones k = w * L.multiJones k) : v = w :=
  sub_eq_zero.1 (L.eq_zero_of_mul_multiJones_eq_zero' (sub_mem hv hw)
    (by rw [sub_mul, h, sub_self]))

/-- The reflection is the only element of `A k (2 k)` that agrees with `x` on `f k`. -/
theorem reflect_eq_of_mul_multiJones_eq {k : ℕ} {x w : 𝔄} (hw : w ∈ L.alg k (2 * k))
    (h : w * L.multiJones k = x * L.multiJones k) : reflect L k x = w := by
  rw [reflect_apply, ← h, L.cond_mul_of_mem_left hw, cond_multiJones, mul_smul_comm, mul_one,
    smul_smul, modulus_sq_pow_mul_inv, one_smul]

/-- An element of `A 0 (2 k)` agrees with its reflection on `f k`. -/
theorem reflect_mul_multiJones {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 (2 * k)) :
    reflect L k x * L.multiJones k = x * L.multiJones k := by
  obtain ⟨w, hw, h⟩ := L.exists_mem_mul_multiJones_eq' hx
  rw [reflect_eq_of_mul_multiJones_eq hw h, h]

/-- An element of `A 0 k` lies in `A 0 (2 k)`. -/
theorem mem_alg_two_mul {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) : x ∈ L.alg 0 (2 * k) :=
  L.alg_mono _ _ _ _ le_rfl (by omega) hx

/-- The reflection preserves the trace. -/
theorem tr_reflect {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) : L.tr (reflect L k x) = L.tr x := by
  have h := L.tr_multiJones_mul (reflect_mem (L := L) k x)
  rw [L.tr_mul_comm, reflect_mul_multiJones (mem_alg_two_mul hx), L.tr_mul_comm,
    L.tr_multiJones_mul_of_mem hx] at h
  exact (mul_left_cancel₀ (pow_ne_zero k L.inv_modulus_sq_ne_zero) h).symm

/-- The reflection is injective on `A 0 k`. -/
theorem eq_of_reflect_eq {k : ℕ} {x x' : 𝔄} (hx : x ∈ L.alg 0 k) (hx' : x' ∈ L.alg 0 k)
    (h : reflect L k x = reflect L k x') : x = x' := by
  refine sub_eq_zero.1 (L.eq_zero_of_mul_multiJones_eq_zero (sub_mem hx hx') ?_)
  rw [sub_mul, ← reflect_mul_multiJones (mem_alg_two_mul hx),
    ← reflect_mul_multiJones (mem_alg_two_mul hx'), h, sub_self]

/-- The reflection maps `A 0 k` onto `A k (2 k)`. -/
theorem exists_reflect_eq {k : ℕ} {w : 𝔄} (hw : w ∈ L.alg k (2 * k)) :
    ∃ x ∈ L.alg 0 k, reflect L k x = w := by
  obtain ⟨x, hx, h⟩ := L.exists_mem_mul_multiJones_eq
    (L.alg_mono _ _ _ _ (Nat.zero_le k) le_rfl hw)
  exact ⟨x, hx, reflect_eq_of_mul_multiJones_eq hw h.symm⟩

/-- In a standard lattice `A 0 k` commutes with `A k (2 k)`. -/
theorem mul_comm_of_standard (hst : L.IsStandard) {k : ℕ} {x w : 𝔄} (hx : x ∈ L.alg 0 k)
    (hw : w ∈ L.alg k (2 * k)) : x * w = w * x :=
  hst 0 k k (2 * k) le_rfl (Nat.zero_le _) (by omega) x hx w hw

/-- The reflection reverses products. -/
theorem reflect_mul (hst : L.IsStandard) {k : ℕ} {x y : 𝔄} (hx : x ∈ L.alg 0 k)
    (hy : y ∈ L.alg 0 k) : reflect L k (x * y) = reflect L k y * reflect L k x := by
  refine reflect_eq_of_mul_multiJones_eq (mul_mem (reflect_mem k y) (reflect_mem k x)) ?_
  rw [mul_assoc, reflect_mul_multiJones (mem_alg_two_mul hx), ← mul_assoc,
    ← mul_comm_of_standard hst hx (reflect_mem k y), mul_assoc,
    reflect_mul_multiJones (mem_alg_two_mul hy), mul_assoc]

/-- The reflection commutes with the involution. -/
theorem reflect_star (hst : L.IsStandard) {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    reflect L k (star x) = star (reflect L k x) := by
  refine L.eq_of_tr_mul_eq (reflect_mem k _) (star_mem (reflect_mem k x)) fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := exists_reflect_eq hw
  have hf := L.multiJones_mul_self k
  have e1 : L.tr (reflect L k (star x) * reflect L k z) = L.tr (star x * z) := by
    rw [← reflect_mul hst hz (star_mem hx), tr_reflect (mul_mem hz (star_mem hx)), L.tr_mul_comm]
  have h1 : L.multiJones k * star (reflect L k x) = L.multiJones k * star x := by
    have := congrArg star (reflect_mul_multiJones (L := L) (mem_alg_two_mul hx))
    rwa [star_mul, star_mul, L.star_multiJones] at this
  have e2 : L.tr (L.multiJones k * (star (reflect L k x) * reflect L k z)) =
      L.tr (L.multiJones k * (star x * z)) := by
    have step : ∀ a : 𝔄, L.tr (L.multiJones k * a) =
        L.tr (L.multiJones k * a * L.multiJones k) := fun a => by
      rw [L.tr_mul_comm _ (L.multiJones k), ← mul_assoc, hf]
    rw [step, step (star x * z), ← mul_assoc _ (star (reflect L k x)), h1,
      mul_assoc _ (reflect L k z), reflect_mul_multiJones (mem_alg_two_mul hz)]
    simp only [mul_assoc]
  rw [L.tr_multiJones_mul (mul_mem (star_mem (reflect_mem k x)) (reflect_mem k z)),
    L.tr_multiJones_mul_of_mem (mul_mem (star_mem hx) hz)] at e2
  rw [e1, mul_left_cancel₀ (pow_ne_zero k L.inv_modulus_sq_ne_zero) e2]

/-- An element of `A 0 k` reflected about `k + 1` is the shift of its reflection about `k`. -/
theorem reflect_succ {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    reflect L (k + 1) x = L.shift (reflect L k x) := by
  obtain ⟨y, hy⟩ := exists_isShift (L := L) (i := k) (m := k) (x := reflect L k x)
    (L.alg_mono _ _ _ _ le_rfl (by omega) (reflect_mem k x))
  have hys : L.shift (reflect L k x) = y :=
    shift_eq (L.alg_mono _ _ _ _ le_rfl (by omega) (reflect_mem k x)) hy
  rw [hys]
  refine reflect_eq_of_mul_multiJones_eq
    (L.alg_mono _ _ _ _ (by omega) (by omega) hy.1) ?_
  calc y * L.multiJones (k + 1)
      = ((L.modulus : ℂ) ^ 2) ^ k • (L.asc k (k + 1) *
          (reflect L k x * L.multiJones k) * star (L.asc k (k + 1))) := by
        rw [multiJones_succ, mul_smul_comm, ← mul_assoc, ← mul_assoc, hy.2]
        simp only [mul_assoc]
    _ = x * L.multiJones (k + 1) := by
        rw [reflect_mul_multiJones (mem_alg_two_mul hx), ← mul_assoc,
          (asc_commute_of_mem L le_rfl (k + 1) hx).eq, multiJones_succ, mul_smul_comm]
        simp only [mul_assoc]

/-- The `k`-step Jones projection of the row `1` absorbs the `(k + 1)`-step one. -/
theorem rowJones_one_mul_multiJones (k : ℕ) :
    rowJones L 1 k * L.multiJones (k + 1) = L.multiJones (k + 1) := by
  induction k with
  | zero => exact one_mul _
  | succ k ih =>
    have hu : L.asc (k + 1) (k + 1 + 1) = L.asc (k + 1) (k + 1) * L.e (k + 1 + (k + 1) + 1) :=
      L.asc_succ _ _
    have hG : Commute (L.e (k + 1 + k + 1)) (rowJones L 1 k) :=
      L.e_mul_comm_of_mem (by omega) (rowJones_mem L 1 k)
    have hG' : Commute (L.e (k + 1 + (k + 1) + 1)) (rowJones L 1 k) :=
      L.e_mul_comm_of_mem (by omega) (rowJones_mem L 1 k)
    have hve : L.asc (k + 1) (k + 1) * L.e (k + 1 + k + 1) = L.asc (k + 1) (k + 1) :=
      L.asc_mul_e _ _
    have hvv := L.star_asc_mul_asc (k + 1) k
    have key : rowJones L 1 (k + 1) * L.asc (k + 1) (k + 1 + 1) =
        L.asc (k + 1) (k + 1 + 1) * rowJones L 1 k :=
      calc rowJones L 1 (k + 1) * L.asc (k + 1) (k + 1 + 1)
          = ((L.modulus : ℂ) ^ 2) ^ k • (L.asc (k + 1) (k + 1) * rowJones L 1 k *
              (star (L.asc (k + 1) (k + 1)) * L.asc (k + 1) (k + 1)) *
              L.e (k + 1 + (k + 1) + 1)) := by
            rw [hu, rowJones_succ, Nat.add_comm 1 k, smul_mul_assoc]
            simp only [mul_assoc]
        _ = L.asc (k + 1) (k + 1) * (rowJones L 1 k * L.e (k + 1 + k + 1)) *
              L.e (k + 1 + (k + 1) + 1) := by
            rw [hvv, mul_smul_comm, smul_mul_assoc, smul_smul, modulus_sq_pow_mul_inv, one_smul,
              mul_assoc (L.asc (k + 1) (k + 1))]
        _ = L.asc (k + 1) (k + 1 + 1) * rowJones L 1 k := by
            rw [← hG.eq, ← mul_assoc (L.asc (k + 1) (k + 1)), hve, hu, mul_assoc, ← hG'.eq,
              mul_assoc]
    rw [multiJones_succ (k := k + 1), mul_smul_comm, ← mul_assoc, ← mul_assoc, key,
      mul_assoc _ (rowJones L 1 k), ih]

/-- The reflection about `k` in the dual lattice is the reflection about `k + 1` on
`A 1 (k + 1)`. -/
theorem reflect_succ_of_mem_one {k : ℕ} {x : L.dualCarrier} (hx : x ∈ L.dual.alg 0 k) :
    reflect L (k + 1) (x : 𝔄) = ((reflect L.dual k x : L.dualCarrier) : 𝔄) := by
  have hm : ((reflect L.dual k x : L.dualCarrier) : 𝔄) ∈ L.alg (k + 1) (2 * k + 1) :=
    reflect_mem (L := L.dual) k x
  refine reflect_eq_of_mul_multiJones_eq (L.alg_mono _ _ _ _ le_rfl (by omega) hm) ?_
  have hG : ((L.dual.multiJones k : L.dualCarrier) : 𝔄) = rowJones L 1 k := by
    rw [← rowJones_zero_eq, coe_dual_rowJones]
  have h := congrArg (fun z : L.dualCarrier => (z : 𝔄))
    (reflect_mul_multiJones (L := L.dual) (mem_alg_two_mul hx))
  simp only [MulMemClass.coe_mul, hG] at h
  rw [← rowJones_one_mul_multiJones, ← mul_assoc, h, mul_assoc]

/-- The `(m + 2)`-step Jones projection takes the same values on `e (m + 1)` and `e (m + 3)`. -/
theorem reflect_e_pred (m : ℕ) : reflect L (m + 2) (L.e (m + 1)) = L.e (m + 3) := by
  refine reflect_eq_of_mul_multiJones_eq
    (L.alg_mono _ _ _ _ le_rfl (by omega) (L.e_mem (m + 3) (by omega))) ?_
  suffices h : L.e (m + 3) * (L.asc (m + 1) (m + 2) * L.asc m (m + 1)) =
      L.e (m + 1) * (L.asc (m + 1) (m + 2) * L.asc m (m + 1)) by
    have hf : L.multiJones (m + 2) = (((L.modulus : ℂ) ^ 2) ^ (m + 1) *
        ((L.modulus : ℂ) ^ 2) ^ m) • (L.asc (m + 1) (m + 2) * L.asc m (m + 1) *
          (L.multiJones m * star (L.asc m (m + 1)) * star (L.asc (m + 1) (m + 2)))) := by
      rw [multiJones_succ (k := m + 1), multiJones_succ (k := m), mul_smul_comm, smul_mul_assoc,
        smul_smul]
      simp only [mul_assoc]
    rw [hf, mul_smul_comm, mul_smul_comm, ← mul_assoc (L.e (m + 3)), h]
    simp only [mul_assoc]
  have hu : L.asc (m + 1) (m + 2) = L.e (m + 2) * L.asc (m + 2) (m + 1) := L.asc_succ' _ _
  have hw : L.asc (m + 2) (m + 1) = L.e (m + 3) * L.asc (m + 3) m := L.asc_succ' _ _
  have hv : L.asc m (m + 1) = L.e (m + 1) * L.asc (m + 1) m := L.asc_succ' _ _
  have hc : Commute (L.asc (m + 2) (m + 1)) (L.e (m + 1)) :=
    asc_commute_of_mem L le_rfl (m + 1) (L.e_mem (m + 1) (by omega))
  calc L.e (m + 3) * (L.asc (m + 1) (m + 2) * L.asc m (m + 1))
      = L.e (m + 3) * L.e (m + 2) * L.e (m + 3) * L.asc (m + 3) m * L.asc m (m + 1) := by
        rw [hu, hw]
        simp only [mul_assoc]
    _ = ((L.modulus : ℂ)⁻¹ ^ 2) • (L.asc (m + 2) (m + 1) * L.asc m (m + 1)) := by
        rw [show L.e (m + 3) * L.e (m + 2) * L.e (m + 3) = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e (m + 3)
          from L.e_succ_mul_e_mul_e_succ (m + 2) (by omega), smul_mul_assoc, smul_mul_assoc, hw]
    _ = L.e (m + 1) * L.e (m + 2) * L.e (m + 1) * (L.asc (m + 2) (m + 1) * L.asc (m + 1) m) := by
        rw [show L.e (m + 1) * L.e (m + 2) * L.e (m + 1) = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e (m + 1)
          from L.e_mul_e_succ_mul_e (m + 1) (by omega), smul_mul_assoc, hv, ← mul_assoc, hc.eq,
          mul_assoc]
    _ = L.e (m + 1) * (L.asc (m + 1) (m + 2) * L.asc m (m + 1)) := by
        rw [hu, hv, mul_assoc (L.e (m + 2)), ← mul_assoc (L.asc (m + 2) (m + 1)), hc.eq]
        simp only [mul_assoc]

end SmallIndexSubfactors
