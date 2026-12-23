/-
The standard representations of `U_h(sl₂)` are irreducible.
-/
import Canon.Lemmas.RepresentationRing.Weights

/-!
# Irreducibility of the standard representations

The standard representation `V_n` of `U_h(sl₂)` has a basis `v_0, …, v_n` over `ℚ⟦X⟧` with
`e v_i = [n - i + 1] v_{i-1}` and `f v_i = [i + 1] v_{i+1}`.  Since `X V_n` is a proper nonzero
submodule, irreducibility means that a submodule `W` such that `V_n / W` is torsion-free is `0` or
`V_n`.

## Main results

* `ComparisonTheorems.RepresentationRing.eq_bot_or_eq_top`: `V_n` is irreducible.
-/

open PowerSeries QuantumSl2 QuantumSl2.UhRibbon

noncomputable section

namespace ComparisonTheorems.RepresentationRing

variable {V : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V]

/-- In a submodule with a torsion-free quotient one can cancel every nonzero scalar. -/
theorem mem_of_smul_mem {W : Submodule ℚ⟦X⟧ V} (hW : ∀ x, (X : ℚ⟦X⟧) • x ∈ W → x ∈ W)
    {c : ℚ⟦X⟧} (hc : c ≠ 0) {x : V} (hx : c • x ∈ W) : x ∈ W := by
  have hpow : ∀ (k : ℕ) (y : V), (X : ℚ⟦X⟧) ^ k • y ∈ W → y ∈ W := fun k => by
    induction k with
    | zero => intro y hy; rwa [pow_zero, one_smul] at hy
    | succ k ih => exact fun y hy => hW y (ih _ (by rwa [smul_smul, ← pow_succ]))
  rw [← X_pow_order_mul_divXPowOrder (f := c), mul_smul] at hx
  exact (Submodule.smul_mem_iff_of_isUnit W (isUnit_divided_by_X_pow_order hc)).1 (hpow _ _ hx)

variable {e f : Module.End ℚ⟦X⟧ V} {n : ℕ} {v : ℕ → V}

/-- The powers of `e` on the standard basis. -/
theorem pow_e_apply (he : ∀ i, e (v (i + 1)) = quantumScalar ((n : ℚ) - i) • v i) (i : ℕ) :
    (e ^ i) (v i) = (∏ j ∈ Finset.range i, quantumScalar ((n : ℚ) - j)) • v 0 := by
  induction i with
  | zero => rw [pow_zero, Finset.prod_range_zero, one_smul, Module.End.one_apply]
  | succ i ih =>
    rw [pow_succ, Module.End.mul_apply, he, map_smul, ih, smul_smul, Finset.prod_range_succ_comm]

/-- The powers of `f` on the first vector of the standard basis. -/
theorem pow_f_apply (hf : ∀ i, f (v i) = quantumScalar ((i : ℚ) + 1) • v (i + 1)) (i : ℕ) :
    (f ^ i) (v 0) = (∏ j ∈ Finset.range i, quantumScalar ((j : ℚ) + 1)) • v i := by
  induction i with
  | zero => rw [pow_zero, Finset.prod_range_zero, one_smul, Module.End.one_apply]
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, hf, smul_smul, Finset.prod_range_succ]

/-- **The standard representation `V_n` is irreducible**: a submodule that is stable under `e` and
`f` and has a torsion-free quotient is `0` or everything. -/
theorem eq_bot_or_eq_top (b : Module.Basis (Fin (n + 1)) ℚ⟦X⟧ V)
    (hb : ∀ i : Fin (n + 1), v i = b i) (he0 : e (v 0) = 0)
    (he : ∀ i, e (v (i + 1)) = quantumScalar ((n : ℚ) - i) • v i)
    (hf : ∀ i, f (v i) = quantumScalar ((i : ℚ) + 1) • v (i + 1)) {W : Submodule ℚ⟦X⟧ V}
    (hW : ∀ x, (X : ℚ⟦X⟧) • x ∈ W → x ∈ W) (hWe : ∀ x ∈ W, e x ∈ W) (hWf : ∀ x ∈ W, f x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  refine or_iff_not_imp_left.2 fun hbot => ?_
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  -- the last basis vector that occurs in `x`
  have hne : (Finset.univ.filter fun i => b.repr x i ≠ 0).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h0
    exact hx0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => not_not.1 (h0 (Finset.mem_univ i))))
  set m := Finset.max' _ hne with hm
  have hm0 : b.repr x m ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hlt : ∀ i, m < i → b.repr x i = 0 := fun i hi => by
    by_contra h0
    exact absurd (Finset.le_max' _ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h0⟩)) (not_le.2 hi)
  have hzero : ∀ i k : ℕ, i < k → (e ^ k) (v i) = 0 := fun i k hik => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hik
    rw [show i + d + 1 = d + 1 + i by ring, pow_add, Module.End.mul_apply, pow_e_apply he, map_smul,
      pow_succ, Module.End.mul_apply, he0, map_zero, smul_zero]
  have hex : (e ^ (m : ℕ)) x =
      (b.repr x m * ∏ j ∈ Finset.range m, quantumScalar ((n : ℚ) - j)) • v 0 := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, Finset.sum_eq_single m]
    · rw [map_smul, ← hb, pow_e_apply he, smul_smul]
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with h | h
      · rw [map_smul, ← hb, hzero _ _ h, smul_zero]
      · rw [hlt i h, zero_smul, map_zero]
    · exact fun h => absurd (Finset.mem_univ m) h
  have hv0 : v 0 ∈ W := by
    refine mem_of_smul_mem hW (mul_ne_zero hm0 (Finset.prod_ne_zero_iff.2 fun j hj => ?_))
      (hex ▸ Module.End.pow_apply_mem_of_forall_mem m hWe x hx)
    refine (isUnit_quantumScalar (sub_ne_zero.2 ?_)).ne_zero
    have := m.2
    have := Finset.mem_range.1 hj
    exact_mod_cast (by omega : n ≠ j)
  refine top_le_iff.1 (b.span_eq ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  rw [← hb]
  refine mem_of_smul_mem hW (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    (pow_f_apply hf i ▸ Module.End.pow_apply_mem_of_forall_mem i hWf _ hv0)
  exact (isUnit_quantumScalar (by positivity)).ne_zero

end ComparisonTheorems.RepresentationRing

end
