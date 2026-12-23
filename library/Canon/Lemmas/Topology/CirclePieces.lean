/-
Loops that are given in pieces, and the degree along them.
-/
import Canon.Lemmas.Topology.CircleDegree

/-!
# Loops in pieces

A loop can be given by a string of paths, each of which starts where the one before ends, and the
last one ends where the first one starts.  The degree of a map to the circle along the loop is the
sum of the increments of the angle along the pieces.

## Main results

* `Circle.exists_loop_of_pieces`: the loop that runs along the given pieces.
* `Circle.two_pi_mul_degree_eq_sum`: the degree as a sum over the pieces.
-/

open Set unitInterval

namespace Circle

/-- **The loop that runs along given pieces**, each of which starts where the one before ends. -/
theorem exists_loop_of_pieces {R : Type*} [TopologicalSpace R] {N : ℕ} (hN : N ≠ 0)
    (p : ℕ → C(I, R)) (h : ∀ k, k + 1 < N → p k 1 = p (k + 1) 0) (h' : p (N - 1) 1 = p 0 0) :
    ∃ γ : C(Circle, R), ∀ k < N, ∀ s : I, γ (exp (2 * Real.pi * (k + s) / N)) = p k s := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  let q : ℤ → C(I, R) := fun k => p (k % N).toNat
  have hq : ∀ k, q k 1 = q (k + 1) 0 := fun k => by
    have h1 := Int.emod_nonneg k hN'.ne'
    have h2 := Int.emod_lt_of_pos k hN'
    by_cases hk : k % N + 1 < N
    · have e : (k + 1) % N = k % N + 1 := by
        rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by lia) hk]
      have e' : ((k + 1) % N).toNat = (k % N).toNat + 1 := by lia
      change p _ 1 = p _ 0
      rw [e']
      exact h _ (by lia)
    · have e : (k + 1) % N = 0 := by
        rw [← Int.emod_add_emod, show k % N + 1 = N by lia, Int.emod_self]
      have e' : (k % N).toNat = N - 1 := by lia
      change p _ 1 = p _ 0
      rw [e', e]
      exact h'
  let f : ℝ → R := fun t => q ⌊t⌋ ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hf : ∀ (k : ℤ) (s : I), f (k + s) = q k s := fun k s => by
    rcases s.2.2.lt_or_eq with hs | hs
    · have e : ⌊(k : ℝ) + s⌋ = k := by
        rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨s.2.1, hs⟩, add_zero]
      simp only [f, e, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨s.2.1, hs⟩]
    · obtain rfl : s = 1 := Subtype.ext hs
      have e : (k : ℝ) + (1 : I) = ((k + 1 : ℤ) : ℝ) := by simp
      rw [e]
      simp only [f, Int.floor_intCast, Int.fract_intCast]
      exact (hq k).symm
  have hfc : Continuous f := by
    have hl : LocallyFinite fun m : ℤ => Icc (m : ℝ) (m + 1) :=
      locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
        (Filter.tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 Filter.tendsto_id))
    refine hl.continuous (eq_univ_of_forall fun t => mem_iUnion.2
      ⟨⌊t⌋, Int.floor_le t, (Int.lt_floor_add_one t).le⟩) (fun _ => isClosed_Icc) fun k => ?_
    refine ContinuousOn.congr (f := fun t => q k (projIcc 0 1 zero_le_one (t - k)))
      (by fun_prop) fun t ht => ?_
    have hs : t - k ∈ I := ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
    exact (congrArg f (add_sub_cancel _ _).symm).trans
      ((hf k ⟨t - k, hs⟩).trans (congrArg (q k) (projIcc_of_mem zero_le_one hs).symm))
  have hper : Function.FactorsThrough (fun t => f (N * t / (2 * Real.pi))) exp := by
    intro a b hab
    obtain ⟨m, rfl⟩ := exp_eq_exp.1 hab
    have e : N * (b + m * (2 * Real.pi)) / (2 * Real.pi) =
        N * b / (2 * Real.pi) + ((m * N : ℤ) : ℝ) := by
      push_cast
      field_simp
    simp only [e, f, Int.floor_add_intCast, Int.fract_add_intCast, q, Int.add_mul_emod_self_right]
  have hquot : Topology.IsQuotientMap (exp : ℝ → Circle) :=
    isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap exp.continuous exp_surjective
  refine ⟨hquot.lift ⟨fun t => f (N * t / (2 * Real.pi)), by fun_prop⟩ hper, fun k hk s => ?_⟩
  have h1 := congrArg (fun u : C(ℝ, R) => u (2 * Real.pi * (k + s) / N))
    (hquot.lift_comp ⟨fun t => f (N * t / (2 * Real.pi)), by fun_prop⟩ hper)
  refine h1.trans ((congrArg f ?_).trans ((hf k s).trans ?_))
  · have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    push_cast
    field_simp
  · simp only [q, Int.emod_eq_of_lt (Int.natCast_nonneg k) (Int.ofNat_lt.2 hk), Int.toNat_natCast]

/-- **The degree of a self-map of the circle** is the sum of the increments of the angle along the
equal pieces into which the circle is cut. -/
theorem two_pi_mul_degree_eq_sum (g : C(Circle, Circle)) {N : ℕ} (hN : N ≠ 0)
    (F : ℕ → C(I, ℝ))
    (h : ∀ k < N, ∀ s : I, g (exp (2 * Real.pi * (k + s) / N)) = exp (F k s)) :
    2 * Real.pi * degree g = ∑ k ∈ Finset.range N, (F k 1 - F k 0) := by
  obtain ⟨G, hG⟩ := exists_lift g
  have hk : ∀ k ∈ Finset.range N, F k 1 - F k 0 =
      G (2 * Real.pi * (k + 1 : ℕ) / N) - G (2 * Real.pi * k / N) := fun k hk => by
    obtain ⟨m, hm⟩ := exists_int_of_exp_eq (F := fun s : I => G (2 * Real.pi * (k + s) / N))
      (G := F k) (by fun_prop) (F k).continuous
      fun s => (hG _).trans (h k (Finset.mem_range.1 hk) s)
    have h0 := hm 0
    have h1 := hm 1
    simp only [Icc.coe_zero, Icc.coe_one, add_zero] at h0 h1
    rw [Nat.cast_add_one, h0, h1]
    ring
  rw [Finset.sum_congr rfl hk, Finset.sum_range_sub fun k : ℕ => G (2 * Real.pi * k / N),
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hN), Nat.cast_zero, mul_zero, zero_div,
    ← zero_add (2 * Real.pi), lift_add_two_pi G.continuous hG]
  ring

end Circle
