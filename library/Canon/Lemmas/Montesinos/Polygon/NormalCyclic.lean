import Canon.Lemmas.Montesinos.Polygon.TraceZero
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Polygon groups have no normal cyclic subgroup

If the reflections of a mirror system conjugate an element to its powers, the vector of the trace
free part of its matrix is an eigenvector of every reflection, so orthogonal to every normal or
parallel to one that is orthogonal to all others.  For a hyperbolic polygon only the zero vector is
left, and the element is trivial.

## Main results

* `PolygonPlane.eq_one_of_conj_mem_zpowers`
* `PolygonPlane.eq_bot_of_normal_of_isCyclic`
-/

noncomputable section

open MirrorChamber Matrix

namespace PolygonPlane

variable {B : Type*} {M : CoxeterMatrix B} {n : B → Fin 3 → ℝ}

theorem matProd_append (l l' : List B) : matProd n (l ++ l') = matProd n l * matProd n l' := by
  simp [matProd]

theorem matProd_cons (i : B) (l : List B) : matProd n (i :: l) = toMat (n i) * matProd n l := by
  simp [matProd]

/-- Words of one element have proportional matrices. -/
theorem exists_matProd_eq_smul (hn : IsMirrorSystem form M n) (hne : (chamber form n).Nonempty)
    {l l' : List B} (h : M.toCoxeterSystem.wordProd l = M.toCoxeterSystem.wordProd l') :
    ∃ c : ℝ, matProd n l = c • matProd n l' := by
  obtain ⟨c, hc⟩ := (wordProd_eq_one_iff hn hne (l ++ l'.reverse)).1 (by
    rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_reverse, h, mul_inv_cancel])
  refine ⟨c, ?_⟩
  have e := congrArg (· * matProd n l') hc
  rw [matProd_append] at e
  simp only [mul_assoc, mul_eq_one_comm.1 (matProd_mul_reverse hn l'), mul_one, Matrix.smul_mul,
    one_mul] at e
  exact e

/-- The matrix of a power of an element lies in the plane of `1` and the matrix of the element. -/
theorem exists_matProd_zpow (hn : IsMirrorSystem form M n) (l : List B) (k : ℤ) :
    ∃ l' : List B, M.toCoxeterSystem.wordProd l' = M.toCoxeterSystem.wordProd l ^ k ∧
      ∃ a b : ℝ, matProd n l' = a • 1 + b • matProd n l := by
  set X := matProd n l with hX
  have hsq : X * X = X.trace • X + (-X.det) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  have hrev : ∃ a b : ℝ, matProd n l.reverse = a • 1 + b • X := by
    have hd : X.det ≠ 0 := by
      rw [hX, det_matProd hn]
      exact pow_ne_zero _ (by norm_num)
    refine ⟨X.trace / X.det, -1 / X.det, ?_⟩
    have h1 : X * ((X.trace / X.det) • 1 + (-1 / X.det) • X) = 1 := by
      rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, hsq]
      match_scalars <;> field_simp
      ring
    calc matProd n l.reverse
        = matProd n l.reverse * (X * ((X.trace / X.det) • 1 + (-1 / X.det) • X)) := by
          rw [h1, mul_one]
      _ = (matProd n l.reverse * X) * ((X.trace / X.det) • 1 + (-1 / X.det) • X) := by
          rw [mul_assoc]
      _ = _ := by rw [mul_eq_one_comm.1 (matProd_mul_reverse hn l), one_mul]
  have step : ∀ (l₀ : List B), (∃ a b : ℝ, matProd n l₀ = a • 1 + b • X) → ∀ m : ℕ,
      ∃ l' : List B, M.toCoxeterSystem.wordProd l' = M.toCoxeterSystem.wordProd l₀ ^ m ∧
        ∃ a b : ℝ, matProd n l' = a • 1 + b • X := by
    intro l₀ ⟨a₀, b₀, h₀⟩ m
    induction m with
    | zero => exact ⟨[], by simp, 1, 0, by simp [matProd]⟩
    | succ m ih =>
      obtain ⟨l', hl', a, b, hab⟩ := ih
      refine ⟨l₀ ++ l', by rw [CoxeterSystem.wordProd_append, hl', pow_succ'],
        a₀ * a - b₀ * b * X.det, a₀ * b + b₀ * a + b₀ * b * X.trace, ?_⟩
      rw [matProd_append, h₀, hab]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hsq]
      module
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using step l ⟨0, 1, by simp [hX]⟩ m
  · simpa [CoxeterSystem.wordProd_reverse] using step l.reverse hrev m

/-- **No element is conjugate only to its powers** unless it is trivial, for a mirror system
without a common orthogonal vector and without a mirror perpendicular to all others. -/
theorem eq_one_of_conj_mem_zpowers (hn : IsMirrorSystem form M n)
    (hne : (chamber form n).Nonempty) (hcommon : ∀ z, (∀ i, form (n i) z = 0) → z = 0)
    (hconn : ∀ j, ∃ i, i ≠ j ∧ form (n i) (n j) ≠ 0) {g : M.Group}
    (h : ∀ i, M.simple i * g * M.simple i ∈ Subgroup.zpowers g) : g = 1 := by
  obtain ⟨l, rfl⟩ := M.toCoxeterSystem.wordProd_surjective g
  set X := matProd n l with hX
  set τ := X.trace / 2 with hτ
  obtain ⟨p, hp⟩ := exists_toMat_eq (X := X - τ • 1) (by
    simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hτ])
  have heig : ∀ i, ∃ c : ℝ, reflect form (n i) p = c • p := by
    intro i
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (h i)
    obtain ⟨l', hl', a, b, hab⟩ := exists_matProd_zpow hn l k
    have hw : M.toCoxeterSystem.wordProd (i :: (l ++ [i])) = M.toCoxeterSystem.wordProd l' := by
      rw [hl', hk, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_append,
        CoxeterSystem.wordProd_singleton, M.toCoxeterSystem_simple, mul_assoc]
    obtain ⟨c, hc⟩ := exists_matProd_eq_smul hn hne hw
    rw [matProd_cons, matProd_append, hab] at hc
    set U := toMat (n i) with hU
    have hUU : U * U = 1 := by rw [hU, toMat_mul_self, hn.unit, one_smul]
    have hUi : matProd n [i] = U := by simp [matProd, hU]
    rw [hUi] at hc
    have e : U * toMat p * U = (c * a + c * b * τ - τ) • 1 + (c * b) • toMat p := by
      rw [hp, mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hUU, mul_assoc, hc]
      module
    have htr : (U * toMat p * U).trace = 0 := by
      rw [Matrix.trace_mul_cycle, hUU, one_mul, trace_toMat]
    have h0 : c * a + c * b * τ - τ = 0 := by
      rw [e, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_toMat,
        Matrix.trace_one] at htr
      simpa using htr
    refine ⟨-(c * b), toMat_injective ?_⟩
    rw [toMat_reflect (hn.unit i), ← hU, e, h0, zero_smul, zero_add]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [toMat] <;> ring
  have hcase : ∀ i, form (n i) p = 0 ∨ ∃ d : ℝ, n i = d • p := by
    intro i
    obtain ⟨c, hc⟩ := heig i
    by_cases h0 : form (n i) p = 0
    · exact Or.inl h0
    refine Or.inr ⟨(1 - c) / (2 * form (n i) p), ?_⟩
    have h2 : (2 * form (n i) p) ≠ 0 := mul_ne_zero two_ne_zero h0
    refine smul_right_injective _ h2 ?_
    simp only [smul_smul, mul_div_cancel₀ _ h2]
    rw [reflect_apply] at hc
    linear_combination (norm := module) -hc
  have hp0 : p = 0 := by
    by_contra hp0
    obtain ⟨j, hj⟩ : ∃ j, form (n j) p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hp0 (hcommon p hall)
    obtain ⟨d, hd⟩ := (hcase j).resolve_left hj
    have hd0 : d ≠ 0 := fun e => by
      have := hn.unit j
      simp [hd, e] at this
    obtain ⟨i, hij, hne'⟩ := hconn j
    have hip : form (n i) p ≠ 0 := fun e => hne' (by rw [hd, map_smul, e, smul_zero])
    obtain ⟨d', hd'⟩ := (hcase i).resolve_left hip
    have hdd : d' * d' = d * d := by
      have e1 := hn.unit i
      have e2 := hn.unit j
      simp [hd'] at e1
      simp [hd] at e2
      have hpp : form p p ≠ 0 := fun e => by simp [e] at e2
      exact mul_right_cancel₀ hpp (by linear_combination e1 - e2)
    obtain ⟨x, hx⟩ := hne
    rcases mul_self_eq_mul_self_iff.1 hdd with e | e
    · have hsum : M.simple i = M.simple j := hn.rep_injective ⟨x, hx⟩ (by
        rw [hn.rep_simple, hn.rep_simple, hd', hd, e])
      have hle : form (n i) (n j) ≤ 0 := by
        by_cases hM : M i j = 0
        · linarith [hn.infinite i j hM]
        · rw [hn.finite i j hM]
          have h2 : (2 : ℝ) ≤ M i j := by
            have := M.off_diagonal i j hij
            exact_mod_cast (by omega : 2 ≤ M i j)
          have : 0 ≤ Real.pi / (M i j : ℝ) := by positivity
          linarith [Real.cos_nonneg_of_neg_pi_div_two_le_of_le
            (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / M i j)
            (div_le_div_of_nonneg_left Real.pi_pos.le two_pos h2)]
      rw [hd', hd, e, ← hd, hn.unit] at hle
      linarith
    · have hxi := hx i
      rw [hd', e, neg_smul, map_neg, LinearMap.neg_apply, ← hd] at hxi
      linarith [hx j]
  refine (wordProd_eq_one_iff hn hne l).2 ⟨τ, ?_⟩
  rw [hp0] at hp
  have h0 : toMat 0 = 0 := by ext r s; fin_cases r <;> fin_cases s <;> simp [toMat]
  rw [h0] at hp
  exact sub_eq_zero.1 hp.symm

/-- **A hyperbolic polygon group has no nontrivial normal cyclic subgroup.** -/
theorem eq_bot_of_normal_of_isCyclic {r : ℕ} (hr : 3 ≤ r) [NeZero r] {α : ZMod r → ℕ}
    (hα : ∀ i, 2 ≤ α i) (hA : 2 < ∑ i, (1 - 1 / (α i : ℝ)))
    (N : Subgroup (cycleCoxeter hr α hα).Group) [N.Normal] (hN : IsCyclic N) : N = ⊥ := by
  obtain ⟨n, hn, hx, -, hcommon⟩ := exists_polygon hr α hα hA
  have : Fact (1 < r) := ⟨by omega⟩
  have h2 := add_two_ne_self hr
  have hconn : ∀ j, ∃ i, i ≠ j ∧ form (n i) (n j) ≠ 0 := by
    intro j
    by_contra hall
    push Not at hall
    have hzero : ∀ i, i ≠ j → cycleCoxeter hr α hα i j = 2 := by
      intro i hi
      have e := hall i hi
      have hne0 : cycleCoxeter hr α hα i j ≠ 0 := fun h0 => by linarith [hn.infinite i j h0]
      rw [hn.finite i j hne0, neg_eq_zero] at e
      have hoff := (cycleCoxeter hr α hα).off_diagonal i j hi
      by_contra hne2
      have h3 : (3 : ℝ) ≤ cycleCoxeter hr α hα i j := by
        exact_mod_cast (by omega : 3 ≤ cycleCoxeter hr α hα i j)
      have hlo : 0 < Real.pi / (cycleCoxeter hr α hα i j : ℝ) := by positivity
      have hhi : Real.pi / (cycleCoxeter hr α hα i j : ℝ) ≤ Real.pi / 3 :=
        div_le_div_of_nonneg_left Real.pi_pos.le three_pos h3
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne' e
    have e1 := hzero (j - 1) fun h => one_ne_zero (sub_eq_self.1 h)
    have e2 := hzero (j + 1) (add_one_ne_self j)
    rw [cycleCoxeter_apply, if_neg (fun h => one_ne_zero (sub_eq_self.1 h.symm)),
      if_pos (sub_add_cancel j 1).symm] at e1
    rw [cycleCoxeter_apply, if_neg (Ne.symm (add_one_ne_self j)), if_neg (Ne.symm (h2 j)),
      if_pos rfl] at e2
    by_cases hr3 : r = 3
    · subst hr3
      have hsum : ∑ i, (1 - 1 / (α i : ℝ)) = (1 - 1 / (α (j - 1) : ℝ)) + (1 - 1 / (α j : ℝ)) +
          (1 - 1 / (α (j + 1) : ℝ)) := by
        rw [← Equiv.sum_comp (Equiv.addLeft (j - 1))]
        simp only [Equiv.coe_addLeft]
        erw [Fin.sum_univ_three]
        have a1 : j - 1 + (1 : ZMod 3) = j := sub_add_cancel j 1
        have a2 : j - 1 + (2 : ZMod 3) = j + 1 := by ring
        erw [a1, a2, add_zero]
      rw [hsum, e1, e2] at hA
      have : 0 < 1 / (α (j + 1) : ℝ) :=
        one_div_pos.2 (by exact_mod_cast (by have := hα (j + 1); omega : 0 < α (j + 1)))
      push_cast at hA
      linarith
    · have e := hzero (j + 1 + 1) (h2 j)
      rw [cycleCoxeter_apply, if_neg (Ne.symm (h2 j)), if_neg, if_neg] at e
      · simp at e
      · intro h
        exact add_one_ne_self j (by linear_combination h)
      · intro h
        have h' : ((3 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -h
        have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 r).1 h')
        omega
  obtain ⟨g, hg⟩ := N.isCyclic_iff_exists_zpowers_eq_top.1 hN
  rw [← hg, Subgroup.zpowers_eq_bot]
  refine eq_one_of_conj_mem_zpowers hn ⟨_, hx⟩ hcommon hconn fun i => ?_
  have hmem : g ∈ N := by rw [← hg]; exact Subgroup.mem_zpowers g
  have := Subgroup.Normal.conj_mem ‹_› g hmem ((cycleCoxeter hr α hα).simple i)
  rw [← (cycleCoxeter hr α hα).toCoxeterSystem_simple, CoxeterSystem.inv_simple,
    (cycleCoxeter hr α hα).toCoxeterSystem_simple, ← hg] at this
  exact this

end PolygonPlane

end
