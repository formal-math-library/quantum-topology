import Canon.Other.Proofs.FiniteType.FreeSeries

/-!
# Coefficients of products of non-commutative power series
-/

namespace Canon.FreeSeries

open GradedCompletion

variable {R : Type*} [CommSemiring R] {X : Type*}

theorem wordProd_append (u v : List X) :
    (wordProd (u ++ v) : FreeAlgebra R X) = wordProd u * wordProd v := by
  simp [wordProd]

theorem coeff_one [DecidableEq X] (w : List X) :
    coeff w (1 : FreeSeries R X) = if w = [] then 1 else 0 := by
  rcases w with _ | ⟨a, l⟩
  · simp [coeff, component_one, MonoidAlgebra.one_def]
  · simp [coeff, component_one]

theorem component_var_pow (i : X) (k n : ℕ) :
    component n ((var i : FreeSeries R X) ^ k) = if n = k then FreeAlgebra.ι R i ^ k else 0 := by
  induction k generalizing n with
  | zero => simp [component_one]
  | succ k ih =>
    rw [pow_succ, component_mul]
    simp only [ih, component_var, ite_mul, zero_mul, mul_ite, mul_zero]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single (k, 1) (fun p hp hne => ?_) (by simp)]
      · simp [pow_succ]
      · rw [Finset.mem_antidiagonal] at hp
        rw [if_neg]
        intro h'
        exact hne (Prod.ext (by simp; omega) (by simpa using h'))
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      split_ifs <;> first | rfl | omega

variable [Fintype X]

theorem coeff_mul (w : List X) (a b : FreeSeries R X) :
    coeff w (a * b) =
      ∑ i ∈ Finset.range (w.length + 1), coeff (w.take i) a * coeff (w.drop i) b := by
  classical
  have key : ∀ i j, i + j = w.length →
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (component i a * component j b)).coeff
        (FreeMonoid.ofList w) = coeff (w.take i) a * coeff (w.drop i) b := by
    intro i j hij
    have hl : (w.take i).length = i := by simp; omega
    have hr : (w.drop i).length = j := by simp; omega
    rw [component_eq_sum i a, component_eq_sum j b, Finset.sum_mul_sum]
    simp only [map_sum, map_mul, map_smul, equiv_wordProd, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, smul_mul_assoc, mul_smul_comm, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
      ← FreeMonoid.ofList_append, Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq,
      smul_eq_mul, mul_one, mul_ite, mul_zero]
    rw [Finset.sum_eq_single (fun x : Fin i => (w.take i).get (x.cast hl.symm)),
      Finset.sum_eq_single (fun x : Fin j => (w.drop i).get (x.cast hr.symm))]
    · have h1 : List.ofFn (fun x : Fin i => (w.take i).get (x.cast hl.symm)) = w.take i := by
        rw [← List.ofFn_congr hl (w.take i).get, List.ofFn_get]
      have h2 : List.ofFn (fun x : Fin j => (w.drop i).get (x.cast hr.symm)) = w.drop i := by
        rw [← List.ofFn_congr hr (w.drop i).get, List.ofFn_get]
      rw [h1, h2, List.take_append_drop, if_pos rfl, mul_comm]
    · intro g _ hg
      rw [if_neg]
      intro e
      refine hg (List.ofFn_inj.mp ?_)
      rw [← List.ofFn_congr hr (w.drop i).get, List.ofFn_get]
      have := congrArg (List.drop i) e
      simpa using this
    · simp
    · intro f _ hf
      refine Finset.sum_eq_zero fun g _ => if_neg fun e => hf (List.ofFn_inj.mp ?_)
      rw [← List.ofFn_congr hl (w.take i).get, List.ofFn_get]
      have := congrArg (List.take i) e
      simpa using this
    · simp
  conv_lhs => simp only [coeff, LinearMap.coe_mk, AddHom.coe_mk, component_mul, map_sum,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun i hi => key i _ (by simp at hi; omega)

theorem coeff_append_singleton_mul_var [DecidableEq X] (w : List X) (i k : X)
    (a : FreeSeries R X) :
    coeff (w ++ [k]) (a * var i) = if k = i then coeff w a else 0 := by
  rw [coeff_mul, Finset.sum_eq_single w.length]
  · simp [coeff_var]
  · intro j hj hne
    simp only [List.length_append, List.length_singleton, Finset.mem_range] at hj
    rw [coeff_var, if_neg, mul_zero]
    intro h
    have := congrArg List.length h
    simp at this
    omega
  · simp

theorem coeff_nil_mul_var (i : X) (a : FreeSeries R X) : coeff [] (a * var i) = 0 := by
  classical
  simp [coeff_mul, coeff_var]

theorem coeff_exp_var {X : Type*} [DecidableEq X] (i : X) (w : List X) :
    coeff w (GradedCompletion.exp (var i : FreeSeries ℚ X) (component_zero_var i)) =
      if w = List.replicate w.length i then 1 / (w.length.factorial : ℚ) else 0 := by
  classical
  have h : (FreeAlgebra.ι ℚ i : FreeAlgebra ℚ X) ^ w.length =
      wordProd (List.replicate w.length i) := by simp [wordProd]
  simp [coeff, GradedCompletion.exp, component_evalSeries, component_var_pow,
    PowerSeries.coeff_exp, h, equiv_wordProd, Finsupp.single_apply, eq_comm]

end Canon.FreeSeries
