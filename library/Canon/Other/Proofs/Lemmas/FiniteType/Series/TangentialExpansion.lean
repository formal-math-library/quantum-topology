import Canon.Other.Proofs.Lemmas.FiniteType.CyclicWords
import Canon.Other.Proofs.Lemmas.FiniteType.Series.TangentialDerivation
import Mathlib.Algebra.DualNumber

/-!
# Expansions to third order

Low-order terms of exponentials of tangential derivations, of power series evaluated at a series
and of non-commutative series evaluated at operators; and the vanishing of Lie series without
linear part among cyclic words.
-/

namespace Canon

noncomputable section

open GradedCompletion FreeSeries Finset

variable {R : Type*} [CommRing R] {X : Type*}

namespace FreeSeries

theorem coeff_eq_zero_of_mem_degreeGE {k : ℕ} {s : FreeSeries R X} (hs : s ∈ degreeGE k)
    (w : List X) (hw : w.length < k) : coeff w s = 0 := by
  simp [coeff, hs _ hw]

theorem mem_degreeGE_of_coeff [Fintype X] {k : ℕ} {s : FreeSeries R X}
    (h : ∀ w : List X, w.length < k → coeff w s = 0) : s ∈ degreeGE k := by
  intro n hn
  rw [component_eq_sum]
  exact sum_eq_zero fun f _ => by rw [h _ (by simpa using hn), zero_smul]

theorem coeff_evalSeries (x : FreeSeries R X) (hx : component 0 x = 0) (f : PowerSeries R)
    (w : List X) : coeff w (evalSeries x hx f) =
      ∑ k ∈ range (w.length + 1), PowerSeries.coeff k f * coeff w (x ^ k) := by
  simp [coeff, component_evalSeries, map_sum, Finsupp.finsetSum_apply]

section Lie

attribute [local instance] LieRing.ofAssociativeRing

/-- The coefficient at the letter `i` of an element of the free algebra, as the `ε`-part of the
homomorphism that sends `i` to `ε` and the other letters to zero. -/
def letterLift [DecidableEq X] (i : X) : FreeAlgebra R X →ₐ[R] DualNumber R :=
  FreeAlgebra.lift R fun j => if j = i then DualNumber.eps else 0

theorem letterLift_wordProd [DecidableEq X] (i : X) (w : List X) (hw : 2 ≤ w.length) :
    letterLift (R := R) i (wordProd w) = 0 := by
  obtain ⟨a, b, l, rfl⟩ : ∃ a b l, w = a :: b :: l := by
    match w, hw with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
  have e : (wordProd (a :: b :: l) : FreeAlgebra R X) =
      FreeAlgebra.ι R a * FreeAlgebra.ι R b * wordProd l := by simp [wordProd, mul_assoc]
  rw [e, map_mul, map_mul, letterLift, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  split_ifs <;> simp

theorem mem_commutatorSpan_of_mem_lieWords [Fintype X] [DecidableEq X] {a : FreeAlgebra R X}
    (ha : a ∈ lieWords R X) :
    a - ∑ i, (letterLift i a).snd • FreeAlgebra.ι R i ∈ commutatorSpan R X := by
  refine LieSubalgebra.lieSpan_induction (p := fun a _ =>
    a - ∑ i, (letterLift i a).snd • FreeAlgebra.ι R i ∈ commutatorSpan R X) R ?_ ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨j, rfl⟩
    rw [sum_eq_single j (fun i _ hi => by simp [letterLift, Ne.symm hi]) (by simp)]
    simp [letterLift]
  · simp
  · intro a b _ _ ha hb
    simp only [map_add, TrivSqZeroExt.snd_add, add_smul, sum_add_distrib]
    rw [add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    simp only [map_smul, TrivSqZeroExt.snd_smul, smul_eq_mul, mul_smul, ← smul_sum, ← smul_sub]
    exact Submodule.smul_mem _ r ha
  · intro a b _ _ _ _
    have h : ∀ i : X, letterLift (R := R) i (⁅a, b⁆) = 0 := fun i => by
      rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, mul_comm, sub_self]
    simp only [h, TrivSqZeroExt.snd_zero, zero_smul, sum_const_zero, sub_zero]
    rw [LieRing.of_associative_ring_bracket]
    exact Submodule.subset_span ⟨(a, b), rfl⟩

theorem tr_eq_zero_of_mem_lieSeries [Fintype X] [DecidableEq X] {s : FreeSeries R X}
    (hs : s ∈ lieSeries R X) (h1 : ∀ i, coeff [i] s = 0) : CyclicWords.tr R X s = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  simp only [cyclicRelations, Submodule.mem_iInf, Submodule.mem_comap]
  intro k
  rcases k with _ | k
  · rw [component_eq_sum]
    refine Submodule.sum_mem _ fun f _ => ?_
    rw [List.ofFn_succ, List.ofFn_zero, h1, zero_smul]
    exact Submodule.zero_mem _
  · have h := mem_commutatorSpan_of_mem_lieWords (mem_lieSeries.mp hs (k + 2))
    have hz : ∀ i, (letterLift i (component (k + 2) s)).snd = 0 := fun i => by
      rw [component_eq_sum, map_sum]
      simp [map_smul, letterLift_wordProd]
    simpa [hz] using h

theorem coeff_pair_of_mem_lieSeries [Fintype X] [DecidableEq X] {s : FreeSeries R X}
    (hs : s ∈ lieSeries R X) (i j : X) : coeff [i, j] s + coeff [j, i] s = 0 := by
  have hmem : s - ∑ l, coeff [l] s • var l ∈ lieSeries R X :=
    Submodule.sub_mem _ hs (Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (var_mem_lieSeries l))
  have h := tr_eq_zero_of_mem_lieSeries hmem fun l => by
    simp [coeff_var]
  have e : ∀ l (w : List X), w.length = 2 → coeff w (var l : FreeSeries R X) = 0 := fun l w hw => by
    rw [coeff_var, if_neg (fun h => by simp [h] at hw)]
  have h2 := congrArg (CyclicWords.rotationSum [i, j]) h
  rw [CyclicWords.rotationSum_tr] at h2
  simpa [e, Finset.sum_range_succ, List.rotate] using h2

end Lie

end FreeSeries

theorem evalOperators_one {Y : Type*} (T : Y → Module.End R (FreeSeries R X))
    (s : FreeSeries R X) : evalOperators T 1 s = s := by
  refine GradedCompletion.ext fun n => ?_
  simp only [evalOperators, LinearMap.coe_mk, AddHom.coe_mk, seriesSum, component_mk]
  rw [sum_eq_single 0 (fun k _ hk => by simp [component_one, hk]) (by simp)]
  simp [component_one]

theorem evalOperators_of_component_eq_zero {Y : Type*} {T : Y → Module.End R (FreeSeries R X)}
    (φ : FreeSeries R Y) {s : FreeSeries R X} {N : ℕ}
    (h : ∀ k, N ≤ k → component k φ = 0)
    (hd : ∀ k n, k < N → n < k → component n (FreeAlgebra.lift R T (component k φ) s) = 0) :
    evalOperators T φ s = ∑ k ∈ range N, FreeAlgebra.lift R T (component k φ) s := by
  refine GradedCompletion.ext fun n => ?_
  simp only [evalOperators, LinearMap.coe_mk, AddHom.coe_mk, seriesSum, component_mk, map_sum]
  rcases le_total (n + 1) N with hN | hN
  · exact sum_subset (range_subset_range.mpr hN) fun k hk hk' => by
      simp only [mem_range] at hk hk'
      exact hd k n hk (by omega)
  · exact (sum_subset (range_subset_range.mpr hN) fun k _ hk => by
      simp only [mem_range] at hk
      simp [h k (by omega)]).symm

theorem RaisesDegree.comp_mem {D E : Module.End R (FreeSeries R X)} (hD : RaisesDegree D)
    (hE : RaisesDegree E) {k : ℕ} {s : FreeSeries R X} (hs : s ∈ degreeGE k) :
    D (E s) ∈ degreeGE (k + 2) :=
  hD _ _ (hE _ _ hs)

namespace TangentialDerivation

variable [Algebra ℚ R] {n : ℕ} (u v : TangentialDerivation R n)

theorem coeff_exp_of_length_le_three {s : FreeSeries R (Fin n)} (hs : s ∈ degreeGE 1)
    (w : List (Fin n)) (hw : w.length ≤ 3) :
    coeff w (u.exp s) = coeff w s + coeff w (u.toEnd s) +
      algebraMap ℚ R (1 / 2) * coeff w (u.toEnd (u.toEnd s)) := by
  rw [exp_apply, coeff_evalOperator,
    sum_subset (s₂ := range 4) (range_subset_range.mpr (by omega))]
  · have h3 : coeff w (u.toEnd (u.toEnd (u.toEnd s))) = 0 :=
      coeff_eq_zero_of_mem_degreeGE
        (u.raisesDegree_toEnd _ _ (u.raisesDegree_toEnd.comp_mem u.raisesDegree_toEnd hs)) w
        (by omega)
    simp [sum_range_succ, h3, pow_succ', PowerSeries.coeff_exp]
  · intro k _ hk
    simp only [mem_range] at hk
    rw [coeff_eq_zero_of_mem_degreeGE (u.raisesDegree_toEnd.pow_mem hs k) w (by omega), mul_zero]

theorem coeff_exp_exp_of_length_le_three {s : FreeSeries R (Fin n)} (hs : s ∈ degreeGE 1)
    (w : List (Fin n)) (hw : w.length ≤ 3) :
    coeff w (u.exp (v.exp s)) = coeff w s + coeff w (u.toEnd s) + coeff w (v.toEnd s) +
      algebraMap ℚ R (1 / 2) * coeff w (u.toEnd (u.toEnd s)) + coeff w (u.toEnd (v.toEnd s)) +
      algebraMap ℚ R (1 / 2) * coeff w (v.toEnd (v.toEnd s)) := by
  have hu := u.raisesDegree_toEnd
  have hv := v.raisesDegree_toEnd
  have hvs : v.exp s ∈ degreeGE 1 := by
    rw [exp_apply]; exact evalOperator_mem_degreeGE hv _ hs
  have h3 : v.exp s - (s + v.toEnd s) ∈ degreeGE 3 := mem_degreeGE_of_coeff fun l hl => by
    rw [map_sub, map_add, v.coeff_exp_of_length_le_three hs l (by omega),
      coeff_eq_zero_of_mem_degreeGE (hv.comp_mem hv hs) l (by omega)]
    ring
  have h1 := coeff_eq_zero_of_mem_degreeGE (hu _ _ h3) w (by omega)
  have h2 := coeff_eq_zero_of_mem_degreeGE (hu.comp_mem hu h3) w (by omega)
  have h4 := coeff_eq_zero_of_mem_degreeGE (hu _ _ (hu.comp_mem hv hs)) w (by omega)
  simp only [map_sub, map_add, sub_eq_zero] at h1 h2
  rw [u.coeff_exp_of_length_le_three hvs w hw, v.coeff_exp_of_length_le_three hs w hw, h1, h2, h4]
  ring

omit [Algebra ℚ R] in
/-- The coefficients in degree three of a derivation applied to a letter. -/
theorem coeff_three_toEnd_var (u : TangentialDerivation R n) (i j k l : Fin n) :
    coeff [j, k, l] (u.toEnd (var i)) = (if j = i then coeff [k, l] (u.coord i) else 0) -
      (if l = i then coeff [j, k] (u.coord i) else 0) := by
  simp [toEnd_var, coeff_mul, coeff_var, Finset.sum_range_succ]

omit [Algebra ℚ R] in
/-- The coefficients in degree three of two derivations applied to a letter. -/
theorem coeff_three_toEnd_toEnd_var (u v : TangentialDerivation R n) (i j k l : Fin n) :
    let d := fun m p q => (if p = m then coeff [q] (u.coord m) else 0) -
      (if q = m then coeff [p] (u.coord m) else 0)
    coeff [j, k, l] (u.toEnd (v.toEnd (var i))) =
      (if j = i then ∑ m, coeff [m] (v.coord i) * d m k l else 0) -
        (if l = i then ∑ m, coeff [m] (v.coord i) * d m j k else 0) +
        (d i j k * coeff [l] (v.coord i) - coeff [j] (v.coord i) * d i k l) := by
  intro d
  have h1 : u.toEnd 1 = 0 := by simpa using u.toEnd_mul 1 1
  have hd : ∀ m p q, coeff [p, q] (u.toEnd (var m)) = d m p q := fun m p q => by
    simp [d, toEnd_var, coeff_mul, coeff_var, Finset.sum_range_succ]
  have hp : ∀ (s : FreeSeries R (Fin n)) p q,
      coeff [p, q] (u.toEnd s) = ∑ m, coeff [m] s * d m p q := by
    intro s p q
    have hr : s - coeff [] s • 1 - ∑ m, coeff [m] s • var m ∈ degreeGE 2 :=
      mem_degreeGE_of_coeff fun w hw => by
        match w, hw with
        | [], _ => simp [coeff_one, coeff_var]
        | [e], _ => simp [coeff_one, coeff_var]
    have h := coeff_eq_zero_of_mem_degreeGE (u.raisesDegree_toEnd _ _ hr) [p, q] (by simp)
    simpa [h1, hd, sub_eq_zero] using h
  have hz : ∀ m p, coeff [p] (u.toEnd (var m)) = 0 := fun m p => by
    simp [toEnd_var, coeff_mul, coeff_var, Finset.sum_range_succ]
  have hn : ∀ m, coeff [] (u.toEnd (var m)) = 0 := fun m => by
    simp [toEnd_var, coeff_mul, coeff_var]
  rw [v.toEnd_var, map_sub u.toEnd, toEnd_mul, toEnd_mul]
  generalize v.coord i = b
  simp [coeff_mul, coeff_var, Finset.sum_range_succ, hz, hn, hp b, hd]
  split_ifs <;> ring

end TangentialDerivation

end

end Canon
