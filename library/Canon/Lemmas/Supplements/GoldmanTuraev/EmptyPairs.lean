/-
Series whose pairs of classes all contain an empty word.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.TransportedCobracket

/-!
# Pairs of classes with an empty word

The pair of classes of a series linear in the extra letter may vanish on all pairs of nonempty
cyclic words.  The derivations of tuples keep this property, and so do the automorphisms of tuples
of Lie series when they act on a series `b` and the pair of classes is that of `T · b`.

## Main definitions

* `Supplements.HasEmptyPairs f`: the property.

## Main results

* `Supplements.HasEmptyPairs.tupleDer`: derivations of tuples keep the property.
* `Supplements.hasEmptyPairs_tanExp`, `Supplements.hasEmptyPairs_jacobianSeries`.
* `Supplements.hasEmptyPairs_mul_mul`: products of three Lie series of class zero have it.
-/

noncomputable section

namespace Supplements

open GoldmanTuraev KV GradedCompletion FreeAlgebra Finset

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {n : ℕ}

/-- The pair of classes of the series has no coefficient at a pair of nonempty cyclic words. -/
def HasEmptyPairs (f : Ass K (Fin (n + 1))) : Prop :=
  ∀ cd : Cycle (Fin n) × Cycle (Fin n), cd.1.length ≠ 0 → cd.2.length ≠ 0 → pairClass f cd = 0

/-- With finitely many letters every series of cyclic words is a class. -/
theorem exists_cyclicClass_eq (s : CyclicSeries K (Fin n)) :
    ∃ f : Ass K (Fin n), Ass.cyclicClass f = s := by
  obtain ⟨f, hf⟩ := Ass.exists_coeff_eq (X := Fin n)
    fun w => if cycleWord (↑w : Cycle (Fin n)) = w then s ↑w else 0
  refine ⟨f, funext fun c => ?_⟩
  rw [Ass.cyclicClass_apply, sum_eq_single (cycleWord c)]
  · rw [hf, coe_cycleWord, if_pos rfl]
  · intro w hw hne
    rw [hf, if_neg]
    rw [Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)]
    exact Ne.symm hne
  · exact fun h => absurd
      (Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 (coe_cycleWord c))) h

/-- The class of `1` is the empty word. -/
theorem cyclicClass_one_apply (c : Cycle (Fin n)) :
    Ass.cyclicClass (1 : Ass K (Fin n)) c = if c.length = 0 then 1 else 0 := by
  have h := Ass.cyclicClass_prod_gen (K := K) ([] : List (Fin n)) c
  rw [List.map_nil, List.prod_nil] at h
  rw [h]
  refine if_congr ⟨fun h => by rw [← h]; rfl, fun h => ?_⟩ rfl rfl
  induction c using Quotient.inductionOn with
  | h v => exact congrArg _ (List.length_eq_zero_iff.1 h).symm

/-- **The derivations of tuples keep the property.** -/
theorem HasEmptyPairs.tupleDer (w : Fin n → Ass K (Fin n)) {f : Ass K (Fin (n + 1))}
    (hf : IsLinearExtra f) (h : HasEmptyPairs f) :
    HasEmptyPairs (KV.tupleDer (extendTuple w) f) := by
  obtain ⟨a, ha⟩ := exists_cyclicClass_eq (K := K) (n := n) fun d => pairClass f (Cycle.nil, d)
  obtain ⟨b, hb⟩ := exists_cyclicClass_eq (K := K) (n := n) fun c =>
    if c.length = 0 then 0 else pairClass f (c, Cycle.nil)
  have hnil : ∀ c : Cycle (Fin n), c.length = 0 → c = Cycle.nil := fun c hc => by
    induction c using Quotient.inductionOn with
    | h v => exact congrArg _ (List.length_eq_zero_iff.1 hc)
  have e : pairClass f = pairClass (extend 1 * extra * extend a + extend b * extra * extend 1) := by
    funext cd
    rw [map_add, Pi.add_apply, pairClass_split, pairClass_split, ha, hb, cyclicClass_one_apply,
      cyclicClass_one_apply]
    by_cases h1 : cd.1.length = 0
    · simp only [if_pos h1, one_mul, zero_mul, add_zero, ← hnil _ h1]
    · by_cases h2 : cd.2.length = 0
      · simp only [if_neg h1, if_pos h2, mul_one, zero_mul, zero_add, ← hnil _ h2]
      · simp only [if_neg h1, if_neg h2, mul_zero, zero_mul, add_zero, h cd h1 h2]
  intro cd h1 h2
  rw [pairClass_tupleDer_congr w hf ((isLinearExtra_extend_extra_extend _ _).add
    (isLinearExtra_extend_extra_extend _ _)) e]
  simp only [map_add, tupleDer_extendTuple_split, Pi.add_apply, pairClass_split, tupleDer_one,
    map_zero, Pi.zero_apply, cyclicClass_one_apply, if_neg h1, if_neg h2, zero_mul, mul_zero,
    add_zero]

/-- The property is additive. -/
theorem HasEmptyPairs.add {f g : Ass K (Fin (n + 1))} (hf : HasEmptyPairs f)
    (hg : HasEmptyPairs g) : HasEmptyPairs (f + g) := fun cd h1 h2 => by
  rw [map_add, Pi.add_apply, hf cd h1 h2, hg cd h1 h2, add_zero]

/-- Multiples keep the property. -/
theorem HasEmptyPairs.smul (c : K) {f : Ass K (Fin (n + 1))} (hf : HasEmptyPairs f) :
    HasEmptyPairs (c • f) := fun cd h1 h2 => by
  rw [map_smul, Pi.smul_apply, hf cd h1 h2, smul_zero]

/-- The powers of the derivation of a tuple of Lie series keep the property of the action on
`T`. -/
theorem hasEmptyPairs_tupleDer_pow {w : Fin n → Ass K (Fin n)} (hw : ∀ k, w k ∈ lie K (Fin n))
    {b : Ass K (Fin n)} (hb : HasEmptyPairs (adjointExtra b)) (m : ℕ) :
    HasEmptyPairs (adjointExtra ((tupleDer w ^ m) b)) := by
  induction m with
  | zero => exact hb
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ← tupleDer_adjointExtra hw]
    exact ih.tupleDer w (isLinearExtra_adjointExtra _)

private theorem tupleDer_pow_mem (w : Fin n → Ass K (Fin n)) (m : ℕ) (b : Ass K (Fin n)) :
    (tupleDer w ^ m) b ∈ degreeGE (gradedPart K (Fin n)) m := by
  simpa using tupleDer_pow_mem_degreeGE w m (mem_degreeGE_zero b)

/-- A convergent sum keeps the property of the action on `T`. -/
theorem hasEmptyPairs_adjointExtra_sum {s : ℕ → Ass K (Fin n)}
    (hs : ∀ m, s m ∈ degreeGE (gradedPart K (Fin n)) m)
    (h : ∀ m, HasEmptyPairs (adjointExtra (s m))) :
    HasEmptyPairs (adjointExtra (Ass.sum s)) := fun cd h1 h2 => by
  have e := pairClass_eq_zero_of_mem (adjointExtra_mem_degreeGE
    (Ass.sum_sub_partial_mem_degreeGE hs (cd.1.length + cd.2.length + 2))) cd (by omega)
  rw [map_sub, map_sub, Pi.sub_apply, sub_eq_zero] at e
  rw [e, map_sum, map_sum, Finset.sum_apply]
  exact sum_eq_zero fun m _ => h m cd h1 h2

/-- The automorphisms of tuples of Lie series keep the property of the action on `T`. -/
theorem hasEmptyPairs_tanExp {w : Fin n → Ass K (Fin n)} (hw : ∀ k, w k ∈ lie K (Fin n))
    {b : Ass K (Fin n)} (hb : HasEmptyPairs (adjointExtra b)) :
    HasEmptyPairs (adjointExtra (tanExp w b)) :=
  hasEmptyPairs_adjointExtra_sum (s := fun m => (m.factorial : K)⁻¹ • (tupleDer w ^ m) b)
    (fun m => Submodule.smul_mem _ _ (tupleDer_pow_mem w m b)) fun m => by
    rw [map_smul]
    exact (hasEmptyPairs_tupleDer_pow hw hb m).smul _

/-- The Jacobian of a tuple of Lie series has the property if the divergence has it. -/
theorem hasEmptyPairs_jacobianSeries {w : Fin n → Ass K (Fin n)}
    (hw : ∀ k, w k ∈ lie K (Fin n))
    (hb : HasEmptyPairs (adjointExtra (∑ k, Ass.gen k * leftDeriv k (w k)))) :
    HasEmptyPairs (adjointExtra (jacobianSeries w)) :=
  hasEmptyPairs_adjointExtra_sum (fun m => Submodule.smul_mem _ _ (tupleDer_pow_mem w m _))
    fun m => by
    rw [map_smul]
    exact (hasEmptyPairs_tupleDer_pow hw hb m).smul _

/-- A Lie series acts on the product of a series with it by a commutator. -/
theorem adjointExtra_mul_of_mem_lie (b : Ass K (Fin n)) {a : Ass K (Fin n)}
    (ha : a ∈ lie K (Fin n)) :
    adjointExtra (b * a) = adjointExtra b * extend a - extend a * adjointExtra b := by
  rw [adjointExtra_mul, adjointExtra_of_mem_lie ha,
    insertExtra_extra_commutator (isLinearExtra_adjointExtra _).coeff_nil]

/-- **Products of three Lie series of class zero have the property.** -/
theorem hasEmptyPairs_mul_mul {p q r : Ass K (Fin n)} (hp : p ∈ lie K (Fin n))
    (hq : q ∈ lie K (Fin n)) (hr : r ∈ lie K (Fin n)) (hp0 : Ass.cyclicClass p = 0)
    (hq0 : Ass.cyclicClass q = 0) (hr0 : Ass.cyclicClass r = 0) :
    HasEmptyPairs (adjointExtra (p * q * r)) := fun cd h1 h2 => by
  have e : adjointExtra (p * q * r) =
      extend 1 * extra * extend (p * q * r) - extend p * extra * extend (q * r) -
        (extend q * extra * extend (p * r) - extend (q * p) * extra * extend r) -
        (extend r * extra * extend (p * q) - extend (r * p) * extra * extend q -
          (extend (r * q) * extra * extend p - extend (r * q * p) * extra * extend 1)) := by
    rw [adjointExtra_mul_of_mem_lie _ hr, adjointExtra_mul_of_mem_lie _ hq,
      adjointExtra_of_mem_lie hp]
    simp only [extend_mul, extend_one, mul_sub, sub_mul, mul_assoc, one_mul, mul_one]
  simp only [e, map_sub, Pi.sub_apply, pairClass_split, hp0, hq0, hr0, Pi.zero_apply,
    cyclicClass_one_apply, if_neg h1, if_neg h2, zero_mul, mul_zero, sub_zero]

end Supplements

end
