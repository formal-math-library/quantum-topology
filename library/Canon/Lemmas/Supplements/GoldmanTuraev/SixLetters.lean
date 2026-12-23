/-
A derivation in six letters whose divergence is a product of three brackets.
-/
import Canon.Lemmas.Supplements.GoldmanTuraev.CompositeJacobian

/-!
# A derivation in six letters

In the letters `x, y, c, d, e, f` some tangential derivation kills the sum of the letters and has
the divergence `|[x, y] (a b + b a)|` for `a = [c, d]` and `b = [e, f]`.  This class is not
central, while the pairs of classes of its action on the extra letter all contain an empty word.

## Main result

* `Supplements.exists_tuple_six_letters`: some tuple in six letters carries the cobracket of loops
  to the divergence cobracket on the pairs of nonempty words, but not on all pairs.
-/

noncomputable section

namespace Supplements

open GoldmanTuraev KV GradedCompletion FreeAlgebra Finset

attribute [local instance] LieRing.ofAssociativeRing

section Ring

variable {R : Type*} [Ring R]

/-- Six commutators of degree six. -/
private def sexticTuple (x y c d e f : R) : Fin 6 → R :=
  ![⁅⁅y, ⁅c, d⁆⁆, ⁅⁅e, f⁆, x⁆⁆ + ⁅⁅x, ⁅y, ⁅c, d⁆⁆⁆, ⁅e, f⁆⁆ + ⁅⁅c, d⁆, ⁅⁅y, ⁅e, f⁆⁆, x⁆⁆ +
      ⁅⁅x, ⁅c, d⁆⁆, ⁅y, ⁅e, f⁆⁆⁆,
    ⁅⁅c, d⁆, ⁅⁅⁅e, f⁆, x⁆, x⁆⁆ + ⁅⁅e, f⁆, ⁅x, ⁅x, ⁅c, d⁆⁆⁆⁆,
    ⁅d, ⁅⁅⁅⁅e, f⁆, x⁆, x⁆, y⁆ + ⁅⁅⁅y, ⁅e, f⁆⁆, x⁆, x⁆⁆,
    ⁅⁅⁅⁅⁅e, f⁆, x⁆, x⁆, y⁆ + ⁅⁅⁅y, ⁅e, f⁆⁆, x⁆, x⁆, c⁆,
    ⁅f, ⁅x, ⁅x, ⁅y, ⁅c, d⁆⁆⁆⁆ + ⁅⁅x, ⁅x, ⁅c, d⁆⁆⁆, y⁆⁆,
    ⁅⁅x, ⁅x, ⁅y, ⁅c, d⁆⁆⁆⁆ + ⁅⁅x, ⁅x, ⁅c, d⁆⁆⁆, y⁆, e⁆]

private theorem bracket_identity (x y a b : R) :
    ⁅x, ⁅⁅y, a⁆, ⁅b, x⁆⁆ + ⁅⁅x, ⁅y, a⁆⁆, b⁆ + ⁅a, ⁅⁅y, b⁆, x⁆⁆ + ⁅⁅x, a⁆, ⁅y, b⁆⁆⁆ +
      ⁅y, ⁅a, ⁅⁅b, x⁆, x⁆⁆ + ⁅b, ⁅x, ⁅x, a⁆⁆⁆⁆ +
      ⁅a, ⁅⁅⁅b, x⁆, x⁆, y⁆ + ⁅⁅⁅y, b⁆, x⁆, x⁆⁆ +
      ⁅b, ⁅x, ⁅x, ⁅y, a⁆⁆⁆ + ⁅⁅x, ⁅x, a⁆⁆, y⁆⁆ = 0 := by
  simp only [Ring.lie_def]
  noncomm_ring

private theorem lie_lie_add (p q r : R) : ⁅p, ⁅q, r⁆⁆ + ⁅q, ⁅r, p⁆⁆ = ⁅⁅p, q⁆, r⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

/-- The derivation of the tuple kills the sum of the letters. -/
private theorem sum_lie_sexticTuple (x y c d e f : R) :
    ⁅x, sexticTuple x y c d e f 0⁆ + ⁅y, sexticTuple x y c d e f 1⁆ +
      ⁅c, sexticTuple x y c d e f 2⁆ + ⁅d, sexticTuple x y c d e f 3⁆ +
      ⁅e, sexticTuple x y c d e f 4⁆ + ⁅f, sexticTuple x y c d e f 5⁆ = 0 := by
  have h := bracket_identity x y ⁅c, d⁆ ⁅e, f⁆
  rw [← lie_lie_add c d (⁅⁅⁅⁅e, f⁆, x⁆, x⁆, y⁆ + ⁅⁅⁅y, ⁅e, f⁆⁆, x⁆, x⁆),
    ← lie_lie_add e f (⁅x, ⁅x, ⁅y, ⁅c, d⁆⁆⁆⁆ + ⁅⁅x, ⁅x, ⁅c, d⁆⁆⁆, y⁆), ← add_assoc,
    ← add_assoc] at h
  exact h

/-- The divergence, up to a commutator. -/
private theorem divergence_identity (x y a b : R) :
    x * (b * (y * a - a * y) + (y * a - a * y) * b + (y * b - b * y) * a + a * (y * b - b * y)) =
      (x * y - y * x) * a * b + (x * y - y * x) * b * a +
        (y * (x * (a * b + b * a)) - x * (a * b + b * a) * y) := by
  noncomm_ring

end Ring

variable {K : Type*} [Field K]

/-- The tuple of the derivation. -/
private def specialTuple (K : Type*) [Field K] : Fin 6 → Ass K (Fin 6) :=
  sexticTuple (Ass.gen 0) (Ass.gen 1) (Ass.gen 2) (Ass.gen 3) (Ass.gen 4) (Ass.gen 5)

private theorem specialTuple_mem (k : Fin 6) :
    specialTuple K k ∈ lie K (Fin 6) ∧ specialTuple K k ∈ degreeGE (gradedPart K (Fin 6)) 6 := by
  have h : ∀ {m l : ℕ} {p q : Ass K (Fin 6)},
      p ∈ lie K (Fin 6) ∧ p ∈ degreeGE (gradedPart K (Fin 6)) m →
      q ∈ lie K (Fin 6) ∧ q ∈ degreeGE (gradedPart K (Fin 6)) l →
      ⁅p, q⁆ ∈ lie K (Fin 6) ∧ ⁅p, q⁆ ∈ degreeGE (gradedPart K (Fin 6)) (m + l) :=
    fun hp hq => ⟨(lie K (Fin 6)).lie_mem hp.1 hq.1, sub_mem (Ass.mul_mem_degreeGE hp.2 hq.2)
      (Nat.add_comm _ _ ▸ Ass.mul_mem_degreeGE hq.2 hp.2)⟩
  have hs : ∀ {m l : ℕ} {p q : Ass K (Fin 6)},
      p ∈ lie K (Fin 6) ∧ p ∈ degreeGE (gradedPart K (Fin 6)) m →
      q ∈ lie K (Fin 6) ∧ q ∈ degreeGE (gradedPart K (Fin 6)) l → m = l →
      p + q ∈ lie K (Fin 6) ∧ p + q ∈ degreeGE (gradedPart K (Fin 6)) m :=
    fun hp hq e => ⟨add_mem hp.1 hq.1, add_mem hp.2 (e ▸ hq.2)⟩
  have hg : ∀ i : Fin 6, (Ass.gen i : Ass K (Fin 6)) ∈ lie K (Fin 6) ∧
      (Ass.gen i : Ass K (Fin 6)) ∈ degreeGE (gradedPart K (Fin 6)) 1 :=
    fun i => ⟨gen_mem_lie i, Ass.gen_mem_degreeGE_one i⟩
  have ha := h (hg 2) (hg 3)
  have hb := h (hg 4) (hg 5)
  have hA := hs (h (h (h hb (hg 0)) (hg 0)) (hg 1)) (h (h (h (hg 1) hb) (hg 0)) (hg 0)) rfl
  have hB := hs (h (hg 0) (h (hg 0) (h (hg 1) ha))) (h (h (hg 0) (h (hg 0) ha)) (hg 1)) rfl
  have h0 := hs (hs (hs (h (h (hg 1) ha) (h hb (hg 0))) (h (h (hg 0) (h (hg 1) ha)) hb) rfl)
    (h ha (h (h (hg 1) hb) (hg 0))) rfl) (h (h (hg 0) ha) (h (hg 1) hb)) rfl
  have h1 := hs (h ha (h (h hb (hg 0)) (hg 0))) (h hb (h (hg 0) (h (hg 0) ha))) rfl
  have h2 := h (hg 3) hA
  have h3 := h hA (hg 2)
  have h4 := h (hg 5) hB
  have h5 := h hB (hg 4)
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5

private theorem tupleDer_specialTuple :
    tupleDer (specialTuple K) (∑ i, Ass.gen i) = 0 := by
  rw [map_sum, Fin.sum_univ_six]
  simp only [tupleDer_gen]
  exact sum_lie_sexticTuple _ _ _ _ _ _

private theorem leftDeriv_gen (k i : Fin 6) :
    leftDeriv k (Ass.gen i : Ass K (Fin 6)) = if i = k then 1 else 0 := Ass.ext fun w => by
  rw [coeff_leftDeriv, Ass.coeff_gen]
  split_ifs <;> simp_all [Ass.coeff_one]

/-- The bracket of two letters. -/
private abbrev br (K : Type*) [Field K] (i j : Fin 6) : Ass K (Fin 6) :=
  Ass.gen i * Ass.gen j - Ass.gen j * Ass.gen i

/-- The class of the divergence of the tuple. -/
private theorem cyclicClass_divergence :
    Ass.cyclicClass (∑ k, (Ass.gen k : Ass K (Fin 6)) * leftDeriv k (specialTuple K k)) =
      Ass.cyclicClass (br K 0 1 * br K 2 3 * br K 4 5 + br K 0 1 * br K 4 5 * br K 2 3) := by
  have h0 : ∀ i : Fin 6, Ass.coeff [] (Ass.gen i : Ass K (Fin 6)) = 0 := fun i => by
    simp [Ass.coeff_gen]
  have hm : ∀ p q : Ass K (Fin 6), Ass.coeff [] (p * q) = Ass.coeff [] p * Ass.coeff [] q :=
    fun p q => by simp [Ass.coeff_mul]
  have hn : ∀ p q : Ass K (Fin 6), -(p * q) = -p * q := fun p q => (neg_mul p q).symm
  have e : ∑ k, Ass.gen k * leftDeriv k (specialTuple K k) =
      Ass.gen 0 * (br K 4 5 * (Ass.gen 1 * br K 2 3 - br K 2 3 * Ass.gen 1) +
        (Ass.gen 1 * br K 2 3 - br K 2 3 * Ass.gen 1) * br K 4 5 +
        (Ass.gen 1 * br K 4 5 - br K 4 5 * Ass.gen 1) * br K 2 3 +
        br K 2 3 * (Ass.gen 1 * br K 4 5 - br K 4 5 * Ass.gen 1)) := by
    rw [Fin.sum_univ_six]
    simp only [specialTuple, sexticTuple, Ring.lie_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_add, map_sub, leftDeriv_mul, leftDeriv_gen, h0, hm, Fin.reduceEq,
      if_true, if_false, one_ne_zero, zero_ne_one, one_mul, mul_zero, zero_mul, zero_smul,
      smul_zero, add_zero, zero_sub, sub_zero, sub_self, hn, neg_sub]
  rw [e, divergence_identity, map_add, map_sub, Ass.cyclicClass_mul_comm (Ass.gen 1), sub_self,
    add_zero]

private theorem cyclicClass_br (i j : Fin 6) : Ass.cyclicClass (br K i j) = 0 := by
  rw [br, map_sub, Ass.cyclicClass_mul_comm, sub_self]

private theorem hasEmptyPairs_divergence :
    HasEmptyPairs (adjointExtra (∑ k, (Ass.gen k : Ass K (Fin 6)) *
      leftDeriv k (specialTuple K k))) := fun cd h1 h2 => by
  have hl : ∀ i j, br K i j ∈ lie K (Fin 6) := fun i j =>
    mul_sub_mul_mem_lie (gen_mem_lie i) (gen_mem_lie j)
  have h : ∀ i j k l m q : Fin 6,
      HasEmptyPairs (adjointExtra (br K i j * br K k l * br K m q)) := fun i j k l m q =>
    hasEmptyPairs_mul_mul (hl i j) (hl k l) (hl m q) (cyclicClass_br i j) (cyclicClass_br k l)
      (cyclicClass_br m q)
  rw [pairClass_adjointExtra_congr cyclicClass_divergence, map_add]
  exact ((h _ _ _ _ _ _).add (h _ _ _ _ _ _)) cd h1 h2

/-- The class of the divergence at two cyclic words. -/
private theorem cyclicClass_divergence_apply :
    Ass.cyclicClass (∑ k, (Ass.gen k : Ass K (Fin 6)) * leftDeriv k (specialTuple K k))
        ↑([0, 1, 2, 3, 4, 5] : List (Fin 6)) = 1 ∧
      Ass.cyclicClass (∑ k, (Ass.gen k : Ass K (Fin 6)) * leftDeriv k (specialTuple K k))
        ↑([1, 0, 2, 3, 4, 5] : List (Fin 6)) = -1 := by
  have hw : ∀ i j k l m q : Fin 6, (Ass.gen i * Ass.gen j * (Ass.gen k * Ass.gen l) *
      (Ass.gen m * Ass.gen q) : Ass K (Fin 6)) = ([i, j, k, l, m, q].map Ass.gen).prod :=
    fun i j k l m q => by simp [mul_assoc]
  rw [cyclicClass_divergence]
  simp only [br, mul_sub, sub_mul, hw, map_add, map_sub, Pi.add_apply, Pi.sub_apply,
    Ass.cyclicClass_prod_gen, Cycle.coe_eq_coe]
  simp +decide

/-- The lowest part of a series of iterated derivations. -/
private theorem cyclicClass_sum_tupleDer_pow (w : Fin 6 → Ass K (Fin 6)) (r : ℕ → K)
    {b : Ass K (Fin 6)} {N : ℕ} (hb : b ∈ degreeGE (gradedPart K (Fin 6)) N)
    {c : Cycle (Fin 6)} (hc : c.length ≤ N) :
    Ass.cyclicClass (Ass.sum fun m => r m • (tupleDer w ^ m) b) c = r 0 * Ass.cyclicClass b c := by
  rw [cyclicClass_sum_apply, sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [map_smul, Pi.smul_apply, Ass.cyclicClass_apply, sum_eq_zero, smul_zero]
    intro v hv
    refine Ass.mem_degreeGE_iff_coeff.1 (tupleDer_pow_mem_degreeGE w m hb) v ?_
    rw [← Cycle.length_coe, Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hv)]
    omega
  · simp

variable [CharZero K]

/-- The transported Jacobian of the tuple is not central. -/
private theorem not_central :
    ¬∀ a, necklaceBracket a (Ass.cyclicClass
      (tanExp (-specialTuple K) (jacobianSeries (specialTuple K)))) = 0 := fun hc => by
  obtain ⟨h, h₀, hh⟩ := exists_eq_of_forall_necklaceBracket_eq_zero _ hc
  set D := ∑ k, (Ass.gen k : Ass K (Fin 6)) * leftDeriv k (specialTuple K k) with hD
  have hD6 : D ∈ degreeGE (gradedPart K (Fin 6)) 6 := sum_mem fun k _ =>
    Ass.mul_mem_degreeGE (m := 1) (n := 5) (Ass.gen_mem_degreeGE_one k)
      (leftDeriv_mem_degreeGE k (specialTuple_mem k).2)
  have hJ6 : jacobianSeries (specialTuple K) ∈ degreeGE (gradedPart K (Fin 6)) 6 :=
    Ass.mem_degreeGE_iff_coeff.2 fun w hw => by
      rw [Ass.coeff_sum]
      exact sum_eq_zero fun m _ => by
        rw [map_smul, Ass.mem_degreeGE_iff_coeff.1 (tupleDer_pow_mem_degreeGE _ m hD6) w
          (by omega), smul_zero]
  have key : ∀ v : List (Fin 6), v.length = 6 → rotationCount v = 1 →
      (∀ i, v ≠ List.replicate 6 i) →
        Ass.cyclicClass D ↑v = -(6 * PowerSeries.coeff 6 h₀) := fun v hl hr hi => by
    have hc : (↑v : Cycle (Fin 6)).length ≤ 6 := by simp [hl]
    have e := rotationCount_mul_cyclicClass_sum_evalSeries h h₀ v
    have e1 : Ass.cyclicClass (tanExp (-specialTuple K) (jacobianSeries (specialTuple K))) ↑v = _ :=
      cyclicClass_sum_tupleDer_pow (-specialTuple K) (fun m => (m.factorial : K)⁻¹) hJ6 hc
    have e2 : Ass.cyclicClass (jacobianSeries (specialTuple K)) ↑v = _ :=
      cyclicClass_sum_tupleDer_pow (specialTuple K) (fun m => ((m + 1).factorial : K)⁻¹) hD6 hc
    rw [← hh, hr, hl, sum_eq_zero fun i _ => if_neg (hi i), e1, e2] at e
    simpa using e
  have h1 := key [0, 1, 2, 3, 4, 5] rfl (by decide) (by decide)
  have h2 := key [1, 0, 2, 3, 4, 5] rfl (by decide) (by decide)
  rw [hD, cyclicClass_divergence_apply.1] at h1
  rw [hD, cyclicClass_divergence_apply.2, ← h1] at h2
  norm_num at h2

variable (K) in
/-- **Turaev's cobracket only**: in six letters some tuple of Lie series solves the first equation
and carries the cobracket of loops to the divergence cobracket on the pairs of nonempty words, but
not on all pairs. -/
theorem exists_tuple_six_letters :
    ∃ u : Fin 6 → Ass K (Fin 6), (∀ i, u i ∈ lie K (Fin 6)) ∧
      tanExp u (∑ i, Ass.gen i) = bchList 6 ∧
      (∀ x cd, cd.1.length ≠ 0 → cd.2.length ≠ 0 →
        Finsupp.linearCombination K (transPair u) (Gap.classCobracket K x) cd =
          divCobracket (transClass u x) cd) ∧
      ¬∀ x, Finsupp.linearCombination K (transPair u) (Gap.classCobracket K x) =
        divCobracket (transClass u x) :=
  exists_tuple_nonempty_pairs (mem_tder_iff.2 fun k => ⟨(specialTuple_mem k).1,
    Ass.mem_degreeGE_iff_coeff.1 (specialTuple_mem k).2 [k] (by simp)⟩) tupleDer_specialTuple
    hasEmptyPairs_divergence not_central

end Supplements

end
