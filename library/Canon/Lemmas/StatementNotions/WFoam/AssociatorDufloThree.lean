import Canon.Lemmas.KashiwaraVergne.AssociatorConjugator
import Canon.Lemmas.KashiwaraVergne.DufloDegreeTwo
import Canon.Lemmas.KashiwaraVergne.SubstCoeff

/-!
# The Duflo function of an associator's solution in degree three

Let `Φ` be a Drinfeld associator and `F = exp u` the solution of the Kashiwara–Vergne problem with
`Φ_F = Φ^{1,2,3}` and `u = r / 2 + ⋯`. This file computes the first odd term of its Duflo
function `a`: three times the coefficient of `s ^ 3` is the coefficient of `y y x` in `Φ`
(`KV.three_mul_coeff_three_of_isDufloFunction`). In particular the Duflo function is not even as
soon as `Φ` has this term.

The two formulas for the conjugating series of `u` (`KV.conjExp_one_eq_tanExp_subst`,
`KV.exp_ch_eq_mul_conjExp`), read at the words `y x` and `y y x`, give the difference of the
coefficients of `y y x` in the two members of `u`. The Jacobian equation, read by the functional
that adds the three rotations of `y y x`, equates it with three times the coefficient of `s ^ 3`.

The coefficient of a word of three letters after a linear substitution is
`KV.Ass.coeff_triple_subst_linear`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- A series is its constant term and its derivatives times the two letters. -/
private theorem eq_partialDeriv_two (f : Ass K (Fin 2)) :
    f = algebraMap K (Ass K (Fin 2)) (coeff [] f) + partialDeriv 0 f * gen 0 +
      partialDeriv 1 f * gen 1 := by
  have h := Ass.eq_algebraMap_add_sum_partialDeriv f
  rw [Fin.sum_univ_two, ← add_assoc] at h
  exact h

/-- The coefficient of a word of three letters after a linear substitution of two letters. -/
theorem Ass.coeff_triple_subst_linear (s : Fin 2 → Fin 2 → K) (f : Ass K (Fin 2))
    (i j l : Fin 2) :
    coeff [i, j, l] (subst (fun k => s k 0 • gen 0 + s k 1 • gen 1) f) =
      ∑ p, ∑ q, ∑ r, coeff [p, q, r] f * (s p i * s q j * s r l) := by
  have hb : ∀ k, coeff [] (s k 0 • gen 0 + s k 1 • gen 1 : Ass K (Fin 2)) = 0 := fun k => by
    simp [coeff_gen]
  have hg : ∀ k, subst (fun k => s k 0 • gen 0 + s k 1 • gen 1) (gen k : Ass K (Fin 2)) =
      (s k 0 • gen 0 + s k 1 • gen 1 : Ass K (Fin 2)) := fun k => subst_gen_of_coeff_nil (hb k)
  conv_lhs => rw [eq_partialDeriv_two f]
  simp only [map_add, subst_algebraMap, subst_mul, hg]
  simp only [map_add, map_smul, mul_add, mul_smul_comm, coeff_mul_gen,
    Algebra.algebraMap_eq_smul_one, coeff_one, smul_eq_mul]
  have h2 : ∀ g : Ass K (Fin 2),
      coeff [i, j] (subst (fun k => s k 0 • gen 0 + s k 1 • gen 1) g) =
        ∑ p, ∑ q, coeff [p, q] g * (s p i * s q j) := fun g => by
    rw [coeff_pair_subst hb]
    fin_cases i <;> fin_cases j <;> simp [coeff_gen, Fin.sum_univ_two]
  fin_cases l <;> simp [h2, coeff_partialDeriv, Fin.sum_univ_two] <;> ring

/-- The conditions on the terms of low degree of `u = r / 2 + ⋯` used below. -/
private def IsLowNormal (a : Fin 2 → Ass K (Fin 2)) : Prop :=
  (∀ k, coeff [] (a k) = 0) ∧ coeff [0] (a 0) = 0 ∧ coeff [0] (a 1) = 0 ∧ coeff [1] (a 1) = 0 ∧
    coeff [1, 1] (a 0) = 0 ∧ coeff [1, 1] (a 1) = 0

variable {a : Fin 2 → Ass K (Fin 2)}

/-- The image of the derivation of such a tuple has no constant term. -/
private theorem coeff_nil_tupleDer (ha : IsLowNormal a) (f : Ass K (Fin 2)) :
    coeff [] (tupleDer a f) = 0 := by
  rw [coeff_tupleDer_of_length_lt_three a ha.1 f (by simp)]
  simp [tupleDer_gen, coeff_gen_mul, coeff_mul_gen]

/-- The derivation of such a tuple kills the terms of degree one. -/
private theorem coeff_single_tupleDer (ha : IsLowNormal a) (f : Ass K (Fin 2)) (i : Fin 2) :
    coeff [i] (tupleDer a f) = 0 := by
  rw [coeff_tupleDer_of_length_lt_three a ha.1 f (by simp)]
  simp [tupleDer_gen, coeff_gen_mul, coeff_mul_gen, ha.1]

/-- The derivation of such a tuple at the word `y x`. -/
private theorem coeff_yx_tupleDer (ha : IsLowNormal a) (f : Ass K (Fin 2)) :
    coeff [1, 0] (tupleDer a f) = -(coeff [1] (a 0) * coeff [0] f) := by
  rw [coeff_tupleDer_of_length_lt_three a ha.1 f (by simp)]
  obtain ⟨-, -, hBx, -⟩ := ha
  simp [tupleDer_gen, coeff_gen_mul, coeff_mul_gen, hBx, Fin.sum_univ_two]
  ring

/-- The derivation of such a tuple at a word of three letters, by the last letter. -/
private theorem coeff_triple_tupleDer (ha : IsLowNormal a) (f : Ass K (Fin 2)) (i j l : Fin 2) :
    coeff [i, j, l] (tupleDer a f) =
      (∑ k, coeff [k, l] f * coeff [i, j] (tupleDer a (gen k))) +
      (∑ k, coeff [i, k] f * coeff [j, l] (tupleDer a (gen k))) +
      ∑ k, coeff [k] f * coeff [i, j, l] (tupleDer a (gen k)) := by
  conv_lhs => rw [eq_partialDeriv_two f]
  simp only [Algebra.algebraMap_eq_smul_one, map_add, map_smul, tupleDer_one, smul_zero,
    zero_add, tupleDer_mul]
  have h2 := fun r : Fin 2 =>
    coeff_tupleDer_of_length_lt_three a ha.1 (partialDeriv r f) (w := [i, j]) (by simp)
  have hg : ∀ (k : Fin 2) (w : List (Fin 2)), w.length < 2 →
      coeff w (tupleDer a (gen k)) = 0 := fun k w hw => by
    match w, hw with
    | [], _ => simp [tupleDer_gen, coeff_gen_mul, coeff_mul_gen]
    | [z], _ => exact coeff_single_tupleDer ha (gen k) z
    | _ :: _ :: _, hw => exact absurd hw (by simp)
  simp only [coeff_mul_gen]
  fin_cases l <;>
    simp [h2, coeff_mul, Finset.sum_range_succ, coeff_partialDeriv, Fin.sum_univ_two, hg] <;>
    ring

/-- The derivation of such a tuple at the word `y y x`. -/
private theorem coeff_yyx_tupleDer (ha : IsLowNormal a) (f : Ass K (Fin 2)) :
    coeff [1, 1, 0] (tupleDer a f) =
      -(coeff [1] (a 0) * coeff [1, 0] f) + coeff [1, 0] (a 1) * coeff [1] f := by
  rw [coeff_triple_tupleDer ha]
  obtain ⟨-, -, hBx, -, hAyy, -⟩ := ha
  simp [tupleDer_gen, coeff_gen_mul, coeff_mul_gen, hBx, hAyy, Fin.sum_univ_two]
  ring

/-- The rotations of `y y x` do not see the image of the derivation of such a tuple. -/
private theorem coeff_rotations_tupleDer (ha : IsLowNormal a) (f : Ass K (Fin 2)) :
    coeff [1, 1, 0] (tupleDer a f) + coeff [1, 0, 1] (tupleDer a f) +
      coeff [0, 1, 1] (tupleDer a f) = 0 := by
  rw [coeff_triple_tupleDer ha, coeff_triple_tupleDer ha, coeff_triple_tupleDer ha]
  obtain ⟨-, -, hBx, -, hAyy, -⟩ := ha
  simp [tupleDer_gen, coeff_gen_mul, coeff_mul_gen, hBx, hAyy, Fin.sum_univ_two]
  ring

variable [CharZero K]

omit [CharZero K] in
/-- The coefficient of `y x` in `exp u (f)`. -/
private theorem coeff_yx_tanExp (ha : IsLowNormal a) (f : Ass K (Fin 2)) :
    coeff [1, 0] (tanExp a f) = coeff [1, 0] f - coeff [1] (a 0) * coeff [0] f := by
  rw [coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ', coeff_yx_tupleDer ha, coeff_single_tupleDer ha]
  ring

/-- The coefficient of `y y x` in `exp u (f)`. -/
private theorem coeff_yyx_tanExp (ha : IsLowNormal a) (f : Ass K (Fin 2)) :
    coeff [1, 1, 0] (tanExp a f) =
      coeff [1, 1, 0] f - coeff [1] (a 0) * coeff [1, 0] f + coeff [1, 0] (a 1) * coeff [1] f +
        coeff [1] (a 0) ^ 2 * coeff [0] f / 2 := by
  rw [coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ', Nat.factorial, coeff_yyx_tupleDer ha,
    coeff_yx_tupleDer ha, coeff_single_tupleDer ha]
  ring

/-- The low coefficients of the conjugating series of such a tuple. -/
private theorem coeff_conjExp_one (ha : IsLowNormal a) (k : Fin 2) :
    coeff [1] (conjExp a k 1) = coeff [1] (a k) ∧
      coeff [1, 0] (conjExp a k 1) = coeff [1, 0] (a k) ∧
      coeff [1, 1] (conjExp a k 1) = coeff [1, 1] (a k) + coeff [1] (a k) ^ 2 / 2 ∧
      coeff [1, 1, 0] (conjExp a k 1) = coeff [1, 1, 0] (a k) +
        (coeff [1, 0] (a 1) * coeff [1] (a k) - coeff [1] (a 0) * coeff [1, 0] (a k) +
          coeff [1] (a k) * coeff [1, 0] (a k)) / 2 := by
  have h := mem_degreeGE_iff_coeff.1 (conjExp_sub_sum_mem_degreeGE a (ha.1 k) 1 4)
  have hx : coeff [0] (a k) = 0 := by
    fin_cases k
    exacts [ha.2.1, ha.2.2.1]
  have hyy : coeff [1, 1] (a k) = 0 := by
    fin_cases k
    exacts [ha.2.2.2.2.1, ha.2.2.2.2.2]
  have h11 : ∀ f, coeff [1, 1] (tupleDer a f) = 0 := fun f => by
    rw [coeff_tupleDer_of_length_lt_three a ha.1 f (by simp)]
    simp [tupleDer_gen, coeff_gen_mul, coeff_mul_gen]
  have h1 := h [1] (by simp)
  have h2 := h [1, 0] (by simp)
  have h3 := h [1, 1] (by simp)
  have h4 := h [1, 1, 0] (by simp)
  simp [Finset.sum_range_succ, pow_succ', Nat.factorial, conjOp, coeff_mul, coeff_one,
    tupleDer_one, coeff_nil_tupleDer ha, coeff_single_tupleDer ha, coeff_yx_tupleDer ha, coeff_yyx_tupleDer ha, h11,
    ha.1, hx, hyy, sub_eq_zero] at h1 h2 h3 h4
  refine ⟨h1, ?_, ?_, ?_⟩
  · linear_combination h2
  · linear_combination h3 - hyy
  · linear_combination h4

/-- The coefficients of degree two and three of a Drinfeld associator used below. -/
private theorem coeff_associator {Φ : Ass K (Fin 2)} (h : IsDrinfeldAssociator Φ) :
    coeff [0, 0] Φ = 0 ∧ coeff [1, 1] Φ = 0 ∧ coeff [0, 0, 0] Φ = 0 ∧ coeff [1, 1, 1] Φ = 0 ∧
      coeff [1, 0, 0] Φ = -coeff [1, 1, 0] Φ ∧ coeff [0, 1, 0] Φ = 2 * coeff [1, 1, 0] Φ := by
  have e1 := h.coeff_letter
  have s : ∀ u v : List (Fin 2), coeff u Φ * coeff v Φ =
      ((shuffles u v).map fun w => coeff w Φ).sum := h.1.2
  have a1 := s [0] [0]
  have a2 := s [1] [1]
  have a3 := s [0] [0, 0]
  have a4 := s [1] [1, 1]
  have a5 := s [0] [1, 0]
  have a6 := s [0] [0, 1]
  simp [shuffles, shufflesAux, e1] at a1 a2 a3 a4 a5 a6
  have hinv := congrArg (coeff [1, 1, 0]) h.2.1
  have hb : (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) =
      fun k => (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → K) k 0 • gen 0 +
        (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → K) k 1 • gen 1 := by
    funext k
    fin_cases k <;> simp
  have hb0 : ∀ k, coeff [] ((![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) k) = 0 := fun k => by
    fin_cases k <;> simp [coeff_gen]
  rw [coeff_mul] at hinv
  simp [Finset.sum_range_succ, Fin.sum_univ_two, coeff_one, coeff_nil_subst,
    coeff_single_subst hb0, coeff_pair_subst hb0, coeff_gen, e1, h.1.1] at hinv
  rw [hb, Ass.coeff_triple_subst_linear] at hinv
  simp [Fin.sum_univ_two] at hinv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-1 / 2 : K) * a1
  · linear_combination (-1 / 2 : K) * a2
  · linear_combination (-1 / 3 : K) * a3
  · linear_combination (-1 / 3 : K) * a4
  · linear_combination (1 / 2 : K) * a6 - (1 / 2 : K) * a5 + hinv
  · linear_combination -a6 - 2 * hinv

/-- **The term of degree three of the Duflo function.** For a Drinfeld associator `Φ`, a
tangential derivation `u = r / 2 + ⋯` with `Φ_F = Φ^{1,2,3}` for `F = exp u` and
`F (x + y) = ch(x, y)`, and a Duflo function `a` of `F`, three times the coefficient of `s ^ 3` in
`a` is the coefficient of `y y x` in `Φ`. -/
theorem three_mul_coeff_three_of_isDufloFunction {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) {u : tder K 2} {a : PowerSeries K}
    (h1 : (u : Fin 2 → Ass K (Fin 2)) - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2)
    (hpu : pentagonSolution (u : Fin 2 → Ass K (Fin 2)) = assocAut Φ 0 1 2)
    (hkv : tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = ch (gen 0) (gen 1))
    (hd : IsDufloFunction u a) : 3 * PowerSeries.coeff 3 a = coeff [1, 1, 0] Φ := by
  have R1 := conjExp_one_eq_tanExp_subst h u.2 h1 hpu
  have R0 := exp_ch_eq_mul_conjExp h u.2 h1 hpu hkv
  have ha2 := PowerSeries.X_pow_dvd_iff.1 hd.1
  replace hd := hd.2
  have hu := mem_tder_iff.1 u.2
  generalize (u : Fin 2 → Ass K (Fin 2)) = v at *
  have hl0 := (hu 0).1
  have hl1 := (hu 1).1
  -- the terms of degree one
  have hv := fun k i => mem_degreeGE_iff_coeff.1 (mem_tupleDegGE_iff.1 h1 k) [i] (by simp)
  have hp : coeff [1] (v 0) = 1 / 2 := by
    have e := hv 0 1
    simp [rTuple, coeff_gen, sub_eq_zero] at e
    rw [e, one_div]
  have hBx : coeff [0] (v 1) = 0 := by simpa [rTuple, coeff_gen] using hv 1 0
  have hN : IsLowNormal v :=
    ⟨fun k => coeff_nil_of_mem_lie (hu k).1, (hu 0).2, hBx, (hu 1).2,
      coeff_replicate_of_mem_lie hl0 1 (k := 2) (by norm_num),
      coeff_replicate_of_mem_lie hl1 1 (k := 2) (by norm_num)⟩
  obtain ⟨f00, f11, f000, f111, f100, f010⟩ := coeff_associator h
  have e1 := h.coeff_letter
  -- the substitutions
  set b₁ : Fin 2 → Ass K (Fin 2) := ![-(gen 0 + gen 1), gen 1] with hb₁
  set b₀ : Fin 2 → Ass K (Fin 2) := ![gen 0, -(gen 0 + gen 1)] with hb₀
  have hb₁0 : ∀ k, coeff [] (b₁ k) = 0 := fun k => by fin_cases k <;> simp [b₁, coeff_gen]
  have hb₀0 : ∀ k, coeff [] (b₀ k) = 0 := fun k => by fin_cases k <;> simp [b₀, coeff_gen]
  have hS3 : coeff [1, 1, 0] (subst b₁ Φ) = 0 := by
    have e : b₁ = fun k => (![![-1, -1], ![0, 1]] : Fin 2 → Fin 2 → K) k 0 • gen 0 +
        (![![-1, -1], ![0, 1]] : Fin 2 → Fin 2 → K) k 1 • gen 1 := by
      funext k
      fin_cases k <;> simp [b₁, add_comm]
    rw [e, Ass.coeff_triple_subst_linear]
    simp [Fin.sum_univ_two]
    linear_combination f010 + f100 - f000
  have hT3 : coeff [1, 1, 0] (subst b₀ Φ) = coeff [1, 1, 0] Φ := by
    have e : b₀ = fun k => (![![1, 0], ![-1, -1]] : Fin 2 → Fin 2 → K) k 0 • gen 0 +
        (![![1, 0], ![-1, -1]] : Fin 2 → Fin 2 → K) k 1 • gen 1 := by
      funext k
      fin_cases k <;> simp [b₀, add_comm]
    rw [e, Ass.coeff_triple_subst_linear]
    simp [Fin.sum_univ_two, f111]
  have hS2 : coeff [1, 0] (subst b₁ Φ) = -coeff [1, 0] Φ := by
    rw [coeff_pair_subst hb₁0]
    simp [b₁, coeff_gen, e1, f00, Fin.sum_univ_two]
  have hT2 : coeff [1, 0] (subst b₀ Φ) = -coeff [1, 0] Φ := by
    rw [coeff_pair_subst hb₀0]
    simp [b₀, coeff_gen, e1, f11, Fin.sum_univ_two]
  have hS1 : ∀ i, coeff [i] (subst b₁ Φ) = 0 := fun i => by
    rw [coeff_single_subst hb₁0]
    simp [e1]
  have hT1 : ∀ i, coeff [i] (subst b₀ Φ) = 0 := fun i => by
    rw [coeff_single_subst hb₀0]
    simp [e1]
  -- the second conjugating series at `y x` and at `y y x`
  obtain ⟨-, c10, -, c110⟩ := coeff_conjExp_one hN 1
  obtain ⟨g1, g10, g11, g110⟩ := coeff_conjExp_one hN 0
  have q2 := congrArg (coeff [1, 0]) R1
  rw [c10, coeff_yx_tanExp hN, hS1, hS2] at q2
  have q3 := congrArg (coeff [1, 1, 0]) R1
  rw [c110, coeff_yyx_tanExp hN, hS1, hS1, hS2, hS3] at q3
  -- the first conjugating series at `y y x`
  have hexp : coeff [1, 1, 0] (GradedCompletion.exp ((2 : K)⁻¹ • ch (gen 0) (gen 1)) :
      Ass K (Fin 2)) = 0 := by
    have hc : ∀ w : List (Fin 2), w.length < 3 →
        coeff w (ch (gen 0) (gen 1) : Ass K (Fin 2)) =
        coeff w (gen 0 : Ass K (Fin 2)) + coeff w (gen 1 : Ass K (Fin 2)) + 2⁻¹ *
          (coeff w (gen 0 * gen 1 : Ass K (Fin 2)) - coeff w (gen 1 * gen 0 : Ass K (Fin 2))) :=
      fun w hw => coeff_ch_of_length_lt_three (by simp [coeff_gen]) (by simp [coeff_gen]) hw
    have k0 := hc [] (by simp)
    have k1 := hc [0] (by simp)
    have k2 := hc [1] (by simp)
    have k3 := hc [1, 1] (by simp)
    have k4 := hc [1, 0] (by simp)
    simp [coeff_gen, coeff_gen_mul] at k0 k1 k2 k3 k4
    have e := congrArg (coeff [1, 1, 0]) (exp_ch (gen 0 : Ass K (Fin 2)) (gen 1))
    rw [Ass.coeff_exp] at e
    simp [Finset.sum_range_succ, pow_succ, coeff_mul, coeff_one, Ass.coeff_exp_gen, k0, k1, k2,
      k3, k4, Nat.factorial] at e
    rw [Ass.coeff_exp]
    simp [Finset.sum_range_succ, pow_succ, coeff_mul, coeff_one, k0, k1, k2, k3, k4,
      Nat.factorial]
    linear_combination (1 / 2 : K) * e
  have hx : ∀ w : List (Fin 2),
      coeff (1 :: w) (GradedCompletion.exp ((2 : K)⁻¹ • gen 0) : Ass K (Fin 2)) = 0 := fun w => by
    rw [Ass.coeff_exp]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [smul_pow, map_smul, coeff_gen_pow, if_neg, smul_zero, mul_zero]
    cases n <;> simp [List.replicate_succ]
  have q0 := congrArg (coeff [1, 1, 0]) R0
  have hx0 : coeff [] (GradedCompletion.exp ((2 : K)⁻¹ • gen 0) : Ass K (Fin 2)) = 1 := by
    simp [Ass.coeff_exp, coeff_one]
  have hF0 : ∀ f : Ass K (Fin 2), coeff [] (tanExp v f) = coeff [] f := fun f => by
    simp [coeff_tanExp]
  have hF1 : ∀ (f : Ass K (Fin 2)) i, coeff [i] (tanExp v f) = coeff [i] f := fun f i => by
    simp [coeff_tanExp, Finset.sum_range_succ, coeff_single_tupleDer hN]
  rw [hexp, coeff_mul] at q0
  simp [Finset.sum_range_succ, hx, hx0, coeff_mul, coeff_nil_conjExp_one v (hN.1 0),
    coeff_yyx_tanExp hN, coeff_yx_tanExp hN, hF0, hF1, g1, g11, g110, hT1, hT2, hT3,
    coeff_nil_subst, h.1.1] at q0
  -- the Jacobian at the rotations of `y y x`
  set φ : Ass K (Fin 2) →ₗ[K] K := coeff [1, 1, 0] + coeff [1, 0, 1] + coeff [0, 1, 1] with hφ
  have hφc : ∀ f g : Ass K (Fin 2), φ (f * g) = φ (g * f) := fun f g => by
    simp only [φ, LinearMap.add_apply, coeff_mul, List.length_cons, List.length_nil,
      Finset.sum_range_succ, Finset.sum_range_zero, List.take, List.drop]
    ring
  have hφ1 : φ 1 = 0 := by simp [φ, coeff_one]
  rw [jac] at hd
  have e4 := tr.apply_eq_of_mk_eq _ hφ1 hφc hd
  set D : Ass K (Fin 2) := ∑ k, gen k * partialDeriv k (v k) with hD
  have hD' : ∀ m, coeff [1, 1, 0] ((tupleDer v ^ (m + 1)) D) +
      coeff [1, 0, 1] ((tupleDer v ^ (m + 1)) D) +
      coeff [0, 1, 1] ((tupleDer v ^ (m + 1)) D) = 0 := fun m => by
    rw [pow_succ', Module.End.mul_apply]
    exact coeff_rotations_tupleDer hN _
  have hl : φ (Ass.sum fun m => ((m + 1).factorial : K)⁻¹ • (tupleDer v ^ m) D) =
      coeff [1, 1, 0] D + coeff [1, 0, 1] D + coeff [0, 1, 1] D := by
    have d1 := hD' 0
    have d2 := hD' 1
    have d3 := hD' 2
    simp only [φ, LinearMap.add_apply, coeff_sum, List.length_cons, List.length_nil,
      Finset.sum_range_succ, Finset.sum_range_zero, map_smul, smul_eq_mul, pow_zero,
      Module.End.one_apply, Nat.factorial]
    linear_combination (norm := (push_cast; ring))
      (1 / 2 : K) * d1 + (1 / 6 : K) * d2 + (1 / 24 : K) * d3
  have hc : ∀ w : List (Fin 2), w.length < 3 → coeff w (ch (gen 0) (gen 1) : Ass K (Fin 2)) =
      coeff w (gen 0 : Ass K (Fin 2)) + coeff w (gen 1 : Ass K (Fin 2)) + 2⁻¹ *
        (coeff w (gen 0 * gen 1 : Ass K (Fin 2)) - coeff w (gen 1 * gen 0 : Ass K (Fin 2))) :=
    fun w hw => coeff_ch_of_length_lt_three (by simp [coeff_gen]) (by simp [coeff_gen]) hw
  have k0 := hc [] (by simp)
  have k1 := hc [0] (by simp)
  have k2 := hc [1] (by simp)
  have k3 := hc [1, 1] (by simp)
  have k4 := hc [1, 0] (by simp)
  have k5 := hc [0, 1] (by simp)
  simp [coeff_gen, coeff_gen_mul] at k0 k1 k2 k3 k4 k5
  rw [hl] at e4
  simp only [φ, LinearMap.add_apply, map_sub, map_add, Ass.coeff_evalSeries, List.length_cons,
    List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, ha2 0 (by norm_num),
    ha2 1 (by norm_num)] at e4
  simp [D, Fin.sum_univ_two, coeff_partialDeriv, pow_succ, coeff_mul, coeff_one,
    coeff_gen, Finset.sum_range_succ, k0, k1, k2, k3, k4, k5] at e4
  -- the rotations in a Lie series
  have hrot := (mem_lie_iff_sum_coeff_shuffles.1 hl1) [1] [1, 0]
  have hrot' := (mem_lie_iff_sum_coeff_shuffles.1 hl1) [1] [0, 1]
  simp [shuffles, shufflesAux] at hrot hrot'
  have hBy : coeff [1] (v 1) = 0 := (hu 1).2
  rw [hBy] at q3
  linear_combination e4 - (1 / 2 : K) * hrot - (1 / 2 : K) * hrot' + q3 + q0 +
    coeff [1] (v 0) * q2

end KV
