import Canon.NumberTheory.LegendreSymbol.JacobiSymbol.Algorithm
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum.LegendreSymbol

open NumberTheorySymbols
open scoped ENNReal

section AlgorithmTests

/-- The RAM algorithm that halts at once on every input (`I₀` is `HALT`). -/
def haltAlgorithm : Computability.RAM.Algorithm where
  program := [.halt]
  valid := Set.univ
  task xs s := s = Computability.RAM.initState xs
  halts _ _ := Part.dom_iff_mem.2 ⟨_, StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, rfl⟩⟩
  ends_at_halt _ _ := by
    rw [Part.get_eq_of_mem (StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, rfl⟩)]
    rfl
  accomplishes _ _ :=
    Part.get_eq_of_mem (StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, rfl⟩) _

/-- `(a | 1) = 1` for all `a`, and `(a | n) = 0` whenever `gcd(a, n) > 1` (`n ≠ 0`). -/
theorem jacobiSym_test : (∀ a : ℤ, J(a | 1) = 1) ∧
    ∀ (a : ℤ) (n : ℕ), n ≠ 0 → 1 < a.gcd n → J(a | n) = 0 := by
  refine ⟨jacobiSym.one_right, fun a n hn hg => ?_⟩
  have : NeZero n := ⟨hn⟩
  exact jacobiSym.eq_zero_iff_not_coprime.2 (ne_of_gt hg)

/-- On `(a, n) = (0, 1)` the algorithm returns `σ = 1`, the convention `(0 | 1) = 1`. -/
theorem jacobiSymAlgorithm_zero_one : jacobiSymAlgorithm 0 1 = 1 := by
  decide +kernel

/-- The rule for `2`: the algorithm gives `(2 | 7) = 1` (`7 ≡ −1 mod 8`, no flip) and
`(2 | 3) = −1` (`3 ≢ ±1 mod 8`, flip), as Mathlib's Jacobi symbol does. -/
theorem jacobiSymAlgorithm_two : jacobiSymAlgorithm 2 7 = J(2 | 7) ∧
    jacobiSymAlgorithm 2 3 = J(2 | 3) := by
  rw [show J(2 | 7) = 1 by norm_num, show J(2 | 3) = -1 by norm_num]
  decide +kernel

/-- Reciprocity and reduction: the algorithm gives `(3 | 7) = −1` (both `≡ 3 mod 4`, flip) and
`(−1 | 7) = −1` (`−1` reduced to `6 = 2 · 3`), as Mathlib's Jacobi symbol does. -/
theorem jacobiSymAlgorithm_reciprocity : jacobiSymAlgorithm 3 7 = J(3 | 7) ∧
    jacobiSymAlgorithm (-1) 7 = J(-1 | 7) := by
  rw [show J(3 | 7) = -1 by norm_num, show J(-1 | 7) = -1 by norm_num]
  decide +kernel

/-- Common factor: the algorithm gives `(6 | 15) = 0`, reaching `a = 0` at `n = 3 ≠ 1`. -/
theorem jacobiSymAlgorithm_six_fifteen : jacobiSymAlgorithm 6 15 = J(6 | 15) := by
  rw [show J(6 | 15) = 0 by norm_num]
  decide +kernel

/-- `J_7([3]) = −1`: `3` is not a square modulo the prime `7`. -/
theorem jacobiMap_seven_three :
    ZMod.jacobiMap 7 (ZMod.unitOfCoprime 3 (by norm_num)) = -1 := by
  ext
  rw [ZMod.jacobiMap_apply, ZMod.coe_unitOfCoprime, Units.val_neg, Units.val_one]
  rw [show ((3 : ℕ) : ZMod 7).val = 3 from rfl]
  norm_num

/-- Agreement: `J_n([a]_n) = (a | n)` for every `a` coprime to `n`. -/
theorem jacobiMap_unitOfCoprime (n a : ℕ) (h : a.Coprime n) :
    (ZMod.jacobiMap n (ZMod.unitOfCoprime a h) : ℤ) = J(a | n) := by
  rw [ZMod.jacobiMap_apply, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Int.natCast_mod,
    ← jacobiSym.mod_left]

/-- `[2] ∈ Ker J_15` (`(2 | 15) = (2 | 3)(2 | 5) = 1`) but `[2]` is not a square modulo `15`. -/
theorem two_mem_ker_jacobiMap_fifteen :
    ZMod.unitOfCoprime 2 (by norm_num) ∈ (ZMod.jacobiMap 15).ker ∧
      ¬IsSquare (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 15)ˣ) := by
  refine ⟨?_, ?_⟩
  · rw [MonoidHom.mem_ker, Units.ext_iff, jacobiMap_unitOfCoprime, Units.val_one]
    norm_num
  · rintro ⟨r, hr⟩
    have h2 : (2 : ZMod 15) = (r : ZMod 15) * r := by
      simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat, Units.val_mul] using
        congrArg Units.val hr
    revert h2
    generalize (r : ZMod 15) = x
    revert x
    decide

/-- `[−1]` is a pseudosquare modulo `21 = 3 · 7`: `J_21([−1]) = 1`, and the factor `3`
decides that `[−1]` is not a square (`−1` is not a square modulo `3`). -/
theorem neg_one_mem_pseudosquares_twentyOne : (-1 : (ZMod 21)ˣ) ∈ ZMod.pseudosquares 21 := by
  refine ⟨?_, ?_⟩
  · rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.jacobiMap_apply, Units.val_neg, Units.val_one,
      show (-1 : ZMod 21).val = 20 from rfl, Units.val_one]
    norm_num
  · rintro ⟨r, hr⟩
    have h3 : (-1 : ZMod 3) = ZMod.castHom (by norm_num : 3 ∣ 21) (ZMod 3) r *
        ZMod.castHom (by norm_num : 3 ∣ 21) (ZMod 3) r := by
      have := congrArg (fun u : (ZMod 21)ˣ => ZMod.castHom (by norm_num : 3 ∣ 21) (ZMod 3) u) hr
      simpa only [Units.val_neg, Units.val_one, map_neg, map_one, Units.val_mul, map_mul] using
        this
    revert h3
    generalize ZMod.castHom (by norm_num : 3 ∣ 21) (ZMod 3) r = x
    revert x
    decide

/-- Non-instance: `[2]` is not a square modulo `21` but is no pseudosquare: `J_21([2]) = −1`. -/
theorem two_not_mem_pseudosquares_twentyOne :
    ZMod.unitOfCoprime 2 (by norm_num) ∉ ZMod.pseudosquares 21 := by
  rintro ⟨hker, -⟩
  rw [MonoidHom.mem_ker, Units.ext_iff, jacobiMap_unitOfCoprime, Units.val_one] at hker
  norm_num at hker

/-- Non-instance: the square `[4] = [2]²` is no pseudosquare modulo `21`. -/
theorem four_not_mem_pseudosquares_twentyOne :
    ZMod.unitOfCoprime 4 (by norm_num) ∉ ZMod.pseudosquares 21 := by
  rintro ⟨-, hsq⟩
  refine hsq ⟨ZMod.unitOfCoprime 2 (by norm_num), ?_⟩
  ext
  rfl

/-- Non-instance: the algorithm that halts at once does not decide quadratic residuosity: on
`(21, rep([1]))` it outputs the 2 cells `m[1], m[2]` = `21, 1`, not the bit `1`. -/
theorem not_decidesQuadraticResiduosity_haltAlgorithm :
    ¬ZMod.DecidesQuadraticResiduosity haltAlgorithm := by
  intro hA
  obtain ⟨h, hout⟩ := hA 3 7 Nat.prime_three (by decide) (by decide) 1 (one_mem _)
  have hlen : (Computability.RAM.readOutput (Part.get _ (haltAlgorithm.halts _ h)).mem).length = 2 := by
    rw [Part.get_eq_of_mem (StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, rfl⟩)]
    rfl
  rcases hout with ⟨ho, -⟩ | ⟨ho, -⟩ <;> rw [ho, List.length_singleton] at hlen <;> omega

end AlgorithmTests

namespace JacobiAlgorithm.Sanity

open Computability

/-- Once a RAM has halted it stays halted. -/
theorem exec_eq_none_of_le' {P : List RAM.Instr} :
    ∀ {t t' : ℕ} {s : RAM.State}, RAM.exec P t s = none → t ≤ t' → RAM.exec P t' s = none
  | 0, _, s, h, _ => (Option.some_ne_none s h).elim
  | _ + 1, 0, _, _, hle => absurd hle (by omega)
  | t + 1, t' + 1, s, h, hle => by
    change (RAM.step P s).bind (RAM.exec P t') = none
    change (RAM.step P s).bind (RAM.exec P t) = none at h
    cases hs : RAM.step P s with
    | none => rfl
    | some s' =>
      rw [hs] at h
      exact exec_eq_none_of_le' (t := t) (s := s') h (by omega)

/-- A RandRAM step of a RAM program is a RAM step, whatever the bit. -/
theorem step_ofRAM (Q : List RAM.Instr) (b : Bool) (s : RAM.State) :
    RandRAM.step (RandRAM.ofRAM Q) b s = RAM.step Q s := by
  unfold RandRAM.step RandRAM.ofRAM
  rw [show (RandRAM.Instr.base RAM.Instr.halt) = RandRAM.Instr.base RAM.Instr.halt from rfl,
    List.getD_map]
  simp only [List.map_map]
  congr 2
  exact List.map_id'' (fun _ => rfl) Q

/-- Driving a RAM program by `w` runs it for `|w|` steps. -/
theorem drive_ofRAM (Q : List RAM.Instr) :
    ∀ (w : List Bool) (s : RAM.State), RandRAM.drive (RandRAM.ofRAM Q) w s = RAM.exec Q w.length s
  | [], _ => rfl
  | b :: w, s => by
    change (RandRAM.step _ b s).bind _ = (RAM.step Q s).bind (RAM.exec Q w.length)
    rw [step_ofRAM]
    congr 1
    funext s'
    exact drive_ofRAM Q w s'

/-- Running `a + b` instructions is running `a`, then `b`. -/
theorem exec_add' (P : List RAM.Instr) :
    ∀ (a b : ℕ) (s : RAM.State), RAM.exec P (a + b) s = (RAM.exec P a s).bind (RAM.exec P b)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by
    rw [Nat.add_right_comm]
    change (RAM.step P s).bind (RAM.exec P (a + b)) =
      ((RAM.step P s).bind (RAM.exec P a)).bind (RAM.exec P b)
    rw [Option.bind_assoc]
    congr 1
    funext s'
    exact exec_add' P a b s'

/-- The execution law of a RAM program halting at step `T + 1` after state `s`. -/
theorem execution_ofRAM_run {Q : List RAM.Instr} {xs : List ℤ} {T : ℕ} {s : RAM.State}
    (hT : RAM.exec Q T (RAM.initState xs) = some s) (hs : RAM.step Q s = none) (w : List Bool) :
    (RandRAM.execution (RandRAM.ofRAM Q) xs).run w =
      if w.length = T + 1 then some (T + 1, RAM.readOutput s.mem) else none := by
  have hT1 : RAM.exec Q (T + 1) (RAM.initState xs) = none := by
    rw [exec_add', hT, Option.bind_some]
    change (RAM.step Q s).bind (RAM.exec Q 0) = none
    rw [hs, Option.bind_none]
  unfold RandRAM.execution
  dsimp only
  rw [drive_ofRAM, drive_ofRAM, List.length_dropLast]
  rcases lt_trichotomy w.length (T + 1) with hlt | heq | hgt
  · have hne : RAM.exec Q w.length (RAM.initState xs) ≠ none := fun h =>
      Option.some_ne_none s (hT ▸ exec_eq_none_of_le' h (by omega))
    rw [if_neg (show w.length ≠ T + 1 by omega)]
    split_ifs with h
    · exact absurd (Option.isNone_iff_eq_none.mp h.2) hne
    · rfl
  · have hw : w ≠ [] := fun h => by simp only [h, List.length_nil] at heq; omega
    rw [if_pos heq, if_pos ⟨hw, by rw [heq, hT1]; rfl⟩, heq, Nat.add_sub_cancel, hT,
      Option.map_some]
  · rw [if_neg (show w.length ≠ T + 1 by omega),
      exec_eq_none_of_le' hT1 (by omega : T + 1 ≤ w.length - 1), Option.map_none]
    split_ifs <;> rfl

/-- A RAM program run as a probabilistic one outputs its output with probability `1`. -/
theorem outputProb_ofRAM {Q : List RAM.Instr} {xs : List ℤ} {T : ℕ} {s : RAM.State}
    (hT : RAM.exec Q T (RAM.initState xs) = some s) (hs : RAM.step Q s = none) (y : List ℤ) :
    (RandRAM.execution (RandRAM.ofRAM Q) xs).outputProb y =
      if RAM.readOutput s.mem = y then 1 else 0 := by
  unfold ProbabilisticExecution.outputProb
  have hrun := execution_ofRAM_run hT hs
  split_ifs with hy
  · have e : {ω : List Bool // ∃ t, (RandRAM.execution (RandRAM.ofRAM Q) xs).run ω = some (t, y)}
        ≃ List.Vector Bool (T + 1) :=
      Equiv.subtypeEquivRight fun ω => by
        rw [hrun]
        split_ifs with h
        · simp only [h, hy, Option.some.injEq, Prod.mk.injEq, and_true, exists_eq']
        · simp only [h, exists_false]
    rw [tsum_congr (β := {ω : List Bool // ∃ t, (RandRAM.execution (RandRAM.ofRAM Q) xs).run ω =
        some (t, y)}) (g := fun _ => (2⁻¹ : ℝ≥0∞) ^ (T + 1)) fun ω => by
      obtain ⟨t, ht⟩ := ω.2
      rw [hrun] at ht
      unfold ProbabilisticExecution.pathProb
      split_ifs at ht with h
      rw [h]]
    rw [ENNReal.tsum_const, ENat.card_congr e, ENat.card_eq_coe_fintype_card, card_vector,
      Fintype.card_bool]
    rw [show ((((2 ^ (T + 1) : ℕ) : ℕ∞) : ℝ≥0∞)) = 2 ^ (T + 1) by
      rw [ENat.toENNReal_coe, Nat.cast_pow, Nat.cast_ofNat], ← mul_pow,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  · have : IsEmpty {ω : List Bool //
        ∃ t, (RandRAM.execution (RandRAM.ofRAM Q) xs).run ω = some (t, y)} :=
      ⟨fun ⟨ω, t, ht⟩ => by
        rw [hrun] at ht
        split_ifs at ht
        exact hy (Prod.mk.inj (Option.some.inj ht)).2⟩
    exact tsum_empty

/-- The QR experiment's moduli are finite in number at each bit length. -/
theorem balancedPrimePairs_finite (ℓ : ℕ) : (ZMod.balancedPrimePairs ℓ).Finite :=
  ((Set.finite_Iio (2 ^ ℓ)).prod (Set.finite_Iio (2 ^ ℓ))).subset fun _ h =>
    ⟨Nat.size_le.1 h.2.2.2.1.le, Nat.size_le.1 h.2.2.2.2.le⟩

/-- An acceptance probability that is `1` on every sampled input averages to `1`. -/
theorem qrAcceptProb_eq_one {P : List RandRAM.Instr} {ℓ : ℕ} {S : ∀ n : ℕ, Set (ZMod n)ˣ}
    (hne : (ZMod.balancedPrimePairs ℓ).Nonempty)
    (hS : ∀ pq ∈ ZMod.balancedPrimePairs ℓ, (S (pq.1 * pq.2)).Nonempty ∧ (S (pq.1 * pq.2)).Finite)
    (h1 : ∀ pq ∈ ZMod.balancedPrimePairs ℓ, ∀ α ∈ S (pq.1 * pq.2),
      (RandRAM.execution P (encodeNats [pq.1 * pq.2, (α : ZMod (pq.1 * pq.2)).val])
        ).outputProb [1] = 1) :
    ZMod.qrAcceptProb P ℓ S = 1 := by
  unfold ZMod.qrAcceptProb
  have hinv : ∀ {β : Type} {s : Set β}, s.Nonempty → s.Finite →
      ((s.encard : ℝ≥0∞))⁻¹ * (s.encard : ℝ≥0∞) = 1 := fun hn hf =>
    ENNReal.inv_mul_cancel (by rw [Ne, ENat.toENNReal_eq_zero]; exact Set.encard_ne_zero.2 hn)
      (ENat.toENNReal_ne_top.2 hf.encard_lt_top.ne)
  rw [tsum_congr (g := fun _ => (1 : ℝ≥0∞)) fun pq => by
    rw [show (∑' α : S (pq.1.1 * pq.1.2), _) = ∑' _ : S (pq.1.1 * pq.1.2), (1 : ℝ≥0∞) from
      tsum_congr fun α => h1 pq.1 pq.2 α.1 α.2, ENNReal.tsum_set_const, mul_one]
    exact hinv (hS pq.1 pq.2).1 (hS pq.1 pq.2).2,
    ENNReal.tsum_set_const, mul_one]
  exact hinv hne (balancedPrimePairs_finite ℓ)

/-- An acceptance probability that is `0` on every sampled input averages to `0`. -/
theorem qrAcceptProb_eq_zero {P : List RandRAM.Instr} {ℓ : ℕ} {S : ∀ n : ℕ, Set (ZMod n)ˣ}
    (h0 : ∀ pq ∈ ZMod.balancedPrimePairs ℓ, ∀ α ∈ S (pq.1 * pq.2),
      (RandRAM.execution P (encodeNats [pq.1 * pq.2, (α : ZMod (pq.1 * pq.2)).val])
        ).outputProb [1] = 0) :
    ZMod.qrAcceptProb P ℓ S = 0 := by
  unfold ZMod.qrAcceptProb
  rw [tsum_congr (g := fun _ => (0 : ℝ≥0∞)) fun pq => by
    rw [show (∑' α : S (pq.1.1 * pq.1.2), _) = ∑' _ : S (pq.1.1 * pq.1.2), (0 : ℝ≥0∞) from
      tsum_congr fun α => h0 pq.1 pq.2 α.1 α.2, tsum_zero, mul_zero], tsum_zero, mul_zero]

/-- Pigeonhole on bit lengths: if no bit length `ℓ ≥ L` carries two distinct primes, then
`π(2^k) ≤ 2^L + k + 2`. -/
theorem primeCounting_two_pow_le {L : ℕ}
    (hL : ∀ ℓ ≥ L, ¬(ZMod.balancedPrimePairs ℓ).Nonempty) (k : ℕ) :
    Nat.primeCounting (2 ^ k) ≤ 2 ^ L + k + 2 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, ← Nat.primesBelow_card_eq_primeCounting']
  set S := (2 ^ k + 1).primesBelow
  have hsplit : S ⊆ Finset.range (2 ^ L) ∪ S.filter (2 ^ L ≤ ·) := fun p hp => by
    by_cases h : 2 ^ L ≤ p
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
  have hbig : (S.filter (2 ^ L ≤ ·)).card ≤ (Finset.range (k + 2)).card := by
    refine Finset.card_le_card_of_injOn Nat.size (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    · obtain ⟨hp, -⟩ := Finset.mem_filter.1 hp
      have := (Nat.mem_primesBelow.1 hp).1
      have := Nat.one_le_two_pow (n := k)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.size_le.2 (by
        rw [pow_succ]; omega)))
    · obtain ⟨hp, hpL⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq, -⟩ := Finset.mem_filter.1 hq
      by_contra hne
      exact hL p.size (Nat.lt_size.2 hpL).le ⟨(p, q), (Nat.mem_primesBelow.1 hp).2,
        (Nat.mem_primesBelow.1 hq).2, hne, rfl, hpq.symm⟩
  calc S.card ≤ (Finset.range (2 ^ L) ∪ S.filter (2 ^ L ≤ ·)).card := Finset.card_le_card hsplit
    _ ≤ (Finset.range (2 ^ L)).card + (S.filter (2 ^ L ≤ ·)).card := Finset.card_union_le _ _
    _ ≤ 2 ^ L + (k + 2) := by
      rw [Finset.card_range]; rw [Finset.card_range] at hbig; omega
    _ = 2 ^ L + k + 2 := by ring

/-- The polynomial inequality closing the pigeonhole count. -/
theorem bertrand_count_aux (B : ℕ) :
    (B + 4 * (B + 8) + 2) * (4 * (B + 8)) + 4 * (B + 8) + 1 ≤ 20 * (B + 8) ^ 2 := by
  ring_nf; omega

/-- For infinitely many bit lengths there are two distinct primes of that length
(Chebyshev's lower bound `π(n) ≥ (n log 2 − log(n + 1)) / log n` and pigeonhole). -/
theorem exists_balancedPrimePairs_nonempty (L : ℕ) :
    ∃ ℓ ≥ L, (ZMod.balancedPrimePairs ℓ).Nonempty := by
  by_contra hcon
  have hL : ∀ ℓ ≥ L, ¬(ZMod.balancedPrimePairs ℓ).Nonempty := fun ℓ hℓ h =>
    hcon ⟨ℓ, hℓ, h⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ L := ⟨_, rfl⟩
  obtain ⟨M, hMB⟩ : ∃ M, M = B + 8 := ⟨_, rfl⟩
  obtain ⟨k, hkM⟩ : ∃ k, k = 4 * M := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ k := ⟨_, rfl⟩
  have hk : 1 ≤ k := by omega
  have hπ := primeCounting_two_pow_le hL k
  rw [← hB, ← hN] at hπ
  have hcheb := Chebyshev.pi_ge N
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log (N : ℝ) = k * Real.log 2 := by
    rw [hN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogpos : 0 < Real.log (N : ℝ) := by
    rw [hlogn]; exact mul_pos (by exact_mod_cast hk) hlog2
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Nat.one_le_two_pow
  have hlog1 : Real.log ((N : ℝ) + 1) ≤ (k + 1) * Real.log 2 := by
    calc Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = (k + 1) * Real.log 2 := by
        rw [Real.log_mul two_ne_zero (by positivity), hlogn]; ring
  rw [div_le_iff₀ hlogpos, hlogn] at hcheb
  have hreal : (N : ℝ) ≤ (Nat.primeCounting N : ℝ) * k + k + 1 :=
    le_of_mul_le_mul_right (a := Real.log 2) (by nlinarith) hlog2
  have hπR : (Nat.primeCounting N : ℝ) ≤ (B : ℝ) + k + 2 := by exact_mod_cast hπ
  have hkR : (0 : ℝ) ≤ k := by positivity
  have hnat : N ≤ (B + k + 2) * k + k + 1 := by
    have : (N : ℝ) ≤ ((B : ℝ) + k + 2) * k + k + 1 := by nlinarith
    exact_mod_cast this
  have hM : M < 2 ^ M := Nat.lt_two_pow_self
  have h4 : M ^ 4 < (2 ^ M) ^ 4 := Nat.pow_lt_pow_left hM (by norm_num)
  rw [← pow_mul, mul_comm M 4, ← hkM, ← hN] at h4
  have hM9 : 9 ≤ M := by have := Nat.one_le_two_pow (n := L); omega
  have h20 : 20 * M ^ 2 ≤ M ^ 4 :=
    calc 20 * M ^ 2 ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = M ^ 4 := by ring
  have : (B + k + 2) * k + k + 1 ≤ 20 * M ^ 2 := by
    rw [hkM, hMB]; exact bertrand_count_aux B
  omega

/-- Squares lie in the kernel of the Jacobi map. -/
theorem mem_ker_jacobiMap_of_isSquare {n : ℕ} {u : (ZMod n)ˣ} (h : IsSquare u) :
    u ∈ (ZMod.jacobiMap n).ker := by
  obtain ⟨r, rfl⟩ := h
  rw [MonoidHom.mem_ker, map_mul]
  exact Int.units_mul_self _

/-- The brute-force square search `A₀` on input `m[0] = n`, `m[1] = a`: for `r = 0, 1, …,
n − 1` compute `r² − ⌊r²/n⌋·n = r² mod n` in `m[3]` and stop with `m[1] ← 1` when it equals `a`;
after the loop `m[1] ← 0`; finally `m[0] ← 1`, so the output is the bit `m[1]`. -/
def sqSearchProg : List RAM.Instr :=
  [.arith .add (.direct 2) (.const 0) (.const 0),
    .branch .ge (.cell (.direct 2)) (.cell (.direct 0)) 9,
    .arith .mul (.direct 3) (.cell (.direct 2)) (.cell (.direct 2)),
    .arith .div (.direct 4) (.cell (.direct 3)) (.cell (.direct 0)),
    .arith .mul (.direct 4) (.cell (.direct 4)) (.cell (.direct 0)),
    .arith .sub (.direct 3) (.cell (.direct 3)) (.cell (.direct 4)),
    .branch .eq (.cell (.direct 3)) (.cell (.direct 1)) 11,
    .arith .add (.direct 2) (.cell (.direct 2)) (.const 1),
    .branch .eq (.const 0) (.const 0) 1,
    .arith .add (.direct 1) (.const 0) (.const 0),
    .branch .eq (.const 0) (.const 0) 12,
    .arith .add (.direct 1) (.const 0) (.const 1),
    .arith .add (.direct 0) (.const 0) (.const 1),
    .halt]

open Function in
/-- The straight-line instructions of `sqSearchProg`, one step each. -/
theorem sqSearch_step (m : ℕ → ℤ) :
    RAM.step sqSearchProg ⟨0, m⟩ = some ⟨1, update m 2 0⟩ ∧
    RAM.step sqSearchProg ⟨2, m⟩ = some ⟨3, update m 3 (m 2 * m 2)⟩ ∧
    (m 0 ≠ 0 → RAM.step sqSearchProg ⟨3, m⟩ = some ⟨4, update m 4 ((m 3).fdiv (m 0))⟩) ∧
    RAM.step sqSearchProg ⟨4, m⟩ = some ⟨5, update m 4 (m 4 * m 0)⟩ ∧
    RAM.step sqSearchProg ⟨5, m⟩ = some ⟨6, update m 3 (m 3 - m 4)⟩ ∧
    RAM.step sqSearchProg ⟨7, m⟩ = some ⟨8, update m 2 (m 2 + 1)⟩ ∧
    RAM.step sqSearchProg ⟨8, m⟩ = some ⟨1, m⟩ ∧
    RAM.step sqSearchProg ⟨9, m⟩ = some ⟨10, update m 1 0⟩ ∧
    RAM.step sqSearchProg ⟨10, m⟩ = some ⟨12, m⟩ ∧
    RAM.step sqSearchProg ⟨11, m⟩ = some ⟨12, update m 1 1⟩ ∧
    RAM.step sqSearchProg ⟨12, m⟩ = some ⟨13, update m 0 1⟩ ∧
    RAM.step sqSearchProg ⟨13, m⟩ = none :=
  ⟨rfl, rfl, fun h => by simp [RAM.step, sqSearchProg, RAM.Operand.eval, RAM.Dest.addr,
    RAM.ArithOp.apply, h], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The loop test `IF m[2] ≥ m[0] GOTO 9`. -/
theorem sqSearch_step_one (m : ℕ → ℤ) :
    RAM.step sqSearchProg ⟨1, m⟩ = some ⟨if m 0 ≤ m 2 then 9 else 2, m⟩ := by
  show some _ = _
  simp only [decide_eq_true_eq]

/-- The hit test `IF m[3] = m[1] GOTO 11`. -/
theorem sqSearch_step_six (m : ℕ → ℤ) :
    RAM.step sqSearchProg ⟨6, m⟩ = some ⟨if m 3 = m 1 then 11 else 7, m⟩ := by
  show some _ = _
  simp only [decide_eq_true_eq]

/-- The loop invariant: entering the test with `m[2] = r ≤ n`, `A₀` halts with output bit
`1` iff some `r' ∈ [r, n)` has `r'² mod n = a`. -/
theorem sqSearch_loop (n a : ℕ) : ∀ (d r : ℕ) (m : ℕ → ℤ), n - r = d → r ≤ n →
    m 0 = n → m 1 = a → m 2 = r → ∃ s, StateTransition.Reaches (RAM.step sqSearchProg) ⟨1, m⟩ s ∧
      RAM.step sqSearchProg s = none ∧ s.mem 0 = 1 ∧
      s.mem 1 = if ∃ r' < n, r ≤ r' ∧ r' * r' % n = a then 1 else 0 := by
  intro d
  induction d with
  | zero =>
    intro r m hd hr h0 h1 h2
    have hrn : r = n := by omega
    obtain ⟨-, -, -, -, -, -, -, s9, s10, -, s12, s13⟩ := sqSearch_step (m := m)
    refine ⟨_, Relation.ReflTransGen.head (b := ⟨9, m⟩) (by
        rw [sqSearch_step_one, if_pos (by rw [h0, h2, hrn])]; rfl)
      (Relation.ReflTransGen.head (by rw [s9]; rfl)
      (Relation.ReflTransGen.head
        (by rw [(sqSearch_step (Function.update m 1 0)).2.2.2.2.2.2.2.2.1]; rfl)
      (Relation.ReflTransGen.head
        (by rw [(sqSearch_step (Function.update m 1 0)).2.2.2.2.2.2.2.2.2.2.1]; rfl)
        Relation.ReflTransGen.refl))), (sqSearch_step _).2.2.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
    · simp only [Function.update_self]
    · rw [if_neg fun ⟨r', hlt, hle, _⟩ => by omega]
      simp only [Function.update_apply]
      rfl
  | succ d ih =>
    intro r m hd hr h0 h1 h2
    have hrn : r < n := by omega
    set m₁ := Function.update m 3 (m 2 * m 2)
    set m₂ := Function.update m₁ 4 ((m₁ 3).fdiv (m₁ 0))
    set m₃ := Function.update m₂ 4 (m₂ 4 * m₂ 0)
    set m₄ := Function.update m₃ 3 (m₃ 3 - m₃ 4)
    have e0 : m₄ 0 = n := by
      simp only [m₄, m₃, m₂, m₁, Function.update_apply, Nat.reduceEqDiff, reduceIte, h0]
    have e1 : m₄ 1 = a := by
      simp only [m₄, m₃, m₂, m₁, Function.update_apply, Nat.reduceEqDiff, reduceIte, h1]
    have e2 : m₄ 2 = r := by
      simp only [m₄, m₃, m₂, m₁, Function.update_apply, Nat.reduceEqDiff, reduceIte, h2]
    have e3 : m₄ 3 = ((r * r % n : ℕ) : ℤ) := by
      simp only [m₄, m₃, m₂, m₁, Function.update_apply, Nat.reduceEqDiff, reduceIte, h0, h2]
      rw [Int.fdiv_eq_ediv, if_pos (Or.inl (Int.natCast_nonneg n)), sub_zero, Int.natCast_mod,
        Nat.cast_mul, Int.emod_def, mul_comm (n : ℤ)]
    have reach : StateTransition.Reaches (RAM.step sqSearchProg) ⟨1, m⟩ ⟨6, m₄⟩ :=
      Relation.ReflTransGen.head (b := ⟨2, m⟩)
        (by
          rw [sqSearch_step_one, if_neg (by rw [h0, h2]; exact_mod_cast Nat.not_le_of_lt hrn)]
          rfl)
      (Relation.ReflTransGen.head (by rw [(sqSearch_step m).2.1]; rfl)
      (Relation.ReflTransGen.head (by
          rw [(sqSearch_step m₁).2.2.1 (by
            simp only [m₁, Function.update_apply, Nat.reduceEqDiff, reduceIte, h0]; omega)]
          rfl)
      (Relation.ReflTransGen.head (by rw [(sqSearch_step m₂).2.2.2.1]; rfl)
      (Relation.ReflTransGen.head (by rw [(sqSearch_step m₃).2.2.2.2.1]; rfl)
        Relation.ReflTransGen.refl))))
    by_cases hsq : r * r % n = a
    · have h6 : m₄ 3 = m₄ 1 := by rw [e3, e1, hsq]
      refine ⟨⟨13, Function.update (Function.update m₄ 1 1) 0 1⟩,
        reach.trans (Relation.ReflTransGen.head (b := ⟨11, m₄⟩)
          (by rw [sqSearch_step_six, if_pos h6]; rfl)
        (Relation.ReflTransGen.head (by rw [(sqSearch_step m₄).2.2.2.2.2.2.2.2.2.1]; rfl)
        (Relation.ReflTransGen.head
          (by rw [(sqSearch_step (Function.update m₄ 1 1)).2.2.2.2.2.2.2.2.2.2.1]; rfl)
          Relation.ReflTransGen.refl))),
        (sqSearch_step _).2.2.2.2.2.2.2.2.2.2.2, by simp only [Function.update_self], ?_⟩
      rw [if_pos ⟨r, hrn, le_rfl, hsq⟩]
      simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]
    · have h6 : m₄ 3 ≠ m₄ 1 := by rw [e3, e1]; exact_mod_cast hsq
      set m₅ := Function.update m₄ 2 (m₄ 2 + 1)
      obtain ⟨s, hs, hstop, hs0, hs1⟩ := ih (r + 1) m₅ (by omega) (by omega)
        (by simp only [m₅, Function.update_apply, Nat.reduceEqDiff, reduceIte, e0])
        (by simp only [m₅, Function.update_apply, Nat.reduceEqDiff, reduceIte, e1])
        (by simp only [m₅, Function.update_apply, reduceIte, e2]; push_cast; rfl)
      refine ⟨s, reach.trans (Relation.ReflTransGen.head (b := ⟨7, m₄⟩)
          (by rw [sqSearch_step_six, if_neg h6]; rfl)
        (Relation.ReflTransGen.head (by rw [(sqSearch_step m₄).2.2.2.2.2.1]; rfl)
        (Relation.ReflTransGen.head (by rw [(sqSearch_step m₅).2.2.2.2.2.2.1]; rfl) hs))),
        hstop, hs0, ?_⟩
      rw [hs1]
      congr 1
      refine propext ⟨fun ⟨r', hlt, hle, h⟩ => ⟨r', hlt, by omega, h⟩,
        fun ⟨r', hlt, hle, h⟩ => ⟨r', hlt, ?_, h⟩⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
      · exact absurd h hsq
      · exact hlt'

/-- A unit mod `n` is a square iff its representative is `r² mod n` for some `r < n`. -/
theorem isSquare_units_iff_exists_mod {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    IsSquare u ↔ ∃ r < n, r * r % n = (u : ZMod n).val := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(v : ZMod n).val, ZMod.val_lt _, by rw [Units.val_mul, ZMod.val_mul]⟩
  · rintro ⟨r, -, hr⟩
    have hru : (r : ZMod n) * r = u := by
      rw [← Nat.cast_mul, ← ZMod.natCast_mod, hr, ZMod.natCast_zmod_val]
    have hunit : IsUnit (r : ZMod n) := isUnit_of_mul_isUnit_left (hru ▸ u.isUnit)
    exact ⟨hunit.unit, Units.ext (by rw [Units.val_mul, IsUnit.unit_spec, hru])⟩

/-- At a prime `p` dividing `n`, `J(rep(u) | p) = 1` iff `u` reduces to a square. -/
theorem jacobiSym_val_eq_one_iff {n p : ℕ} [NeZero n] [Fact p.Prime] (hp : p ∣ n)
    (u : (ZMod n)ˣ) :
    J(((u : ZMod n).val : ℤ) | p) = 1 ↔ IsSquare (ZMod.castHom hp (ZMod p) u) := by
  have hc : (((u : ZMod n).val : ℤ) : ZMod p) = ZMod.castHom hp (ZMod p) u := by
    rw [Int.cast_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]
  have hne : (((u : ZMod n).val : ℤ) : ZMod p) ≠ 0 := by
    rw [hc]; exact ((u.isUnit).map (ZMod.castHom hp (ZMod p))).ne_zero
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff p hne, hc]

/-- With the factorization known, squareness modulo `n = pq` is decided by two Legendre
symbols: `u ∈ (ℤ_pq^*)²` iff `J(rep(u) | p) = J(rep(u) | q) = 1`. -/
theorem isSquare_iff_jacobiSym_eq_one {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (u : (ZMod (p * q))ˣ) :
    IsSquare u ↔ J(((u : ZMod (p * q)).val : ℤ) | p) = 1 ∧
      J(((u : ZMod (p * q)).val : ℤ) | q) = 1 := by
  have : NeZero (p * q) := ⟨mul_ne_zero hp.out.ne_zero hq.out.ne_zero⟩
  rw [jacobiSym_val_eq_one_iff (dvd_mul_right p q), jacobiSym_val_eq_one_iff (dvd_mul_left q p)]
  set cp := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  set cq := ZMod.castHom (dvd_mul_left q p) (ZMod q)
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨⟨cp v, by rw [Units.val_mul, map_mul]⟩, ⟨cq v, by rw [Units.val_mul, map_mul]⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    set e := ZMod.chineseRemainder ((Nat.coprime_primes hp.out hq.out).2 hpq)
    have e1 : ∀ w, (e w).1 = cp w := fun w =>
      congrArg (fun f : ZMod (p * q) →+* ZMod p => f w)
        (RingHom.ext_zmod ((RingHom.fst _ _).comp e.toRingHom) cp)
    have e2 : ∀ w, (e w).2 = cq w := fun w =>
      congrArg (fun f : ZMod (p * q) →+* ZMod q => f w)
        (RingHom.ext_zmod ((RingHom.snd _ _).comp e.toRingHom) cq)
    set z := e.symm (x, y)
    have hz : z * z = u := e.injective (by
      rw [map_mul, RingEquiv.apply_symm_apply, Prod.mk_mul_mk, ← hx, ← hy, ← e1, ← e2])
    have hunit : IsUnit z := isUnit_of_mul_isUnit_left (hz ▸ u.isUnit)
    exact ⟨hunit.unit, Units.ext (by rw [Units.val_mul, IsUnit.unit_spec, hz])⟩

/-- Degenerate case (the `n = 0` convention): `J(a | 0) = 1` for every `a`, the empty product. -/
theorem jacobiSym_zero_right (a : ℤ) : J(a | 0) = 1 :=
  jacobiSym.zero_right a

/-- Degenerate case: `J_0` is the trivial homomorphism (`ZMod 0 = ℤ`, `J(a | 0) = 1`). -/
theorem jacobiMap_zero : ZMod.jacobiMap 0 = 1 := by
  ext u
  simp only [ZMod.jacobiMap_apply, jacobiSym.zero_right, MonoidHom.one_apply, Units.val_one]

/-- Degenerate case: modulo a prime there are no pseudosquares (`Ker J_p = (ℤ_p^*)²`). -/
theorem pseudosquares_prime_eq_empty (p : ℕ) [Fact p.Prime] : ZMod.pseudosquares p = ∅ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Set.eq_empty_of_forall_notMem fun u hu => hu.2 ?_
  have hJ : J(((u : ZMod p).val : ℤ) | p) = 1 := by
    rw [← ZMod.jacobiMap_apply, MonoidHom.mem_ker.1 hu.1, Units.val_one]
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact u.ne_zero hr
  exact ⟨Units.mk0 r hr0, Units.ext (by rw [Units.val_mul, Units.val_mk0, hr])⟩

/-- The QR assumption fails exactly when some program polynomial-time on the experiment's inputs
has non-negligible advantage: above `ℓ^{-c}` for some `c` and infinitely many `ℓ`. -/
theorem not_quadraticResiduosityAssumption_iff :
    ¬ZMod.QuadraticResiduosityAssumption ↔ ∃ P, ZMod.IsPolynomialTimeOnResiduosityInputs P ∧
      ∃ c : ℕ, ∃ᶠ ℓ : ℕ in Filter.atTop, ((ℓ : ℝ) ^ c)⁻¹ < ZMod.qrAdvantage P ℓ := by
  simp only [ZMod.QuadraticResiduosityAssumption, not_forall, Filter.not_eventually, not_le,
    exists_prop]

end JacobiAlgorithm.Sanity

namespace JacobiAlgorithm.Sanity

open Computability

/-- The brute-force square search `A₀` on input `m[1] = n`, `m[2] = a` (the length `2` in
`m[0]`): for `r = 0, 1, …, n − 1` in `m[3]` compute `r² − ⌊r²/n⌋·n = r² mod n` in `m[4]` and stop
with `m[1] ← 1` when it equals `a`; after the loop `m[1] ← 0`; finally `m[0] ← 1`, so the output
is the bit `m[1]`. -/
def sqSearchProgLen : List RAM.Instr :=
  [.arith .add (.direct 3) (.const 0) (.const 0),
    .branch .ge (.cell (.direct 3)) (.cell (.direct 1)) 9,
    .arith .mul (.direct 4) (.cell (.direct 3)) (.cell (.direct 3)),
    .arith .div (.direct 5) (.cell (.direct 4)) (.cell (.direct 1)),
    .arith .mul (.direct 5) (.cell (.direct 5)) (.cell (.direct 1)),
    .arith .sub (.direct 4) (.cell (.direct 4)) (.cell (.direct 5)),
    .branch .eq (.cell (.direct 4)) (.cell (.direct 2)) 11,
    .arith .add (.direct 3) (.cell (.direct 3)) (.const 1),
    .branch .eq (.const 0) (.const 0) 1,
    .arith .add (.direct 1) (.const 0) (.const 0),
    .branch .eq (.const 0) (.const 0) 12,
    .arith .add (.direct 1) (.const 0) (.const 1),
    .arith .add (.direct 0) (.const 0) (.const 1),
    .halt]

open Function in
/-- The straight-line instructions of `sqSearchProgLen`, one step each. -/
theorem sqSearchLen_step (m : ℕ → ℤ) :
    RAM.step sqSearchProgLen ⟨0, m⟩ = some ⟨1, update m 3 0⟩ ∧
    RAM.step sqSearchProgLen ⟨2, m⟩ = some ⟨3, update m 4 (m 3 * m 3)⟩ ∧
    (m 1 ≠ 0 → RAM.step sqSearchProgLen ⟨3, m⟩ = some ⟨4, update m 5 ((m 4).fdiv (m 1))⟩) ∧
    RAM.step sqSearchProgLen ⟨4, m⟩ = some ⟨5, update m 5 (m 5 * m 1)⟩ ∧
    RAM.step sqSearchProgLen ⟨5, m⟩ = some ⟨6, update m 4 (m 4 - m 5)⟩ ∧
    RAM.step sqSearchProgLen ⟨7, m⟩ = some ⟨8, update m 3 (m 3 + 1)⟩ ∧
    RAM.step sqSearchProgLen ⟨8, m⟩ = some ⟨1, m⟩ ∧
    RAM.step sqSearchProgLen ⟨9, m⟩ = some ⟨10, update m 1 0⟩ ∧
    RAM.step sqSearchProgLen ⟨10, m⟩ = some ⟨12, m⟩ ∧
    RAM.step sqSearchProgLen ⟨11, m⟩ = some ⟨12, update m 1 1⟩ ∧
    RAM.step sqSearchProgLen ⟨12, m⟩ = some ⟨13, update m 0 1⟩ ∧
    RAM.step sqSearchProgLen ⟨13, m⟩ = none :=
  ⟨rfl, rfl, fun h => by simp [RAM.step, sqSearchProgLen, RAM.Operand.eval, RAM.Dest.addr,
    RAM.ArithOp.apply, h], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The loop test `IF m[3] ≥ m[1] GOTO 9` of `sqSearchProgLen`. -/
theorem sqSearchLen_step_one (m : ℕ → ℤ) :
    RAM.step sqSearchProgLen ⟨1, m⟩ = some ⟨if m 1 ≤ m 3 then 9 else 2, m⟩ := by
  show some _ = _
  simp only [decide_eq_true_eq]

/-- The hit test `IF m[4] = m[2] GOTO 11` of `sqSearchProgLen`. -/
theorem sqSearchLen_step_six (m : ℕ → ℤ) :
    RAM.step sqSearchProgLen ⟨6, m⟩ = some ⟨if m 4 = m 2 then 11 else 7, m⟩ := by
  show some _ = _
  simp only [decide_eq_true_eq]

/-- The loop invariant of `sqSearchProgLen`: entering the test with `m[3] = r ≤ n`, it
halts with output bit `1` iff some `r' ∈ [r, n)` has `r'² mod n = a`. -/
theorem sqSearchLen_loop (n a : ℕ) : ∀ (d r : ℕ) (m : ℕ → ℤ), n - r = d → r ≤ n →
    m 1 = n → m 2 = a → m 3 = r →
    ∃ s, StateTransition.Reaches (RAM.step sqSearchProgLen) ⟨1, m⟩ s ∧
      sqSearchProgLen[s.pc]? = some .halt ∧ s.mem 0 = 1 ∧
      s.mem 1 = if ∃ r' < n, r ≤ r' ∧ r' * r' % n = a then 1 else 0 := by
  intro d
  induction d with
  | zero =>
    intro r m hd hr h1 h2 h3
    have hrn : r = n := by omega
    obtain ⟨-, -, -, -, -, -, -, s9, -, -, -, -⟩ := sqSearchLen_step (m := m)
    refine ⟨_, Relation.ReflTransGen.head (b := ⟨9, m⟩) (by
        rw [sqSearchLen_step_one, if_pos (by rw [h1, h3, hrn])]; rfl)
      (Relation.ReflTransGen.head (by rw [s9]; rfl)
      (Relation.ReflTransGen.head
        (by rw [(sqSearchLen_step (Function.update m 1 0)).2.2.2.2.2.2.2.2.1]; rfl)
      (Relation.ReflTransGen.head
        (by rw [(sqSearchLen_step (Function.update m 1 0)).2.2.2.2.2.2.2.2.2.2.1]; rfl)
        Relation.ReflTransGen.refl))), rfl, ?_, ?_⟩
    · simp only [Function.update_self]
    · rw [if_neg fun ⟨r', hlt, hle, _⟩ => by omega]
      simp only [Function.update_apply]
      rfl
  | succ d ih =>
    intro r m hd hr h1 h2 h3
    have hrn : r < n := by omega
    set m₁ := Function.update m 4 (m 3 * m 3)
    set m₂ := Function.update m₁ 5 ((m₁ 4).fdiv (m₁ 1))
    set m₃ := Function.update m₂ 5 (m₂ 5 * m₂ 1)
    set m₄ := Function.update m₃ 4 (m₃ 4 - m₃ 5)
    have e1 : m₄ 1 = n := by
      simp only [m₄, m₃, m₂, m₁, Function.update_apply, Nat.reduceEqDiff, reduceIte, h1]
    have e2 : m₄ 2 = a := by
      simp only [m₄, m₃, m₂, m₁, Function.update_apply, Nat.reduceEqDiff, reduceIte, h2]
    have e3 : m₄ 3 = r := by
      simp only [m₄, m₃, m₂, m₁, Function.update_apply, Nat.reduceEqDiff, reduceIte, h3]
    have e4 : m₄ 4 = ((r * r % n : ℕ) : ℤ) := by
      simp only [m₄, m₃, m₂, m₁, Function.update_apply, Nat.reduceEqDiff, reduceIte, h1, h3]
      rw [Int.fdiv_eq_ediv, if_pos (Or.inl (Int.natCast_nonneg n)), sub_zero, Int.natCast_mod,
        Nat.cast_mul, Int.emod_def, mul_comm (n : ℤ)]
    have reach : StateTransition.Reaches (RAM.step sqSearchProgLen) ⟨1, m⟩ ⟨6, m₄⟩ :=
      Relation.ReflTransGen.head (b := ⟨2, m⟩)
        (by
          rw [sqSearchLen_step_one, if_neg (by rw [h1, h3]; exact_mod_cast Nat.not_le_of_lt hrn)]
          rfl)
      (Relation.ReflTransGen.head (by rw [(sqSearchLen_step m).2.1]; rfl)
      (Relation.ReflTransGen.head (by
          rw [(sqSearchLen_step m₁).2.2.1 (by
            simp only [m₁, Function.update_apply, Nat.reduceEqDiff, reduceIte, h1]; omega)]
          rfl)
      (Relation.ReflTransGen.head (by rw [(sqSearchLen_step m₂).2.2.2.1]; rfl)
      (Relation.ReflTransGen.head (by rw [(sqSearchLen_step m₃).2.2.2.2.1]; rfl)
        Relation.ReflTransGen.refl))))
    by_cases hsq : r * r % n = a
    · have h6 : m₄ 4 = m₄ 2 := by rw [e4, e2, hsq]
      refine ⟨⟨13, Function.update (Function.update m₄ 1 1) 0 1⟩,
        reach.trans (Relation.ReflTransGen.head (b := ⟨11, m₄⟩)
          (by rw [sqSearchLen_step_six, if_pos h6]; rfl)
        (Relation.ReflTransGen.head (by rw [(sqSearchLen_step m₄).2.2.2.2.2.2.2.2.2.1]; rfl)
        (Relation.ReflTransGen.head
          (by rw [(sqSearchLen_step (Function.update m₄ 1 1)).2.2.2.2.2.2.2.2.2.2.1]; rfl)
          Relation.ReflTransGen.refl))),
        rfl, by simp only [Function.update_self], ?_⟩
      rw [if_pos ⟨r, hrn, le_rfl, hsq⟩]
      simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]
    · have h6 : m₄ 4 ≠ m₄ 2 := by rw [e4, e2]; exact_mod_cast hsq
      set m₅ := Function.update m₄ 3 (m₄ 3 + 1)
      obtain ⟨s, hs, hstop, hs0, hs1⟩ := ih (r + 1) m₅ (by omega) (by omega)
        (by simp only [m₅, Function.update_apply, Nat.reduceEqDiff, reduceIte, e1])
        (by simp only [m₅, Function.update_apply, Nat.reduceEqDiff, reduceIte, e2])
        (by simp only [m₅, Function.update_apply, reduceIte, e3]; push_cast; rfl)
      refine ⟨s, reach.trans (Relation.ReflTransGen.head (b := ⟨7, m₄⟩)
          (by rw [sqSearchLen_step_six, if_neg h6]; rfl)
        (Relation.ReflTransGen.head (by rw [(sqSearchLen_step m₄).2.2.2.2.2.1]; rfl)
        (Relation.ReflTransGen.head (by rw [(sqSearchLen_step m₅).2.2.2.2.2.2.1]; rfl) hs))),
        hstop, hs0, ?_⟩
      rw [hs1]
      congr 1
      refine propext ⟨fun ⟨r', hlt, hle, h⟩ => ⟨r', hlt, by omega, h⟩,
        fun ⟨r', hlt, hle, h⟩ => ⟨r', hlt, ?_, h⟩⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
      · exact absurd h hsq
      · exact hlt'

/-- On input `(n, a)`, `sqSearchProgLen` halts with `m[0] = 1` and `m[1] = 1` iff `a` is
some `r² mod n`, `r < n`. -/
theorem sqSearchLen_run (n a : ℕ) :
    ∃ s, StateTransition.Reaches (RAM.step sqSearchProgLen)
      (RAM.initState (encodeNats [n, a])) s ∧ sqSearchProgLen[s.pc]? = some .halt ∧
      s.mem 0 = 1 ∧ s.mem 1 = if ∃ r < n, r * r % n = a then 1 else 0 := by
  set m := (RAM.initState (encodeNats [n, a])).mem
  obtain ⟨s, hs, hstop, h0, h1⟩ := sqSearchLen_loop n a n 0 (Function.update m 3 0)
    (Nat.sub_zero n) (Nat.zero_le n) rfl rfl rfl
  have h01 : StateTransition.Reaches (RAM.step sqSearchProgLen)
      (RAM.initState (encodeNats [n, a])) ⟨1, Function.update m 3 0⟩ :=
    Relation.ReflTransGen.single (show _ ∈ RAM.step sqSearchProgLen ⟨0, m⟩ by
      rw [(sqSearchLen_step m).1]; rfl)
  refine ⟨s, h01.trans hs, hstop, h0, ?_⟩
  rw [h1]
  congr 1
  exact propext ⟨fun ⟨r, hr, _, h⟩ => ⟨r, hr, h⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, Nat.zero_le r, h⟩⟩

/-- The brute-force decider `A₀` over the ordered layout: `sqSearchProgLen`, valid on every input
`(n, a)` of two cells. -/
def sqSearchAlgorithmLen : RAM.Algorithm where
  program := sqSearchProgLen
  valid := {xs | ∃ n a : ℕ, xs = encodeNats [n, a]}
  task xs s := ∀ n a : ℕ, xs = encodeNats [n, a] →
    s.mem 0 = 1 ∧ s.mem 1 = if ∃ r < n, r * r % n = a then 1 else 0
  halts xs h := by
    obtain ⟨n, a, rfl⟩ := h
    obtain ⟨s, hs, hstop, -, -⟩ := sqSearchLen_run n a
    exact Part.dom_iff_mem.2
      ⟨s, StateTransition.mem_eval.2 ⟨hs, by simp [RAM.step, hstop]⟩⟩
  ends_at_halt xs h := by
    obtain ⟨n, a, rfl⟩ := h
    obtain ⟨s, hs, hstop, -, -⟩ := sqSearchLen_run n a
    rw [Part.get_eq_of_mem (StateTransition.mem_eval.2 ⟨hs, by simp [RAM.step, hstop]⟩)]
    exact hstop
  accomplishes xs h n a he := by
    subst he
    obtain ⟨s, hs, hstop, h0, h1⟩ := sqSearchLen_run n a
    rw [Part.get_eq_of_mem (StateTransition.mem_eval.2 ⟨hs, by simp [RAM.step, hstop]⟩)]
    exact ⟨h0, h1⟩

/-- The output of `sqSearchAlgorithmLen` on `(n, a)` is the bit
`[∃ r < n, r² mod n = a]`. -/
theorem sqSearchAlgorithmLen_output (n a : ℕ)
    (h : encodeNats [n, a] ∈ sqSearchAlgorithmLen.valid) :
    RAM.readOutput (Part.get _ (sqSearchAlgorithmLen.halts _ h)).mem = [if ∃ r < n, r * r % n = a then 1 else 0] := by
  obtain ⟨s, hs, hstop, h0, h1⟩ := sqSearchLen_run n a
  rw [Part.get_eq_of_mem (show s ∈ StateTransition.eval (RAM.step sqSearchAlgorithmLen.program) _
    from StateTransition.mem_eval.2 ⟨hs, by simp [RAM.step, sqSearchAlgorithmLen, hstop]⟩)]
  unfold RAM.readOutput
  rw [h0, ← h1]
  rfl

/-- Non-vacuity of `DecidesQuadraticResiduosity` over the ordered layout: the brute-force search
`sqSearchAlgorithmLen` decides quadratic residuosity (it is not polynomial-time: it runs through
all `r < n`). -/
theorem decidesQuadraticResiduosity_sqSearchAlgorithmLen :
    ZMod.DecidesQuadraticResiduosity sqSearchAlgorithmLen := by
  intro p q hp hq _ u _
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hv : encodeNats [p * q, (u : ZMod (p * q)).val] ∈ sqSearchAlgorithmLen.valid :=
    ⟨p * q, _, rfl⟩
  refine ⟨hv, ?_⟩
  rw [sqSearchAlgorithmLen_output _ _ hv]
  by_cases h : IsSquare u
  · exact Or.inl ⟨by rw [if_pos ((isSquare_units_iff_exists_mod u).1 h)], h⟩
  · exact Or.inr ⟨by rw [if_neg (mt (isSquare_units_iff_exists_mod u).2 h)], h⟩

end JacobiAlgorithm.Sanity
