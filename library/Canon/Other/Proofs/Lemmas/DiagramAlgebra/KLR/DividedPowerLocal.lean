import Canon.Other.Proofs.DiagramAlgebra.KLR.DividedPower
import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeIdeal
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Factor
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.PolynomialRepresentation
import Canon.Other.Proofs.DiagramAlgebra.KLR.Projective
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Spanning

/-!
# The module of a divided power is absolutely local

In `R(m i)` the elements of degree zero of the corner of the divided power idempotent are scalars,
and this idempotent generates the unit ideal.

## Main statements

* `Canon.KLR.isAbsolutelyLocal_dividedPowerSummand`: the module of a divided power is absolutely
  local.
* `Canon.KLR.one_mem_factorIdeal_dividedPower`: its idempotent generates the unit ideal.
-/

noncomputable section

namespace Canon.KLR

universe u v

open GradedProjective CategoryTheory

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  (i : I) (m : ℕ)

/-- The summand of `R(m i)` cut out by the divided power idempotent, not shifted. -/
abbrev dividedPowerSummand : Proj P (Finsupp.single i m) :=
  GradedProjective.ofIdempotent 0 (dividedPowerIdempotent P i m)
    (dividedPowerIdempotent_mem_degreePiece P i m) (dividedPowerIdempotent_mul_self P i m)

lemma longestWord_eq_dividedPower_mul :
    longestWord (tau P (Finsupp.single i m)) m =
      dividedPowerIdempotent P i m * longestWord (tau P (Finsupp.single i m)) m :=
  (nilHeckeRelations P).longestWord_staircase_longestWord.symm

lemma one_mem_factorIdeal_dividedPower :
    (1 : KLRAlgebra P (Finsupp.single i m)) ∈ factorIdeal k (dividedPowerIdempotent P i m) := by
  refine (nilHeckeRelations P).one_mem_of_longestWord_mem
    (factorIdeal k (dividedPowerIdempotent P i m)).toAddSubgroup (fun a b hb => ?_)
    (fun b hb a => ?_) ?_
  · simpa using mul_mul_mem_factorIdeal hb a 1
  · simpa using mul_mul_mem_factorIdeal hb 1 a
  · show _ ∈ factorIdeal k _
    rw [longestWord_eq_dividedPower_mul P i m]
    simpa using mul_mul_mem_factorIdeal (self_mem_factorIdeal (k := k)
      (dividedPowerIdempotent P i m)) 1 (longestWord (tau P (Finsupp.single i m)) m)

lemma dividedPowerIdempotent_ne_zero [Nontrivial k] : dividedPowerIdempotent P i m ≠ 0 :=
    fun h => by
  have h1 := one_mem_factorIdeal_dividedPower P i m
  have h0 : factorIdeal k (0 : KLRAlgebra P (Finsupp.single i m)) ≤ ⊥ :=
    Submodule.span_le.2 (by rintro _ ⟨a, b, rfl⟩; simp)
  rw [h] at h1
  exact e_ne_zero P (Seq.const i m) ((e_const P).trans ((Submodule.mem_bot k).1 (h0 h1)))

/-- A dot polynomial is a scalar up to positive degrees. -/
lemma dotAlgebra_le_scalar_sup :
    Subalgebra.toSubmodule (dotAlgebra P (Finsupp.single i m)) ≤
      ⨆ d : ℤ, if d < 0 then ⊥ else if d = 0 then Submodule.span k {1}
        else degreePiece P (Finsupp.single i m) d := by
  set T : ℤ → Submodule k (KLRAlgebra P (Finsupp.single i m)) := fun d =>
    if d < 0 then ⊥ else if d = 0 then Submodule.span k {1}
      else degreePiece P (Finsupp.single i m) d
  have hT : ∀ d, T d ≤ degreePiece P (Finsupp.single i m) d := fun d => by
    simp only [T]
    split_ifs with h1 h2
    · exact bot_le
    · rw [Submodule.span_le, Set.singleton_subset_iff, h2]
      exact SetLike.GradedOne.one_mem (A := degreePiece P _)
    · exact le_rfl
  have h1 : (1 : KLRAlgebra P (Finsupp.single i m)) ∈ T 0 := by
    simp [T, Submodule.mem_span_singleton_self]
  have hmul : ∀ d d' a b, a ∈ T d → b ∈ T d' → a * b ∈ T (d + d') := fun d d' a b ha hb => by
    rcases lt_or_ge d 0 with hd | hd
    · simp only [T, if_pos hd, Submodule.mem_bot] at ha
      simp [ha]
    rcases lt_or_ge d' 0 with hd' | hd'
    · simp only [T, if_pos hd', Submodule.mem_bot] at hb
      simp [hb]
    rcases eq_or_ne (d + d') 0 with h0 | h0
    · obtain ⟨rfl, rfl⟩ : d = 0 ∧ d' = 0 := ⟨by omega, by omega⟩
      simp only [T, lt_irrefl, if_false, if_true] at ha hb
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hb
      show _ ∈ T (0 + 0)
      simp only [T, add_zero, lt_irrefl, if_false, if_true]
      exact Submodule.mem_span_singleton.2 ⟨c * c', by simp [smul_smul, mul_comm c c']⟩
    · have := SetLike.GradedMul.mul_mem (hT d ha) (hT d' hb)
      show _ ∈ if d + d' < 0 then ⊥ else if d + d' = 0 then Submodule.span k {1} else _
      rwa [if_neg (by omega), if_neg h0]
  intro r hr
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    rcases hr with ⟨a, rfl⟩ | ⟨s, rfl⟩
    · refine Submodule.mem_iSup_of_mem (D.dot i i) ?_
      have hd := D.d_pos i
      rw [if_neg (by rw [CartanDatum.dot_self]; omega),
        if_neg (by rw [CartanDatum.dot_self]; omega)]
      exact x_mem_degreePiece_single P a
    · rw [Seq.eq_const s, e_const]
      exact Submodule.mem_iSup_of_mem 0 h1
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem 0 h1)
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb =>
    refine Submodule.iSup_induction T (motive := (· * b ∈ ⨆ d, T d)) ha (fun d a ha => ?_)
      (by simp) (fun y z hy hz => by simpa [add_mul] using add_mem hy hz)
    refine Submodule.iSup_induction T (motive := (a * · ∈ ⨆ d, T d)) hb (fun d' b hb => ?_)
      (by simp) (fun y z hy hz => by simpa [mul_add] using add_mem hy hz)
    exact Submodule.mem_iSup_of_mem (d + d') (hmul d d' a b ha hb)

/-- On the longest word every element acts as a dot polynomial. -/
lemma exists_dot_mul_longestWord (b : KLRAlgebra P (Finsupp.single i m)) :
    ∀ p ∈ dotAlgebra P (Finsupp.single i m), ∃ q ∈ dotAlgebra P (Finsupp.single i m),
      b * p * longestWord (tau P (Finsupp.single i m)) m =
        q * longestWord (tau P (Finsupp.single i m)) m := by
  induction b using KLR.induction with
  | algebraMap c =>
    exact fun p hp => ⟨_, mul_mem (Subalgebra.algebraMap_mem _ c) hp, rfl⟩
  | e s => exact fun p hp => ⟨_, mul_mem (e_mem_dotAlgebra P s) hp, rfl⟩
  | x a => exact fun p hp => ⟨_, mul_mem (x_mem_dotAlgebra P a) hp, rfl⟩
  | tau a =>
    intro p hp
    obtain ⟨p', -, p'', h'', h⟩ := tau_mul_mem_dotAlgebra P a hp
    have h0 : tau P (Finsupp.single i m) a * longestWord (tau P (Finsupp.single i m)) m = 0 := by
      rcases lt_or_ge (a + 1) m with ha | ha
      · exact (nilHeckeRelations P).mul_longestWord ha le_rfl
      · rw [tau_out P (by simpa using ha), zero_mul]
    exact ⟨p'', h'', by rw [h, add_mul, mul_assoc, h0, mul_zero, zero_add]⟩
  | add a b ha hb =>
    intro p hp
    obtain ⟨q, hq, h⟩ := ha p hp
    obtain ⟨q', hq', h'⟩ := hb p hp
    exact ⟨q + q', add_mem hq hq', by rw [add_mul, add_mul, h, h', add_mul]⟩
  | mul a b ha hb =>
    intro p hp
    obtain ⟨q, hq, h⟩ := hb p hp
    obtain ⟨q', hq', h'⟩ := ha q hq
    exact ⟨q', hq', by rw [mul_assoc a b p, mul_assoc a, h, ← mul_assoc, h']⟩

/-- In degrees at most zero the corner of the divided power idempotent consists of scalars of
degree zero. -/
lemma exists_smul_dividedPower {d : ℤ} (hd : d ≤ 0) {y : KLRAlgebra P (Finsupp.single i m)}
    (hy : y ∈ degreePiece P _ d) (h : y * dividedPowerIdempotent P i m = y) :
    ∃ c : k, (d ≠ 0 → c = 0) ∧ y = c • dividedPowerIdempotent P i m := by
  set L := longestWord (tau P (Finsupp.single i m)) m
  set dL : ℤ := -D.dot i i * ∑ a ∈ Finset.range m, (a : ℤ)
  obtain ⟨q, hq, hqL⟩ := exists_dot_mul_longestWord P i m y 1 (one_mem _)
  rw [mul_one] at hqL
  have hLdeg : L ∈ degreePiece P _ dL := longestWord_mem_degreePiece P (i := i) (m := m) m
  have hyL : y * L ∈ degreePiece P _ (d + dL) := SetLike.GradedMul.mul_mem hy hLdeg
  let T : ℤ → Submodule k (KLRAlgebra P (Finsupp.single i m)) := fun d =>
    (if d - dL < 0 then ⊥ else if d - dL = 0 then Submodule.span k {1}
      else degreePiece P (Finsupp.single i m) (d - dL)).map (LinearMap.mulRight k L)
  have hT : ∀ d, T d ≤ degreePiece P _ d := fun d => by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ degreePiece P (Finsupp.single i m) (d - dL) := by
      split_ifs at hz with h1 h2
      · rw [(Submodule.mem_bot k).1 hz]; exact zero_mem _
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
        rw [h2]
        exact Submodule.smul_mem _ c (SetLike.GradedOne.one_mem (A := degreePiece P _))
      · exact hz
    show z * L ∈ _
    simpa only [sub_add_cancel] using SetLike.GradedMul.mul_mem hz' hLdeg
  have hqT : q * L ∈ ⨆ d, T d := by
    refine Submodule.iSup_induction _ (motive := fun z => z * L ∈ ⨆ d, T d)
      (dotAlgebra_le_scalar_sup P i m hq) (fun d z hz => ?_) (by simp)
      fun a b ha hb => by rw [add_mul]; exact add_mem ha hb
    exact Submodule.mem_iSup_of_mem (d + dL) ⟨z, by rwa [add_sub_cancel_right], rfl⟩
  obtain ⟨z, hz, hzL⟩ := mem_of_mem_iSup
    (isInternal_degreePiece P (Finsupp.single i m)).submodule_iSupIndep hT hyL (hqL ▸ hqT)
  rw [add_sub_cancel_right] at hz
  obtain ⟨c, hc, rfl⟩ : ∃ c : k, (d ≠ 0 → c = 0) ∧ c • (1 : KLRAlgebra P _) = z := by
    rcases hd.lt_or_eq with hd | rfl
    · rw [if_pos hd] at hz
      exact ⟨0, fun _ => rfl, by rw [zero_smul]; exact ((Submodule.mem_bot k).1 hz).symm⟩
    · rw [if_neg (lt_irrefl _), if_pos rfl] at hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact ⟨c, fun h => absurd rfl h, rfl⟩
  refine ⟨c, hc, ?_⟩
  rw [← h]
  conv_lhs => rw [dividedPowerIdempotent, ← mul_assoc, ← hzL]
  simp [LinearMap.mulRight_apply, dividedPowerIdempotent, L]

/-- The module of a divided power is absolutely local. -/
theorem isAbsolutelyLocal_dividedPowerSummand {k : Type v} [Field k] (P : KLRParameters D k)
    (i : I) (m : ℕ) :
    IsAbsolutelyLocal (dividedPowerSummand P i m) := by
  refine ⟨fun h => dividedPowerIdempotent_ne_zero P i m
    (congrFun (congrFun (congrArg matrix h) ()) ()), fun f => ?_⟩
  have h : matrix f () () * dividedPowerIdempotent P i m = matrix f () () := by
    have := congrFun (congrFun (matrix_mul_idem f) ()) ()
    exact (Fintype.sum_unique (fun _ : Unit =>
      matrix f () () * dividedPowerIdempotent P i m)).symm.trans this
  have hm : matrix f () () ∈ degreePiece P (Finsupp.single i m) 0 := by
    simpa using matrix_mem f () ()
  obtain ⟨c, -, hc⟩ := exists_smul_dividedPower P i m le_rfl hm h
  refine ⟨c, 1, ?_⟩
  rw [pow_one, sub_eq_zero, Algebra.algebraMap_eq_smul_one]
  exact GradedProjective.hom_ext (Matrix.ext fun _ _ => hc)

end Canon.KLR

end
