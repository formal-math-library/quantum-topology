import Canon.Other.Proofs.Lemmas.QuantumGroup.CoordinateSL2.Positivity
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Kashiwara's monomials are a basis

The members of the canonical basis of `O_q(SL(2))` span it for every `q`, and they are linearly
independent over every commutative ring: the algebra acts on functions on the chart where the
entry `a` is invertible, and there the triple of exponents can be read off the lowest term.
-/

noncomputable section

namespace Canon

namespace CoordinateSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The canonical basis spans the quantum coordinate algebra. -/
theorem span_canonicalBasis : Submodule.span R (canonicalBasis q) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  set S := Submodule.span R (canonicalBasis q)
  have hpos : ∀ {z}, z ∈ positiveSpan q (canonicalBasis q) → z ∈ S := fun {z} hz => by
    induction hz using AddSubmonoid.closure_induction with
    | mem w hw => obtain ⟨k, b, hb, rfl⟩ := hw; exact S.smul_mem _ (Submodule.subset_span hb)
    | zero => exact S.zero_mem
    | add a b _ _ ha hb => exact S.add_mem ha hb
  have hgen : ∀ e z, z ∈ S → z * gen e ∈ S := fun e z hz => by
    induction hz using Submodule.span_induction with
    | mem w hw => exact hpos (mul_gen_mem_positiveSpan hw e)
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact S.add_mem ha hb
    | smul t a _ ha => rw [smul_mul_assoc]; exact S.smul_mem t ha
  have h1 : (1 : CoordinateSL2 q) ∈ S :=
    Submodule.subset_span (by simpa using monomial_a_mem (q := q) 0 0 0)
  suffices h : ∀ (p : FreeAlgebra R Entry) z, z ∈ S → z * mk q p ∈ S by
    obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective R (freeRel q) x
    have := h p 1 h1
    rwa [one_mul] at this
  intro p
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    intro z hz
    rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
    exact S.smul_mem r hz
  | grade1 e => exact hgen e
  | mul a b ha hb =>
    intro z hz
    rw [map_mul, ← mul_assoc]
    exact hb _ (ha z hz)
  | add a b ha hb =>
    intro z hz
    rw [map_add, mul_add]
    exact S.add_mem (ha z hz) (hb z hz)

/-- At `q = 1` the quantum coordinate algebra is commutative. -/
theorem mul_comm_of_eq_one (hq : q = 1) (x y : CoordinateSL2 q) : x * y = y * x := by
  subst hq
  have hgen : ∀ e e', Commute (gen (q := (1 : Rˣ)) e) (gen e') := by
    have ca := eq_of_rel (q := (1 : Rˣ)) .c_a
    have db := eq_of_rel (q := (1 : Rˣ)) .d_b
    have ba := eq_of_rel (q := (1 : Rˣ)) .b_a
    have dc := eq_of_rel (q := (1 : Rˣ)) .d_c
    have cb := eq_of_rel (q := (1 : Rˣ)) .c_b
    have ad := eq_of_rel (q := (1 : Rˣ)) .a_d
    have da := eq_of_rel (q := (1 : Rˣ)) .d_a
    simp only [Units.val_one, inv_one, one_smul] at ca db ba dc ad da
    intro e e'
    obtain rfl | rfl | rfl | rfl := e.eq_or <;> obtain rfl | rfl | rfl | rfl := e'.eq_or <;>
      first | exact Commute.refl _ | simp only [commute_iff_eq, ca, db, ba, dc, cb, ad, da]
  have htop : ∀ z, z ∈ Algebra.adjoin R (Set.range (gen (q := (1 : Rˣ)))) := fun z => by
    obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective R (freeRel (1 : Rˣ)) z
    induction p using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | grade1 e => exact Algebra.subset_adjoin ⟨e, rfl⟩
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  exact Algebra.commute_of_mem_adjoin_of_forall_mem_commute (htop y) fun b hb =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (htop x) fun a ha => by
      obtain ⟨e, rfl⟩ := ha
      obtain ⟨e', rfl⟩ := hb
      exact hgen e' e).symm

/-- The monomial with exponent `m` at `a` when `m ≥ 0`, at `d` otherwise, between powers of `c`
and `b`. -/
def basisMonomial (i : ℤ × ℕ × ℕ) : CoordinateSL2 q :=
  if 0 ≤ i.1 then gen .c ^ i.2.1 * gen .a ^ i.1.toNat * gen .b ^ i.2.2
  else gen .c ^ i.2.1 * gen .d ^ (-i.1).toNat * gen .b ^ i.2.2

lemma range_basisMonomial : Set.range (basisMonomial (q := q)) = canonicalBasis q := by
  ext x
  constructor
  · rintro ⟨⟨m, l, n⟩, rfl⟩
    unfold basisMonomial
    split_ifs
    exacts [monomial_a_mem _ _ _, monomial_d_mem _ _ _]
  · rintro (⟨l, m, n, rfl⟩ | ⟨l, m, n, hm, rfl⟩)
    · exact ⟨(m, l, n), by simp [basisMonomial]⟩
    · refine ⟨(-(m : ℤ), l, n), ?_⟩
      rw [basisMonomial, if_neg (by simp only; omega)]
      simp

private lemma inv_mul_zpow {G : Type*} [Group G] (x : G) (k : ℤ) : x⁻¹ * x ^ k = x ^ (-1 + k) := by
  rw [zpow_add, zpow_neg_one]

open Finsupp in
/-- The operators of multiplication on the chart where `a` is invertible, in the basis
`a ^ m b ^ n c ^ l`. -/
def chart : CoordinateSL2 q →ₐ[R] Module.End R (ℤ × ℕ × ℕ →₀ R) :=
  lift
    (linearCombination R fun i : ℤ × ℕ × ℕ => single (i.1 + 1, i.2) 1)
    (linearCombination R fun i : ℤ × ℕ × ℕ => single (i.1, i.2.1, i.2.2 + 1) ((q ^ i.1 : Rˣ) : R))
    (linearCombination R fun i : ℤ × ℕ × ℕ => single (i.1, i.2.1 + 1, i.2.2) ((q ^ i.1 : Rˣ) : R))
    (linearCombination R fun i : ℤ × ℕ × ℕ => single (i.1 - 1, i.2) 1 +
      single (i.1 - 1, i.2.1 + 1, i.2.2 + 1) ((q ^ (2 * i.1 - 1) : Rˣ) : R)) fun x y h => by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine Finsupp.lhom_ext fun ⟨m, l, n⟩ t => ?_ <;>
        simp [Module.End.mul_apply, smul_add, smul_single, add_assoc] <;>
        simp only [mul_assoc, mul_left_comm (q : R) t, mul_left_comm ((q⁻¹ : Rˣ) : R) t,
          ← Units.val_mul, ← zpow_add, ← zpow_one_add, inv_mul_zpow] <;>
        ring_nf

open Finsupp in
lemma chart_gen :
    ∀ i : ℤ × ℕ × ℕ, ∀ t : R,
      chart (q := q) (gen .a) (single i t) = single (i.1 + 1, i.2) t ∧
      chart (q := q) (gen .b) (single i t) =
        single (i.1, i.2.1, i.2.2 + 1) (t * ((q ^ i.1 : Rˣ) : R)) ∧
      chart (q := q) (gen .c) (single i t) =
        single (i.1, i.2.1 + 1, i.2.2) (t * ((q ^ i.1 : Rˣ) : R)) ∧
      chart (q := q) (gen .d) (single i t) = single (i.1 - 1, i.2) t +
        single (i.1 - 1, i.2.1 + 1, i.2.2 + 1) (t * ((q ^ (2 * i.1 - 1) : Rˣ) : R)) := by
  intro i t
  simp [chart, values, smul_single, smul_add]

open Finsupp in
lemma chart_pow_apply (k l n : ℕ) (i : ℤ × ℕ × ℕ) (t : R) :
    (∃ u : Rˣ, (chart (q := q) (gen .b) ^ n) (single i t) =
        single (i.1, i.2.1, i.2.2 + n) (u * t)) ∧
      (∃ u : Rˣ, (chart (q := q) (gen .c) ^ l) (single i t) =
        single (i.1, i.2.1 + l, i.2.2) (u * t)) ∧
      (chart (q := q) (gen .a) ^ k) (single i t) = single (i.1 + k, i.2) t := by
  refine ⟨?_, ?_, ?_⟩
  · induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u * q ^ i.1, ?_⟩
      rw [pow_succ', Module.End.mul_apply, hu, (chart_gen _ _).2.1, Units.val_mul]
      simp [mul_comm, mul_assoc, add_assoc]
  · induction l with
    | zero => exact ⟨1, by simp⟩
    | succ l ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u * q ^ i.1, ?_⟩
      rw [pow_succ', Module.End.mul_apply, hu, (chart_gen _ _).2.2.1, Units.val_mul]
      simp [mul_comm, mul_assoc, add_assoc]
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, (chart_gen _ _).1]
      simp [add_assoc]

open Finsupp in
/-- On the vacuum a monomial is its exponents with a unit coefficient, up to terms with a higher
exponent at `c`. -/
lemma chart_basisMonomial (i : ℤ × ℕ × ℕ) :
    ∃ u : Rˣ, chart (basisMonomial (q := q) i) (single 0 1) - single i (u : R) ∈
      Finsupp.supported R R {j : ℤ × ℕ × ℕ | i.2.1 < j.2.1} := by
  obtain ⟨m, l, n⟩ := i
  have hd : ∀ k : ℕ, ∀ t : R, (chart (q := q) (gen .d) ^ k) (single (0, 0, n) t) -
      single (-(k : ℤ), 0, n) t ∈ Finsupp.supported R R {j : ℤ × ℕ × ℕ | 0 < j.2.1} := by
    intro k t
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      set v := (chart (q := q) (gen .d) ^ k) (single (0, 0, n) t)
      have h : chart (q := q) (gen .d) (v - single (-(k : ℤ), 0, n) t) ∈
          Finsupp.supported R R {j : ℤ × ℕ × ℕ | 0 < j.2.1} := by
        rw [← Finsupp.sum_single (v - _), map_finsuppSum]
        refine Submodule.sum_mem _ fun j hj => ?_
        dsimp only
        rw [(chart_gen _ _).2.2.2]
        have hj' : 0 < j.2.1 := ih hj
        exact add_mem (Finsupp.single_mem_supported R _ hj')
          (Finsupp.single_mem_supported R _ (Nat.succ_pos _))
      rw [map_sub, (chart_gen _ _).2.2.2] at h
      have h' : single (-(k : ℤ) - 1, 0 + 1, n + 1) (t * ((q ^ (2 * -(k : ℤ) - 1) : Rˣ) : R)) ∈
          Finsupp.supported R R {j : ℤ × ℕ × ℕ | 0 < j.2.1} :=
        Finsupp.single_mem_supported R _ Nat.one_pos
      convert add_mem h h' using 1
      rw [show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 by push_cast; ring]
      abel
  obtain ⟨u, hu⟩ := (chart_pow_apply (q := q) 0 0 n (0 : ℤ × ℕ × ℕ) (1 : R)).1
  unfold basisMonomial
  split_ifs with hm
  · simp only [map_mul, map_pow, Module.End.mul_apply, hu]
    obtain ⟨-, -, ha⟩ := chart_pow_apply (q := q) m.toNat 0 0 (0, 0, n) ((u : R) * 1)
    simp only [Prod.fst_zero, Prod.snd_zero, zero_add] at ha ⊢
    rw [ha]
    obtain ⟨w, hw⟩ := (chart_pow_apply (q := q) 0 l 0 ((m.toNat : ℤ), 0, n) ((u : R) * 1)).2.1
    refine ⟨w * u, ?_⟩
    rw [hw]
    simp [Int.toNat_of_nonneg hm]
  · simp only [map_mul, map_pow, Module.End.mul_apply, hu]
    simp only [Prod.fst_zero, Prod.snd_zero, zero_add]
    have h := hd (-m).toNat ((u : R) * 1)
    set v := (chart (q := q) (gen .d) ^ (-m).toNat) (single (0, 0, n) ((u : R) * 1))
    obtain ⟨w, hw⟩ :=
      (chart_pow_apply (q := q) 0 l 0 (-((-m).toNat : ℤ), 0, n) ((u : R) * 1)).2.1
    refine ⟨w * u, ?_⟩
    have e : single (m, l, n) ((w * u : Rˣ) : R) =
        (chart (q := q) (gen .c) ^ l) (single (-((-m).toNat : ℤ), 0, n) ((u : R) * 1)) := by
      rw [hw, show (-((-m).toNat : ℤ)) = m by simp only at hm; omega]
      simp
    rw [e, ← map_sub, ← Finsupp.sum_single (v - _), map_finsuppSum]
    refine Submodule.sum_mem _ fun j hj => ?_
    dsimp only
    obtain ⟨z, hz⟩ := (chart_pow_apply (q := q) 0 l 0 j
      ((v - single ((-((-m).toNat : ℤ), 0, n) : ℤ × ℕ × ℕ) ((u : R) * 1) : ℤ × ℕ × ℕ →₀ R) j)).2.1
    rw [hz]
    have hj' : 0 < j.2.1 := h hj
    exact Finsupp.single_mem_supported R _ (show l < j.2.1 + l by omega)

/-- The canonical basis is linearly independent, over any commutative ring and for every
parameter. -/
theorem linearIndependent_basisMonomial : LinearIndependent R (basisMonomial (q := q)) := by
  classical
  refine LinearIndependent.of_comp
    ((LinearMap.applyₗ (Finsupp.single 0 1)).comp (chart (q := q)).toLinearMap) ?_
  rw [linearIndependent_iff']
  intro s c hc i hi
  induction hk : i.2.1 using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    choose u hu using chart_basisMonomial (R := R) (q := q)
    have hcoe := congrArg (fun f : ℤ × ℕ × ℕ →₀ R => f i) hc
    simp only [Function.comp_def, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, smul_eq_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply] at hcoe
    rw [Finset.sum_eq_single_of_mem i hi] at hcoe
    · have h0 := Finsupp.notMem_support_iff.1 fun h => lt_irrefl i.2.1 (hu i h)
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, sub_eq_zero] at h0
      rw [h0] at hcoe
      simpa using hcoe
    · intro b hb hne
      by_cases hlt : b.2.1 < k
      · rw [ih _ hlt b hb rfl, zero_mul]
      · have h0 := Finsupp.notMem_support_iff.1 fun h =>
          hlt (hk ▸ show b.2.1 < i.2.1 from hu b h)
        rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (Ne.symm hne), sub_zero] at h0
        rw [h0, mul_zero]

end CoordinateSL2

end Canon

end
