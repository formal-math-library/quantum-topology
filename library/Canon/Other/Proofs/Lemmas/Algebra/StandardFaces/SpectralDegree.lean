import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Finset.Max

/-!
# Degree functions on integral extensions

Let `K` be a domain that is finite over an integrally closed subring `P` with a valuation-like
degree `w`, and let `ω` be a submultiplicative degree on `K` extending `w`, multiplicative on
powers, for which some finite family generates `K` without raising degrees. Then `ω` is the
spectral degree of the minimal polynomial, so it is additive against elements of `P`. Read on
associated graded rings: a reduced graded ring, finite over a graded polynomial ring and coming
from a domain, is torsion-free over it.
-/

open Polynomial Finset

namespace Canon.SpectralDegree

variable {P K : Type*} [CommRing P] [CommRing K] [Algebra P K]

/-- A degree on a commutative ring: subadditive for sums, multiplicative on powers, and `⊥` at zero
alone. -/
structure IsDegree (ω : K → WithBot ℕ) : Prop where
  eq_bot_iff : ∀ a, ω a = ⊥ ↔ a = 0
  add_le : ∀ a b, ω (a + b) ≤ max (ω a) (ω b)
  neg : ∀ a, ω (-a) = ω a
  mul_le : ∀ a b, ω (a * b) ≤ ω a + ω b
  pow : ∀ a, ∀ n : ℕ, ω (a ^ n) = n • ω a

/-- The weighted degree of `f` with weight `α` for the variable is at most `B`. -/
def Bounded (w : P → WithBot ℕ) (α B : ℕ) (f : P[X]) : Prop :=
  ∀ i, w (f.coeff i) + (↑(i * α) : WithBot ℕ) ≤ B

/-- An element of `WithBot ℕ` other than `⊥` is a natural number. -/
lemma exists_eq_cast {x : WithBot ℕ} (hx : x ≠ ⊥) : ∃ n : ℕ, x = n := by
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.1 hx
  exact ⟨n, by rw [← hn]; rfl⟩

namespace IsDegree

variable {ω : K → WithBot ℕ} (h : IsDegree ω)

include h

/-- The degree of zero is `⊥`. -/
lemma map_zero : ω 0 = ⊥ := (h.eq_bot_iff 0).2 rfl

/-- The degree of a finite sum is at most the largest degree. -/
lemma sum_le {ι : Type*} (s : Finset ι) (f : ι → K) {B : WithBot ℕ} (hB : ∀ i ∈ s, ω (f i) ≤ B) :
    ω (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h.add_le _ _).trans (max_le (hB a (mem_insert_self a s))
      (ih fun i hi => hB i (mem_insert_of_mem hi)))

/-- A finite sum with one term of degree above all others has that degree. -/
lemma sum_eq_of_dominant {ι : Type*} (s : Finset ι) (f : ι → K) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hd : ∀ i ∈ s, i ≠ i₀ → ω (f i) < ω (f i₀)) : ω (∑ i ∈ s, f i) = ω (f i₀) := by
  classical
  refine le_antisymm (h.sum_le s f fun i hi => ?_) ?_
  · exact (eq_or_ne i i₀).elim (fun e => e ▸ le_rfl) fun e => (hd i hi e).le
  · by_contra hlt
    push Not at hlt
    rw [← add_sum_erase _ _ hi₀] at hlt
    set T := ∑ i ∈ s.erase i₀, f i
    have hT : ω T < ω (f i₀) := by
      rcases (s.erase i₀).eq_empty_or_nonempty with he | hne
      · have : T = 0 := by simp [T, he]
        rw [this, h.map_zero]
        exact (bot_le.trans_lt hlt)
      · obtain ⟨j, hj, hjmax⟩ := (s.erase i₀).exists_max_image (fun i => ω (f i)) hne
        exact (h.sum_le _ f hjmax).trans_lt (hd j (mem_of_mem_erase hj) (ne_of_mem_erase hj))
    have := h.add_le (f i₀ + T) (-T)
    rw [add_neg_cancel_right, h.neg] at this
    exact absurd this (not_le.2 (max_lt hlt hT))

end IsDegree

variable [IsDomain P] {w : P → WithBot ℕ}

/-- Gauss's lemma for weighted degrees: monic factors of a monic polynomial of weighted degree at
most its degree have the same property. -/
theorem bounded_of_mul (hw : IsDegree w) (hmul : ∀ p q, w (p * q) = w p + w q) (α : ℕ)
    {Q R : P[X]} (hQ : Q.Monic) (hR : R.Monic) (h : Bounded w α ((Q * R).natDegree * α) (Q * R)) :
    Bounded w α (Q.natDegree * α) Q := by
  classical
  have hone : w 1 = 0 := by simpa using hw.pow 1 0
  let v : P[X] → ℕ → WithBot ℕ := fun f i => w (f.coeff i) + (↑(i * α) : WithBot ℕ)
  have key : ∀ f : P[X], f.Monic → ∃ i ∈ f.support, (∀ j, v f j ≤ v f i) ∧
      (∀ j, i < j → v f j < v f i) ∧ ((f.natDegree * α : ℕ) : WithBot ℕ) ≤ v f i ∧ v f i ≠ ⊥ := by
    intro f hf
    have hn : f.natDegree ∈ f.support := natDegree_mem_support_of_nonzero hf.ne_zero
    obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (v f) ⟨_, hn⟩
    obtain ⟨i, hi, himax⟩ := (f.support.filter fun j => v f j = v f m).exists_max_image id
      ⟨m, mem_filter.2 ⟨hm, rfl⟩⟩
    rw [mem_filter] at hi
    have hbot : ∀ j ∉ f.support, v f j = ⊥ := fun j hj => by
      simp [v, notMem_support_iff.1 hj, hw.map_zero]
    have hlead : ((f.natDegree * α : ℕ) : WithBot ℕ) ≤ v f i := by
      rw [hi.2]
      refine le_trans (le_of_eq ?_) (hmax _ hn)
      simp [v, hf.coeff_natDegree, hone]
    have hne : v f i ≠ ⊥ := fun e =>
      WithBot.natCast_ne_bot _ (le_bot_iff.1 (e ▸ hlead))
    refine ⟨i, hi.1, fun j => ?_, fun j hj => ?_, hlead, hne⟩
    · by_cases hjs : j ∈ f.support
      · exact hi.2 ▸ hmax j hjs
      · simp [hbot j hjs]
    · by_cases hjs : j ∈ f.support
      · refine lt_of_le_of_ne (hi.2 ▸ hmax j hjs) fun e => ?_
        exact absurd (himax j (mem_filter.2 ⟨hjs, e.trans hi.2⟩)) (not_le.2 hj)
      · exact hbot j hjs ▸ bot_lt_iff_ne_bot.2 hne
  obtain ⟨i, -, hile, hilt, hin, hib⟩ := key Q hQ
  obtain ⟨j, -, hjle, hjlt, hjn, hjb⟩ := key R hR
  have hc : v (Q * R) (i + j) = v Q i + v R j := by
    have hterm : ∀ a b, a + b = i + j → (a, b) ≠ (i, j) →
        w (Q.coeff a * R.coeff b) + (↑((i + j) * α) : WithBot ℕ) < v Q i + v R j := by
      intro a b hab hne
      have e : w (Q.coeff a * R.coeff b) + (↑((i + j) * α) : WithBot ℕ) = v Q a + v R b := by
        simp only [v, hmul, ← hab, add_mul, Nat.cast_add, add_add_add_comm]
      rw [e]
      rcases lt_trichotomy i a with hia | rfl | hia
      · rcases eq_or_ne (v R b) ⊥ with hb | hb
        · rw [hb, WithBot.add_bot]
          exact bot_lt_iff_ne_bot.2 (by simp [hib, hjb])
        · exact WithBot.add_lt_add_of_lt_of_le hb (hilt a hia) (hjle b)
      · exact absurd (by simp; omega) hne
      · rcases eq_or_ne (v Q a) ⊥ with hb | hb
        · rw [hb, WithBot.bot_add]
          exact bot_lt_iff_ne_bot.2 (by simp [hib, hjb])
        · exact WithBot.add_lt_add_of_le_of_lt hb (hile a) (hjlt b (by omega))
    have e0 : v Q i + v R j = w (Q.coeff i * R.coeff j) + (↑((i + j) * α) : WithBot ℕ) := by
      simp only [v, hmul, add_mul, Nat.cast_add, add_add_add_comm]
    rw [e0]
    simp only [v, coeff_mul]
    congr 1
    refine hw.sum_eq_of_dominant _ (fun x : ℕ × ℕ => Q.coeff x.1 * R.coeff x.2)
      (i₀ := (i, j)) (HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx hne => ?_
    exact lt_of_add_lt_add_right (e0 ▸ hterm x.1 x.2 (HasAntidiagonal.mem_antidiagonal.1 hx) hne)
  intro k
  refine (hile k).trans ?_
  have hsum : v Q i + v R j ≤ ((Q.natDegree * α : ℕ) : WithBot ℕ) + ↑(R.natDegree * α) := by
    rw [← hc, ← Nat.cast_add, ← add_mul, ← hQ.natDegree_mul hR]
    exact h (i + j)
  obtain ⟨x, hx⟩ := exists_eq_cast hib
  obtain ⟨y, hy⟩ := exists_eq_cast hjb
  rw [hx, hy, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le] at hsum
  rw [hy, Nat.cast_le] at hjn
  rw [hx, Nat.cast_le]
  omega

/-- A finite family that generates `K` over `P` without raising degrees. -/
def IsAdapted (w : P → WithBot ℕ) (ω : K → WithBot ℕ) {κ : Type*} [Fintype κ] (g : κ → K) :
    Prop :=
  ∀ a, ∃ c : κ → P, a = ∑ l, algebraMap P K (c l) * g l ∧ ∀ l, w (c l) + ω (g l) ≤ ω a

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ω : K → WithBot ℕ} {g : κ → K}

/-- An element of degree `α` is killed by a monic polynomial of weighted degree at most `α` times
its degree. -/
theorem exists_monic_bounded (hw : IsDegree w) (hmul : ∀ p q, w (p * q) = w p + w q)
    (hω : IsDegree ω) (hg : IsAdapted w ω g) (hg0 : ∀ l, g l ≠ 0) {a : K} {α : ℕ}
    (ha : ω a = α) :
    ∃ f : P[X], f.Monic ∧ aeval a f = 0 ∧ Bounded w α (f.natDegree * α) f := by
  classical
  have hone : w 1 = 0 := by simpa using hw.pow 1 0
  choose M hMeq hMle using fun l => hg (a * g l)
  let N : Matrix κ κ P := Matrix.of M
  refine ⟨N.charpoly, N.charpoly_monic, ?_, ?_⟩
  · let T : Matrix κ κ K := (N.charmatrix).map (aeval a)
    have hT : T.mulVec g = 0 := by
      funext l
      have hdiag : ∀ m : κ, aeval a ((Matrix.diagonal fun _ : κ => (X : P[X])) l m) =
          if l = m then a else 0 := fun m => by by_cases e : l = m <;> simp [e]
      simp only [T, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.charmatrix_apply,
        map_sub, aeval_C, hdiag, sub_mul, sum_sub_distrib, Pi.zero_apply, ite_mul, zero_mul,
        sum_ite_eq, mem_univ, if_true, N, Matrix.of_apply]
      exact sub_eq_zero.2 (hMeq l)
    have hdet : ∀ l, T.det * g l = 0 := fun l => by
      have := congrFun (congrArg T.adjugate.mulVec hT) l
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
        Matrix.one_mulVec] at this
      simpa using this
    obtain ⟨c, hc, -⟩ := hg 1
    have hchar : aeval a N.charpoly = T.det := by
      rw [Matrix.charpoly, AlgHom.map_det]
      rfl
    rw [hchar, ← mul_one T.det, hc, mul_sum]
    exact sum_eq_zero fun l _ => by rw [mul_left_comm, hdet, mul_zero]
  · have hγ : ∀ l, ∃ γ : ℕ, ω (g l) = γ := fun l =>
      exists_eq_cast fun e => hg0 l ((hω.eq_bot_iff _).1 e)
    choose γ hγ using hγ
    have hent : ∀ l m i, w ((N.charmatrix l m).coeff i) + (↑(i * α) : WithBot ℕ) + ω (g m) ≤
        (α : WithBot ℕ) + ω (g l) := by
      intro l m i
      have hN : w (N l m) + ω (g m) ≤ (α : WithBot ℕ) + ω (g l) :=
        (hMle l m).trans ((hω.mul_le a (g l)).trans (by rw [ha]))
      rw [Matrix.charmatrix_apply]
      rcases i with _ | _ | i
      · by_cases e : l = m <;> simp [e, hw.neg] <;> simpa [e] using hN
      · by_cases e : l = m
        · simp [e, hone]
        · simp [e, hw.map_zero]
      · have hC : (C (N l m)).coeff (i + 1 + 1) = 0 := by simp
        by_cases e : l = m <;> simp [e, hw.map_zero, coeff_X, hC]
    intro i
    rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    have hterm : ∀ σ : Equiv.Perm κ, ∀ n : ℕ, ∀ s : Finset κ,
        w ((∏ l ∈ s, N.charmatrix (σ l) l).coeff n) + (↑(n * α) : WithBot ℕ) +
          ↑(∑ l ∈ s, γ l) ≤ ↑(s.card * α + ∑ l ∈ s, γ (σ l)) := by
      intro σ n s
      induction s using Finset.induction_on generalizing n with
      | empty => rcases n with _ | n <;> simp [coeff_one, hone, hw.map_zero]
      | insert l s hl ih =>
        rw [prod_insert hl, sum_insert hl, sum_insert hl, card_insert_of_notMem hl, coeff_mul]
        obtain ⟨x, hx, hmax⟩ := (antidiagonal n).exists_max_image
          (fun x => w ((N.charmatrix (σ l) l).coeff x.1 *
            (∏ l ∈ s, N.charmatrix (σ l) l).coeff x.2))
          ⟨(0, n), HasAntidiagonal.mem_antidiagonal.2 (zero_add n)⟩
        refine (add_le_add (add_le_add (hw.sum_le _ _ hmax) le_rfl) le_rfl).trans ?_
        rw [hmul, ← HasAntidiagonal.mem_antidiagonal.1 hx]
        have h1 := hent (σ l) l x.1
        rw [hγ, hγ] at h1
        have h2 := ih x.2
        refine le_trans (le_of_eq ?_) (le_trans (add_le_add h1 h2) (le_of_eq ?_))
        · simp only [add_mul, Nat.cast_add]; abel
        · simp only [add_mul, one_mul, Nat.cast_add]; abel
    have hle : w (∑ σ : Equiv.Perm κ,
        (Equiv.Perm.sign σ • ∏ l, N.charmatrix (σ l) l).coeff i) + (↑(i * α) : WithBot ℕ) +
          ↑(∑ l, γ l) ≤ ↑(Fintype.card κ * α) + ↑(∑ l, γ l) := by
      obtain ⟨σ, -, hmax⟩ := (univ : Finset (Equiv.Perm κ)).exists_max_image
        (fun σ => w ((Equiv.Perm.sign σ • ∏ l, N.charmatrix (σ l) l).coeff i)) univ_nonempty
      refine (add_le_add (add_le_add (hw.sum_le _ _ hmax) le_rfl) le_rfl).trans ?_
      have := hterm σ i univ
      rw [Equiv.sum_comp σ γ, card_univ, Nat.cast_add] at this
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
      · simpa using this
      · simpa [hw.neg] using this
    exact WithBot.le_of_add_le_add_right (WithBot.natCast_ne_bot _) hle

/-- **The degree is spectral.** In a domain finite over an integrally closed subring by an adapted
family, a degree that is multiplicative on powers is additive against the subring. -/
theorem map_algebraMap_mul [IsDomain K] [IsIntegrallyClosed P] [FaithfulSMul P K]
    (hw : IsDegree w) (hmul : ∀ p q, w (p * q) = w p + w q) (hω : IsDegree ω)
    (hext : ∀ p, ω (algebraMap P K p) = w p) (hg : IsAdapted w ω g) (hg0 : ∀ l, g l ≠ 0)
    {p : P} (hp : p ≠ 0) (a : K) : ω (algebraMap P K p * a) = w p + ω a := by
  classical
  refine le_antisymm ((hω.mul_le _ _).trans (hext p ▸ le_rfl)) ?_
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [hω.map_zero]
  set b := algebraMap P K p * a with hb
  have hp' : algebraMap P K p ≠ 0 := fun e =>
    hp (FaithfulSMul.algebraMap_injective P K (e.trans (map_zero _).symm))
  obtain ⟨α, hα⟩ := exists_eq_cast fun e => ha0 ((hω.eq_bot_iff a).1 e)
  obtain ⟨β, hβ⟩ := exists_eq_cast fun e => mul_ne_zero hp' ha0 ((hω.eq_bot_iff b).1 e)
  obtain ⟨r, hr⟩ := exists_eq_cast fun e => hp ((hw.eq_bot_iff p).1 e)
  obtain ⟨f, hfm, hf0, hfb⟩ := exists_monic_bounded hw hmul hω hg hg0 hα
  obtain ⟨f', hf'm, hf'0, hf'b⟩ := exists_monic_bounded hw hmul hω hg hg0 hβ
  have hia : IsIntegral P a := ⟨f, hfm, hf0⟩
  have hib : IsIntegral P b := ⟨f', hf'm, hf'0⟩
  set Q := minpoly P a
  set Q' := minpoly P b
  have hQm : Q.Monic := minpoly.monic hia
  have hQ'm : Q'.Monic := minpoly.monic hib
  have hQb : Bounded w α (Q.natDegree * α) Q := by
    obtain ⟨R, hR⟩ := minpoly.isIntegrallyClosed_dvd hia hf0
    exact bounded_of_mul hw hmul α hQm (hQm.of_mul_monic_left (hR ▸ hfm)) (hR ▸ hfb)
  have hQ'b : Bounded w β (Q'.natDegree * β) Q' := by
    obtain ⟨R, hR⟩ := minpoly.isIntegrallyClosed_dvd hib hf'0
    exact bounded_of_mul hw hmul β hQ'm (hQ'm.of_mul_monic_left (hR ▸ hf'm)) (hR ▸ hf'b)
  have hscale : Q' = Q.scaleRoots p := by
    have hdvd := minpoly.isIntegrallyClosed_dvd hib
      (scaleRoots_aeval_eq_zero (r := p) (minpoly.aeval P a))
    have hne : Q'.comp (C p * X) ≠ 0 := fun e => by
      rcases comp_eq_zero_iff.1 e with h0 | ⟨-, h1⟩
      · exact hQ'm.ne_zero h0
      · have h2 := congrArg (fun f : P[X] => f.coeff 1) h1
        simp [hp] at h2
    have hroot : aeval a (Q'.comp (C p * X)) = 0 := by
      rw [aeval_comp, map_mul, aeval_C, aeval_X]
      exact minpoly.aeval P b
    have hle : Q.natDegree ≤ Q'.natDegree := by
      have := natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hia hroot) hne
      rwa [natDegree_comp, natDegree_C_mul_X p hp, mul_one] at this
    exact eq_of_monic_of_dvd_of_natDegree_le hQ'm ((monic_scaleRoots_iff p).2 hQm) hdvd
      (by rwa [natDegree_scaleRoots]) |>.symm
  set n := Q.natDegree
  have hn : 0 < n := minpoly.natDegree_pos hia
  -- some coefficient attains the degree
  obtain ⟨i, hin, hge⟩ : ∃ i, i < n ∧ (↑(n * α) : WithBot ℕ) ≤ w (Q.coeff i) + ↑(i * α) := by
    by_contra hc
    push Not at hc
    have h0 : a ^ n + ∑ i ∈ range n, algebraMap P K (Q.coeff i) * a ^ i = 0 := by
      have := minpoly.aeval P a
      rw [aeval_eq_sum_range, sum_range_succ, hQm.coeff_natDegree, one_smul, add_comm] at this
      simpa [Algebra.smul_def] using this
    have hbig : ω (∑ i ∈ range n, algebraMap P K (Q.coeff i) * a ^ i) = ↑(n * α) := by
      rw [eq_neg_of_add_eq_zero_right h0, hω.neg, hω.pow, hα, nsmul_eq_mul, ← Nat.cast_mul]
    obtain ⟨i, hi, hmax⟩ := (range n).exists_max_image
      (fun i => ω (algebraMap P K (Q.coeff i) * a ^ i)) (nonempty_range_iff.2 hn.ne')
    refine absurd (hbig ▸ hω.sum_le _ _ hmax) (not_le.2 ((hω.mul_le _ _).trans_lt ?_))
    rw [hext, hω.pow, hα, nsmul_eq_mul, ← Nat.cast_mul]
    exact hc i (mem_range.1 hi)
  have hle := hQ'b i
  rw [hscale, coeff_scaleRoots, natDegree_scaleRoots, hmul, hw.pow] at hle
  obtain ⟨c, hc⟩ : ∃ c : ℕ, w (Q.coeff i) = c := exists_eq_cast fun e => by
    rw [e, WithBot.bot_add, le_bot_iff] at hge
    exact WithBot.natCast_ne_bot _ hge
  rw [hc, ← Nat.cast_add, Nat.cast_le] at hge
  rw [hc, hr, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le] at hle
  rw [hr, hα, hβ, ← Nat.cast_add, Nat.cast_le]
  obtain ⟨m, hm, hnm⟩ : ∃ m, 0 < m ∧ n = i + m := ⟨n - i, by omega, by omega⟩
  rw [show Q.natDegree = i + m from hnm, Nat.add_sub_cancel_left, add_mul] at hle
  rw [hnm, add_mul] at hge
  refine (Nat.mul_le_mul_left_iff hm).1 ?_
  rw [mul_add]
  omega

end Canon.SpectralDegree
