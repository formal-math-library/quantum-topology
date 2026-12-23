import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Basic
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.SpectralDegree
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The degree of leading-term data is multiplicative on powers

The multiples of a standard element are standard, so in leading terms the lexicographically
largest member of the top of an element has a power that no other product reaches. Hence the
degree of a power is the multiple of the degree, and the degree of a commutative algebra with
leading-term data is a degree in the sense of `SpectralDegree`.
-/

noncomputable section

open Finset

namespace Canon.StandardFaces.Data

variable {ι : Type*} [Finite ι] {S : Shape ι} {k A : Type*} [Field k] [Ring A] [Algebra k A]
  (D : Data S k A)

/-- A numbering of the coordinates read as a lexicographic key. -/
def lexKey (s : ι → ℕ) : Lex (Fin (Nat.card ι) → ℕ) :=
  toLex fun i => s ((Finite.equivFin ι).symm i)

/-- The key is additive. -/
lemma lexKey_add (s t : ι → ℕ) : lexKey (s + t) = lexKey s + lexKey t := rfl

/-- The key separates exponent vectors. -/
lemma lexKey_injective : Function.Injective (lexKey (ι := ι)) := fun s t h => funext fun i => by
  simpa using congrFun (toLex.injective h) (Finite.equivFin ι i)

/-- An element has a largest member of its top. -/
lemma exists_top {x : A} {m : ℕ} (hx : D.deg x = m) :
    ∃ s : S.L, S.weight s = m ∧ D.basis.repr x s ≠ 0 ∧
      ∀ t : S.L, S.weight t = m → D.basis.repr x t ≠ 0 → lexKey (t : ι → ℕ) ≤ lexKey s.1 := by
  classical
  set T := (D.basis.repr x).support.filter fun s : S.L => S.weight s = m
  have hne : T.Nonempty := by
    have hx0 : (D.basis.repr x).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h
      rw [Data.deg, h, Finsupp.support_zero, Finset.sup_empty] at hx
      exact WithBot.natCast_ne_bot _ hx.symm
    obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup _ hx0 fun s : S.L => (S.weight s : WithBot ℕ)
    exact ⟨s, mem_filter.2 ⟨hs, by exact_mod_cast (e.symm.trans hx)⟩⟩
  obtain ⟨s, hs, hmax⟩ := T.exists_max_image (fun s => lexKey s.1) hne
  exact ⟨s, (mem_filter.1 hs).2, Finsupp.mem_support_iff.1 (mem_filter.1 hs).1,
    fun t ht h => hmax t (mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, ht⟩)⟩

/-- The coefficient of a product at the sum of the largest members of the tops of its factors. -/
theorem repr_mul_extreme {x y : A} {m n : ℕ} (hx : D.deg x ≤ m) (hy : D.deg y ≤ n) {s t : S.L}
    (hs : S.weight s = m) (ht : S.weight t = n)
    (hsmax : ∀ s' : S.L, S.weight s' = m → D.basis.repr x s' ≠ 0 → lexKey s'.1 ≤ lexKey s.1)
    (htmax : ∀ t' : S.L, S.weight t' = n → D.basis.repr y t' ≠ 0 → lexKey t'.1 ≤ lexKey t.1)
    (hst : (s : ι → ℕ) + t ∈ S.L) :
    D.basis.repr (x * y) ⟨s + t, hst⟩ = D.basis.repr x s * D.basis.repr y t * D.twist s t := by
  classical
  rw [D.repr_mul_eq_top hx hy ⟨_, hst⟩ (by simp [hs, ht])]
  have huniq : ∀ s' t' : S.L, S.weight s' = m → S.weight t' = n → D.basis.repr x s' ≠ 0 →
      D.basis.repr y t' ≠ 0 → (s' : ι → ℕ) + t' = s + t → s' = s ∧ t' = t := by
    intro s' t' h1 h2 h3 h4 e
    have e' := congrArg lexKey e
    rw [lexKey_add, lexKey_add] at e'
    obtain ⟨e1, e2⟩ := (add_eq_add_iff_eq_and_eq (hsmax s' h1 h3) (htmax t' h2 h4)).1 e'
    exact ⟨Subtype.ext (lexKey_injective e1), Subtype.ext (lexKey_injective e2)⟩
  rw [sum_eq_single s, sum_eq_single t, if_pos rfl]
  · intro t' ht' hne
    obtain ⟨h1, h2⟩ := mem_filter.1 ht'
    by_cases hs0 : D.basis.repr x s = 0
    · simp [hs0]
    · exact if_neg fun e => hne (huniq s t' hs h2 hs0 (Finsupp.mem_support_iff.1 h1) e).2
  · intro h
    rw [mem_filter, Finsupp.mem_support_iff] at h
    simp [not_not.1 fun h' => h ⟨h', ht⟩]
  · intro s' hs' hne
    obtain ⟨h1, h2⟩ := mem_filter.1 hs'
    refine sum_eq_zero fun t' ht' => if_neg fun e => hne ?_
    exact (huniq s' t' h2 (mem_filter.1 ht').2 (Finsupp.mem_support_iff.1 h1)
      (Finsupp.mem_support_iff.1 (mem_filter.1 ht').1) e).1
  · intro h
    rw [mem_filter, Finsupp.mem_support_iff] at h
    simp [not_not.1 fun h' => h ⟨h', hs⟩]

omit [Finite ι] in
/-- A member of the top of a product is a sum of members of the tops of the factors. -/
theorem exists_add_eq_of_repr_mul_ne_zero {x y : A} {m n : ℕ} (hx : D.deg x ≤ m) (hy : D.deg y ≤ n)
    {z : S.L} (hz : S.weight z = m + n) (h : D.basis.repr (x * y) z ≠ 0) :
    ∃ s t : S.L, S.weight s = m ∧ S.weight t = n ∧ D.basis.repr x s ≠ 0 ∧
      D.basis.repr y t ≠ 0 ∧ (s : ι → ℕ) + t = z := by
  classical
  rw [D.repr_mul_eq_top hx hy z hz] at h
  obtain ⟨s, hs, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨t, ht, h⟩ := exists_ne_zero_of_sum_ne_zero h
  simp only [mem_filter, Finsupp.mem_support_iff] at hs ht
  exact ⟨s, t, hs.2, ht.2, hs.1, ht.1, by_contra fun e => h (if_neg e)⟩

/-- **The degree of a power.** -/
theorem deg_pow (x : A) (n : ℕ) : D.deg (x ^ n) = n • D.deg x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases n with _ | n
    · simp [deg_one]
    · rw [zero_pow n.succ_ne_zero, (D.deg_eq_bot).2 rfl, succ_nsmul, WithBot.add_bot]
  obtain ⟨m, hm⟩ := SpectralDegree.exists_eq_cast fun e => hx0 (D.deg_eq_bot.1 e)
  obtain ⟨s, hs, hs0, hsmax⟩ := D.exists_top hm
  suffices ∀ n : ℕ, D.deg (x ^ n) = (n * m : ℕ) ∧
      D.basis.repr (x ^ n) ⟨n • s.1, S.nsmul_std n _ s.2⟩ ≠ 0 ∧
      ∀ t : S.L, S.weight t = n * m → D.basis.repr (x ^ n) t ≠ 0 →
        lexKey t.1 ≤ lexKey (n • s.1) by
    rw [(this n).1, hm, nsmul_eq_mul, Nat.cast_mul]
  intro n
  induction n with
  | zero =>
    have h1 : D.basis.repr 1 = Finsupp.single ⟨0, S.zero_std⟩ 1 := by
      rw [← D.basis_zero, D.basis.repr_self]
    refine ⟨by simpa using D.deg_one, ?_, fun t _ h => ?_⟩
    · simp [pow_zero, h1]
    · rw [pow_zero, h1, Finsupp.single_apply_ne_zero] at h
      rw [h.1, zero_smul]
  | succ n ih =>
    obtain ⟨ihd, ih0, ihmax⟩ := ih
    have hst : n • s.1 + s.1 ∈ S.L := succ_nsmul (s : ι → ℕ) n ▸ S.nsmul_std (n + 1) _ s.2
    have hwn : S.weight (n • s.1) = n * m := by rw [map_nsmul, hs, smul_eq_mul]
    have key : D.basis.repr (x ^ (n + 1))
        ⟨(n + 1) • s.1, S.nsmul_std (n + 1) _ s.2⟩ ≠ 0 := by
      have := D.repr_mul_extreme ihd.le hm.le (s := ⟨_, S.nsmul_std n _ s.2⟩) (t := s) hwn hs
        ihmax hsmax hst
      rw [← pow_succ] at this
      simp only [succ_nsmul]
      rw [this]
      exact mul_ne_zero (mul_ne_zero ih0 hs0) (D.twist_ne_zero _ _)
    have hle : D.deg (x ^ (n + 1)) ≤ (((n + 1) * m : ℕ) : WithBot ℕ) := by
      rw [pow_succ, add_one_mul, Nat.cast_add]
      exact (D.deg_mul_le _ _).trans (add_le_add ihd.le hm.le)
    refine ⟨le_antisymm hle ?_, key, fun t ht h => ?_⟩
    · refine le_of_eq_of_le ?_ (D.le_deg key)
      rw [map_nsmul, hs, smul_eq_mul]
    · rw [pow_succ] at h
      obtain ⟨a, b, ha, hb, ha0, hb0, e⟩ := D.exists_add_eq_of_repr_mul_ne_zero ihd.le hm.le
        (by rw [ht, add_one_mul]) h
      rw [← e, succ_nsmul, lexKey_add, lexKey_add]
      exact add_le_add (ihmax a ha ha0) (hsmax b hb hb0)

include D in
/-- An algebra with leading-term data is reduced. -/
theorem isReduced : IsReduced A where
  eq_zero x := fun ⟨n, hn⟩ => by
    rcases n with _ | n
    · rw [pow_zero] at hn
      rw [← one_mul x, hn, zero_mul]
    · by_contra hx
      obtain ⟨m, hm⟩ := SpectralDegree.exists_eq_cast fun e => hx (D.deg_eq_bot.1 e)
      have h := D.deg_pow x (n + 1)
      rw [hn, D.deg_eq_bot.2 rfl, hm, nsmul_eq_mul, ← Nat.cast_mul] at h
      exact WithBot.natCast_ne_bot _ h.symm

/-- The degree of commutative data is a degree. -/
theorem isDegree {A : Type*} [CommRing A] [Algebra k A] (D : Data S k A) :
    SpectralDegree.IsDegree D.deg where
  eq_bot_iff _ := D.deg_eq_bot
  add_le := D.deg_add_le
  neg := D.deg_neg
  mul_le := D.deg_mul_le
  pow := D.deg_pow

end Canon.StandardFaces.Data
