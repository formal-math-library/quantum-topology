import Canon.Braid.Dehornoy
import Canon.Lemmas.Braid.Dehornoy.Comparison
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Group

/-!
# The Dehornoy ordering is a limit of its conjugates

The Dehornoy ordering `Braid.BraidGroup.DehornoyLT` is a strict total order that is invariant under
multiplication on the left, by Properties A and C. From three strands on, it is a limit of its other
conjugates: let `a` and `b` be the last two Artin generators. Every braid larger than `1` is a power
of `b` or larger than `b ^ (-k) * a` for some `k`, and these braids decrease to `1` as `k` grows,
apart from the powers of `b`. Hence the conjugate of any finite set of positive braids by
`b ^ (-k) * a` consists of positive braids for large `k`, but this fails for the set of all positive
braids.
-/

namespace SharedLemmas.Dehornoy

open Braid Braid.BraidGroup

variable {n : ℕ}

/-- A braid is `σ`-positive exactly when it is the braid of a `σ_i`-positive word for some `i`. -/
theorem isSigmaPositive_iff {β : BraidGroup n} :
    β.IsSigmaPositive ↔ ∃ i w, IsSigmaPositiveWord i w ∧ mk n (FreeGroup.mk w) = β := by
  simp only [IsSigmaPositive, mk_mk_eq_prod]

/-- The product of two `σ`-positive braids is `σ`-positive. -/
theorem isSigmaPositive_mul {β β' : BraidGroup n} (h : β.IsSigmaPositive)
    (h' : β'.IsSigmaPositive) : (β * β').IsSigmaPositive := by
  obtain ⟨i, w, ⟨h1, h2, h3⟩, rfl⟩ := isSigmaPositive_iff.1 h
  obtain ⟨j, w', ⟨h1', h2', h3'⟩, rfl⟩ := isSigmaPositive_iff.1 h'
  obtain ⟨k, hk⟩ := exists_pos_append h1 h2 h3 h1' h2' h3'
  exact isSigmaPositive_iff.2 ⟨k, w ++ w', hk, mk_mk_append w w'⟩

/-- The Dehornoy ordering is a strict total order: irreflexivity is Property A and comparability is
Property C. -/
theorem isStrictTotalOrder_dehornoyLT (n : ℕ) : IsStrictTotalOrder (BraidGroup n) DehornoyLT where
  irrefl β h := by
    obtain ⟨i, w, ⟨h1, h2, h3⟩, h⟩ := isSigmaPositive_iff.1 h
    exact mk_mk_ne_one_of_pos h3 h1 h2 (h.trans (inv_mul_cancel β))
  trans α β γ h h' := by
    have := isSigmaPositive_mul h h'
    rwa [mul_assoc, mul_inv_cancel_left] at this
  trichotomous β β' h h' := by
    rcases eq_one_or_exists_pos (β⁻¹ * β') with h1 | ⟨i, w, h1, h2, h3, h4⟩ | ⟨i, w, h1, h2, h3, h4⟩
    · exact inv_mul_eq_one.1 h1
    · exact absurd (isSigmaPositive_iff.2 ⟨i, w, ⟨h1, h2, h3⟩, h4⟩) h
    · rw [mul_inv_rev, inv_inv] at h4
      exact absurd (isSigmaPositive_iff.2 ⟨i, w, ⟨h1, h2, h3⟩, h4⟩) h'

/-- The Dehornoy ordering is invariant under multiplication on the left. -/
theorem dehornoyLT_mul_left (α β β' : BraidGroup n) (h : DehornoyLT β β') :
    DehornoyLT (α * β) (α * β') := by
  rwa [DehornoyLT, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

section LastTwo

variable {i j : Fin (n - 1)}

/-- Two neighbouring generators `a`, `b` satisfy `a⁻¹ * b * a = b * a * b⁻¹`. -/
theorem inv_mul_σ_mul (hij : i.val + 1 = j.val) :
    (σ i)⁻¹ * σ j * σ i = (σ j * σ i * (σ j)⁻¹ : BraidGroup n) := by
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul]
  simpa only [mul_assoc] using (σ_braid hij).symm

/-- The braids `σ_j ^ k * σ_i` with `i < j` are `σ`-positive. -/
theorem isSigmaPositive_zpow_mul (hij : i < j) (k : ℤ) :
    (σ j ^ k * σ i : BraidGroup n).IsSigmaPositive := by
  refine isSigmaPositive_iff.2 ⟨i, zpow_induction_left (g := σ j)
    (P := fun β => ∃ w, IsSigmaPositiveWord i w ∧ mk n (FreeGroup.mk w) = β * σ i)
    ⟨[(i, true)], by simp [IsSigmaPositiveWord], (one_mul _).symm⟩ ?_ ?_ k⟩
  · rintro β ⟨w, ⟨h1, h2, h3⟩, h⟩
    exact ⟨(j, true) :: w, ⟨by simp [h1], by simp [h2], by simpa [hij.le] using h3⟩,
      by rw [mk_mk_cons_true, h, mul_assoc]⟩
  · rintro β ⟨w, ⟨h1, h2, h3⟩, h⟩
    exact ⟨(j, false) :: w, ⟨by simp [h1], by simp [h2, hij.ne], by simpa [hij.le] using h3⟩,
      by rw [mk_mk_cons_false, h, mul_assoc]⟩

/-- The braids `a⁻¹ * b ^ m * a` with `m > 0` are `σ`-positive, for neighbouring generators `a`,
`b`. -/
theorem isSigmaPositive_inv_mul_pow_mul (hij : i.val + 1 = j.val) (m : ℕ) :
    ((σ i)⁻¹ * σ j ^ (m + 1) * σ i : BraidGroup n).IsSigmaPositive := by
  have h : ((σ i)⁻¹ * σ j * σ i : BraidGroup n).IsSigmaPositive := by
    have hlt : i < j := Fin.lt_def.2 (by omega)
    rw [inv_mul_σ_mul hij]
    exact isSigmaPositive_iff.2 ⟨i, [(j, true), (i, true), (j, false)],
      ⟨by simp, by simp [hlt.ne], by simp [hlt.le]⟩, rfl⟩
  induction m with
  | zero => simpa using h
  | succ m ih => simpa [pow_succ _ (m + 1), mul_assoc] using isSigmaPositive_mul ih h

/-- For the last two generators `a`, `b`, a `σ`-positive braid is a power of `b` or larger than some
`b ^ (-k) * a`. -/
theorem eq_pow_or_exists_isSigmaPositive (hij : i.val + 1 = j.val) (hj : ∀ l, l ≤ j)
    {β : BraidGroup n} (h : β.IsSigmaPositive) :
    (∃ m : ℕ, β = σ j ^ (m + 1)) ∨ ∃ k : ℤ, ((σ i)⁻¹ * (σ j ^ k * β)).IsSigmaPositive := by
  obtain ⟨l, w, ⟨h1, h2, h3⟩, rfl⟩ := isSigmaPositive_iff.1 h
  have hl := hj l
  rcases lt_trichotomy l i with h | rfl | h
  · refine Or.inr ⟨0, isSigmaPositive_iff.2 ⟨l, (i, false) :: w, ⟨by simp [h1], by simp [h2, h.ne],
      by simpa [h.le] using h3⟩, ?_⟩⟩
    rw [mk_mk_cons_false, zpow_zero, one_mul]
  · have hlj : l < j := Fin.lt_def.2 (by omega)
    right
    clear hl h
    induction w with
    | nil => simp at h1
    | cons p w ih =>
      obtain ⟨x, e⟩ := p
      have hneg : (l, false) ∉ w := fun h => h2 (List.mem_cons_of_mem _ h)
      have hw : ∀ p ∈ w, l ≤ p.1 := fun p hp => h3 p (List.mem_cons_of_mem _ hp)
      have hx : l ≤ x := h3 _ List.mem_cons_self
      rcases hx.eq_or_lt with rfl | hx
      · obtain rfl : e = true := by cases e <;> simp_all
        refine ⟨1, isSigmaPositive_iff.2 ⟨l, (j, true) :: (l, true) :: (j, false) :: w,
          ⟨by simp, by simp [hneg, hlj.ne], by simpa [hlj.le] using hw⟩, ?_⟩⟩
        rw [mk_mk_cons_true, mk_mk_cons_true, mk_mk_cons_false, mk_mk_cons_true, zpow_one]
        simp only [← mul_assoc, inv_mul_σ_mul hij]
      · obtain rfl : x = j := le_antisymm (hj x) (Fin.le_def.2 (by have := Fin.lt_def.1 hx; omega))
        obtain ⟨k, hk⟩ := ih (by simpa [hx.ne] using h1) hneg hw
        cases e
        · exact ⟨k + 1, by
            rwa [mk_mk_cons_false, zpow_add_one, mul_assoc (_ ^ _), mul_inv_cancel_left]⟩
        · exact ⟨k - 1, by
            rwa [mk_mk_cons_true, zpow_sub_one, mul_assoc (_ ^ _), inv_mul_cancel_left]⟩
  · obtain rfl : l = j := by omega
    refine Or.inl ⟨w.length - 1, ?_⟩
    have hw : w = List.replicate w.length (l, true) := List.eq_replicate_of_mem fun p hp => by
      obtain ⟨x, e⟩ := p
      obtain rfl : x = l := le_antisymm (hj x) (h3 _ hp)
      cases e <;> simp_all
    rw [Nat.sub_add_cancel (List.length_pos_of_mem h1), ← mk_mk_replicate_true, ← hw]

/-- For the last two generators `a`, `b`, conjugation by `b ^ (-k) * a` keeps a given `σ`-positive
braid `σ`-positive for all large `k`. -/
theorem eventually_dehornoyLT (hij : i.val + 1 = j.val) (hj : ∀ l, l ≤ j) {β : BraidGroup n}
    (h : β.IsSigmaPositive) :
    ∀ᶠ k : ℕ in Filter.atTop,
      DehornoyLT (σ j ^ (-k : ℤ) * σ i) (β * (σ j ^ (-k : ℤ) * σ i)) := by
  rcases eq_pow_or_exists_isSigmaPositive hij hj h with ⟨m, rfl⟩ | ⟨K, hK⟩
  · refine .of_forall fun k => ?_
    rw [DehornoyLT]
    convert isSigmaPositive_inv_mul_pow_mul hij m using 1
    group
  · refine Filter.eventually_atTop.2 ⟨K.toNat + 1, fun k hk => ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (k : ℤ) = m + 1 + K := ⟨(k - K - 1).toNat, by omega⟩
    rw [DehornoyLT]
    convert isSigmaPositive_mul (isSigmaPositive_mul (isSigmaPositive_inv_mul_pow_mul hij m) hK)
      (isSigmaPositive_zpow_mul (i := i) (j := j) (Fin.lt_def.2 (by omega)) (-k)) using 1
    rw [hm]
    group

end LastTwo

/-- **From three strands on, the Dehornoy ordering is a limit of its other conjugates.** For every
finite set of positive braids there is a braid `γ` such that conjugation by `γ` keeps them positive,
but not all positive braids. -/
theorem exists_conj_isSigmaPositive (hn : 3 ≤ n) (F : Finset (BraidGroup n))
    (hF : ∀ β ∈ F, DehornoyLT 1 β) :
    ∃ γ, (∀ β ∈ F, DehornoyLT γ (β * γ)) ∧ ∃ β, DehornoyLT 1 β ∧ ¬DehornoyLT γ (β * γ) := by
  obtain ⟨i, j, hij, hj⟩ : ∃ i j : Fin (n - 1), i.val + 1 = j.val ∧ ∀ l, l ≤ j :=
    ⟨⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, by simp only; omega,
      fun l => Fin.le_def.2 (by simp only; omega)⟩
  have hlt : i < j := Fin.lt_def.2 (by omega)
  obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset F).2 fun β hβ =>
    eventually_dehornoyLT hij hj (by simpa [DehornoyLT] using hF β hβ)).exists
  refine ⟨_, hk, σ j ^ (-k - 2 : ℤ) * σ i * σ j ^ (k + 1), ?_, fun h => ?_⟩
  · rw [DehornoyLT, inv_one, one_mul]
    exact isSigmaPositive_mul (isSigmaPositive_zpow_mul hlt _) (isSigmaPositive_iff.2
      ⟨j, List.replicate (k + 1) (j, true), by simp [IsSigmaPositiveWord],
        mk_mk_replicate_true j (k + 1)⟩)
  · -- The conjugate of this braid is `σ_j * σ_i⁻¹`, the inverse of a `σ`-positive braid.
    have e : (σ j ^ (-k : ℤ) * σ i)⁻¹ * (σ j ^ (-k - 2 : ℤ) * σ i * σ j ^ (k + 1) *
        (σ j ^ (-k : ℤ) * σ i)) = (σ j * (σ i)⁻¹ : BraidGroup n) := calc
      _ = ((σ i)⁻¹ * σ j * σ i)⁻¹ * ((σ i)⁻¹ * σ j * σ i)⁻¹ * σ j * σ i := by group
      _ = _ := by rw [inv_mul_σ_mul hij]; group
    have h' : (σ i * (σ j)⁻¹ : BraidGroup n).IsSigmaPositive :=
      isSigmaPositive_iff.2 ⟨i, [(i, true), (j, false)],
        ⟨by simp, by simp [hlt.ne], by simp [hlt.le]⟩, rfl⟩
    rw [DehornoyLT, e] at h
    exact (isStrictTotalOrder_dehornoyLT n).irrefl 1
      (by simpa [DehornoyLT] using isSigmaPositive_mul h' h)

end SharedLemmas.Dehornoy
