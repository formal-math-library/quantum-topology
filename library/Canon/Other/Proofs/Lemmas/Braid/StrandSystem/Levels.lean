import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Strand systems with the same levels

Between chosen times, at which the first coordinates of the points are distinct, the points of a
strand system may be told apart by levels: wherever two of them share the first coordinate, their
second coordinates are in the order of the levels. Two systems with the same levels, and the same
order of the first coordinates at the chosen times, give isotopic links, also when the times
differ.

## Main results

* `Canon.StrandSystem.isIsotopic_reparam`: a change of time of degree one keeps the link.
* `Canon.StrandSystem.isIsotopic_of_levels`: equal orders and levels give isotopic links.
-/

noncomputable section

open scoped ContDiff
open Real Function Set

namespace Canon.StrandSystem

variable {n : ℕ}

/-- Two numbers of one sign are not joined through zero by a segment. -/
theorem segment_ne_zero {x y u : ℝ} (h : 0 < x * y) (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * x + u * y ≠ 0 := fun e => by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp at e
    simp [e] at h
  · have e' : (1 - u) * (x * x) + u * (x * y) = 0 := by linear_combination x * e
    linarith [mul_pos hu0 h, mul_nonneg (sub_nonneg.2 hu.2) (mul_self_nonneg x)]

/-- Systems with equal first coordinates are joined when, wherever two points share it, their
second coordinates are in the same order in both. -/
theorem isIsotopic_of_fst_eq (P Q : StrandSystem n) (hperm : Q.perm = P.perm)
    (hx : ∀ p t, (Q.point p t).1 = (P.point p t).1)
    (hy : ∀ t p q, p ≠ q → (P.point p t).1 = (P.point q t).1 →
      0 < ((P.point p t).2 - (P.point q t).2) * ((Q.point p t).2 - (Q.point q t).2)) :
    P.toLink.IsIsotopic Q.toLink := by
  refine isIsotopic_of_family
    (H := fun u p t => ((P.point p t).1, (1 - u) * (P.point p t).2 + u * (Q.point p t).2))
    (fun p => ?_) (fun u _ p t => ?_) (fun u hu t p q h => ?_) (fun p t => by simp)
    (fun p t => by simp [Prod.ext_iff, hx]) hperm
  · have := P.contDiff p
    have := Q.contDiff p
    fun_prop
  · simp only [P.point_add_one, Q.point_add_one, hperm]
  · simp only [Prod.mk.injEq] at h
    by_contra hne
    exact segment_ne_zero (hy t p q hne h.1) hu (by linear_combination h.2)

/-- Systems with equal second coordinates are joined when, wherever two points share it, their
first coordinates are in the same order in both. -/
theorem isIsotopic_of_snd_eq (P Q : StrandSystem n) (hperm : Q.perm = P.perm)
    (hy : ∀ p t, (Q.point p t).2 = (P.point p t).2)
    (hx : ∀ t p q, p ≠ q → (P.point p t).2 = (P.point q t).2 →
      0 < ((P.point p t).1 - (P.point q t).1) * ((Q.point p t).1 - (Q.point q t).1)) :
    P.toLink.IsIsotopic Q.toLink := by
  refine isIsotopic_of_family
    (H := fun u p t => ((1 - u) * (P.point p t).1 + u * (Q.point p t).1, (P.point p t).2))
    (fun p => ?_) (fun u _ p t => ?_) (fun u hu t p q h => ?_) (fun p t => by simp)
    (fun p t => by simp [Prod.ext_iff, hy]) hperm
  · have := P.contDiff p
    have := Q.contDiff p
    fun_prop
  · simp only [P.point_add_one, Q.point_add_one, hperm]
  · simp only [Prod.mk.injEq] at h
    by_contra hne
    exact segment_ne_zero (hx t p q hne h.2) hu (by linear_combination h.1)

/-- A smooth change of time of degree one does not change the link, up to isotopy. -/
theorem isIsotopic_reparam (P Q : StrandSystem n) (hperm : Q.perm = P.perm) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg₁ : ∀ t, g (t + 1) = g t + 1)
    (h : ∀ p t, Q.point p t = P.point p (g t)) : P.toLink.IsIsotopic Q.toLink :=
  isIsotopic_of_family (H := fun u p t => P.point p ((1 - u) * t + u * g t))
    (fun p => (P.contDiff p).comp (by fun_prop))
    (fun u _ p t => by
      rw [hg₁, show (1 - u) * (t + 1) + u * (g t + 1) = (1 - u) * t + u * g t + 1 by ring,
        P.point_add_one])
    (fun u _ t => P.injective _) (fun p t => by simp) (fun p t => by simp [h]) hperm

/-- A time between the first and the last of increasing times lies in one of the intervals. -/
theorem exists_interval {m : ℕ} {τ : Fin (m + 1) → ℝ} {t : ℝ}
    (ht : t ∈ Ico (τ 0) (τ (Fin.last m))) :
    ∃ k : Fin m, t ∈ Ico (τ k.castSucc) (τ k.succ) := by
  induction m with
  | zero => exact absurd (ht.1.trans_lt ht.2) (lt_irrefl _)
  | succ m ih =>
    rcases lt_or_ge t (τ (Fin.last m).castSucc) with h | h
    · obtain ⟨k, hk⟩ := ih (τ := fun i => τ i.castSucc) ⟨ht.1, h⟩
      exact ⟨k.castSucc, hk⟩
    · exact ⟨Fin.last m, h, ht.2⟩

/-- A family of functions that vanish outside `(0, 1)` extends to the line so that one unit of
time permutes its members. -/
theorem exists_twistedExtension (σ : Equiv.Perm (Fin n)) {f : ℝ → Fin n → ℝ}
    (hf : ∀ p, ContDiff ℝ ∞ fun t => f t p)
    (hout : ∀ t, t ≤ 0 ∨ 1 ≤ t → ∀ p, f t p = 0) :
    ∃ Z : Fin n → ℝ → ℝ, (∀ p, ContDiff ℝ ∞ (Z p)) ∧
      (∀ p t, Z p (t + 1) = Z (σ p) t) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, Z p t = f t p := by
  refine ⟨fun p t => f (Int.fract t) ((σ ^ ⌊t⌋) p), fun p => ?_, fun p t => ?_, fun t ht p => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun s => ?_
    obtain ⟨m, hm⟩ : ∃ m : ℤ, s ∈ Ioo ((m : ℝ) - 1) (m + 1) :=
      ⟨⌊s⌋, by linarith [Int.floor_le s], Int.lt_floor_add_one s⟩
    have hd : ∀ (j : ℤ) (b : Fin n), ContDiff ℝ ∞ fun t : ℝ => f (t - j) b := fun j b =>
      (hf b).comp (contDiff_id.sub contDiff_const)
    refine ((hd (m - 1) ((σ ^ (m - 1)) p)).add (hd m ((σ ^ m) p))).contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hm.1 hm.2) fun t ht => ?_)
    rcases lt_or_ge t m with h | h
    · have : ⌊t⌋ = m - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
      simp [Int.fract, this, hout (t - m) (Or.inl (by linarith))]
    · have : ⌊t⌋ = m := Int.floor_eq_iff.2 ⟨h, ht.2⟩
      simp [Int.fract, this, hout (t - ((m : ℝ) - 1)) (Or.inr (by linarith))]
  · simp only [Int.floor_add_one, Int.fract_add_one, zpow_add_one, Equiv.Perm.mul_apply]
  · rcases ht.2.eq_or_lt with rfl | h
    · simp [hout 1 (Or.inr le_rfl), hout 0 (Or.inl le_rfl)]
    · simp [Int.fract, Int.floor_eq_zero_iff.2 ⟨ht.1, h⟩]

/-- Functions that between consecutive times are positive multiples of given levels. -/
theorem exists_levels (σ : Equiv.Perm (Fin n)) {m : ℕ} {τ : Fin (m + 1) → ℝ} (hτ : StrictMono τ)
    (h0 : τ 0 = 0) (h1 : τ (Fin.last m) = 1) (h : Fin m → Fin n → ℝ) :
    ∃ Z : Fin n → ℝ → ℝ, (∀ p, ContDiff ℝ ∞ (Z p)) ∧ (∀ p t, Z p (t + 1) = Z (σ p) t) ∧
      ∀ k, ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ), ∃ c : ℝ, 0 < c ∧ ∀ p, Z p t = c * h k p := by
  let b : Fin m → ℝ → ℝ := fun k t =>
    expNegInvGlue (t - τ k.castSucc) * expNegInvGlue (τ k.succ - t)
  have hb0 : ∀ k t, t ≤ τ k.castSucc ∨ τ k.succ ≤ t → b k t = 0 := fun k t h => by
    rcases h with h | h <;> simp [b, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)]
  obtain ⟨Z, hZ, hZ1, hZe⟩ := exists_twistedExtension σ (f := fun t p => ∑ k, b k t * h k p)
    (fun p => ContDiff.sum fun k _ =>
      ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
        (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))).mul contDiff_const)
    (fun t ht p => Finset.sum_eq_zero fun k _ => by
      rw [hb0 k t, zero_mul]
      rcases ht with ht | ht
      · exact Or.inl (ht.trans (h0 ▸ hτ.monotone (Fin.zero_le _)))
      · exact Or.inr (le_trans (h1 ▸ hτ.monotone (Fin.le_last _)) ht))
  refine ⟨Z, hZ, hZ1, fun k t ht => ⟨b k t, mul_pos (expNegInvGlue.pos_of_pos (sub_pos.2 ht.1))
    (expNegInvGlue.pos_of_pos (sub_pos.2 ht.2)), fun p => ?_⟩⟩
  rw [hZe t ⟨?_, ?_⟩, Finset.sum_eq_single k (fun l _ hl => ?_) (by simp)]
  · rw [hb0 l t, zero_mul]
    rcases hl.lt_or_gt with hl | hl
    · exact Or.inr ((hτ.monotone (Fin.succ_le_castSucc_iff.2 hl)).trans ht.1.le)
    · exact Or.inl (ht.2.le.trans (hτ.monotone (Fin.succ_le_castSucc_iff.2 hl)))
  · exact h0 ▸ (hτ.monotone (Fin.zero_le _)).trans ht.1.le
  · exact h1 ▸ ht.2.le.trans (hτ.monotone (Fin.le_last _))

/-- A smooth map of degree one that takes given increasing times in `[0, 1]`, and the open
intervals between them, to others. -/
theorem exists_timeChange {m : ℕ} {τ σ : Fin (m + 1) → ℝ} (hτ : StrictMono τ) (hσ : StrictMono σ)
    (hτ0 : τ 0 = 0) (hτ1 : τ (Fin.last m) = 1) (hσ0 : σ 0 = 0) (hσ1 : σ (Fin.last m) = 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, g (t + 1) = g t + 1) ∧ (∀ i, g (τ i) = σ i) ∧
      ∀ k : Fin m, ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ), g t ∈ Ioo (σ k.castSucc) (σ k.succ) := by
  let s : Fin m → ℝ → ℝ := fun k t =>
    smoothTransition ((t - τ k.castSucc) / (τ k.succ - τ k.castSucc))
  have hlen : ∀ k : Fin m, 0 < τ k.succ - τ k.castSucc := fun k =>
    sub_pos.2 (hτ (Fin.castSucc_lt_succ))
  have hs0 : ∀ k t, t ≤ τ k.castSucc → s k t = 0 := fun k t h =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (hlen k).le)
  have hs1 : ∀ k t, τ k.succ ≤ t → s k t = 1 := fun k t h =>
    smoothTransition.one_of_one_le ((one_le_div (hlen k)).2 (by linarith))
  have hsum : ∀ i : Fin (m + 1),
      (∑ k : Fin m, if k.castSucc < i then σ k.succ - σ k.castSucc else 0) = σ i := fun i => by
    induction i using Fin.induction with
    | zero => simp [hσ0]
    | succ i ih =>
      have hstep : ∀ k : Fin m, (if k.castSucc < i.succ then σ k.succ - σ k.castSucc else 0) =
          (if k.castSucc < i.castSucc then σ k.succ - σ k.castSucc else 0) +
            if k = i then σ k.succ - σ k.castSucc else 0 := fun k => by
        simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> first | omega | simp
      rw [Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_add_distrib, ih,
        Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
      ring
  let f : ℝ → ℝ := fun t => ∑ k : Fin m, (σ k.succ - σ k.castSucc) * s k t
  have hfτ : ∀ i, f (τ i) = σ i := fun i => by
    rw [← hsum i]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [hs1 k _ (hτ.monotone (Fin.castSucc_lt_iff_succ_le.1 h)), mul_one]
    · rw [hs0 k _ (hτ.monotone (not_lt.1 h)), mul_zero]
  have hf0 : ∀ t ≤ 0, f t = 0 := fun t ht => Finset.sum_eq_zero fun k _ => by
    rw [hs0 k t (ht.trans (hτ0 ▸ hτ.monotone (Fin.zero_le _))), mul_zero]
  have hf1 : ∀ t, 1 ≤ t → f t = 1 := fun t ht => by
    rw [← hσ1, ← hfτ (Fin.last m)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hs1 k t (le_trans (hτ.monotone (Fin.le_last _)) (hτ1.le.trans ht)),
      hs1 k _ (hτ.monotone (Fin.le_last _))]
  have hfd : ContDiff ℝ ∞ f := ContDiff.sum fun k _ => contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hg : ∀ (t : ℝ) (j : ℤ), t ∈ Icc (j : ℝ) (j + 1) →
      f (Int.fract t) + ⌊t⌋ = f (t - j) + j := fun t j ht => by
    rcases ht.2.eq_or_lt with h | h
    · have : ⌊t⌋ = j + 1 := by rw [h]; exact_mod_cast Int.floor_intCast (R := ℝ) (j + 1)
      rw [Int.fract, this]
      push_cast
      rw [hf0 (t - (j + 1)) (by linarith), hf1 (t - j) (by linarith)]
      ring
    · rw [Int.fract, Int.floor_eq_iff.2 ⟨ht.1, h⟩]
  refine ⟨fun t => f (Int.fract t) + ⌊t⌋, ?_, fun t => by simp; ring, fun i => ?_,
    fun k t ht => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    obtain ⟨j, hj⟩ : ∃ j : ℤ, t ∈ Ioo ((j : ℝ) - 1) (j + 1) :=
      ⟨⌊t⌋, by linarith [Int.floor_le t], Int.lt_floor_add_one t⟩
    refine ((((hfd.comp (contDiff_id.sub (contDiff_const (c := (j : ℝ) - 1)))).add
      (hfd.comp (contDiff_id.sub (contDiff_const (c := (j : ℝ)))))).add
        (contDiff_const (c := (j : ℝ) - 1))).contDiffAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hj.1 hj.2) fun x hx => ?_)
    simp only [Function.comp_apply, id]
    rcases le_total x j with h | h
    · rw [hg x (j - 1) ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩,
        hf0 (x - j) (by linarith)]
      push_cast; ring_nf
    · rw [hg x j ⟨h, hx.2.le⟩, hf1 (x - ((j : ℝ) - 1)) (by linarith)]
      ring
  · beta_reduce
    rw [hg (τ i) 0 ⟨?_, ?_⟩]
    · simpa using hfτ i
    · simpa [hτ0] using hτ.monotone (Fin.zero_le i)
    · simpa [hτ1] using hτ.monotone (Fin.le_last i)
  · have hlo := (hτ0 ▸ hτ.monotone (Fin.zero_le k.castSucc) : (0 : ℝ) ≤ τ k.castSucc)
    have hhi := (hτ1 ▸ hτ.monotone (Fin.le_last k.succ) : τ k.succ ≤ 1)
    beta_reduce
    rw [hg t 0 ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩]
    simp only [Int.cast_zero, sub_zero, add_zero]
    have hsk : s k t ∈ Ioo (0 : ℝ) 1 :=
      ⟨smoothTransition.pos_of_pos (div_pos (sub_pos.2 ht.1) (hlen k)),
        smoothTransition.lt_one_of_lt_one ((div_lt_one (hlen k)).2 (by linarith [ht.2]))⟩
    have hrest : f t = σ k.castSucc + (σ k.succ - σ k.castSucc) * s k t := by
      have hstep : ∀ l : Fin m, (σ l.succ - σ l.castSucc) * s l t =
          (if l.castSucc < k.castSucc then σ l.succ - σ l.castSucc else 0) +
            if l = k then (σ l.succ - σ l.castSucc) * s l t else 0 := fun l => by
        rcases lt_trichotomy l k with h | rfl | h
        · rw [hs1 l t ((hτ.monotone (Fin.succ_le_castSucc_iff.2 h)).trans ht.1.le), mul_one,
            if_pos (Fin.castSucc_lt_castSucc_iff.2 h), if_neg h.ne, add_zero]
        · rw [if_neg (lt_irrefl _), if_pos rfl, zero_add]
        · rw [hs0 l t (ht.2.le.trans (hτ.monotone (Fin.succ_le_castSucc_iff.2 h))), mul_zero,
            if_neg fun e => (Fin.castSucc_lt_castSucc_iff.1 e).not_gt h, if_neg h.ne', add_zero]
      simp only [f]
      rw [Finset.sum_congr rfl fun l _ => hstep l, Finset.sum_add_distrib, hsum,
        Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _)]
    have hpos : 0 < σ k.succ - σ k.castSucc := sub_pos.2 (hσ Fin.castSucc_lt_succ)
    rw [hrest]
    constructor <;> nlinarith [hsk.1, hsk.2]

/-- Between consecutive times the levels order the points that share the first coordinate, and
at those times no two points share it. -/
def HasLevels (P : StrandSystem n) {m : ℕ} (τ : Fin (m + 1) → ℝ) (h : Fin m → Fin n → ℝ) :
    Prop :=
  (∀ i, Injective fun p => (P.point p (τ i)).1) ∧
    ∀ k, ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ), ∀ p q, p ≠ q →
      (P.point p t).1 = (P.point q t).1 →
        0 < ((P.point p t).2 - (P.point q t).2) * (h k p - h k q)

/-- A property of pairs of points that holds over one unit of time holds always. -/
theorem forall_of_unit {σ : Equiv.Perm (Fin n)} {F : ℝ → Fin n → Fin n → Prop}
    (hF : ∀ (t : ℝ) (k : ℤ) p q, F t ((σ ^ k) p) ((σ ^ k) q) → F (t + k) p q)
    (h : ∀ t ∈ Ico (0 : ℝ) 1, ∀ p q, p ≠ q → F t p q) (t : ℝ) (p q : Fin n) (hpq : p ≠ q) :
    F t p q := by
  have := hF (Int.fract t) ⌊t⌋ p q
    (h _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _ _ ((σ ^ ⌊t⌋).injective.ne hpq))
  rwa [Int.fract_add_floor] at this

/-- Systems with the same levels and the same orders at the same times give isotopic links. -/
theorem isIsotopic_of_levels_eq_times (P Q : StrandSystem n) (hperm : Q.perm = P.perm) {m : ℕ}
    {τ : Fin (m + 1) → ℝ} (hτ : StrictMono τ) (h0 : τ 0 = 0) (h1 : τ (Fin.last m) = 1)
    {h : Fin m → Fin n → ℝ} (hh : ∀ k, Injective (h k)) (hP : P.HasLevels τ h)
    (hQ : Q.HasLevels τ h)
    (hord : ∀ i p q, (P.point p (τ i)).1 < (P.point q (τ i)).1 →
      (Q.point p (τ i)).1 < (Q.point q (τ i)).1) :
    P.toLink.IsIsotopic Q.toLink := by
  obtain ⟨Z, hZ, hZ1, hZk⟩ := exists_levels P.perm hτ h0 h1 h
  have hZint : ∀ (t : ℝ) (k : ℤ) p, Z p (t + k) = Z ((P.perm ^ k) p) t := fun t k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro p
      push_cast at ih ⊢
      rw [← add_assoc, hZ1, zpow_add_one, Equiv.Perm.mul_apply, ← ih]
    | pred k ih =>
      intro p
      push_cast at ih ⊢
      have h' := hZ1 (P.perm.symm p) (t + (-(k : ℝ) - 1))
      rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, Equiv.apply_symm_apply, ih] at h'
      rw [← h', zpow_sub_one, Equiv.Perm.mul_apply]
      rfl
  have key : ∀ R : StrandSystem n, R.perm = P.perm → R.HasLevels τ h → ∀ t p q, p ≠ q →
      (R.point p t).1 = (R.point q t).1 →
        0 < ((R.point p t).2 - (R.point q t).2) * (Z p t - Z q t) := by
    intro R hR hl
    refine forall_of_unit (σ := P.perm) (fun t k p q hpq e => ?_) fun t ht p q hpq e => ?_
    · rw [R.point_add_intCast, R.point_add_intCast, hR] at e
      simpa only [R.point_add_intCast, hZint, hR] using hpq e
    · obtain ⟨k, hk⟩ := exists_interval (by rwa [h0, h1] : t ∈ Ico (τ 0) (τ (Fin.last m)))
      rcases hk.1.eq_or_lt with rfl | hlt
      · exact absurd (hl.1 _ e) hpq
      obtain ⟨c, hc, hcZ⟩ := hZk k t ⟨hlt, hk.2⟩
      have := mul_pos hc (hl.2 k t ⟨hlt, hk.2⟩ p q hpq e)
      rw [hcZ, hcZ]
      linarith
  have hinj : ∀ R : StrandSystem n, R.perm = P.perm → R.HasLevels τ h → ∀ t,
      Injective fun p => ((R.point p t).1, Z p t) := fun R hR hl t p q e => by
    simp only [Prod.mk.injEq] at e
    by_contra hne
    simpa [e.2] using key R hR hl t p q hne e.1
  let P' : StrandSystem n :=
    { perm := P.perm
      point := fun p t => ((P.point p t).1, Z p t)
      contDiff := fun p => (P.contDiff p).fst.prodMk (hZ p)
      point_add_one := fun p t => by simp [P.point_add_one, hZ1]
      injective := hinj P rfl hP }
  let Q' : StrandSystem n :=
    { perm := Q.perm
      point := fun p t => ((Q.point p t).1, Z p t)
      contDiff := fun p => (Q.contDiff p).fst.prodMk (hZ p)
      point_add_one := fun p t => by simp [Q.point_add_one, hZ1, hperm]
      injective := hinj Q hperm hQ }
  refine ((isIsotopic_of_fst_eq P P' rfl (fun _ _ => rfl) (key P rfl hP)).trans
    (isIsotopic_of_snd_eq P' Q' hperm (fun _ _ => rfl) ?_)).trans
    (isIsotopic_of_fst_eq Q Q' rfl (fun _ _ => rfl) (key Q hperm hQ)).symm
  refine forall_of_unit (σ := P.perm) (fun t k p q hpq e => ?_) fun t ht p q hpq e => ?_
  · change Z p (t + k) = Z q (t + k) at e
    rw [hZint, hZint] at e
    change 0 < ((P.point p (t + k)).1 - (P.point q (t + k)).1) *
      ((Q.point p (t + k)).1 - (Q.point q (t + k)).1)
    rw [P.point_add_intCast, P.point_add_intCast, Q.point_add_intCast, Q.point_add_intCast, hperm]
    exact hpq e
  · obtain ⟨k, hk⟩ := exists_interval (by rwa [h0, h1] : t ∈ Ico (τ 0) (τ (Fin.last m)))
    rcases hk.1.eq_or_lt with rfl | hlt
    · rcases lt_or_gt_of_ne ((hP.1 k.castSucc).ne hpq) with hl | hl
      · exact mul_pos_of_neg_of_neg (sub_neg.2 hl) (sub_neg.2 (hord _ _ _ hl))
      · exact mul_pos (sub_pos.2 hl) (sub_pos.2 (hord _ _ _ hl))
    obtain ⟨c, hc, hcZ⟩ := hZk k t ⟨hlt, hk.2⟩
    change Z p t = Z q t at e
    rw [hcZ, hcZ] at e
    exact absurd (hh k (mul_left_cancel₀ hc.ne' e)) hpq

/-- Systems with the same levels and the same orders at corresponding times give isotopic
links. -/
theorem isIsotopic_of_levels (P Q : StrandSystem n) (hperm : Q.perm = P.perm) {m : ℕ}
    {τ σ : Fin (m + 1) → ℝ} (hτ : StrictMono τ) (hσ : StrictMono σ) (hτ0 : τ 0 = 0)
    (hτ1 : τ (Fin.last m) = 1) (hσ0 : σ 0 = 0) (hσ1 : σ (Fin.last m) = 1)
    {h : Fin m → Fin n → ℝ} (hh : ∀ k, Injective (h k)) (hP : P.HasLevels τ h)
    (hQ : Q.HasLevels σ h)
    (hord : ∀ i p q, (P.point p (τ i)).1 < (P.point q (τ i)).1 →
      (Q.point p (σ i)).1 < (Q.point q (σ i)).1) :
    P.toLink.IsIsotopic Q.toLink := by
  obtain ⟨g, hg, hg1, hgτ, hgk⟩ := exists_timeChange hτ hσ hτ0 hτ1 hσ0 hσ1
  let R : StrandSystem n :=
    { perm := Q.perm
      point := fun p t => Q.point p (g t)
      contDiff := fun p => (Q.contDiff p).comp hg
      point_add_one := fun p t => by simp [hg1, Q.point_add_one]
      injective := fun t => Q.injective _ }
  refine (isIsotopic_of_levels_eq_times P R hperm hτ hτ0 hτ1 hh hP
    ⟨fun i => ?_, fun k t ht => ?_⟩ fun i p q hlt => ?_).trans
    (isIsotopic_reparam Q R rfl hg hg1 fun _ _ => rfl).symm
  · show Injective fun p => (Q.point p (g (τ i))).1
    rw [hgτ]
    exact hQ.1 i
  · exact hQ.2 k _ (hgk k t ht)
  · show (Q.point p (g (τ i))).1 < (Q.point q (g (τ i))).1
    rw [hgτ]
    exact hord i p q hlt

end Canon.StrandSystem
