import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagCount
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The signed count of the faces above a face

When the faces above each face are exact with the top cycle as augmentation, their incidences give
from the face on an exact sequence ending in the integers. Hence the signed count of the faces from
a face on is the sign of the top degree, and for simplices of an odd-dimensional manifold the
signed counts of the flags at a face are the sign of its dimension and its opposite.

## Main results

* `Canon.IsExactAbove.sum_neg_one_pow_deg_eq`
* `Canon.IsExactAbove.sum_first_eq_neg_one_pow`, `Canon.EndingFlag.sum_last_eq_neg_one_pow`
-/

noncomputable section

open Finset Module

namespace Canon

open scoped Classical

variable {σ : Type*} [Fintype σ]

theorem finrank_range_add_finrank_ker_int {α β : Type*} [Fintype α]
    (f : (α → ℤ) →ₗ[ℤ] (β → ℤ)) :
    (finrank ℤ (LinearMap.range f) : ℤ) + finrank ℤ (LinearMap.ker f) = Fintype.card α := by
  rw [← f.quotKerEquivRange.finrank_eq, ← Nat.cast_add, Submodule.finrank_quotient_add_finrank,
    finrank_fintype_fun_eq_card]

namespace IsExactAbove

variable {lt : σ → σ → Prop} {deg : σ → ℕ} {m : ℕ} {d : σ → σ → ℤ} {o : σ → ℤ}

theorem exists_top (h : IsExactAbove lt deg m d o) (s : σ) :
    ∃ t, (t = s ∨ lt s t) ∧ deg t = m := by
  induction hn : m - deg s generalizing s with
  | zero => exact ⟨s, .inl rfl, by have := h.deg_le s; omega⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := h.exists_incidence (s := s) (by omega)
    obtain ⟨u, hu, hum⟩ := ih t (by have := h.deg_of_incidence ht; omega)
    exact ⟨u, .inr (hu.elim (fun e => e ▸ h.lt_of_incidence ht)
      (h.trans (h.lt_of_incidence ht))), hum⟩

/-- The signed count of the faces from a face on is the sign of the top degree. -/
theorem sum_neg_one_pow_deg_eq (h : IsExactAbove lt deg m d o) (s : σ) :
    ∑ t ∈ univ.filter (fun t => t = s ∨ lt s t), (-1 : ℤ) ^ deg t = (-1 : ℤ) ^ m := by
  let P : ℕ → Type _ := fun j => {t : σ // (t = s ∨ lt s t) ∧ deg t = j}
  let δ : ∀ j, (P j → ℤ) →ₗ[ℤ] (P (j + 1) → ℤ) := fun j =>
    (Matrix.of fun (t : P (j + 1)) (q : P j) => d q.1 t.1).mulVecLin
  let ε : (P m → ℤ) →ₗ[ℤ] (Unit → ℤ) :=
    (Matrix.of fun (_ : Unit) (t : P m) => o t.1).mulVecLin
  let ext : ∀ j, (P j → ℤ) → σ → ℤ := fun j e t =>
    if ht : (t = s ∨ lt s t) ∧ deg t = j then e ⟨t, ht⟩ else 0
  have hsum : ∀ j (e : P j → ℤ) (G : σ → ℤ),
      ∑ t, ext j e t * G t = ∑ t : P j, e t * G t.1 := fun j e G => by
    refine Eq.trans ?_ ((sum_subtype (univ.filter fun t => (t = s ∨ lt s t) ∧ deg t = j)
      (by simp) fun t => ext j e t * G t).trans (sum_congr rfl fun t _ => ?_))
    · exact (sum_filter_of_ne fun t _ h0 => by
        by_contra hn
        exact h0 (by simp only [ext, dif_neg hn, zero_mul])).symm
    · simp only [ext, dif_pos t.2]
  -- the images of one degree are the cycles of the next
  have hker : ∀ j (c : P j → ℤ), deg s < j → δ j c = 0 → (j = m → ∑ r : P j, c r * o r.1 = 0) →
      ∃ e : P (j - 1) → ℤ, ∀ r : P j, c r = ∑ q : P (j - 1), d q.1 r.1 * e q := by
    intro j c hj h0 hε
    obtain ⟨e, he, hec⟩ := h.exact s j (ext j c) (fun r hr => by
        have hr' : (r = s ∨ lt s r) ∧ deg r = j :=
          by_contra fun hn => hr (by simp only [ext, dif_neg hn])
        exact ⟨hr'.1.resolve_left fun e => by rw [e] at hr'; omega, hr'.2⟩)
      (fun t => by
        rw [hsum j c fun r => d r t]
        by_cases ht : (t = s ∨ lt s t) ∧ deg t = j + 1
        · have := congrFun h0 ⟨t, ht⟩
          simpa [δ, Matrix.mulVec, dotProduct, mul_comm] using this
        · refine sum_eq_zero fun r _ => ?_
          by_contra hne
          have hd := right_ne_zero_of_mul hne
          exact ht ⟨.inr (r.2.1.elim (fun e => e ▸ h.lt_of_incidence hd)
            fun hl => h.trans hl (h.lt_of_incidence hd)), by rw [h.deg_of_incidence hd, r.2.2]⟩)
      (by
        rw [hsum j c o]
        by_cases hm : j = m
        · exact hε hm
        · exact sum_eq_zero fun r _ => by
            rw [show o r.1 = 0 from by_contra fun ho => hm (r.2.2 ▸ h.deg_of_top ho), mul_zero])
    refine ⟨fun q => e q.1, fun r => ?_⟩
    have hr := hec r.1
    simp only [ext, dif_pos r.2] at hr
    rw [hr]
    have he' : ∀ q, ¬((q = s ∨ lt s q) ∧ deg q = j - 1) → e q * d q r.1 = 0 := fun q hq => by
      by_contra hne
      obtain ⟨h1, h2⟩ := he q (left_ne_zero_of_mul hne)
      exact hq ⟨h1, by omega⟩
    refine Eq.trans ?_ ((sum_subtype (univ.filter fun q => (q = s ∨ lt s q) ∧ deg q = j - 1)
      (by simp) fun q => e q * d q r.1).trans (sum_congr rfl fun q _ => mul_comm _ _))
    exact (sum_filter_of_ne fun q _ h0 => by_contra fun hn => h0 (he' q hn)).symm
  have hcomp : ∀ j (e : P j → ℤ), δ (j + 1) (δ j e) = 0 := fun j e => funext fun u => by
    have hz : ∀ q : P j, ∑ t : P (j + 1), d q.1 t.1 * d t.1 u.1 = 0 := fun q => by
      rw [← h.incidence_mul q.1 u.1, ← sum_subtype (univ.filter fun t =>
        (t = s ∨ lt s t) ∧ deg t = j + 1) (by simp) fun t => d q.1 t * d t u.1]
      refine sum_filter_of_ne fun t _ h0 => ⟨?_, ?_⟩
      · exact .inr (q.2.1.elim (fun e => e ▸ h.lt_of_incidence (left_ne_zero_of_mul h0))
          fun hl => h.trans hl (h.lt_of_incidence (left_ne_zero_of_mul h0)))
      · rw [h.deg_of_incidence (left_ne_zero_of_mul h0), q.2.2]
    simp only [δ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_sum,
      Pi.zero_apply]
    rw [sum_comm]
    refine sum_eq_zero fun q _ => ?_
    calc _ = e q * ∑ t : P (j + 1), d q.1 t.1 * d t.1 u.1 := by
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
      _ = 0 := by rw [hz q, mul_zero]
  have hεδ : ∀ j (hj : j + 1 = m) (e : P j → ℤ), ε (hj ▸ δ j e) = 0 := by
    rintro j rfl e
    funext u
    have hz : ∀ q : P j, ∑ t : P (j + 1), d q.1 t.1 * o t.1 = 0 := fun q => by
      rw [← h.incidence_cycle q.1, ← sum_subtype (univ.filter fun t =>
        (t = s ∨ lt s t) ∧ deg t = j + 1) (by simp) fun t => d q.1 t * o t]
      refine sum_filter_of_ne fun t _ h0 => ⟨?_, ?_⟩
      · exact .inr (q.2.1.elim (fun e => e ▸ h.lt_of_incidence (left_ne_zero_of_mul h0))
          fun hl => h.trans hl (h.lt_of_incidence (left_ne_zero_of_mul h0)))
      · rw [h.deg_of_incidence (left_ne_zero_of_mul h0), q.2.2]
    simp only [ε, δ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_sum,
      Pi.zero_apply]
    rw [sum_comm]
    refine sum_eq_zero fun q _ => ?_
    calc _ = e q * ∑ t : P (j + 1), d q.1 t.1 * o t.1 := by
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
      _ = 0 := by rw [hz q, mul_zero]
  -- ranks
  let R : ℕ → ℤ := fun j => finrank ℤ (LinearMap.range (δ j))
  have hn : ∀ j, R j + finrank ℤ (LinearMap.ker (δ j)) = Fintype.card (P j) := fun j =>
    finrank_range_add_finrank_ker_int (δ j)
  have hone : Fintype.card (P (deg s)) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨s, .inl rfl, rfl⟩, fun t => Subtype.ext
      (t.2.1.resolve_right fun hl => (h.deg_lt hl).ne t.2.2.symm)⟩
  have hbot : deg s < m → R (deg s) = 1 := fun hs => by
    have hk0 : finrank ℤ (LinearMap.ker (δ (deg s))) = 0 := by
      rw [LinearMap.ker_eq_bot.2, finrank_bot]
      intro a b hab
      obtain ⟨t, ht⟩ := h.exists_incidence hs
      obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hone
      funext q
      rw [hx q]
      have hu : (Finset.univ : Finset (P (deg s))) = {x} := by ext y; simp [hx y]
      have := congrFun hab ⟨t, .inr (h.lt_of_incidence ht), h.deg_of_incidence ht⟩
      simp only [δ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, hu,
        sum_singleton] at this
      refine mul_left_cancel₀ ?_ this
      rwa [show x.1 = s by rw [← hx ⟨s, .inl rfl, rfl⟩]]
    have hns := hn (deg s)
    rw [hone, hk0, Nat.cast_zero, add_zero, Nat.cast_one] at hns
    exact hns
  have hmid : ∀ j, deg s ≤ j → j + 1 < m →
      LinearMap.ker (δ (j + 1)) = LinearMap.range (δ j) := fun j hj hjm => by
    refine le_antisymm (fun c hc => ?_) (by rintro _ ⟨e, rfl⟩; exact hcomp j e)
    obtain ⟨e, he⟩ := hker (j + 1) c (by omega) hc fun e => absurd e (by omega)
    exact ⟨e, funext fun r => by
      simp [δ, Matrix.mulVec, dotProduct, he r]⟩
  have hcard : ∀ j, deg s ≤ j → j + 1 < m → (Fintype.card (P (j + 1)) : ℤ) = R j + R (j + 1) :=
    fun j hj hjm => by
      rw [← hn (j + 1), hmid j hj hjm]
      ring
  have hεr : (finrank ℤ (LinearMap.range ε) : ℤ) = 1 := by
    rw [LinearMap.range_eq_top.2, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_unit,
      Nat.cast_one]
    intro c
    obtain ⟨t, ht, htm⟩ := h.exists_top s
    refine ⟨Pi.single ⟨t, ht, htm⟩ (c () * o t), funext fun u => ?_⟩
    simp only [ε, Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
      Matrix.of_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [mul_comm, mul_assoc, Int.isUnit_mul_self (h.isUnit_top htm), mul_one]
  have htop : ∀ j, deg s ≤ j → j + 1 = m → (Fintype.card (P (j + 1)) : ℤ) = R j + 1 := by
    rintro j hj rfl
    have hk : LinearMap.ker ε = LinearMap.range (δ j) := by
      refine le_antisymm (fun c hc => ?_) (by rintro _ ⟨e, rfl⟩; exact hεδ j rfl e)
      obtain ⟨e, he⟩ := hker (j + 1) c (by omega)
        (funext fun r => absurd (h.deg_le r.1) (by rw [r.2.2]; omega)) fun _ => by
          simpa [ε, Matrix.mulVec, dotProduct, mul_comm] using congrFun hc ()
      exact ⟨e, funext fun r => by
        simp [δ, Matrix.mulVec, dotProduct, he r]⟩
    rw [← finrank_range_add_finrank_ker_int ε, hεr, hk]
    ring
  have hsplit : ∑ t ∈ univ.filter (fun t => t = s ∨ lt s t), (-1 : ℤ) ^ deg t =
      ∑ j ∈ Finset.Icc (deg s) m, (-1 : ℤ) ^ j * (Fintype.card (P j) : ℤ) := by
    rw [← sum_fiberwise_of_maps_to (g := deg) (t := Finset.Icc (deg s) m) fun t ht => by
      rcases (mem_filter.1 ht).2 with rfl | hl
      · exact Finset.mem_Icc.2 ⟨le_rfl, h.deg_le _⟩
      · exact Finset.mem_Icc.2 ⟨(h.deg_lt hl).le, h.deg_le _⟩]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl (g := fun _ => (-1 : ℤ) ^ j) fun t ht => by rw [(mem_filter.1 ht).2],
      sum_const, filter_filter, nsmul_eq_mul, mul_comm, Fintype.card_subtype]
  rw [hsplit]
  rcases (h.deg_le s).eq_or_lt with e | hs
  · rw [e, Finset.Icc_self, sum_singleton, ← e, hone, Nat.cast_one, mul_one]
  -- the partial sums telescope
  have htel : ∀ j, deg s ≤ j → j < m →
      ∑ i ∈ Finset.Icc (deg s) j, (-1 : ℤ) ^ i * (Fintype.card (P i) : ℤ) = (-1) ^ j * R j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rw [Finset.Icc_self, sum_singleton, hone, hbot hs, Nat.cast_one]
    | succ j hj ih =>
      intro hjm
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), hcard j hj hjm, pow_succ]
      ring
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_Icc_succ_top (by omega), htel j (by omega) (by omega), htop j (by omega) rfl,
    pow_succ]
  ring

variable {q : σ → Prop}

/-- In an odd top degree the flags starting at a face count to minus the sign of its degree. -/
theorem sum_first_eq_neg_one_pow (h : IsExactAbove lt deg m d o) (hm : Odd m)
    (hq : ∀ {r s}, q r → lt r s → q s) {r : σ} (hr : q r) :
    ∑ f ∈ univ.filter (fun f : EndingFlag lt q m => f.first = r), (-1 : ℤ) ^ f.deg =
      -(-1 : ℤ) ^ deg r := by
  have : IsTrans σ lt := ⟨fun _ _ _ => h.trans⟩
  refine EndingFlag.sum_first_eq (ht := deg) (fun a b (hl : lt a b) => h.deg_lt hl) h.deg_le hq
    (c := fun r => -(-1 : ℤ) ^ deg r) (fun s => ?_) hr
  have h1 := h.sum_neg_one_pow_deg_eq s
  have hs : s ∉ univ.filter (lt s ·) := by simpa using fun hl => (h.deg_lt hl).ne rfl
  rw [show univ.filter (fun t => t = s ∨ lt s t) = insert s (univ.filter (lt s ·)) by
    ext; simp, sum_insert hs, hm.neg_one_pow] at h1
  simp only [sum_neg_distrib]
  linarith

end IsExactAbove

/-- The flags ending at a simplex count to the sign of its dimension. -/
theorem EndingFlag.sum_last_eq_neg_one_pow {V : Type*} [DecidableEq V] {face : σ → Finset V}
    {dim : σ → ℕ} {m : ℕ} {q : σ → Prop} (hinj : Function.Injective face)
    (hcard : ∀ s, (face s).card = dim s + 1)
    (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A) (hm : ∀ s, dim s ≤ m)
    {r : σ} (hr : q r) :
    ∑ f ∈ univ.filter (fun f : EndingFlag (fun r s => face r ⊂ face s) q m => f.last = r),
      (-1 : ℤ) ^ f.deg = (-1 : ℤ) ^ dim r := by
  refine EndingFlag.sum_last_eq (fun r s hrs => ?_) hm (c := fun r => (-1 : ℤ) ^ dim r)
    (fun s => ?_) hr
  · have := Finset.card_lt_card hrs
    rw [hcard, hcard] at this
    omega
  · have hs : s ∉ univ.filter (fun t => face t ⊂ face s) := by simp
    have h1 := sum_powerset_neg_one_pow_card (x := face s)
    have hne : (face s).Nonempty := card_pos.1 (by rw [hcard]; omega)
    rw [if_neg hne.ne_empty, ← insert_erase (empty_mem_powerset (face s)),
      sum_insert (notMem_erase _ _), card_empty, pow_zero] at h1
    have h2 : ∑ t ∈ insert s (univ.filter fun t => face t ⊂ face s), (-1 : ℤ) ^ dim t =
        -∑ A ∈ (face s).powerset.erase ∅, (-1 : ℤ) ^ A.card := by
      rw [← sum_neg_distrib]
      refine sum_bij (fun t _ => face t) (fun t ht => ?_) (fun t _ t' _ e => hinj e)
        (fun A hA => ?_) fun t _ => by rw [hcard, pow_succ]; ring
      · rw [mem_erase, mem_powerset]
        refine ⟨(card_pos.1 (by rw [hcard]; omega) : (face t).Nonempty).ne_empty, ?_⟩
        rcases mem_insert.1 ht with rfl | h
        · exact subset_rfl
        · exact (mem_filter.1 h).2.1
      · rw [mem_erase, mem_powerset] at hA
        obtain ⟨t, rfl⟩ := hdown s A hA.2 (nonempty_iff_ne_empty.2 hA.1)
        refine ⟨t, ?_, rfl⟩
        rcases hA.2.eq_or_ssubset with e | e
        · exact mem_insert.2 (.inl (hinj e))
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, e⟩)
    rw [sum_insert hs] at h2
    have h3 : (-1 : ℤ) ^ dim s +
        ∑ t ∈ univ.filter (fun t => face t ⊂ face s), (-1 : ℤ) ^ dim t = 1 := by linarith
    convert h3

end Canon

end
