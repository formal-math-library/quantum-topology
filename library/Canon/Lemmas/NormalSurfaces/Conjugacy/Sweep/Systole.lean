/-
The curves of least weighted crossing between two states.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Systoles between two markings

Between two states `a` and `b` the crossings with their families are added with the weights
`2 ^ (t - k)` and `2 ^ k`.  In each piece a curve least for these weights is taken; the balls of
the tuple around these curves cross boundedly for neighbouring `k`, are short in `a` at `k = 0`
and short in `b` at `k = t`.

## Main results

* `Toolkit.exists_sweep`: the balls.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces.Conjugacy

/-- Neighbouring weights of the sweep differ by a factor two at most. -/
private theorem sweepWeight_le_two (t k x y : ℕ) :
    2 ^ (t - k) * x + 2 ^ k * y ≤ 2 * (2 ^ (t - (k + 1)) * x + 2 ^ (k + 1) * y) ∧
      2 ^ (t - (k + 1)) * x + 2 ^ (k + 1) * y ≤ 2 * (2 ^ (t - k) * x + 2 ^ k * y) := by
  have e1 : 2 ^ (t - k) ≤ 2 * 2 ^ (t - (k + 1)) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ (t - (k + 1)) ≤ 2 ^ (t - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 := Nat.mul_le_mul_right x e1
  have h2 := Nat.mul_le_mul_right x e2
  rw [pow_succ' 2 k]
  constructor <;> nlinarith [Nat.zero_le (2 ^ k * y), Nat.zero_le (2 ^ (t - k) * x)]

namespace Toolkit

variable {A Γ : Type*} [Group A] [MulAction A Γ] [DecidableEq Γ] {H : ℕ} {f : ℕ → ℕ}
  (T : Toolkit A Γ H f) {r : ℕ} {φ : Fin r → A} {C : Finset Γ} {N : ℕ} {a b : A}

include T

/-- A weight which the tuple moves by a factor is, in a ball around least curves, within the
square of its powers of the least in the piece. -/
theorem ball_le_of_least (hC : T.IsSystem φ C) {P : Finset Γ} {L : Γ → ℕ} {K : ℕ} (hK : 1 ≤ K)
    (hL : ∀ i c, L (φ i • c) ≤ K * L c ∧ L ((φ i)⁻¹ • c) ≤ K * L c)
    (hP : ∀ p ∈ P, T.Off C p ∧ ∀ e, T.Linked C p e → L p ≤ L e) (j : ℕ) {p : Γ}
    (hp : p ∈ orbitBall φ P j) :
    T.Off C p ∧ ∀ e, T.Linked C p e → L p ≤ K ^ (2 * j) * L e := by
  refine orbitBall_induction (R := fun j p => T.Off C p ∧
    ∀ e, T.Linked C p e → L p ≤ K ^ (2 * j) * L e) (fun p hp => ?_) (fun j p hp => ?_)
    (fun j i p hp => ⟨?_, ?_⟩) j hp
  · exact ⟨(hP p hp).1, fun e he => by simpa using (hP p hp).2 e he⟩
  · exact ⟨hp.1, fun e he => (hp.2 e he).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK (by omega)))⟩
  · refine ⟨(T.off_smul hC i hp.1).1, fun e he => ?_⟩
    have he' := (T.linked_smul hC i he).2
    rw [inv_smul_smul] at he'
    calc L (φ i • p) ≤ K * L p := (hL i p).1
      _ ≤ K * (K ^ (2 * j) * (K * L e)) := Nat.mul_le_mul_left _
          ((hp.2 _ he').trans (Nat.mul_le_mul_left _ (hL i e).2))
      _ = K ^ (2 * (j + 1)) * L e := by ring
  · refine ⟨(T.off_smul hC i hp.1).2, fun e he => ?_⟩
    have he' := (T.linked_smul hC i he).1
    rw [smul_inv_smul] at he'
    calc L ((φ i)⁻¹ • p) ≤ K * L p := (hL i p).2
      _ ≤ K * (K ^ (2 * j) * (K * L e)) := Nat.mul_le_mul_left _
          ((hp.2 _ he').trans (Nat.mul_le_mul_left _ (hL i e).1))
      _ = K ^ (2 * (j + 1)) * L e := by ring

/-- Curves of a ball around short curves are short. -/
theorem ball_len_le (ha : T.IsState φ N C a) (hN : 1 ≤ N) {P : Finset Γ} {B : ℕ}
    (hP : ∀ p ∈ P, T.len a p ≤ B) (j : ℕ) {p : Γ} (hp : p ∈ orbitBall φ P j) :
    T.len a p ≤ N ^ j * B := by
  refine orbitBall_induction (R := fun j p => T.len a p ≤ N ^ j * B) (fun p hp => ?_)
    (fun j p hp => hp.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN (by omega))))
    (fun j i p hp => ?_) j hp
  · simpa using hP p hp
  · rw [pow_succ', mul_assoc]
    exact ⟨(T.len_smul_le ha i p).trans (Nat.mul_le_mul_left _ hp),
      (T.len_inv_smul_le ha i p).trans (Nat.mul_le_mul_left _ hp)⟩

/-- The curve of least weighted crossing at an end of the sweep, where the weight of one family
is large, is short in that marking as a short curve of its piece is. -/
private theorem len_le_of_least_end (m : A) {x e : Γ} {s u v : ℕ} {N : ℕ} (hH : H ≤ N)
    (hmin : 2 ^ s * T.weight (T.family m) x + u ≤ 2 ^ s * T.weight (T.family m) e + v)
    (hv : v < 2 ^ s) (he : T.len m e ≤ f N) : T.len m x ≤ f^[4] N := by
  have hfH : f H ≤ f^[1] N := T.f_le_iterate hH
  have hWle : T.weight (T.family m) x ≤ T.weight (T.family m) e := by
    by_contra hlt
    have := Nat.mul_le_mul_left (2 ^ s) (Nat.lt_iff_add_one_le.1 (not_le.1 hlt))
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  calc T.len m x ≤ f H * T.weight (T.family m) x := T.len_le_weight m _
    _ ≤ f H * (f H * T.len m e) := Nat.mul_le_mul_left _ (hWle.trans (T.weight_le m _))
    _ ≤ f H * (f H * f N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
    _ ≤ f^[4] N := (T.mul_le hfH (T.mul_le (l := 1) hfH le_rfl)).trans
        (T.iterate_le_iterate (by omega) le_rfl)

/-- Two curves within a factor of the least of a weighted crossing with two families in their
pieces cross little. -/
private theorem inter_le_of_near_least (hH : H ≤ N) {u v R : ℕ} {p q : Γ} (hC : T.IsMulti C)
    (hu : 0 < u) (hp : T.Off C p) (hq : T.Off C q)
    (hpl : ∀ e, T.Linked C p e → u * T.weight (T.family a) p + v * T.weight (T.family b) p ≤
      R * (u * T.weight (T.family a) e + v * T.weight (T.family b) e))
    (hql : ∀ e, T.Linked C q e → u * T.weight (T.family a) q + v * T.weight (T.family b) q ≤
      R * (u * T.weight (T.family a) e + v * T.weight (T.family b) e))
    (hR : R ≤ f^[5] N) : T.inter p q ≤ f^[6] N := by
  classical
  by_cases h0 : T.inter p q = 0
  · rw [h0]; exact Nat.zero_le _
  have hpq := T.linked_of_inter_ne_zero hp hq h0
  have hσ : ∃ σ, ∃ e, T.Linked C p e ∧
      u * T.weight (T.family a) e + v * T.weight (T.family b) e = σ :=
    ⟨_, p, ReflTransGen.refl, rfl⟩
  obtain ⟨e₀, he₀, he₀v⟩ := Nat.find_spec hσ
  rw [Function.iterate_succ_apply']
  exact T.inter_le_of_systole (T.family a) (T.family b) u v
    (u * T.weight (T.family a) e₀ + v * T.weight (T.family b) e₀) hC hp hpq
    (Nat.lt_of_lt_of_le (Nat.mul_pos hu (T.one_le_weight_family a e₀)) (Nat.le_add_right _ _))
    (fun e he => he₀v ▸ Nat.find_min' hσ ⟨e, he, rfl⟩) (hpl e₀ he₀)
    (hql e₀ ((T.linked_symm hpq).trans he₀)) hR (hH.trans (T.le_iterate 5 N))

/-- The ball of a small family is small. -/
private theorem card_ball_le (hH : H ≤ N) (hr : r ≤ N) {P : Finset Γ} (hP : P.card ≤ H) :
    (orbitBall φ P H).card ≤ f^[8] N := by
  have hH0 : H ≤ f^[0] N := hH
  have h1 : 2 * r + 1 ≤ f^[1] N := by
    have h := T.add_le (k := 0) (l := 0) hr hr
    calc 2 * r + 1 ≤ r + r + 2 := by omega
      _ ≤ f^[1] N := h
  exact (((card_orbitBall_le P H).trans (Nat.mul_le_mul_right _ hP)).trans
    (T.mul_le hH0 (T.pow_le h1 hH0))).trans (T.iterate_le_iterate (by omega) le_rfl)

/-- The tuple moves a weighted crossing with the families of two states by a factor. -/
private theorem weighted_smul_le (ha : T.IsState φ N C a) (hb : T.IsState φ N C b) (u v : ℕ)
    (i : Fin r) (d : Γ) :
    u * T.weight (T.family a) (φ i • d) + v * T.weight (T.family b) (φ i • d) ≤
        f H * (N * f H) * (u * T.weight (T.family a) d + v * T.weight (T.family b) d) ∧
      u * T.weight (T.family a) ((φ i)⁻¹ • d) + v * T.weight (T.family b) ((φ i)⁻¹ • d) ≤
        f H * (N * f H) * (u * T.weight (T.family a) d + v * T.weight (T.family b) d) := by
  have key : ∀ {x x' y y' K : ℕ}, x ≤ K * x' → y ≤ K * y' →
      u * x + v * y ≤ K * (u * x' + v * y') := fun hx hy =>
    (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)).trans_eq (by ring)
  exact ⟨key (T.weight_smul_le ha i d).1 (T.weight_smul_le hb i d).1,
    key (T.weight_smul_le ha i d).2 (T.weight_smul_le hb i d).2⟩

/-- **The sweep between two states.** In each piece the curves of least weighted crossing with
the two families give balls which cross boundedly for neighbouring weights, are short in the first
marking at the start and in the second at the end. -/
theorem exists_sweep (hC : T.IsSystem φ C) (hH : H ≤ N) (hr : r ≤ N) (hN : 4 ≤ N)
    (ha : T.IsState φ N C a) (hb : T.IsState φ N C b) {Q : Finset Γ} (hQcard : Q.card ≤ H)
    (hQ : ∀ q ∈ Q, T.Off C q) (hQpieces : ∀ c, T.Off C c → ∃ q ∈ Q, T.Linked C q c)
    (hQne : Q.Nonempty) :
    ∃ (t : ℕ) (P : ℕ → Finset Γ), (∀ k c, T.Off C c → ∃ p ∈ P k, T.Linked C c p) ∧
      (∀ k, ∀ p ∈ orbitBall φ (P k) H, T.Off C p) ∧
      (∀ k, (orbitBall φ (P k) H).card ≤ f^[8] N) ∧
      (∀ k, ∀ p ∈ orbitBall φ (P k) (H + 1), ∀ q,
        q ∈ orbitBall φ (P k) (H + 1) ∨ q ∈ orbitBall φ (P (k + 1)) (H + 1) →
          T.inter p q ≤ f^[8] N) ∧
      (∀ p ∈ orbitBall φ (P 0) H, T.len a p ≤ f^[8] N) ∧
      ∀ p ∈ orbitBall φ (P t) H, T.len b p ≤ f^[8] N := by
  classical
  choose ea hea using fun q => fun hq : q ∈ Q => T.exists_short hH hC ha (hQ q hq)
  choose eb heb using fun q => fun hq : q ∈ Q => T.exists_short hH hC hb (hQ q hq)
  set W := T.weight (T.family a) with hW
  set W' := T.weight (T.family b) with hW'
  set t := ∑ q ∈ Q.attach, (W' (ea q.1 q.2) + W (eb q.1 q.2)) with ht
  let L : ℕ → Γ → ℕ := fun k c => 2 ^ (t - k) * W c + 2 ^ k * W' c
  -- a least curve in each piece
  have hleast : ∀ k q, ∃ c, T.Linked C q c ∧ ∀ e, T.Linked C q e → L k c ≤ L k e := by
    intro k q
    have h : ∃ v, ∃ c, T.Linked C q c ∧ L k c = v := ⟨_, q, ReflTransGen.refl, rfl⟩
    obtain ⟨c, hc, hcv⟩ := Nat.find_spec h
    exact ⟨c, hc, fun e he => hcv ▸ Nat.find_min' h ⟨e, he, rfl⟩⟩
  choose c hc hcmin using hleast
  -- the constants
  set K := f H * (N * f H) with hKdef
  have hfH : f H ≤ f^[1] N := T.f_le_iterate hH
  have hN0 : N ≤ f^[0] N := le_rfl
  have hK : K ≤ f^[3] N := T.mul_le hfH (T.mul_le hN0 hfH)
  have hfH1 : 1 ≤ f H := by
    rcases Nat.eq_zero_or_pos (f H) with h | h
    · have := T.len_le_weight a (hQne.choose)
      rw [h, Nat.zero_mul] at this
      exact absurd ((T.one_le_len _ _).trans this) (by decide)
    · exact h
  have hK1 : 1 ≤ K := Nat.mul_pos hfH1 (Nat.mul_pos (by omega) hfH1)
  have hLK : ∀ k i d, L k (φ i • d) ≤ K * L k d ∧ L k ((φ i)⁻¹ • d) ≤ K * L k d :=
    fun k i d => T.weighted_smul_le ha hb _ _ i d
  let P : ℕ → Finset Γ := fun k => Q.image (c k)
  have hP : ∀ k, ∀ p ∈ P k, T.Off C p ∧ ∀ e, T.Linked C p e → L k p ≤ L k e := by
    intro k p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨T.off_of_linked (hQ q hq) (hc k q), fun e he =>
      hcmin k q e ((hc k q).trans he)⟩
  have hball := fun k j p (hp : p ∈ orbitBall φ (P k) j) =>
    T.ball_le_of_least hC hK1 (hLK k) (hP k) j hp
  have hH0 : H ≤ f^[0] N := hH
  have hexp : 2 * (H + 1) ≤ f^[2] N :=
    (show _ = H + H + 2 by ring).trans_le
      ((T.add_le hH0 hH0).trans (T.iterate_le_iterate one_le_two le_rfl))
  set R := 4 * K ^ (2 * (H + 1)) with hR
  have hR' : R ≤ f^[5] N :=
    T.mul_le (k := 0) (l := 4) hN (T.pow_le hK hexp)
  have hhalf : ∀ k d, L k d ≤ 2 * L (k + 1) d ∧ L (k + 1) d ≤ 2 * L k d := fun k d =>
    sweepWeight_le_two t k (W d) (W' d)
  refine ⟨t, P, fun k d hd => ?_, fun k p hp => (hball k H p hp).1, fun k => ?_,
    fun k p hp q hq => ?_, ?_, ?_⟩
  · obtain ⟨q, hq, hqd⟩ := hQpieces d hd
    exact ⟨c k q, Finset.mem_image_of_mem _ hq, (T.linked_symm hqd).trans (hc k q)⟩
  · exact T.card_ball_le hH hr (Finset.card_image_le.trans hQcard)
  · -- the two curves are within `R` of the least of their piece
    obtain ⟨hpo, hpl⟩ := hball k _ p hp
    have hq' : T.Off C q ∧ ∀ e, T.Linked C q e → L k q ≤ R * L k e := by
      rcases hq with hq | hq
      · obtain ⟨h1, h2⟩ := hball k _ q hq
        exact ⟨h1, fun e he => (h2 e he).trans (Nat.mul_le_mul_right _ (by omega))⟩
      · obtain ⟨h1, h2⟩ := hball (k + 1) _ q hq
        refine ⟨h1, fun e he => ?_⟩
        calc L k q ≤ 2 * L (k + 1) q := (hhalf k q).1
          _ ≤ 2 * (K ^ (2 * (H + 1)) * (2 * L k e)) := Nat.mul_le_mul_left _
              ((h2 e he).trans (Nat.mul_le_mul_left _ (hhalf k e).2))
          _ = R * L k e := by rw [hR]; ring
    exact (T.inter_le_of_near_least hH (u := 2 ^ (t - k)) (v := 2 ^ k) hC.1 (Nat.two_pow_pos _)
      hpo hq'.1 (fun e he => (hpl e he).trans (Nat.mul_le_mul_right _ (by omega))) hq'.2 hR').trans
      (T.iterate_le_iterate (by omega) le_rfl)
  all_goals
    intro p hp
    have hNH : N ^ H ≤ f^[1] N := T.pow_le hN0 hH0
  · refine (T.ball_len_le ha (by omega) (B := f^[4] N) (fun q hq => ?_) H hp).trans
      ((T.mul_le hNH le_rfl).trans (T.iterate_le_iterate (by omega) le_rfl))
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hq
    have hmin := hcmin 0 q₀ (ea q₀ hq₀) (hea q₀ hq₀).1
    simp only [L, Nat.sub_zero, pow_zero, one_mul] at hmin
    exact T.len_le_of_least_end a hH hmin (((Nat.le_add_right _ _).trans (Finset.single_le_sum
      (f := fun q : {x // x ∈ Q} => W' (ea q.1 q.2) + W (eb q.1 q.2))
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨q₀, hq₀⟩))).trans_lt t.lt_two_pow_self)
      (hea q₀ hq₀).2
  · refine (T.ball_len_le hb (by omega) (B := f^[4] N) (fun q hq => ?_) H hp).trans
      ((T.mul_le hNH le_rfl).trans (T.iterate_le_iterate (by omega) le_rfl))
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hq
    have hmin := hcmin t q₀ (eb q₀ hq₀) (heb q₀ hq₀).1
    simp only [L, Nat.sub_self, pow_zero, one_mul] at hmin
    exact T.len_le_of_least_end b hH
      ((Nat.add_comm _ _).trans_le (hmin.trans_eq (Nat.add_comm _ _)))
      (((Nat.le_add_left _ _).trans (Finset.single_le_sum
        (f := fun q : {x // x ∈ Q} => W' (ea q.1 q.2) + W (eb q.1 q.2))
        (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨q₀, hq₀⟩))).trans_lt t.lt_two_pow_self)
      (heb q₀ hq₀).2

end Toolkit

end NormalSurfaces.Conjugacy
