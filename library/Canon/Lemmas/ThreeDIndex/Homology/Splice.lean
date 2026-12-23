/-
Twisting a curve that crosses a given curve once.
-/
import Canon.Lemmas.ThreeDIndex.Homology.Coherent
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Splicing

A connected tight curve that bounds nothing is crossed once by another curve: either along itself,
between two arcs in one triangle, or through sides that it does not meet.  The turning of the
twisted curves is linear in the number of twists, modulo balanced weights.
-/

noncomputable section

open Finset

namespace TuraevViro.DartSurface

open LevelSelect GluedTetrahedra

variable {D Δ V : Type*} {K : DartSurface D Δ V}

/-- The arc after `a` along the curves. -/
def successor (A : K.Curves) (a : D × ℕ) : D × ℕ :=
  crossingArc A (K.glue (arcEnd A a true).1)
    (A.counts.sideLen (arcEnd A a true).1 - 1 - (arcEnd A a true).2)

/-- The successor is an arc, entered where `a` leaves. -/
theorem successor_spec (A : K.Curves) {a : D × ℕ} (ha : a.2 < (A.arcs a.1).length) :
    (successor A a).2 < (A.arcs (successor A a).1).length ∧
      arcEnd A (successor A a) false = (K.glue (arcEnd A a true).1,
        A.counts.sideLen (arcEnd A a true).1 - 1 - (arcEnd A a true).2) := by
  obtain ⟨h1, -, h3⟩ := arcEnd_spec A ha true
  obtain ⟨h4, h5⟩ := crossing_eq_arcEnd A (s := K.glue (arcEnd A a true).1)
    (j := A.counts.sideLen (arcEnd A a true).1 - 1 - (arcEnd A a true).2)
    (by rw [A.counts.sideLen_glue]; omega)
  rw [crossingDir_glue A h1, h3] at h5
  exact ⟨h4, h5⟩

/-- Different arcs have different successors. -/
theorem successor_injective (A : K.Curves) {a b : D × ℕ} (ha : a.2 < (A.arcs a.1).length)
    (hb : b.2 < (A.arcs b.1).length) (h : successor A a = successor A b) : a = b := by
  have e := (successor_spec A ha).2
  rw [h, (successor_spec A hb).2, Prod.mk.injEq] at e
  obtain ⟨h1, h2, -⟩ := arcEnd_spec A ha true
  obtain ⟨g1, g2, -⟩ := arcEnd_spec A hb true
  have hs : (arcEnd A b true).1 = (arcEnd A a true).1 := by
    simpa [K.glue_glue] using congrArg K.glue e.1
  have hj : (arcEnd A b true).2 = (arcEnd A a true).2 := by
    rw [hs] at e g1
    omega
  rw [hs, hj, h2] at g2
  exact g2

/-- One of two linked arcs follows the other. -/
theorem successor_of_arcStep (A : K.Curves) {a b : D × ℕ} (hab : ArcStep A a b) :
    a.2 < (A.arcs a.1).length ∧ b.2 < (A.arcs b.1).length ∧
      (successor A a = b ∨ successor A b = a) := by
  obtain ⟨s, j, hj, rfl, rfl⟩ := hab
  have hj' : A.counts.sideLen s - 1 - j < A.counts.sideLen (K.glue s) := by
    rw [A.counts.sideLen_glue]; omega
  obtain ⟨h1, h2⟩ := crossing_eq_arcEnd A hj
  obtain ⟨g1, g2⟩ := crossing_eq_arcEnd A hj'
  refine ⟨h1, g1, ?_⟩
  rw [crossingDir_glue A hj] at g2
  cases hd : crossingDir A s j
  · refine Or.inr ?_
    rw [hd, Bool.not_false] at g2
    simp only [successor, g2, K.glue_glue, A.counts.sideLen_glue]
    rw [show A.counts.sideLen s - 1 - (A.counts.sideLen s - 1 - j) = j by omega]
  · refine Or.inl ?_
    rw [hd] at h2
    simp only [successor, h2]

/-- The values at the ends of arcs that follow the successor fit. -/
theorem successor_fit (A : K.Curves) (n : D × ℕ → ℤ) (s : D) (j : ℕ)
    (hj : j < A.counts.sideLen s) :
    crossingValue A n (fun a => n (successor A a)) (K.glue s) (A.counts.sideLen s - 1 - j) =
      -crossingValue A n (fun a => n (successor A a)) s j := by
  have hj' : A.counts.sideLen s - 1 - j < A.counts.sideLen (K.glue s) := by
    rw [A.counts.sideLen_glue]; omega
  obtain ⟨-, h2⟩ := crossing_eq_arcEnd A hj
  obtain ⟨-, g2⟩ := crossing_eq_arcEnd A hj'
  rw [crossingDir_glue A hj] at g2
  simp only [crossingValue, crossingDir_glue A hj]
  cases hd : crossingDir A s j
  · rw [hd, Bool.not_false] at g2
    simp [successor, g2, K.glue_glue, A.counts.sideLen_glue,
      show A.counts.sideLen s - 1 - (A.counts.sideLen s - 1 - j) = j by omega]
  · rw [hd] at h2
    simp [successor, h2]

/-- All arcs lie on one component. -/
def Curves.IsConnected (A : K.Curves) : Prop :=
  ∀ a b : D × ℕ, a.2 < (A.arcs a.1).length → b.2 < (A.arcs b.1).length →
    Relation.EqvGen (ArcStep A) a b

/-- A simple corner with values `p`, `q` at its sides: the coherent turnings of a cycle and of its
difference from the curve differ from the turning of the curve by the gain `J`. -/
theorem coherent_split (a p q z z₁ z₂ J : ℤ) (ha : a.natAbs ≤ 1)
    (hJ : J = 0 ∨ (J = 1 ∧ a < 0) ∨ (J = -1 ∧ 0 < a)) (hsum : p + q = J)
    (hzero : z + (p + z₁) + (q + z₂) = 0)
    (hp : 0 ≤ -a → 0 ≤ p ∧ p ≤ -a) (hp' : -a ≤ 0 → -a ≤ p ∧ p ≤ 0)
    (hq : 0 ≤ a → 0 ≤ q ∧ q ≤ a) (hq' : a ≤ 0 → a ≤ q ∧ q ≤ 0)
    (h₁ : -a ≠ 0 → z₁ = 0) (h₂ : a ≠ 0 → z₂ = 0) :
    cornerFlow (q + z₂) (p + z₁) + cornerFlow (a - (q + z₂)) (-a - (p + z₁)) - a = J := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = -1) with rfl | rfl | rfl
  · obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    simp only [cornerFlow]
    omega
  all_goals
    obtain rfl : z₁ = 0 := h₁ (by omega)
    obtain rfl : z₂ = 0 := h₂ (by omega)
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = -1) with rfl | rfl | rfl <;>
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = -1) with rfl | rfl | rfl <;>
        simp [cornerFlow] at * <;> omega

variable [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- On one component every arc follows every other. -/
theorem exists_iterate_successor {A : K.Curves} (hA : A.IsConnected) {a b : D × ℕ}
    (ha : a.2 < (A.arcs a.1).length) (hb : b.2 < (A.arcs b.1).length) :
    ∃ m, (successor A)^[m] a = b := by
  classical
  let Arc := Σ c : D, Fin (A.arcs c).length
  let pair : Arc → D × ℕ := fun x => (x.1, x.2)
  have hpair : ∀ x : D × ℕ, x.2 < (A.arcs x.1).length → ∃ y, pair y = x :=
    fun x hx => ⟨⟨x.1, x.2, hx⟩, rfl⟩
  have hinj : Function.Injective pair := by
    rintro ⟨c, i⟩ ⟨c', i'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain rfl := Fin.ext h
    rfl
  let next : Arc → Arc := fun x =>
    ⟨(successor A (pair x)).1, (successor A (pair x)).2, (successor_spec A x.2.2).1⟩
  have hnext : ∀ x, pair (next x) = successor A (pair x) := fun x => rfl
  have hni : Function.Injective next := fun x y h =>
    hinj (successor_injective A x.2.2 y.2.2 (congrArg pair h))
  let P : Equiv.Perm Arc := Equiv.ofBijective next (Finite.injective_iff_bijective.1 hni)
  have key : ∀ x y, Relation.EqvGen (ArcStep A) x y →
      x = y ∨ ∃ x' y', pair x' = x ∧ pair y' = y ∧ P.SameCycle x' y' := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨hx, hy, h⟩ := successor_of_arcStep A h
      obtain ⟨x', rfl⟩ := hpair x hx
      obtain ⟨y', rfl⟩ := hpair y hy
      refine Or.inr ⟨x', y', rfl, rfl, ?_⟩
      rcases h with h | h
      · exact ⟨1, by simpa [P] using hinj ((hnext x').trans h)⟩
      · exact Equiv.Perm.SameCycle.symm ⟨1, by simpa [P] using hinj ((hnext y').trans h)⟩
    | refl x => exact Or.inl rfl
    | symm x y _ ih => exact ih.imp Eq.symm fun ⟨a, b, h1, h2, h⟩ => ⟨b, a, h2, h1, h.symm⟩
    | trans x y z _ _ ih ih' =>
      rcases ih with rfl | ⟨a, b, h1, h2, h⟩
      · exact ih'
      rcases ih' with rfl | ⟨b', c, h3, h4, h'⟩
      · exact Or.inr ⟨a, b, h1, h2, h⟩
      obtain rfl := hinj (h2.trans h3.symm)
      exact Or.inr ⟨a, c, h1, h4, h.trans h'⟩
  rcases key a b (hA a b ha hb) with h | ⟨a', b', rfl, rfl, h⟩
  · exact ⟨0, h⟩
  obtain ⟨m, -, hm⟩ := h.exists_pow_eq'
  refine ⟨m, ?_⟩
  rw [← hm]
  clear hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]
    exact (hnext _).symm

/-- Values that go up at the arc `a` and down at the arc `b` and are constant elsewhere. -/
theorem exists_segment {A : K.Curves} (hA : A.IsConnected) {a b : D × ℕ}
    (ha : a.2 < (A.arcs a.1).length) (hb : b.2 < (A.arcs b.1).length) (hab : a ≠ b) :
    ∃ n : D × ℕ → ℤ, (∀ x, 0 ≤ n x ∧ n x ≤ 1) ∧
      ∀ x, x.2 < (A.arcs x.1).length →
        n (successor A x) - n x = (if x = a then 1 else 0) - (if x = b then 1 else 0) := by
  classical
  set σ := successor A
  have hex := exists_iterate_successor hA ha hb
  set m := Nat.find hex
  have hm : σ^[m] a = b := Nat.find_spec hex
  have hmin : ∀ {j}, j < m → σ^[j] a ≠ b := fun hj => Nat.find_min hex hj
  have hm0 : m ≠ 0 := fun h => hab (by rwa [h] at hm)
  have hval : ∀ j, (σ^[j] a).2 < (A.arcs (σ^[j] a).1).length := fun j => by
    induction j with
    | zero => exact ha
    | succ j ih => rw [Function.iterate_succ_apply']; exact (successor_spec A ih).1
  let seg : D × ℕ → Prop := fun x => ∃ j, 1 ≤ j ∧ j ≤ m ∧ σ^[j] a = x
  refine ⟨fun x => if seg x then 1 else 0, fun x => by dsimp only; split_ifs <;> omega, fun x hx =>
      ?_⟩
  -- the segment does not return
  have hna : ¬seg a := fun ⟨j, h1, h2, h⟩ => by
    refine hmin (j := m - j) (by omega) ?_
    nth_rewrite 1 [← h]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h2, hm]
  have hnb : ¬seg (σ b) := fun ⟨j, h1, h2, h⟩ => by
    refine hmin (j := j - 1) (by omega) (successor_injective A (hval _) hb ?_)
    change σ (σ^[j - 1] a) = σ b
    rw [← Function.iterate_succ_apply' σ (j - 1) a, show (j - 1).succ = j by omega, h]
  dsimp only
  rcases eq_or_ne x a with rfl | hxa
  · rw [if_pos rfl, if_pos (⟨1, le_rfl, by omega, rfl⟩ : seg (σ x)), if_neg hna, if_neg hab]
  rcases eq_or_ne x b with rfl | hxb
  · rw [if_pos rfl, if_neg hxa, if_neg hnb, if_pos (⟨m, by omega, le_rfl, hm⟩ : seg x)]
  have hiff : seg (σ x) ↔ seg x := by
    constructor
    · rintro ⟨j, h1, h2, h⟩
      rcases Nat.lt_or_ge j 2 with h3 | h3
      · rw [show j = 1 by omega] at h
        exact absurd (successor_injective A ha hx h).symm hxa
      refine ⟨j - 1, by omega, by omega, successor_injective A (hval _) hx ?_⟩
      change σ (σ^[j - 1] a) = σ x
      rw [← Function.iterate_succ_apply' σ (j - 1) a, show (j - 1).succ = j by omega, h]
    · rintro ⟨j, h1, h2, rfl⟩
      have : j ≠ m := fun h => hxb (by rw [h, hm])
      exact ⟨j + 1, by omega, by omega, Function.iterate_succ_apply' σ j a⟩
  rw [if_neg hxa, if_neg hxb, if_congr hiff rfl rfl, sub_self, sub_self]

variable {F : D → ℤ} (hF : K.IsCycle F)

omit [Fintype D] [DecidableEq D] in
/-- The coherent turning is `± the number of arcs`. -/
theorem coherentCurves_arcs_length (c : D) :
    ((coherentCurves hF).arcs c).length = (K.coherent F c).natAbs :=
  List.length_replicate

/-- A gain of one at the last arc of a corner to the left of it and a loss of one at the last arc of
one to the right are one crossing. -/
theorem sum_gain (c d : D) (hc : K.coherent F c < 0) (hd : 0 < K.coherent F d)
    (n : D × ℕ → ℤ)
    (hn : ∀ x, x.2 < ((coherentCurves hF).arcs x.1).length →
      n (successor (coherentCurves hF) x) - n x =
        (if x = (c, ((coherentCurves hF).arcs c).length - 1) then 1 else 0) -
          (if x = (d, ((coherentCurves hF).arcs d).length - 1) then 1 else 0)) :
    (∀ r, cornerGain (coherentCurves hF) n (fun a => n (successor (coherentCurves hF) a)) r =
        (if r = c then 1 else 0) - if r = d then 1 else 0) ∧
      (∀ r i, i + 1 < ((coherentCurves hF).arcs r).length →
        n (successor (coherentCurves hF) (r, i)) = n (r, i)) ∧
      ∑ r, ∑ i ∈ range ((coherentCurves hF).arcs r).length,
        stepValue (((coherentCurves hF).arcs r).getD i true) *
          (n (successor (coherentCurves hF) (r, i)) - n (r, i)) = -2 := by
  classical
  set A := coherentCurves hF
  have hlc : 0 < (A.arcs c).length := by rw [coherentCurves_arcs_length]; omega
  have hld : 0 < (A.arcs d).length := by rw [coherentCurves_arcs_length]; omega
  have hgain : ∀ r i, i < (A.arcs r).length → n (successor A (r, i)) - n (r, i) =
      (if r = c ∧ i = (A.arcs c).length - 1 then 1 else 0) -
        if r = d ∧ i = (A.arcs d).length - 1 then 1 else 0 := fun r i hi => by
    simpa using hn (r, i) hi
  have hone : ∀ (e : D) (f : D → ℕ → ℤ), 0 < (A.arcs e).length → ∀ r,
      ∑ i ∈ range (A.arcs r).length,
        f r i * (if r = e ∧ i = (A.arcs e).length - 1 then 1 else 0) =
          if r = e then f e ((A.arcs e).length - 1) else 0 := fun e f he r => by
    split_ifs with h
    · subst h
      simp only [true_and, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
      rw [if_pos (by omega)]
    · simp [h]
  refine ⟨fun r => ?_, fun r i hi => ?_, ?_⟩
  · rw [cornerGain, sum_congr rfl fun i hi => hgain r i (mem_range.1 hi), sum_sub_distrib]
    have h1 := hone c (fun _ _ => 1) hlc r
    have h2 := hone d (fun _ _ => 1) hld r
    simp only [one_mul] at h1 h2
    rw [h1, h2]
  · refine sub_eq_zero.1 ((hgain r i (by omega)).trans ?_)
    rw [if_neg, if_neg, sub_zero] <;> rintro ⟨rfl, h⟩ <;> omega
  · rw [sum_congr rfl fun r (_ : r ∈ univ) => sum_congr rfl fun i hi =>
      congrArg (stepValue ((A.arcs r).getD i true) * ·) (hgain r i (mem_range.1 hi))]
    simp only [mul_sub, sum_sub_distrib, hone _ (fun r i => stepValue ((A.arcs r).getD i true)) hlc,
      hone _ (fun r i => stepValue ((A.arcs r).getD i true)) hld, sum_ite_eq', mem_univ, if_true]
    rw [(getD_coherentCurves hF (c := c) (i := (A.arcs c).length - 1) (show _ <
        (A.arcs c).length by omega)).2,
      (getD_coherentCurves hF (c := d) (i := (A.arcs d).length - 1) (show _ <
          (A.arcs d).length by omega)).2]
    simp [stepValue, hd, not_lt.2 hc.le]

omit [Fintype D] [DecidableEq D] in
/-- Coherent turnings are linear along a line of cycles in one direction or the other. -/
theorem coherent_line {F y : D → ℤ} (hF : K.IsCycle F) (hy : K.IsCycle y)
    (h0 : ∀ s, 0 ≤ F s * y s) (h1 : ∀ s, F s * (y s - F s) ≤ 0) (k : ℤ) :
    K.coherent (y + k • F) - K.coherent y - k • K.coherent F =
      if 0 ≤ k then 0 else -(K.coherent y + K.coherent (F - y) - K.coherent F) := by
  split_ifs with hk
  · rw [coherent_add hy (hF.smul k) fun s => ?_, coherent_smul]
    · abel
    · simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith [h0 s]
  · have e : y + k • F = (-1 : ℤ) • (F - y) + (k + 1) • F := by
      funext s; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [e, coherent_add ((hF.sub hy).smul _) (hF.smul _) fun s => ?_, coherent_smul, coherent_smul]
    · funext s
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      nlinarith [h1 s]

open Classical in
omit [Fintype D] in
/-- The three darts of a triangle contain each dart of it once. -/
theorem sum_indicator_tri (e s : D) :
    ((if s = e then (1 : ℤ) else 0) + (if K.next s = e then 1 else 0) +
      if K.next (K.next s) = e then 1 else 0) = if K.tri s = K.tri e then 1 else 0 := by
  have hh := K.next_ne s
  have hh' := K.next_ne (K.next s)
  have h3 : K.next (K.next s) ≠ s := fun h => hh (by
    have := congrArg K.next h; rw [K.next_three] at this; exact this.symm)
  by_cases h : K.tri s = K.tri e
  · rcases K.eq_of_tri_eq s e h with rfl | rfl | rfl <;>
      simp [h, hh, hh', h3, hh.symm, hh'.symm, h3.symm]
  · rw [if_neg (fun e' : s = e => h (e' ▸ rfl)), if_neg (fun e' : K.next s = e => h (by
      rw [← e', K.tri_next])), if_neg (fun e' : K.next (K.next s) = e => h (by
      rw [← e', K.tri_next, K.tri_next])), if_neg h]
    rfl

variable [Fintype Δ] [Fintype V]

open Classical in
/-- Crossing once between two arcs of one triangle. -/
theorem exists_splice_mixed (ht : K.IsTight F) (hc : (coherentCurves hF).IsConnected) {c d : D}
    (htri : K.tri c = K.tri d) (hcn : K.coherent F c < 0) (hdp : 0 < K.coherent F d) :
    ∃ y, ∃ hy : K.IsCycle y, ∑ s, K.coherent F s * y s = 2 ∧ ∀ k : ℤ,
      (coherentCurves (hy.add (hF.smul k))).IsEssential ∧
        K.coherent (y + k • F) - K.coherent y - k • K.coherent F ∈ balanced K := by
  set A := coherentCurves hF
  have hlc : 0 < (A.arcs c).length := by rw [coherentCurves_arcs_length]; omega
  have hld : 0 < (A.arcs d).length := by rw [coherentCurves_arcs_length]; omega
  have hcd : c ≠ d := by rintro rfl; omega
  obtain ⟨n, hn01, hn⟩ := exists_segment hc (a := (c, (A.arcs c).length - 1))
    (b := (d, (A.arcs d).length - 1)) (show _ < (A.arcs c).length by omega) (show _ <
        (A.arcs d).length by omega)
    (fun h => hcd (congrArg Prod.fst h))
  obtain ⟨hgain, hlast, htwo⟩ := sum_gain hF c d hcn hdp n hn
  set nout : D × ℕ → ℤ := fun a => n (successor A a)
  set y := crossingFlux A n nout
  have hsum : ∀ s, cornerGain A n nout s + cornerGain A n nout (K.next s) +
      cornerGain A n nout (K.next (K.next s)) = 0 := fun s => by
    have a := sum_indicator_tri (K := K) c s
    have b := sum_indicator_tri (K := K) d s
    rw [htri] at a
    rw [hgain, hgain, hgain]
    linarith
  have hfit := successor_fit A n
  have hy : K.IsCycle y :=
    ⟨crossingFlux_glue A n nout hfit, fun s => by rw [crossingFlux_tri, hsum]⟩
  have hbound : ∀ s, (0 ≤ F s → 0 ≤ y s ∧ y s ≤ F s) ∧ (F s ≤ 0 → F s ≤ y s ∧ y s ≤ 0) :=
    crossingFlux_mem hF hn01 fun a => hn01 _
  refine ⟨y, hy, ?_, fun k => ?_⟩
  · have := sum_turn_mul_crossingFlux A n nout 0 hfit hlast (fun s h => absurd rfl h) fun s => by
      rw [hsum]; simp
    rw [turn_coherentCurves hF] at this
    simp only [Pi.zero_apply, add_zero] at this
    simp only [nout] at this
    rw [htwo] at this
    exact this
  have hconf : ∀ s, 0 ≤ F s * y s ∧ F s * (y s - F s) ≤ 0 ∧ 0 ≤ (F s - y s) * y s ∧
      (F s = 0 → y s = 0) := fun s => by
    obtain ⟨b1, b2⟩ := hbound s
    rcases le_total 0 (F s) with h | h
    · obtain ⟨b3, b4⟩ := b1 h
      refine ⟨mul_nonneg h b3, mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.2 b4),
        mul_nonneg (sub_nonneg.2 b4) b3, fun h0 => ?_⟩
      omega
    · obtain ⟨b3, b4⟩ := b2 h
      refine ⟨mul_nonneg_of_nonpos_of_nonpos h b4,
        mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.2 b3),
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 b3) b4, fun h0 => ?_⟩
      omega
  refine ⟨isEssential_coherentCurves _ fun b hb hbb => ?_, ?_⟩
  · set ε : ℤ := if 0 ≤ k then 1 else -1
    have hG : ∀ s, (F s = 0 → b s = 0) ∧ 0 ≤ F s * (ε * b s) := fun s => by
      obtain ⟨b1, b2⟩ := hbb s
      obtain ⟨c1, c2, -, c4⟩ := hconf s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at b1 b2
      refine ⟨fun h0 => by rw [c4 h0, h0] at b1 b2; simp at b1 b2; omega, ?_⟩
      obtain ⟨y1, y2⟩ := hbound s
      rcases lt_trichotomy (F s) 0 with hneg | h0 | hpos
      · obtain ⟨y3, y4⟩ := y2 hneg.le
        refine mul_nonneg_of_nonpos_of_nonpos hneg.le ?_
        by_cases hk : 0 ≤ k
        · have := (b2 (by nlinarith)).2
          simp only [ε, if_pos hk]; omega
        · have := (b1 (by nlinarith)).1
          simp only [ε, if_neg hk]; omega
      · simp [h0]
      · obtain ⟨y3, y4⟩ := y1 hpos.le
        refine mul_nonneg hpos.le ?_
        by_cases hk : 0 ≤ k
        · have := (b1 (by nlinarith)).1
          simp only [ε, if_pos hk]; omega
        · have := (b2 (by nlinarith)).2
          simp only [ε, if_neg hk]; omega
    have := ht (ε • b) (hb.smul ε) (fun s hs => by simp [(hG s).1 hs]) fun s => by
      simpa using (hG s).2
    funext s
    have := congrFun this s
    simp only [ε, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    split_ifs at this <;> omega
  · rw [coherent_line hF hy (fun s => (hconf s).1) (fun s => (hconf s).2.1),
      ← coherent_add hy (hF.sub hy) fun s => by
        rw [mul_comm]; exact (hconf s).2.2.1]
    simp [zero_mem]

omit [Fintype D] [DecidableEq D] [Fintype Δ] [Fintype V] in
/-- A boundary is a multiple only of boundaries. -/
theorem IsBoundary.of_smul {b : D → ℤ} {j : ℤ} (hj : j ≠ 0) (h : K.IsBoundary (j • b)) :
    K.IsBoundary b := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun v => u v / j, fun s => ?_⟩
  have e := hu s
  simp only [flux, Pi.smul_apply, smul_eq_mul] at e ⊢
  rw [show u (K.vert (K.next s)) = u (K.vert (K.next (K.next s))) + j * b s by omega,
    Int.add_mul_ediv_left _ _ hj]
  omega

omit [DecidableEq D] [Fintype Δ] [Fintype V] in
/-- Without two last arcs to the two sides of one triangle, every corner has at most one arc and
every triangle at most one such corner. -/
theorem simple_of_not_mixed (hc : (coherentCurves hF).IsConnected)
    (hno : ∀ c d, K.tri c = K.tri d → K.coherent F c < 0 → K.coherent F d ≤ 0) (c : D) :
    (K.coherent F c).natAbs ≤ 1 ∧ (K.coherent F c ≠ 0 →
      K.coherent F (K.next c) = 0 ∧ K.coherent F (K.next (K.next c)) = 0) := by
  classical
  set a := K.coherent F
  set A := coherentCurves hF
  have hside : ∀ s, a (K.next s) = 0 ∨ a (K.next (K.next s)) = 0 := fun s => by
    obtain ⟨-, h2, h3⟩ := hF.coherent_side s
    have h4 := hno (K.next s) (K.next (K.next s)) (K.tri_next _).symm
    have h5 := hno (K.next (K.next s)) (K.next s) (K.tri_next _)
    rcases le_total 0 (F s) with h | h
    · have := h2 h
      simp only [a] at *
      omega
    · have := h3 h
      simp only [a] at *
      omega
  have hsingle : a c ≠ 0 → a (K.next c) = 0 ∧ a (K.next (K.next c)) = 0 := fun h => by
    have h1 := hside (K.next (K.next c))
    have h2 := hside (K.next c)
    simp only [K.next_three] at h1 h2
    tauto
  refine ⟨?_, hsingle⟩
  -- the number of parallel arcs on the left is invariant
  let r : D × ℕ → ℕ := fun x => if 0 < a x.1 then x.2 else (a x.1).natAbs - 1 - x.2
  have hend : ∀ x : D × ℕ, x.2 < (A.arcs x.1).length → ∀ β,
      r x < A.counts.sideLen (arcEnd A x β).1 ∧
      (arcEnd A x β).2 = if β then r x else A.counts.sideLen (arcEnd A x β).1 - 1 - r x := by
    rintro ⟨c, i⟩ hi β
    obtain ⟨hlt, hd⟩ : i < (a c).natAbs ∧ (A.arcs c).getD i true = decide (0 < a c) :=
      getD_coherentCurves hF hi
    have hne : a c ≠ 0 := fun h => by simp [h] at hlt
    have hl : ∀ r, (A.arcs r).length = (a r).natAbs := coherentCurves_arcs_length hF
    have hfirst : A.counts.sideLen (K.next (K.next c)) = (a c).natAbs := by
      have h := hside (K.next (K.next c))
      simp only [K.next_three] at h
      simp only [ArcCounts.sideLen, Curves.counts, hl, K.next_three]
      omega
    have hsecond : A.counts.sideLen (K.next c) = (a c).natAbs := by
      have h := hside (K.next c)
      simp only [K.next_three] at h
      simp only [ArcCounts.sideLen, Curves.counts, hl, K.next_three]
      omega
    simp only [arcEnd, r, hd]
    by_cases h : decide (0 < a c) = β
    · rw [if_pos h]
      dsimp only
      rw [hfirst]
      subst h
      split_ifs <;> simp_all <;> omega
    · rw [if_neg h]
      dsimp only
      rw [hsecond]
      cases β <;> split_ifs <;> simp_all <;> omega
  have hinv : ∀ x : D × ℕ, x.2 < (A.arcs x.1).length → r (successor A x) = r x := fun x hx => by
    obtain ⟨h1, h2⟩ := successor_spec A hx
    obtain ⟨e1, e2⟩ := hend x hx true
    obtain ⟨g1, g2⟩ := hend _ h1 false
    rw [h2] at g1 g2
    simp only [A.counts.sideLen_glue, Bool.false_eq_true, if_false, if_true] at e2 g1 g2
    omega
  by_contra hlong
  have hl : (A.arcs c).length = (a c).natAbs := coherentCurves_arcs_length hF c
  obtain ⟨m, hm⟩ := exists_iterate_successor hc (a := (c, 0)) (b := (c, 1))
    (show 0 < (A.arcs c).length by omega) (show 1 < (A.arcs c).length by omega)
  have key : ∀ j, ((successor A)^[j] (c, 0)).2 < (A.arcs ((successor A)^[j] (c, 0)).1).length ∧
      r ((successor A)^[j] (c, 0)) = r (c, 0) := fun j => by
    induction j with
    | zero => exact ⟨show 0 < (A.arcs c).length by omega, rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(successor_spec A ih.1).1, (hinv _ ih.1).trans ih.2⟩
  have := (key m).2
  rw [hm] at this
  simp only [r] at this
  split_ifs at this
  omega

omit [DecidableEq D] [Fintype Δ] [Fintype V] in
include hF in
/-- A simple curve that bounds nothing has triangles on its two sides that are joined through sides
that it does not meet. -/
theorem exists_sides (hnb : ¬K.IsBoundary F)
    (hsimple : ∀ c, (K.coherent F c).natAbs ≤ 1 ∧ (K.coherent F c ≠ 0 →
      K.coherent F (K.next c) = 0 ∧ K.coherent F (K.next (K.next c)) = 0)) :
    ∃ c d, K.coherent F c < 0 ∧ 0 < K.coherent F d ∧
      Relation.EqvGen (fun p q => K.tri p = K.tri q ∨ (F p = 0 ∧ q = K.glue p)) c d := by
  classical
  set a := K.coherent F
  let R := Relation.EqvGen fun p q => K.tri p = K.tri q ∨ (F p = 0 ∧ q = K.glue p)
  by_contra hcon
  push Not at hcon
  let left : D → ℤ := fun c => if ∃ e, a e < 0 ∧ R e c then 1 else 0
  let z : D → ℤ := fun c => a c + left c
  have hR : ∀ p q, R p q → left p = left q := fun p q h => if_congr
    ⟨fun ⟨e, h1, h2⟩ => ⟨e, h1, h2.trans _ _ _ h⟩,
      fun ⟨e, h1, h2⟩ => ⟨e, h1, h2.trans _ _ _ (h.symm _ _)⟩⟩ rfl rfl
  have hleft : ∀ e c, a e ≠ 0 → K.tri e = K.tri c → left c = if a e < 0 then 1 else 0 := by
    intro e c he htri
    have h : R e c := .rel _ _ (.inl htri)
    simp only [left]
    split_ifs with h1 h2 <;> try rfl
    · obtain ⟨e', h3, h4⟩ := h1
      exact absurd (h4.trans _ _ _ (h.symm _ _)) (hcon e' e h3 (by omega))
    · exact absurd ⟨e, by assumption, h⟩ h1
  have hstep : ∀ c, z (K.next (K.next (K.glue (K.next (K.next c))))) = z c := fun c => by
    set s := K.next (K.next c)
    set g := K.glue s
    have hs : K.next s = c := K.next_three c
    have hts : K.tri s = K.tri c := (K.tri_next _).trans (K.tri_next c)
    have htg : K.tri (K.next (K.next g)) = K.tri g := (K.tri_next _).trans (K.tri_next g)
    have hf : a c - a (K.next c) = F s := by
      have h : a (K.next s) - a (K.next (K.next s)) = F s := (hF.coherent_side s).1
      rwa [hs] at h
    have hg : a (K.next g) - a (K.next (K.next g)) = -F s := by
      rw [← hF.glue]
      exact (hF.coherent_side g).1
    obtain ⟨c1, c2⟩ := hsimple c
    obtain ⟨d1, d2⟩ := hsimple (K.next c)
    obtain ⟨e1, e2⟩ := hsimple (K.next g)
    obtain ⟨f1, f2⟩ := hsimple (K.next (K.next g))
    by_cases hF0 : F s = 0
    · have h0 : a c = 0 ∧ a (K.next (K.next g)) = 0 := by simp only [a] at *; omega
      simp only [z, h0, zero_add]
      exact (hR _ _ (.trans _ _ _ (.rel _ _ (.inl hts.symm)) (.trans _ _ _
        (.rel _ _ (.inr ⟨hF0, rfl⟩)) (.rel _ _ (.inl htg.symm))))).symm
    have hc' : z c = if 0 < F s then 1 else 0 := by
      simp only [z]
      by_cases h : a c = 0
      · rw [hleft (K.next c) c (by omega) (K.tri_next c)]
        split_ifs <;> omega
      · rw [hleft c c h rfl]
        have := c2 h
        simp only [a] at *
        split_ifs <;> omega
    rw [hc']
    simp only [z]
    by_cases h : a (K.next (K.next g)) = 0
    · rw [hleft (K.next g) _ (by omega) ((K.tri_next g).trans htg.symm)]
      simp only [a] at *
      split_ifs <;> omega
    · rw [hleft (K.next (K.next g)) _ h rfl]
      have := f2 h
      simp only [K.next_three] at this
      simp only [a] at *
      split_ifs <;> omega
  have hvert : ∀ p q, K.vert p = K.vert q → z p = z q := fun p q h => by
    have h' := K.vert_connected p q h
    clear h
    induction h' with
    | rel p q hpq => subst hpq; exact (hstep p).symm
    | refl => rfl
    | symm p q _ ih => exact (ih).symm
    | trans p q r _ _ ih ih' => exact ih.trans ih'
  refine hnb ⟨fun v => z (Function.surjInv K.vert_surjective v), fun s => ?_⟩
  have e : ∀ c, z (Function.surjInv K.vert_surjective (K.vert c)) = a c + left c := fun c =>
    hvert _ _ (Function.surjInv_eq K.vert_surjective _)
  simp only [flux, e]
  have : left (K.next s) = left (K.next (K.next s)) :=
    hR _ _ (.rel _ _ (.inl (K.tri_next _).symm))
  have := (hF.coherent_side s).1
  simp only [flux, a] at *
  omega

open Classical in
omit [Fintype Δ] [Fintype V] [DecidableEq D] in
include hF in
/-- A smallest flow through sides without flux between two joined triangles. -/
theorem exists_flow {c d : D} (hcd :
      Relation.EqvGen (fun p q => K.tri p = K.tri q ∨ (F p = 0 ∧ q = K.glue p)) c d) :
    ∃ x : D → ℤ, (∀ s, x (K.glue s) = -x s) ∧ (∀ s, F s ≠ 0 → x s = 0) ∧
      (∀ s, x s + x (K.next s) + x (K.next (K.next s)) =
        (if K.tri s = K.tri d then 1 else 0) - if K.tri s = K.tri c then 1 else 0) ∧
      ∀ z : D → ℤ, (∀ s, z (K.glue s) = -z s) →
        (∀ s, z s + z (K.next s) + z (K.next (K.next s)) = 0) →
        (∀ s, (0 ≤ x s → 0 ≤ z s ∧ z s ≤ x s) ∧ (x s ≤ 0 → x s ≤ z s ∧ z s ≤ 0)) → z = 0 := by
  let P : D → D → (D → ℤ) → Prop := fun c d x =>
    (∀ s, x (K.glue s) = -x s) ∧ (∀ s, F s ≠ 0 → x s = 0) ∧
      ∀ s, x s + x (K.next s) + x (K.next (K.next s)) =
        (if K.tri s = K.tri d then 1 else 0) - if K.tri s = K.tri c then 1 else 0
  have hex : ∃ x, P c d x := by
    induction hcd with
    | rel p q h =>
      rcases h with h | ⟨h0, rfl⟩
      · exact ⟨0, by simp [P, h]⟩
      refine ⟨fun s => (if s = K.glue p then 1 else 0) - if s = p then 1 else 0,
        fun s => ?_, fun s hs => ?_, fun s => ?_⟩
      · have h1 : K.glue s = K.glue p ↔ s = p :=
          ⟨fun e => by simpa [K.glue_glue] using congrArg K.glue e, fun e => by rw [e]⟩
        have h2 : K.glue s = p ↔ s = K.glue p :=
          ⟨fun e => by rw [← e, K.glue_glue], fun e => by rw [e, K.glue_glue]⟩
        simp only [h1, h2]
        ring
      · dsimp only
        rw [if_neg, if_neg, sub_zero] <;> rintro rfl
        · exact hs h0
        · exact hs (by rw [hF.glue, h0, neg_zero])
      · linarith [sum_indicator_tri (K := K) p s, sum_indicator_tri (K := K) (K.glue p) s]
    | refl p => exact ⟨0, by simp [P]⟩
    | symm p q _ ih =>
      obtain ⟨x, h1, h2, h3⟩ := ih
      exact ⟨-x, fun s => by simp [h1], fun s hs => by simp [h2 s hs],
        fun s => by simp only [Pi.neg_apply]; linarith [h3 s]⟩
    | trans p q r _ _ ih ih' =>
      obtain ⟨x, h1, h2, h3⟩ := ih
      obtain ⟨y, g1, g2, g3⟩ := ih'
      exact ⟨x + y, fun s => by simp [h1, g1]; ring, fun s hs => by simp [h2 s hs, g2 s hs],
        fun s => by simp only [Pi.add_apply]; linarith [h3 s, g3 s]⟩
  have hex' : ∃ n, ∃ x, P c d x ∧ ∑ s, (x s).natAbs = n :=
    let ⟨x, hx⟩ := hex; ⟨_, x, hx, rfl⟩
  obtain ⟨x, ⟨h1, h2, h3⟩, hsize⟩ := Nat.find_spec hex'
  refine ⟨x, h1, h2, h3, fun z z1 z2 z3 => ?_⟩
  by_contra hne
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 hne
  have hle : ∀ s, (x s - z s).natAbs ≤ (x s).natAbs := fun s => by
    have := z3 s; omega
  have hlt : (x s₀ - z s₀).natAbs < (x s₀).natAbs := by
    have := z3 s₀
    simp only [Pi.zero_apply] at hs₀
    omega
  refine Nat.find_min hex' (m := ∑ s, (x s - z s).natAbs)
    (hsize ▸ sum_lt_sum (fun s _ => hle s) ⟨s₀, mem_univ _, hlt⟩)
    ⟨x - z, ⟨fun s => by simp only [Pi.sub_apply, h1, z1]; ring, fun s hs => ?_, fun s => ?_⟩, rfl⟩
  · have := z3 s
    have := h2 s hs
    simp only [Pi.sub_apply]
    omega
  · simp only [Pi.sub_apply]
    linarith [h3 s, z2 s]

open Classical in
/-- **Splicing:** a tight connected curve that bounds nothing is crossed once by a curve whose
twists are essential and have turnings linear in the number of twists. -/
theorem exists_splice (ht : K.IsTight F) (hc : (coherentCurves hF).IsConnected)
    (hnb : ¬K.IsBoundary F) :
    ∃ y, ∃ hy : K.IsCycle y, ∑ s, K.coherent F s * y s = 2 ∧ ∀ k : ℤ,
      (coherentCurves (hy.add (hF.smul k))).IsEssential ∧
        K.coherent (y + k • F) - K.coherent y - k • K.coherent F ∈ balanced K := by
  by_cases hmix : ∃ c d, K.tri c = K.tri d ∧ K.coherent F c < 0 ∧ 0 < K.coherent F d
  · obtain ⟨c, d, htri, hcn, hdp⟩ := hmix
    exact exists_splice_mixed hF ht hc htri hcn hdp
  push Not at hmix
  have hsimple := simple_of_not_mixed hF hc hmix
  obtain ⟨c, d, hcn, hdp, hcd⟩ := exists_sides hF hnb hsimple
  obtain ⟨x, x1, x2, x3, xmin⟩ := exists_flow hF hcd
  set a := K.coherent F with ha
  set A := coherentCurves hF
  have hlen : ∀ r, (A.arcs r).length = (a r).natAbs := coherentCurves_arcs_length hF
  obtain ⟨n, hn01, hn⟩ := exists_segment hc (a := (c, (A.arcs c).length - 1))
    (b := (d, (A.arcs d).length - 1))
    (show _ < (A.arcs c).length by rw [hlen]; omega)
    (show _ < (A.arcs d).length by rw [hlen]; omega)
    (fun h => by cases congrArg Prod.fst h; omega)
  obtain ⟨hgain, hlast, htwo⟩ := sum_gain hF c d hcn hdp n hn
  set nout : D × ℕ → ℤ := fun p => n (successor A p) with hnout
  set f := crossingFlux A n nout
  have hfit := successor_fit A n
  have hfsum : ∀ s, f s + f (K.next s) + f (K.next (K.next s)) =
      (if K.tri s = K.tri c then 1 else 0) - if K.tri s = K.tri d then 1 else 0 := fun s => by
    rw [crossingFlux_tri, hgain, hgain, hgain]
    linarith [sum_indicator_tri (K := K) c s, sum_indicator_tri (K := K) d s]
  have hbound : ∀ s, (0 ≤ F s → 0 ≤ f s ∧ f s ≤ F s) ∧ (F s ≤ 0 → F s ≤ f s ∧ f s ≤ 0) :=
    crossingFlux_mem hF hn01 fun p => hn01 _
  have hy : K.IsCycle (f + x) :=
    ⟨fun s => by
      simp only [Pi.add_apply, x1, f, crossingFlux_glue A n nout hfit]; ring,
      fun s => by simp only [Pi.add_apply]; linarith [hfsum s, x3 s]⟩
  have hflat0 : ∀ s, F s = 0 → a (K.next s) = 0 ∧ a (K.next (K.next s)) = 0 := fun s hs => by
    have h1 : a (K.next s) - a (K.next (K.next s)) = F s := (hF.coherent_side s).1
    have h2 := (hsimple (K.next s)).2
    omega
  have hF1 : ∀ s, (F s).natAbs ≤ 1 := fun s => by
    obtain ⟨h1, h2, h3⟩ := hF.coherent_side s
    have := (hsimple (K.next s))
    have := (hsimple (K.next (K.next s))).1
    simp only [flux, ← ha] at h1
    omega
  -- the side opposite a join carries one unit
  have hxside : ∀ r, a r ≠ 0 → F r = 0 ∧
      x r = (if r = d then 1 else 0) - if r = c then 1 else 0 := fun r hr => by
    obtain ⟨h1, h2⟩ := (hsimple r).2 hr
    have hFr : F r = 0 := by
      have e : a (K.next r) - a (K.next (K.next r)) = F r := (hF.coherent_side r).1
      omega
    have g1 : F (K.next r) ≠ 0 := by
      have e : a (K.next (K.next r)) - a r = F (K.next r) := by
        have := (hF.coherent_side (K.next r)).1
        simpa [flux, K.next_three] using this
      omega
    have g2 : F (K.next (K.next r)) ≠ 0 := by
      have e : a r - a (K.next r) = F (K.next (K.next r)) := by
        have := (hF.coherent_side (K.next (K.next r))).1
        simpa [flux, K.next_three] using this
      omega
    have huniq : ∀ e, a e ≠ 0 → (K.tri r = K.tri e ↔ r = e) := fun e he =>
      ⟨fun h => by
        rcases K.eq_of_tri_eq r e h with rfl | rfl | rfl
        exacts [rfl, absurd h1 he, absurd h2 he], fun h => by rw [h]⟩
    refine ⟨hFr, ?_⟩
    have := x3 r
    rw [x2 _ g1, x2 _ g2, if_congr (huniq d (by omega)) rfl rfl,
      if_congr (huniq c (by omega)) rfl rfl] at this
    linarith
  refine ⟨f + x, hy, ?_, fun k => ⟨isEssential_coherentCurves _ fun b hb hbb => ?_, ?_⟩⟩
  · have := sum_turn_mul_crossingFlux A n nout x hfit hlast
      (fun s hs => by rw [turn_coherentCurves hF]; exact hflat0 s (by_contra fun h => hs (x2 s h)))
      fun s => by rw [← crossingFlux_tri]; linarith [hfsum s, x3 s]
    rw [turn_coherentCurves hF, ← ha] at this
    simp only [hnout] at this
    rw [htwo] at this
    exact this
  · -- a boundary below a twisted curve
    let nb : Bool → D × ℕ → ℤ := fun β p => (if β then 1 else -1) * b (arcEnd A p β).1
    let xb : D → ℤ := fun s => if F s = 0 then b s else 0
    have hfb : ∀ s, crossingFlux A (nb false) (nb true) s + xb s = b s := fun s => by
      have hl := sideLen_coherentCurves hF s
      rw [crossingFlux, hl]
      by_cases h0 : F s = 0
      · simp [h0, xb]
      · rw [show (F s).natAbs = 1 by have := hF1 s; omega, sum_range_one]
        have hj : 0 < A.counts.sideLen s := by rw [hl]; omega
        obtain ⟨-, he⟩ := crossing_eq_arcEnd A hj
        simp only [crossingValue, xb, if_neg h0, add_zero, nb]
        cases hd : crossingDir A s 0 <;> rw [hd] at he <;> simp [he]
    have hfitb : ∀ s j, j < A.counts.sideLen s →
        crossingValue A (nb false) (nb true) (K.glue s) (A.counts.sideLen s - 1 - j) =
          -crossingValue A (nb false) (nb true) s j := fun s j hj => by
      obtain ⟨-, h1⟩ := crossing_eq_arcEnd A hj
      obtain ⟨-, h2⟩ := crossing_eq_arcEnd A (s := K.glue s)
        (j := A.counts.sideLen s - 1 - j) (by rw [A.counts.sideLen_glue]; omega)
      rw [crossingDir_glue A hj] at h2
      simp only [crossingValue, crossingDir_glue A hj, nb]
      have := hb.isCycle.glue s
      cases hd : crossingDir A s j <;> rw [hd] at h1 h2 <;>
        simp only [Bool.not_true, Bool.not_false] at h2 <;> simp [h1, h2, this]
    set J := cornerGain A (nb false) (nb true) with hJ
    have hbsum : ∀ s, xb s + xb (K.next s) + xb (K.next (K.next s)) =
        -(J s + J (K.next s) + J (K.next (K.next s))) := fun s => by
      rw [hJ, ← crossingFlux_tri]
      linarith [hfb s, hfb (K.next s), hfb (K.next (K.next s)), hb.isCycle.tri s]
    have hJ0 : ∀ r, a r = 0 → J r = 0 := fun r hr => by
      simp [hJ, cornerGain, hlen, hr]
    have hpair := sum_turn_mul_crossingFlux A (nb false) (nb true) xb hfitb
      (fun r i hi => absurd hi (by have := (hsimple r).1; rw [hlen]; omega))
      (fun s hs => by
        rw [turn_coherentCurves hF]
        exact hflat0 s (by_contra fun h => hs (if_neg h))) hbsum
    rw [turn_coherentCurves hF, ← ha] at hpair
    simp only [hfb] at hpair
    have hzero : ∑ s, a s * b s = 0 := by
      obtain ⟨u, hu⟩ := hb
      rw [show b = K.flux fun p => u (K.vert p) from funext hu, sum_mul_flux, ha,
        hF.flux_coherent, hF.sum_vertex_mul, neg_zero]
    have hterm : ∀ r, ∑ i ∈ range (A.arcs r).length,
        stepValue ((A.arcs r).getD i true) * (nb true (r, i) - nb false (r, i)) = a r * J r :=
        fun r => by
      rw [hJ, cornerGain, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [(getD_coherentCurves hF (mem_range.1 hi)).2]
      have h1 := (hsimple r).1
      have h2 := mem_range.1 hi
      rw [hlen] at h2
      congr 1
      simp only [stepValue, decide_eq_true_eq, ← ha]
      split_ifs <;> omega
    simp only [hterm, hzero] at hpair
    have hxb : ∀ s, (0 ≤ x s → 0 ≤ xb s ∧ xb s ≤ x s) ∧ (x s ≤ 0 → x s ≤ xb s ∧ xb s ≤ 0) :=
      fun s => by
        by_cases h0 : F s = 0
        · obtain ⟨b1, b2⟩ := hbb s
          obtain ⟨f1, f2⟩ := hbound s
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, add_zero] at b1 b2
          simp only [xb, if_pos h0]
          omega
        · simp only [xb, if_neg h0, x2 s h0]; omega
    have hJr : ∀ r, a r ≠ 0 → J r = -b r := fun r hr => by
      obtain ⟨hFr, -⟩ := hxside r hr
      obtain ⟨h1, h2⟩ := (hsimple r).2 hr
      have g := hbsum r
      have k1 : xb (K.next r) = 0 := if_neg fun h => hr (by
        have := (hflat0 _ h).2; rwa [K.next_three] at this)
      have k2 : xb (K.next (K.next r)) = 0 := if_neg fun h => hr (by
        have := (hflat0 _ h).1; rwa [K.next_three] at this)
      rw [k1, k2, hJ0 _ h1, hJ0 _ h2] at g
      simp only [xb, if_pos hFr] at g
      linarith
    have hvanish : ∀ r, J r = 0 := by
      have hcase : ∀ r, a r ≠ 0 → r ≠ c → r ≠ d → J r = 0 := fun r hr h1 h2 => by
        obtain ⟨hFr, hx⟩ := hxside r hr
        have := hxb r
        simp only [xb, if_pos hFr, hx, if_neg h1, if_neg h2] at this
        rw [hJr r hr]; omega
      have hcd' : c ≠ d := by rintro rfl; omega
      have hac := (hsimple c).1
      have had := (hsimple d).1
      have hsum : a c * J c + a d * J d = 0 := by
        rw [← sum_pair (f := fun r => a r * J r) hcd']
        rw [sum_subset (subset_univ _) fun r _ hr => ?_]
        · linarith
        · simp only [mem_insert, mem_singleton, not_or] at hr
          by_cases h0 : a r = 0
          · simp [h0]
          · rw [hcase r h0 hr.1 hr.2, mul_zero]
      obtain ⟨hFc, hxc⟩ := hxside c (by omega)
      obtain ⟨hFd, hxd⟩ := hxside d (by omega)
      have bc := hxb c
      have bd := hxb d
      simp only [xb, if_pos hFc, hxc, if_pos hFd, hxd, if_neg hcd', if_neg hcd'.symm, if_true]
        at bc bd
      rw [hJr c (by omega), hJr d (by omega), show a c = -1 by omega, show a d = 1 by omega]
        at hsum
      intro r
      by_cases h0 : a r = 0
      · exact hJ0 r h0
      rcases eq_or_ne r c with rfl | h1
      · rw [hJr r h0]; omega
      rcases eq_or_ne r d with rfl | h2
      · rw [hJr r h0]; omega
      exact hcase r h0 h1 h2
    have hxb0 : xb = 0 := xmin xb
      (fun s => by
        simp only [xb, hF.glue, neg_eq_zero, hb.isCycle.glue]
        split_ifs <;> simp)
      (fun s => by rw [hbsum]; simp [hvanish]) hxb
    -- the values are constant along the curve
    have hnext : ∀ p : D × ℕ, p.2 < (A.arcs p.1).length →
        nb false (successor A p) = nb false p := fun p hp => by
      have e : nb true p = nb false p := by
        have h1 : p.2 = 0 := by
          have := (hsimple p.1).1; rw [hlen] at hp; omega
        have h2 : (A.arcs p.1).length = 1 := by
          have := (hsimple p.1).1; rw [hlen] at hp ⊢; omega
        have := hvanish p.1
        rw [hJ, cornerGain, h2, sum_range_one, sub_eq_zero] at this
        rwa [show p = (p.1, 0) from Prod.ext rfl h1]
      rw [← e]
      obtain ⟨-, h2⟩ := successor_spec A hp
      simp only [nb, h2, hb.isCycle.glue]
      simp
    have hj : ∀ p q : D × ℕ, p.2 < (A.arcs p.1).length → q.2 < (A.arcs q.1).length →
        nb false p = nb false q := fun p q hp hq => by
      obtain ⟨m, rfl⟩ := exists_iterate_successor hc hp hq
      clear hq
      induction m with
      | zero => rfl
      | succ m ih =>
        have hv : ∀ m, ((successor A)^[m] p).2 < (A.arcs ((successor A)^[m] p).1).length :=
          fun m => by
            induction m with
            | zero => exact hp
            | succ m ih =>
              rw [Function.iterate_succ_apply']; exact (successor_spec A ih).1
        rw [Function.iterate_succ_apply', hnext _ (hv m), ← ih]
    set j₀ := nb false (c, 0)
    have hbF : b = j₀ • F := funext fun s => by
      rw [Pi.smul_apply, smul_eq_mul, ← hfb s, congrFun hxb0 s, crossingFlux,
        sideLen_coherentCurves hF]
      by_cases h0 : F s = 0
      · simp [h0]
      rw [show (F s).natAbs = 1 by have := hF1 s; omega, sum_range_one]
      have hj0 : 0 < A.counts.sideLen s := by rw [sideLen_coherentCurves hF]; omega
      obtain ⟨hv, he⟩ := crossing_eq_arcEnd A hj0
      have hc0 : 0 < (A.arcs c).length := by rw [hlen]; omega
      obtain ⟨hv', hv''⟩ := successor_spec A hv
      have e1 := hj _ (c, 0) hv hc0
      have e2 := hj _ (c, 0) hv' hc0
      rw [crossingValue, crossingDir_coherentCurves hF hj0]
      rw [crossingDir_coherentCurves hF hj0] at he
      have := hF1 s
      by_cases hp : 0 < F s
      · rw [decide_eq_true hp, if_pos rfl] at *
        have : nb true (crossingArc A s 0) = nb false (successor A (crossingArc A s 0)) := by
          simp only [nb, hv'', hb.isCycle.glue]; simp
        rw [this, e2, show F s = 1 by omega]
        simp [j₀]
      · rw [decide_eq_false hp] at *
        rw [if_neg (by simp), e1, show F s = -1 by omega]
        simp [j₀]
    rcases eq_or_ne j₀ 0 with h | h
    · rw [hbF, h, zero_smul]
    · exact absurd ((hbF ▸ hb : K.IsBoundary (j₀ • F)).of_smul h) hnb
  · have hconf : ∀ s, 0 ≤ F s * (f + x) s ∧ F s * ((f + x) s - F s) ≤ 0 := fun s => by
      simp only [Pi.add_apply]
      rcases eq_or_ne (F s) 0 with h0 | h0
      · simp [h0]
      · obtain ⟨f1, f2⟩ := hbound s
        rw [x2 s h0, add_zero]
        rcases le_total 0 (F s) with h | h
        · exact ⟨mul_nonneg h (f1 h).1, mul_nonpos_of_nonneg_of_nonpos h (by have := f1 h; omega)⟩
        · exact ⟨mul_nonneg_of_nonpos_of_nonpos h (f2 h).2,
            mul_nonpos_of_nonpos_of_nonneg h (by have := f2 h; omega)⟩
    rw [coherent_line hF hy (fun s => (hconf s).1) (fun s => (hconf s).2)]
    split_ifs
    · exact zero_mem _
    set E := K.coherent (f + x) + K.coherent (F - (f + x)) - a with hEdef
    have hflux : ∀ s, K.flux E s = 0 := fun s => by
      have h1 := congrFun hy.flux_coherent s
      have h2 := congrFun (hF.sub hy).flux_coherent s
      have h3 := congrFun hF.flux_coherent s
      simp only [hEdef, flux, Pi.add_apply, Pi.sub_apply, ← ha] at h1 h2 h3 ⊢
      linarith
    refine neg_mem (mem_balanced_of_flux_eq_zero hflux ?_)
    have hEn : ∀ s, E (K.next s) = E s := fun s => by
      have h1 := hflux (K.next s)
      have h2 := hflux s
      simp only [flux, K.next_three] at h1 h2
      omega
    set J := cornerGain A n nout with hJ
    have hJ0 : ∀ r, a r = 0 → J r = 0 := fun r hr => by
      simp [hJ, cornerGain, hlen, hr]
    have hat : ∀ r, (a r ≠ 0 ∨ (a (K.next r) = 0 ∧ a (K.next (K.next r)) = 0)) →
        E r = J r + J (K.next r) + J (K.next (K.next r)) := fun r hr => by
      obtain ⟨hn1, hn2⟩ : a (K.next r) = 0 ∧ a (K.next (K.next r)) = 0 :=
        hr.elim (hsimple r).2 id
      have hJr : (J r = 0) ∨ (J r = 1 ∧ a r < 0) ∨ (J r = -1 ∧ 0 < a r) := by
        rw [hgain]
        by_cases e1 : r = c <;> by_cases e2 : r = d
        · subst e1; subst e2; omega
        · subst e1; simp [e2]; omega
        · subst e2; simp [e1]; omega
        · simp [e1, e2]
      rw [hJ0 _ hn1, hJ0 _ hn2, add_zero, add_zero]
      have F2 : a (K.next (K.next r)) - a r = F (K.next r) := by
        simpa [flux, K.next_three] using (hF.coherent_side (K.next r)).1
      have F3 : a r - a (K.next r) = F (K.next (K.next r)) := by
        simpa [flux, K.next_three] using (hF.coherent_side (K.next (K.next r))).1
      have F1 : a (K.next r) - a (K.next (K.next r)) = F r := (hF.coherent_side r).1
      have s1 : f r + f (K.next r) + f (K.next (K.next r)) =
          J r + J (K.next r) + J (K.next (K.next r)) := crossingFlux_tri A n nout r
      rw [hJ0 _ hn1, hJ0 _ hn2, add_zero, add_zero] at s1
      have s2 := hy.tri r
      obtain ⟨u1, v1⟩ := hbound r
      obtain ⟨u2, v2⟩ := hbound (K.next r)
      obtain ⟨u3, v3⟩ := hbound (K.next (K.next r))
      have w2 := x2 (K.next r)
      have w3 := x2 (K.next (K.next r))
      have hr1 : (a r).natAbs ≤ 1 := (hsimple r).1
      simp only [Pi.add_apply] at s2
      simp only [hn1, hn2, sub_zero, zero_sub] at F1 F2 F3
      have hf1 : f r = 0 := by omega
      rw [← F2] at u2 v2 w2
      rw [← F3] at u3 v3 w3
      refine Eq.trans ?_ (coherent_split (a r) (f (K.next r)) (f (K.next (K.next r))) (x r)
        (x (K.next r)) (x (K.next (K.next r))) (J r) hr1 hJr (by omega) (by omega) u2 v2 u3 v3
        w2 w3)
      simp only [hEdef, coherent, Pi.add_apply, Pi.sub_apply, ← F2, ← F3]
    have hE : ∀ s, E s = J s + J (K.next s) + J (K.next (K.next s)) := fun s => by
      by_cases h1 : a (K.next s) = 0
      · by_cases h2 : a (K.next (K.next s)) = 0
        · exact hat s (.inr ⟨h1, h2⟩)
        · have := hat _ (.inl h2)
          rw [hEn, hEn, K.next_three] at this
          linarith
      · have := hat _ (.inl h1)
        rw [hEn, K.next_three] at this
        linarith
    have e1 : ∑ s, J (K.next s) = ∑ s, J s := Equiv.sum_comp K.next J
    have e2 : ∑ s, J (K.next (K.next s)) = ∑ s, J s :=
      (Equiv.sum_comp K.next fun s => J (K.next s)).trans e1
    have e3 : ∑ s, J s = 0 := by
      have e : ∀ s, J s = (if s = c then 1 else 0) - if s = d then 1 else 0 := hgain
      simp [e, sum_sub_distrib]
    simp only [hE, sum_add_distrib, e1, e2, e3, add_zero]

end TuraevViro.DartSurface

end
