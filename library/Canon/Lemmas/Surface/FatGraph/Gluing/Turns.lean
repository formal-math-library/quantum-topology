/-
How far folded pairs of short sides turn round the vertices, before and after the map.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.CornerTies
import Canon.Lemmas.Surface.FatGraph.Gluing.GluedPunctures
import Canon.Lemmas.Surface.FatGraph.Gluing.Images
import Canon.Lemmas.Surface.FatGraph.Junction

/-!
# Turns of folded pairs

Two points which the folding of the short sides identifies have lifts on the line round their
vertex with nothing lower between them, so where their height is not zero the lift is one only.
Over a marked vertex the zeros show which one: for a junction it is on the side away from the
marked strands, and for the first strands of a marked vertex it follows the order of the source.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.markedTurn`: the darts passed by the first strands round a vertex.
* `Surface.FatGraph.FatMap.Folding.eq_junctionTurn`: the pairs at a junction.
* `Surface.FatGraph.FatMap.Folding.eq_markedTurn`: the pairs at a marked vertex.
-/

noncomputable section

open Set Filter
open scoped Topology Classical

namespace Surface

namespace TreeLine

variable (T : TreeLine)

/-- A lift by periods is the nearest one when a zero lies beyond both points. -/
theorem eq_zero_of_lineRel {Q p y z : ℝ} {j : ℤ} (hper : Function.Periodic T.f Q) (hQ : 0 < Q)
    (hp : T.f p ≠ 0) (hz : T.f z = 0) (h1 : max p y ≤ z) (h2 : z ≤ min p y + Q)
    (h : T.LineRel p (y + j * Q)) : j = 0 := by
  have free : ∀ w ∈ uIcc p (y + j * Q), T.f w ≠ 0 := fun w hw e =>
    hp (le_antisymm ((h.2 w hw).trans_eq e) (T.nonneg p))
  rcases lt_trichotomy j 0 with hj | hj | hj
  · exfalso
    have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    refine free (z - Q) (mem_uIcc.2 (.inr ⟨?_, ?_⟩)) ((hper.sub_eq z).trans hz)
    · nlinarith [le_max_right p y]
    · linarith [min_le_left p y]
  · exact hj
  · exfalso
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    refine free z (mem_uIcc.2 (.inl ⟨(le_max_left p y).trans h1, ?_⟩)) hz
    nlinarith [min_le_right p y]

end TreeLine

namespace Contour

/-- The line which starts at another arc is the translated one. -/
theorem lineRel_zpow {D : Type} {π : Equiv.Perm D} {ℓ : D → ℝ} [Finite D]
    (c : Contour π ℓ) (hℓ : ∀ d, 0 < ℓ d) {d : D} (k : ℤ) {a b : ℝ} :
    (c.line hℓ ((π ^ k) d)).LineRel a b ↔
      (c.line hℓ d).LineRel (arcStart π ℓ d k + a) (arcStart π ℓ d k + b) := by
  simp only [TreeLine.LineRel, line, c.height_zpow, ← image_const_add_uIcc, forall_mem_image]

end Contour

namespace FatGraph

variable {G : FatGraph}

theorem zpow_eq_mul_steps {d : G.Dart} {k : ℤ} (h : (G.σ ^ k) d = d) :
    ∃ j : ℤ, k = j * G.steps d d := by
  obtain ⟨i, hi⟩ := exists_eq_mul_steps (n := orderOf G.σ) (d := d)
    (by rw [pow_orderOf_eq_one]; rfl)
  obtain ⟨r, q, -, rfl, -, -⟩ := Contour.exists_mod_div G.σ k
  have hr : (G.σ ^ r) d = d := by
    rwa [zpow_add, mul_comm q, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one,
      one_zpow, mul_one] at h
  obtain ⟨a, ha⟩ := exists_eq_mul_steps hr
  refine ⟨a + q * i, ?_⟩
  rw [ha, hi]
  push_cast
  ring

theorem arcStart_mul_of_fixed {ℓ : G.Dart → ℝ} {d : G.Dart} {s : ℤ} (h : (G.σ ^ s) d = d)
    (j : ℤ) : Contour.arcStart G.σ ℓ d (j * s) = j * Contour.arcStart G.σ ℓ d s := by
  have hj : ∀ j : ℤ, (G.σ ^ (j * s)) d = d := fun j => by
    rw [mul_comm, zpow_mul]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h j
  induction j using Int.induction_on with
  | zero => simp [Contour.arcStart_zero]
  | succ i ih =>
    rw [add_mul, one_mul, Contour.arcStart_add, hj, ih]
    push_cast
    ring
  | pred i ih =>
    have := Contour.arcStart_add (π := G.σ) (ℓ := ℓ) d ((-(i : ℤ) - 1) * s) s
    rw [hj, show (-(i : ℤ) - 1) * s + s = -(i : ℤ) * s by ring, ih] at this
    push_cast at this ⊢
    linarith

theorem periodic_height_turn {ℓ : G.Dart → ℝ} (c : Contour G.σ ℓ) {d : G.Dart} {s : ℤ}
    (h : (G.σ ^ s) d = d) :
    Function.Periodic (c.height d) (Contour.arcStart G.σ ℓ d s) := fun t => by
  rw [add_comm, ← c.height_zpow, h]

theorem zpow_steps_self (d : G.Dart) : (G.σ ^ (G.steps d d : ℤ)) d = d := by
  rw [zpow_natCast, pow_steps (SameVertex.refl G d)]

/-- The start of the next turn. -/
theorem arcStart_add_turn {ℓ : G.Dart → ℝ} (d : G.Dart) (n j : ℤ) :
    Contour.arcStart G.σ ℓ d (n + j * G.steps d d) =
      Contour.arcStart G.σ ℓ d n + j * Contour.arcStart G.σ ℓ d (G.steps d d) := by
  have hj : (G.σ ^ (j * G.steps d d)) d = d := by
    rw [mul_comm, zpow_mul]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (zpow_steps_self d) j
  rw [add_comm, Contour.arcStart_add, hj, arcStart_mul_of_fixed (zpow_steps_self d), add_comm]

namespace FatMap

section MarkedTurn

variable (g : FatMap G G)

/-- The darts of the target passed by the first strands from the dart `d` forward to the dart
`k` steps on, counted negatively backwards. -/
def markedTurn (d : G.Dart) (k : ℤ) : ℤ :=
  (∑ i ∈ Finset.range k.toNat,
      (g.arcLen (g.first ((G.σ ^ (i : ℤ)) d)) (g.first ((G.σ ^ ((i : ℤ) + 1)) d)) : ℤ)) -
    ∑ i ∈ Finset.range (-k).toNat,
      (g.arcLen (g.first ((G.σ ^ (-(i : ℤ) - 1)) d)) (g.first ((G.σ ^ (-(i : ℤ))) d)) : ℤ)

theorem markedTurn_zero (d : G.Dart) : g.markedTurn d 0 = 0 := by simp [markedTurn]

theorem markedTurn_add_one (d : G.Dart) (k : ℤ) :
    g.markedTurn d (k + 1) = g.markedTurn d k +
      g.arcLen (g.first ((G.σ ^ k) d)) (g.first ((G.σ ^ (k + 1)) d)) := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp only [markedTurn, show ((n : ℤ) + 1).toNat = n + 1 by omega,
      show (-((n : ℤ) + 1)).toNat = 0 by omega, Int.toNat_natCast,
      show (-(n : ℤ)).toNat = 0 by omega, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, sub_zero]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
    rw [sub_add_cancel, markedTurn, markedTurn, show (-(n : ℤ) - 1).toNat = 0 by omega,
      show (-(-(n : ℤ) - 1)).toNat = n + 1 by omega, show (-(-(n : ℤ))).toNat = n by omega,
      show (-(n : ℤ)).toNat = 0 by omega, Finset.sum_range_succ]
    ring

theorem markedTurn_add (d : G.Dart) (i j : ℤ) :
    g.markedTurn d (i + j) = g.markedTurn d i + g.markedTurn ((G.σ ^ i) d) j := by
  induction j using Int.induction_on with
  | zero => simp [markedTurn_zero]
  | succ k ih =>
    rw [← add_assoc, markedTurn_add_one, markedTurn_add_one, ih, ← Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm (k : ℤ) i,
      add_comm ((k : ℤ) + 1) i, add_assoc i, add_assoc (g.markedTurn d i)]
  | pred k ih =>
    have h1 := g.markedTurn_add_one d (i + (-(k : ℤ) - 1))
    have h2 := g.markedTurn_add_one ((G.σ ^ i) d) (-(k : ℤ) - 1)
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
      add_comm (-(k : ℤ) - 1) i, add_comm (-(k : ℤ) - 1 + 1) i, ← add_assoc i] at h2
    rw [show i + (-(k : ℤ) - 1) + 1 = i + -(k : ℤ) by ring] at h1 h2
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at h2
    linarith

theorem zpow_markedTurn (d : G.Dart) (k : ℤ) :
    (G.σ ^ g.markedTurn d k) (g.base d) = g.base ((G.σ ^ k) d) := by
  have step : ∀ k : ℤ, (G.σ ^ (g.arcLen (g.first ((G.σ ^ k) d))
      (g.first ((G.σ ^ (k + 1)) d)) : ℤ)) (g.base ((G.σ ^ k) d)) =
        g.base ((G.σ ^ (k + 1)) d) := fun k => by
    rw [zpow_natCast, ← g.over_first, ← g.over_first]
    refine g.pow_arcLen ?_
    rw [g.over_first, g.over_first, add_comm, zpow_one_add, Equiv.Perm.mul_apply]
    exact g.toWalkMap.sameVertex_base (sameVertex_σ _)
  induction k using Int.induction_on with
  | zero => simp [markedTurn_zero]
  | succ i ih =>
    rw [markedTurn_add_one, add_comm (g.markedTurn d i), zpow_add, Equiv.Perm.mul_apply, ih, step]
  | pred i ih =>
    have h := step (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [← sub_add_cancel (-(i : ℤ)) 1, markedTurn_add_one, sub_add_cancel,
      add_comm (g.markedTurn d _), zpow_add, Equiv.Perm.mul_apply, ← h] at ih
    exact (G.σ ^ _).injective ih

/-- Round a vertex the first strands turn once. -/
theorem markedTurn_steps (d : G.Dart) :
    g.markedTurn d (G.steps d d) = G.steps (g.base d) (g.base d) := by
  set N := G.steps d d
  have hN : 0 < N := steps_pos (SameVertex.refl G d)
  have hsum : ∀ i : ℕ, 0 < i → i < N →
      g.markedTurn d i = g.arcLen (g.first d) (g.first ((G.σ ^ i) d)) := by
    intro i
    induction i with
    | zero => exact fun h => absurd h (Nat.lt_irrefl 0)
    | succ i ih =>
      intro _ hi
      rw [Nat.cast_succ, markedTurn_add_one, ← Nat.cast_succ, zpow_natCast, zpow_natCast]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp [markedTurn_zero]
      · rw [ih hi0 (by omega)]
        exact_mod_cast g.arcLen_add
          (g.ordered _ _ _ rfl rfl rfl (btw_pow (a := d) hi0 i.lt_succ_self hi))
  obtain ⟨i, hi⟩ : ∃ i, N = i + 1 := ⟨N - 1, by omega⟩
  rw [hi, Nat.cast_succ, markedTurn_add_one, ← Nat.cast_succ, zpow_natCast, zpow_natCast,
    Nat.succ_eq_add_one, ← hi,
    pow_steps (SameVertex.refl G d)]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [markedTurn_zero, g.arcLen_self, g.over_first]
  · rw [hsum i hi0 (by omega), ← g.over_first d]
    have hne : g.first d ≠ g.first ((G.σ ^ i) d) := fun he =>
      pow_ne_pow (a := d) (i := 0) hi0 (by omega) (congrArg Sigma.fst he)
    exact_mod_cast g.arcLen_add_arcLen (by
      rw [g.over_first, g.over_first]
      exact g.toWalkMap.sameVertex_base (sameVertex_σ_pow d i)) hne

end MarkedTurn

namespace Folding

open Rectangles

variable {g : FatMap G G} (R : g.Folding)

/-- Where the lift of a strand forward from another one starts. -/
def forwardPos (x u : g.Strands) : ℝ :=
  Contour.arcStart G.σ R.wid x.over (g.arcLen x u) + g.widthBefore R.wid R.r u

theorem turn_pos (d : G.Dart) :
    R.wid d ≤ Contour.arcStart G.σ R.wid d (G.steps d d) := by
  have h1 := Contour.arcStart_add_one (π := G.σ) (ℓ := R.wid) d 0
  simp only [Contour.arcStart_zero, zero_add, zpow_zero, Equiv.Perm.one_apply] at h1
  rw [← h1]
  exact (Contour.strictMono_arcStart (π := G.σ) R.wid_pos d).monotone
    (by have := steps_pos (SameVertex.refl G d); omega)

/-- Forward, every strand is after the strand. -/
theorem le_forwardPos {x u : g.Strands} (hv : G.SameVertex x.over u.over) :
    g.widthBefore R.wid R.r x + R.wid x.1 / R.r ≤ R.forwardPos x u := by
  unfold forwardPos
  by_cases hl : g.lt x u
  · rw [g.arcLen_of_lt hl, Nat.cast_zero, Contour.arcStart_zero, zero_add]
    exact R.widthBefore_add_le_of_lt hl
  · rw [g.arcLen_of_not_lt hl]
    have h1 := Contour.arcStart_add_one (π := G.σ) (ℓ := R.wid) x.over 0
    simp only [Contour.arcStart_zero, zero_add, zpow_zero, Equiv.Perm.one_apply] at h1
    have := steps_pos hv
    have := (Contour.strictMono_arcStart (π := G.σ) R.wid_pos x.over).monotone
      (show (1 : ℤ) ≤ (G.steps x.over u.over : ℤ) by omega)
    linarith [R.widthBefore_nonneg u, R.widthBefore_add_le x]

/-- Forward, another strand is before the end of the turn. -/
theorem forwardPos_add_le {x u : g.Strands} (hv : G.SameVertex x.over u.over) (hne : u ≠ x) :
    R.forwardPos x u + R.wid u.1 / R.r ≤ g.widthBefore R.wid R.r x +
      Contour.arcStart G.σ R.wid x.over (G.steps x.over x.over) := by
  have hQ := R.turn_pos x.over
  have huW := R.widthBefore_add_le u
  have hx0 := R.widthBefore_nonneg x
  unfold forwardPos
  by_cases hl : g.lt x u
  · rw [g.arcLen_of_lt hl, Nat.cast_zero, Contour.arcStart_zero, zero_add]
    rw [← g.lt_over x u hl] at huW
    linarith
  rw [g.arcLen_of_not_lt hl]
  by_cases ho : x.over = u.over
  · rw [← ho] at huW ⊢
    have hlt : g.lt u x := (g.lt_total x u ho (Ne.symm hne)).resolve_left hl
    linarith [R.widthBefore_add_le_of_lt hlt]
  · have hlt := steps_lt_self hv ho
    have := (Contour.strictMono_arcStart (π := G.σ) R.wid_pos x.over).monotone
      (show (G.steps x.over u.over : ℤ) + 1 ≤ (G.steps x.over x.over : ℤ) by omega)
    rw [Contour.arcStart_add_one, zpow_natCast, pow_steps hv] at this
    linarith

/-- In cyclic order the forward lifts are in order. -/
theorem forwardPos_le {x u y : g.Strands} (h : CycBtw g.lt x u y) :
    R.forwardPos x u + R.wid u.1 / R.r ≤ R.forwardPos x y := by
  obtain ⟨hxu, hxy⟩ := g.sameVertex_over_of_cycBtw h
  have := R.le_forwardPos (hxu.symm.trans hxy)
  unfold forwardPos at this ⊢
  rw [← g.arcLen_add h, Nat.cast_add, Contour.arcStart_add, zpow_natCast, g.pow_arcLen hxu]
  linarith

/-- The height at a forward lift. -/
theorem height_forwardPos {x u : g.Strands} (hv : G.SameVertex x.over u.over) (s : ℝ) :
    R.cross.height x.over (R.forwardPos x u + s) =
      R.cross.height u.over (g.widthBefore R.wid R.r u + s) := by
  conv_rhs => rw [← g.pow_arcLen hv, ← zpow_natCast, R.cross.height_zpow]
  rw [forwardPos, add_assoc]

/-- A zero over a marked vertex lies in a marked strand. -/
theorem exists_zero_strand {h : G.Dart} (hm : h ∈ G.marked) :
    ∃ u : g.Strands, u.IsMarked ∧ G.SameVertex h u.over ∧ ∃ s ∈ Icc 0 (R.wid u.1),
      R.cross.height u.over (g.widthBefore R.wid R.r u + s / R.r) = 0 := by
  obtain ⟨c, hc, hv⟩ := g.exists_marked_over h hm
  obtain ⟨τ, hτ⟩ := R.cross.exists_height_eq_zero c
  obtain ⟨n, k, s, -, hs, rfl⟩ := Contour.exists_lift (π := G.σ) R.wid_pos c τ
  rw [R.cross.height_lift] at hτ
  have hcn : (G.σ ^ n) c ∈ G.marked := pow_mem_marked hc n
  refine ⟨g.first ((G.σ ^ n) c), g.isMarked_first hcn, ?_, s, Ico_subset_Icc_self hs, ?_⟩
  · rw [g.over_first]
    exact hv.symm.trans (g.toWalkMap.sameVertex_base (sameVertex_σ_pow c n))
  · have := R.height_marked _ hcn s (Ico_subset_Icc_self hs)
    rw [hτ, zero_div] at this
    exact this

/-- **At a junction** a folded pair turns as the junction does. -/
theorem eq_junctionTurn {x y : g.Strands} (hxy : x.SameVertex y) (hx : ¬ x.IsMarked)
    (hv : x.over ∈ G.marked) {t t' : ℝ} (ht : t ∈ Ioo 0 (R.wid x.1))
    (ht' : t' ∈ Ioo 0 (R.wid y.1))
    (hne : R.cross.height x.over (g.widthBefore R.wid R.r x + t / R.r) ≠ 0) {n : ℤ}
    (hn : (G.σ ^ n) x.over = y.over)
    (hl : (R.cross.line R.wid_pos x.over).LineRel (g.widthBefore R.wid R.r x + t / R.r)
      (Contour.arcStart G.σ R.wid x.over n + (g.widthBefore R.wid R.r y + t' / R.r))) :
    (x = y ∧ n = 0) ∨ (x ≠ y ∧ g.IsFree x y ∧ n = g.arcLen x y) ∨
      (x ≠ y ∧ ¬ g.IsFree x y ∧ n = -(g.arcLen y x : ℤ)) := by
  set e := x.over
  set Q := Contour.arcStart G.σ R.wid e (G.steps e e) with hQdef
  have hfix := zpow_steps_self e
  have hper : Function.Periodic (R.cross.line R.wid_pos e).f Q := periodic_height_turn _ hfix
  have hQ : 0 < Q := (R.wid_pos e).trans_le (R.turn_pos e)
  have hr := R.r_pos
  have hxy' := g.sameVertex_over hxy
  have hy : ¬ y.IsMarked := fun h => hx ((g.isMarked_iff_of_sameVertex hxy).2 h)
  obtain ⟨u, hu, huv, s, hs, hz⟩ := R.exists_zero_strand hv
  have hux : u ≠ x := fun h => hx (h ▸ hu)
  have hz' : (R.cross.line R.wid_pos e).f (R.forwardPos x u + s / R.r) = 0 :=
    (R.height_forwardPos huv _).trans hz
  have u1 := R.le_forwardPos huv
  have u2 := R.forwardPos_add_le huv hux
  have hs0 : 0 ≤ s / R.r := div_nonneg hs.1 hr.le
  have hs1 : s / R.r ≤ R.wid u.1 / R.r := div_le_div_of_nonneg_right hs.2 hr.le
  have ht0 : 0 < t / R.r := div_pos ht.1 hr
  have ht1 : t / R.r < R.wid x.1 / R.r := div_lt_div_of_pos_right ht.2 hr
  have ht0' : 0 < t' / R.r := div_pos ht'.1 hr
  have ht1' : t' / R.r < R.wid y.1 / R.r := div_lt_div_of_pos_right ht'.2 hr
  by_cases heq : x = y
  · subst heq
    obtain ⟨j, hj⟩ := zpow_eq_mul_steps hn
    rw [hj, arcStart_mul_of_fixed hfix, ← hQdef, add_comm ((j : ℝ) * Q)] at hl
    obtain rfl := TreeLine.eq_zero_of_lineRel _ hper hQ hne hz'
      (max_le (by linarith) (by linarith))
      (by rw [← sub_le_iff_le_add]; exact le_min (by linarith) (by linarith)) hl
    exact .inl ⟨rfl, by rw [hj, zero_mul]⟩
  · have huy : u ≠ y := fun h => hy (h ▸ hu)
    have y1 := R.le_forwardPos hxy'
    have y2 := R.forwardPos_add_le hxy' (Ne.symm heq)
    obtain ⟨j, hj⟩ : ∃ j : ℤ, n = g.arcLen x y + j * G.steps e e := by
      have h1 : (G.σ ^ (n - g.arcLen x y)) e = e := by
        rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, hn, zpow_neg,
          Equiv.Perm.inv_eq_iff_eq, zpow_natCast, g.pow_arcLen hxy']
      obtain ⟨j, hj⟩ := zpow_eq_mul_steps h1
      exact ⟨j, by omega⟩
    have e0 : Contour.arcStart G.σ R.wid e n + (g.widthBefore R.wid R.r y + t' / R.r) =
        R.forwardPos x y + t' / R.r + j * Q := by
      rw [hj, arcStart_add_turn, forwardPos]
      ring
    rw [e0] at hl
    rcases g.cycBtw_or_cycBtw hxy' huv heq (Ne.symm hux) (Ne.symm huy) with hb | hb
    · -- the zero is beyond
      have hfree : g.IsFree x y :=
        g.isFree_of_cycBtw hxy hx hu (g.cycBtw_rotate (g.cycBtw_rotate hb))
      have hle := R.forwardPos_le hb
      obtain rfl := TreeLine.eq_zero_of_lineRel _ hper hQ hne hz'
        (max_le (by linarith) (by linarith))
        (by rw [← sub_le_iff_le_add]; exact le_min (by linarith) (by linarith)) hl
      exact .inr (.inl ⟨heq, hfree, by rw [hj, zero_mul, add_zero]⟩)
    · have hle := R.forwardPos_le hb
      have hnf : ¬ g.IsFree x y := fun hf => hf u hu hb
      rw [show R.forwardPos x y + t' / R.r + j * Q =
        R.forwardPos x y + t' / R.r - Q + (j + 1 : ℤ) * Q by push_cast; ring] at hl
      have := TreeLine.eq_zero_of_lineRel _ hper hQ hne hz'
        (max_le (by linarith) (by linarith))
        (by rw [← sub_le_iff_le_add]; exact le_min (by linarith) (by linarith)) hl
      refine .inr (.inr ⟨heq, hnf, ?_⟩)
      have hsum := g.arcLen_add_arcLen hxy' heq
      obtain rfl : j = -1 := by omega
      rw [hj]
      simp only [e]
      omega

/-- The start of the lift of the first strand of the dart `k` steps round a vertex. -/
def markedPos (d : G.Dart) (k : ℤ) : ℝ :=
  Contour.arcStart G.σ R.wid (g.base d) (g.markedTurn d k) +
    g.widthBefore R.wid R.r (g.first ((G.σ ^ k) d))

theorem markedPos_add_wid_le (d : G.Dart) (k : ℤ) :
    R.markedPos d k + R.wid ((G.σ ^ k) d) / R.r ≤ R.markedPos d (k + 1) := by
  have h := R.le_forwardPos (x := g.first ((G.σ ^ k) d)) (u := g.first ((G.σ ^ (k + 1)) d)) (by
    rw [g.over_first, g.over_first, add_comm, zpow_one_add, Equiv.Perm.mul_apply]
    exact g.toWalkMap.sameVertex_base (sameVertex_σ _))
  rw [show (g.first ((G.σ ^ k) d)).1 = (G.σ ^ k) d from rfl, forwardPos, g.over_first] at h
  rw [markedPos, markedPos, g.markedTurn_add_one, Contour.arcStart_add, g.zpow_markedTurn]
  linarith

theorem monotone_markedPos (d : G.Dart) : Monotone (R.markedPos d) :=
  monotone_int_of_le_succ fun k => by
    linarith [R.markedPos_add_wid_le d k, div_pos (R.wid_pos ((G.σ ^ k) d)) R.r_pos]

/-- The lifts of the first strands are in the order of the source. -/
theorem markedPos_le {d : G.Dart} {i j : ℤ} {s s' : ℝ} (hs : s ∈ Ioo 0 (R.wid ((G.σ ^ i) d)))
    (hs' : s' ∈ Ioo 0 (R.wid ((G.σ ^ j) d)))
    (h : Contour.arcStart G.σ R.wid d i + s ≤ Contour.arcStart G.σ R.wid d j + s') :
    R.markedPos d i + s / R.r ≤ R.markedPos d j + s' / R.r := by
  have hr := R.r_pos
  rcases lt_trichotomy i j with hij | rfl | hij
  · linarith [R.markedPos_add_wid_le d i, R.monotone_markedPos d (show i + 1 ≤ j by omega),
      div_lt_div_of_pos_right hs.2 hr, div_pos hs'.1 hr]
  · linarith [div_le_div_of_nonneg_right (show s ≤ s' by linarith) hr.le]
  · exfalso
    have := (Contour.strictMono_arcStart (π := G.σ) R.wid_pos d).monotone
      (show j + 1 ≤ i by omega)
    rw [Contour.arcStart_add_one] at this
    linarith [hs.1, hs'.2]

theorem markedPos_add_steps (d : G.Dart) (k : ℤ) :
    R.markedPos d (k + G.steps d d) = R.markedPos d k +
      Contour.arcStart G.σ R.wid (g.base d) (G.steps (g.base d) (g.base d)) := by
  rw [markedPos, markedPos, add_comm k, g.markedTurn_add, g.markedTurn_steps,
    zpow_steps_self, add_comm (G.steps d d : ℤ) k, zpow_add, Equiv.Perm.mul_apply,
    zpow_steps_self, add_comm ((G.steps (g.base d) (g.base d)) : ℤ) _]
  have := arcStart_add_turn (ℓ := R.wid) (g.base d) (g.markedTurn d k) 1
  rw [one_mul, Int.cast_one, one_mul] at this
  rw [this]
  ring

/-- The height at the lift of a point of a first strand. -/
theorem height_markedPos {d : G.Dart} (hd : d ∈ G.marked) {k : ℤ} {s : ℝ}
    (hs : s ∈ Icc 0 (R.wid ((G.σ ^ k) d))) :
    R.cross.height (g.base d) (R.markedPos d k + s / R.r) =
      R.cross.height d (Contour.arcStart G.σ R.wid d k + s) / R.r := by
  have hm : (G.σ ^ k) d ∈ G.marked :=
    (show G.SameVertex d ((G.σ ^ k) d) from ⟨k, rfl⟩).mem_marked.1 hd
  have h := R.height_marked _ hm s hs
  simp only [tailImage, g.over_first] at h
  rw [markedPos, add_assoc, ← R.cross.height_zpow, g.zpow_markedTurn, h, R.cross.height_zpow]

/-- **At a marked vertex** a folded pair turns in the order of the source. -/
theorem eq_markedTurn {d : G.Dart} (hd : d ∈ G.marked) {k k' : ℤ} {t t' : ℝ}
    (ht : t ∈ Ioo 0 (R.wid ((G.σ ^ k) d))) (ht' : t' ∈ Ioo 0 (R.wid ((G.σ ^ k') d)))
    (hne : R.cross.height ((G.σ ^ k) d) t ≠ 0)
    (hs : (R.cross.line R.wid_pos d).LineRel (Contour.arcStart G.σ R.wid d k + t)
      (Contour.arcStart G.σ R.wid d k' + t'))
    {n : ℤ} (hn : (G.σ ^ n) (g.first ((G.σ ^ k) d)).over = (g.first ((G.σ ^ k') d)).over)
    (hl : (R.cross.line R.wid_pos (g.first ((G.σ ^ k) d)).over).LineRel
      (R.tailImage ((G.σ ^ k) d, t)).2
      (Contour.arcStart G.σ R.wid (g.first ((G.σ ^ k) d)).over n +
        (R.tailImage ((G.σ ^ k') d, t')).2)) :
    n = g.markedTurn d k' - g.markedTurn d k := by
  set L := R.cross.line R.wid_pos d
  have hr := R.r_pos
  set A := Contour.arcStart G.σ R.wid d
  set Qs := A (G.steps d d) with hQs
  have hfix := zpow_steps_self d
  have hsper : Function.Periodic L.f Qs := periodic_height_turn _ hfix
  have hQs0 : 0 < Qs := (R.wid_pos d).trans_le (R.turn_pos d)
  rw [R.cross.height_zpow] at hne
  -- a zero after both points and before the next turn
  obtain ⟨z₀, hz₀⟩ := L.exists_zero
  obtain ⟨z, hzI, hze⟩ := hsper.exists_mem_Ico hQs0 z₀ (min (A k + t) (A k' + t'))
  rw [hz₀] at hze
  have hzb : max (A k + t) (A k' + t') < z := by
    by_contra hle
    exact hne (le_antisymm ((hs.2 z ⟨hzI.1, not_lt.1 hle⟩).trans_eq hze.symm) (L.nonneg _))
  obtain ⟨i, hi⟩ := Contour.exists_mem_arc R.wid_pos d (π := G.σ) z
  set s := z - A i with hsdef
  have hzs : A i + s = z := by ring
  have hzne : A i ≠ z := fun he => by
    refine R.corner_ne_zero ((G.σ ^ i) d)
      ((show G.SameVertex d ((G.σ ^ i) d) from ⟨i, rfl⟩).mem_marked.1 hd) ?_
    rw [R.cross.height_zpow, add_zero, show Contour.arcStart G.σ R.wid d i = z from he]
    exact hze.symm
  have hsI : s ∈ Ioo 0 (R.wid ((G.σ ^ i) d)) := by
    have h2 := hi.2
    rw [Contour.arcStart_add_one] at h2
    exact ⟨sub_pos.2 (lt_of_le_of_ne hi.1 hzne), by linarith [hsdef]⟩
  -- in the target
  set e := g.base d
  set Q := Contour.arcStart G.σ R.wid e (G.steps e e)
  have hper : Function.Periodic (R.cross.line R.wid_pos e).f Q :=
    periodic_height_turn _ (zpow_steps_self e)
  have hQ : 0 < Q := (R.wid_pos e).trans_le (R.turn_pos e)
  have hz : (R.cross.line R.wid_pos e).f (R.markedPos d i + s / R.r) = 0 := by
    show R.cross.height e _ = 0
    rw [R.height_markedPos hd (Ioo_subset_Icc_self hsI), hzs,
      show R.cross.height d z = 0 from hze.symm, zero_div]
  have hp : (R.cross.line R.wid_pos e).f (R.markedPos d k + t / R.r) ≠ 0 := by
    show R.cross.height e _ ≠ 0
    rw [R.height_markedPos hd (Ioo_subset_Icc_self ht)]
    exact div_ne_zero hne hr.ne'
  rw [g.over_first, g.over_first, ← g.zpow_markedTurn d k, ← g.zpow_markedTurn d k',
    ← Equiv.Perm.mul_apply, ← zpow_add] at hn
  obtain ⟨j, hj⟩ : ∃ j : ℤ, n + g.markedTurn d k = g.markedTurn d k' + j * G.steps e e := by
    have h1 : (G.σ ^ (n + g.markedTurn d k - g.markedTurn d k')) e = e := by
      rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, hn, zpow_neg, Equiv.Perm.inv_eq_iff_eq]
    obtain ⟨j, hj⟩ := zpow_eq_mul_steps h1
    exact ⟨j, by omega⟩
  simp only [tailImage] at hl
  rw [g.over_first, ← g.zpow_markedTurn d k, R.cross.lineRel_zpow R.wid_pos,
    ← add_assoc (Contour.arcStart G.σ R.wid e _) (Contour.arcStart G.σ R.wid _ n),
    ← Contour.arcStart_add, add_comm (g.markedTurn d k) n, hj, arcStart_add_turn] at hl
  replace hl : (R.cross.line R.wid_pos e).LineRel (R.markedPos d k + t / R.r)
      (R.markedPos d k' + t' / R.r + j * Q) := by
    convert hl using 1 <;> simp only [markedPos] <;> ring
  -- the images are in the order of the lifts
  have next : ∀ {m : ℤ} {τ : ℝ}, τ ∈ Ioo 0 (R.wid ((G.σ ^ m) d)) →
      z ≤ A m + τ + Qs →
      R.markedPos d i + s / R.r ≤ R.markedPos d m + τ / R.r + Q := by
    intro m τ hτ hle
    have hm : (G.σ ^ (m + G.steps d d : ℤ)) d = (G.σ ^ m) d := by
      rw [zpow_add, Equiv.Perm.mul_apply, hfix]
    have hA : A (m + G.steps d d) = A m + Qs := by
      have := arcStart_add_turn (ℓ := R.wid) d m 1
      rwa [one_mul, Int.cast_one, one_mul] at this
    have := R.markedPos_le hsI (j := m + G.steps d d) (by rwa [hm]) (by
      rw [show Contour.arcStart G.σ R.wid d i + s = z from hzs,
        show Contour.arcStart G.σ R.wid d (m + G.steps d d) = A m + Qs from hA]
      linarith)
    rw [R.markedPos_add_steps] at this
    linarith
  have h1 := R.markedPos_le ht hsI (by linarith [le_max_left (A k + t) (A k' + t')])
  have h2 := R.markedPos_le ht' hsI (by linarith [le_max_right (A k + t) (A k' + t')])
  have h3 := next ht (by linarith [hzI.2, min_le_left (A k + t) (A k' + t')])
  have h4 := next ht' (by linarith [hzI.2, min_le_right (A k + t) (A k' + t')])
  obtain rfl := TreeLine.eq_zero_of_lineRel _ hper hQ hp hz (max_le h1 h2)
    (by rw [← sub_le_iff_le_add]; exact le_min (by linarith) (by linarith)) hl
  linarith

end Folding

end FatMap

end FatGraph

end Surface

end
