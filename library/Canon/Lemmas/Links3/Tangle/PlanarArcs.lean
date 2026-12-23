/-
Tangles made of arcs in a plane, and examples of tangles with an arch beside strands.
-/
import Canon.Published3.Tangle.Oriented
import Canon.Tangle.Diagram

/-!
# Tangles in a plane

Disjoint arcs in a strip of the plane form a tangle whose diagram has no crossings.  This file makes
such tangles, and with them examples for tests: an arch with straight strands beside it, a tangle
whose arcs all turn back, and an arch that is crossed by a strand.

## Main definitions

* `Published3.PlanarArcs`: disjoint arcs in a strip of the plane; `PlanarArcs.tangle`: their tangle.
* `Published3.PlanarArcs.arch`, `Published3.PlanarArcs.turnback`, `Published3.PlanarArcs.crossed`:
  the examples.
-/

namespace Published3

open Set
open scoped ContDiff

variable {a : ℕ}

theorem PlanarArcs.hasDerivAt {x z : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hz : ContDiff ℝ ∞ z) (t : ℝ) :
    HasDerivAt (fun t => (x t, (0 : ℝ), z t)) (deriv x t, 0, deriv z t) t :=
  ((hx.differentiable (by simp)) t).hasDerivAt.prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk ((hz.differentiable (by simp)) t).hasDerivAt)

/-- Disjoint arcs `t ↦ (x i t, z i t)` in the strip `0 ≤ z ≤ 1` of the plane. -/
structure PlanarArcs (a : ℕ) where
  w : ℝ
  x : Fin a → ℝ → ℝ
  z : Fin a → ℝ → ℝ
  w_pos : 0 < w
  contDiff_x (i) : ContDiff ℝ ∞ (x i)
  contDiff_z (i) : ContDiff ℝ ∞ (z i)
  deriv_ne_zero (i t) : (deriv (x i) t, deriv (z i) t) ≠ 0
  injective (i i') : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, x i t = x i' t' →
    z i t = z i' t' → i = i' ∧ t = t'
  x_mem (i) : ∀ t ∈ Icc (0 : ℝ) 1, 0 < x i t ∧ x i t < w
  z_mem (i) : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < z i t ∧ z i t < 1
  z_ends (i) : (z i 0 = 0 ∨ z i 0 = 1) ∧ (z i 1 = 0 ∨ z i 1 = 1)

/-- The tangle of arcs in the plane `y = 0`. -/
def PlanarArcs.tangle (P : PlanarArcs a) : TangleB a 0 where
  width := P.w
  height := 1
  width_pos := P.w_pos
  height_pos := one_pos
  arc i t := (P.x i t, 0, P.z i t)
  circle j := j.elim0
  arc_contDiff i := (P.contDiff_x i).prodMk (contDiff_const.prodMk (P.contDiff_z i))
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ h := by
    rw [(PlanarArcs.hasDerivAt (P.contDiff_x i) (P.contDiff_z i) t).deriv] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact P.deriv_ne_zero i t (Prod.ext h1 (Prod.mk.inj h2).2)
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t ht t' ht' h := P.injective i i' t ht t' ht' (congrArg Prod.fst h)
    (congrArg (fun p => p.2.2) h)
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox i t ht := ⟨(P.x_mem i t (Ioo_subset_Icc_self ht)).1,
    (P.x_mem i t (Ioo_subset_Icc_self ht)).2, by norm_num, by norm_num, (P.z_mem i t ht).1,
    (P.z_mem i t ht).2⟩
  circle_mem_openBox j := j.elim0
  arc_zero_mem i := ⟨(P.x_mem i 0 (by simp)).1, (P.x_mem i 0 (by simp)).2, rfl, (P.z_ends i).1⟩
  arc_one_mem i := ⟨(P.x_mem i 1 (by simp)).1, (P.x_mem i 1 (by simp)).2, rfl, (P.z_ends i).2⟩

theorem PlanarArcs.eq_of_proj_eq {p q : ℝ × ℝ × ℝ} (h : TangleB.proj p = TangleB.proj q) (hp : p.2.1 = 0)
    (hq : q.2.1 = 0) : p = q := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (Prod.ext (hp.trans hq.symm) h2)

/-- A tangle whose points lie in the plane `y = 0` has no crossings. -/
theorem PlanarArcs.crossings_eq_empty {c : ℕ} {T : TangleB a c} (h : ∀ p ∈ T.carrier, p.2.1 = 0) :
    T.crossings = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
  obtain ⟨p, hp, p', hp', hne, h1, h2⟩ := hq
  exact hne (PlanarArcs.eq_of_proj_eq (h1.trans h2.symm) (h p hp) (h p' hp'))

/-- A tangle whose points lie in the plane `y = 0` and whose projected velocity vanishes nowhere has
a generic projection. -/
theorem PlanarArcs.hasGenericProjection {c : ℕ} {T : TangleB a c} (h : ∀ p ∈ T.carrier, p.2.1 = 0)
    (h' : ∀ j ∈ T.jets, TangleB.proj j.2 ≠ 0) : T.HasGenericProjection := by
  have key : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, TangleB.proj p = TangleB.proj q → p = q :=
    fun p hp q hq hpq => PlanarArcs.eq_of_proj_eq hpq (h p hp) (h q hq)
  have hj : ∀ j ∈ T.jets, j.1 ∈ T.carrier := by
    rintro j (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
    · exact .inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    · exact .inr (mem_iUnion.2 ⟨k, t, rfl⟩)
  exact ⟨h', fun j hj1 j' hj2 hne hp => absurd (key _ (hj j hj1) _ (hj j' hj2) hp) hne,
    fun p hp q hq _ _ hpq _ => .inl (key p hp q hq hpq)⟩

/-- The diagram of arcs in the plane `y = 0` is generic and has no crossings. -/
theorem PlanarArcs.diagram (P : PlanarArcs a) :
    P.tangle.HasGenericProjection ∧ P.tangle.crossings = ∅ := by
  have h : ∀ p ∈ P.tangle.carrier, p.2.1 = 0 := by
    rintro _ (h | h)
    · obtain ⟨i, t, _, rfl⟩ := mem_iUnion.1 h
      rfl
    · exact (mem_iUnion.1 h).choose.elim0
  refine ⟨hasGenericProjection h ?_, crossings_eq_empty h⟩
  rintro _ (⟨i, t, _, rfl⟩ | ⟨j, _⟩)
  · have h1 : deriv (P.tangle.arc i) t = (deriv (P.x i) t, 0, deriv (P.z i) t) :=
      (PlanarArcs.hasDerivAt (P.contDiff_x i) (P.contDiff_z i) t).deriv
    change TangleB.proj (deriv (P.tangle.arc i) t) ≠ 0
    rw [h1]
    exact P.deriv_ne_zero i t
  · exact j.elim0

namespace PlanarArcs

/-! ### Examples -/

/-- How far the strand at the place `k + 1` of the top line stands to the right below. -/
def shift (i k : ℕ) : ℝ := if k + 1 < i then 0 else 2

/-- The first coordinates of the arcs: the cap between `i` and `i + 1` and the strands beside it. -/
def capX (n i : ℕ) : Fin (n + 1) → ℝ → ℝ :=
  Fin.cons (fun t => i + t) fun k t => ((k : ℕ) + 1) + shift i k * (1 - t)

/-- The heights of the arcs. -/
def capZ (n : ℕ) : Fin (n + 1) → ℝ → ℝ := Fin.cons (fun t => t * (1 - t)) fun _ t => t

theorem shift_mem (i k : ℕ) : shift i k = 0 ∧ k + 1 < i ∨ shift i k = 2 ∧ i ≤ k + 1 := by
  unfold shift
  split_ifs with h
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨rfl, not_lt.1 h⟩

/-- The cap does not meet a strand. -/
theorem cap_ne_strand {i k : ℕ} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : i + t = (k + 1) + shift i k * (1 - t')) (h' : t * (1 - t) = t') : False := by
  obtain ⟨h0, h1⟩ := ht
  rcases shift_mem i k with ⟨hs, hk⟩ | ⟨hs, hk⟩
  · have hk' : (k : ℝ) + 1 + 1 ≤ i := by exact_mod_cast hk
    rw [hs] at h
    linarith
  · have hk' : (i : ℝ) ≤ k + 1 := by exact_mod_cast hk
    rw [hs, ← h'] at h
    nlinarith [sq_nonneg (2 * t - 1)]

/-- Two strands do not meet. -/
theorem eq_of_strand_eq {i k k' : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ((k : ℝ) + 1) + shift i k * (1 - t) = (k' + 1) + shift i k' * (1 - t)) : k = k' := by
  obtain ⟨h0, h1⟩ := ht
  rcases shift_mem i k with ⟨hs, hk⟩ | ⟨hs, hk⟩ <;>
    rcases shift_mem i k' with ⟨hs', hk'⟩ | ⟨hs', hk'⟩ <;> rw [hs, hs'] at h
  · exact_mod_cast (by linarith : (k : ℝ) = k')
  · have h2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    linarith
  · have h2 : (k' : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : k' + 1 ≤ k)
    linarith
  · exact_mod_cast (by linarith : (k : ℝ) = k')

/-- A cap between the places `i` and `i + 1` of `n + 2`, with straight strands beside it. -/
def capArcs (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n + 1) : PlanarArcs (n + 1) where
  w := n + 3
  x := capX n i
  z := capZ n
  w_pos := by positivity
  contDiff_x := by
    refine Fin.cases ?_ fun k => ?_
    · exact contDiff_const.add contDiff_id
    · exact contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))
  contDiff_z := by
    refine Fin.cases ?_ fun k => ?_
    · exact contDiff_id.mul (contDiff_const.sub contDiff_id)
    · exact contDiff_id
  deriv_ne_zero := by
    refine Fin.cases (fun t h => ?_) fun k t h => ?_
    · have h3 : deriv (fun t : ℝ => (i : ℝ) + t) t = 0 := congrArg Prod.fst h
      simp at h3
    · have h3 : deriv (fun t : ℝ => t) t = 0 := congrArg Prod.snd h
      simp at h3
  injective := by
    refine Fin.cases (Fin.cases ?_ fun k' => ?_) fun k => Fin.cases ?_ fun k' => ?_
    · exact fun t _ t' _ h _ => ⟨rfl, add_left_cancel (a := (i : ℝ)) h⟩
    · exact fun t ht t' _ h h' => (cap_ne_strand ht h h').elim
    · exact fun t _ t' ht' h h' => (cap_ne_strand ht' h.symm h'.symm).elim
    · intro t ht t' _ h h'
      obtain rfl : t = t' := h'
      exact ⟨congrArg Fin.succ (Fin.ext (eq_of_strand_eq ht h)), rfl⟩
  x_mem := by
    refine Fin.cases (fun t ht => ?_) fun k t ht => ?_
    · have h3 : (1 : ℝ) ≤ i := by exact_mod_cast h1
      have h4 : (i : ℝ) ≤ n + 1 := by exact_mod_cast h2
      exact ⟨show 0 < (i : ℝ) + t by linarith [ht.1], show (i : ℝ) + t < n + 3 by linarith [ht.2]⟩
    · have h3 : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      have h4 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      have h5 : 0 ≤ shift i k * (1 - t) ∧ shift i k * (1 - t) ≤ 2 := by
        rcases shift_mem i k with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> constructor <;>
          linarith [ht.1, ht.2]
      exact ⟨show 0 < ((k : ℕ) : ℝ) + 1 + shift i k * (1 - t) by linarith [h5.1],
        show ((k : ℕ) : ℝ) + 1 + shift i k * (1 - t) < n + 3 by linarith [h5.2]⟩
  z_mem := by
    refine Fin.cases (fun t ht => ?_) fun k t ht => ht
    obtain ⟨h3, h4⟩ := ht
    exact ⟨mul_pos h3 (sub_pos.2 h4), show t * (1 - t) < 1 by nlinarith⟩
  z_ends := by
    refine Fin.cases ?_ fun k => ?_
    · exact ⟨.inl (by simp [capZ]), .inl (by simp [capZ])⟩
    · exact ⟨.inl rfl, .inr rfl⟩

theorem range_endPoint_capArcs (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n + 1) :
    range (capArcs n i h1 h2).tangle.endPoint =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 (n + 2) ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 n := by
  have hc0 : (capArcs n i h1 h2).tangle.endPoint (0, false) = ((i : ℝ), 0, 0) := by
    simp [TangleB.endPoint, capArcs, PlanarArcs.tangle, capX, capZ]
  have hc1 : (capArcs n i h1 h2).tangle.endPoint (0, true) = ((i : ℝ) + 1, 0, 0) := by
    simp [TangleB.endPoint, capArcs, PlanarArcs.tangle, capX, capZ]
  have hs0 : ∀ k : Fin n, (capArcs n i h1 h2).tangle.endPoint (k.succ, false) =
      (((k : ℕ) : ℝ) + 1 + shift i k, 0, 0) := fun k => by
    simp [TangleB.endPoint, capArcs, PlanarArcs.tangle, capX, capZ]
  have hs1 : ∀ k : Fin n, (capArcs n i h1 h2).tangle.endPoint (k.succ, true) =
      (((k : ℕ) : ℝ) + 1, 0, 1) := fun k => by
    simp [TangleB.endPoint, capArcs, PlanarArcs.tangle, capX, capZ]
  apply Subset.antisymm
  · rintro _ ⟨⟨j, b⟩, rfl⟩
    revert b
    refine Fin.cases ?_ (fun k => ?_) j
    · rintro (_ | _)
      · exact .inl ⟨i, ⟨h1, by omega⟩, hc0.symm⟩
      · exact .inl ⟨i + 1, ⟨by omega, by omega⟩, by rw [hc1]; push_cast; rfl⟩
    · rintro (_ | _)
      · rw [hs0]
        rcases shift_mem i k with ⟨hs, hk⟩ | ⟨hs, hk⟩
        · exact .inl ⟨k + 1, ⟨by omega, by omega⟩, by rw [hs]; push_cast; rw [add_zero]⟩
        · exact .inl ⟨k + 3, ⟨by omega, by omega⟩, by rw [hs]; push_cast; congr 1; ring⟩
      · exact .inr ⟨k + 1, ⟨by omega, by omega⟩, by rw [hs1]; push_cast; rfl⟩
  · rintro _ (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
    · rcases lt_trichotomy j i with h | rfl | h
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
        refine ⟨(Fin.succ ⟨k, by omega⟩, false), (hs0 _).trans ?_⟩
        rw [shift, if_pos (show k + 1 < i from h)]
        push_cast
        rw [add_zero]
      · exact ⟨_, hc0⟩
      · rcases eq_or_ne j (i + 1) with rfl | h'
        · exact ⟨_, hc1.trans (by push_cast; rfl)⟩
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
          refine ⟨(Fin.succ ⟨k, by omega⟩, false), (hs0 _).trans ?_⟩
          rw [shift, if_neg (show ¬ k + 1 < i by omega)]
          push_cast
          congr 1
          ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      exact ⟨(Fin.succ ⟨k, by omega⟩, true), (hs1 _).trans (by push_cast; rfl)⟩

/-- Two arcs below, between the places `1`, `2` and `3`, `4`, and one above, between `1` and `2`. -/
def turnbackArcs : PlanarArcs 3 where
  w := 5
  x := ![fun t => 1 + t, fun t => 3 + t, fun t => 1 + t]
  z := ![fun t => t * (1 - t), fun t => t * (1 - t), fun t => 1 - t * (1 - t)]
  w_pos := by norm_num
  contDiff_x i := by fin_cases i <;> exact contDiff_const.add contDiff_id
  contDiff_z i := by
    fin_cases i
    · exact contDiff_id.mul (contDiff_const.sub contDiff_id)
    · exact contDiff_id.mul (contDiff_const.sub contDiff_id)
    · exact contDiff_const.sub (contDiff_id.mul (contDiff_const.sub contDiff_id))
  deriv_ne_zero i t h := by
    have h1 : ∀ a : ℝ, deriv (fun t : ℝ => a + t) t = 0 → False := fun a h => by simp at h
    fin_cases i
    exacts [h1 _ (congrArg Prod.fst h), h1 _ (congrArg Prod.fst h), h1 _ (congrArg Prod.fst h)]
  injective i i' t ht t' ht' h h' := by
    obtain ⟨h0, h1⟩ := ht
    obtain ⟨h0', h1'⟩ := ht'
    fin_cases i <;> fin_cases i' <;> simp at h h' ⊢ <;>
      nlinarith [sq_nonneg (2 * t - 1), sq_nonneg (2 * t' - 1)]
  x_mem i t ht := by
    obtain ⟨h0, h1⟩ := ht
    fin_cases i <;> constructor <;> simp <;> linarith
  z_mem i t ht := by
    obtain ⟨h0, h1⟩ := ht
    fin_cases i <;> constructor <;> simp <;> nlinarith [sq_nonneg (2 * t - 1)]
  z_ends i := by fin_cases i <;> simp

theorem range_endPoint_turnbackArcs : range turnbackArcs.tangle.endPoint =
    (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 4 ∪
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 2 := by
  have h : ∀ i b, turnbackArcs.tangle.endPoint (i, b) =
      ((((if i = 1 then 3 else 1) + if b then 1 else 0 : ℕ) : ℝ), (0 : ℝ),
        if i = 2 then (1 : ℝ) else 0) := by
    intro i b
    fin_cases i <;> rcases b with _ | _ <;>
      simp [TangleB.endPoint, turnbackArcs, PlanarArcs.tangle] <;> norm_num
  apply Subset.antisymm
  · rintro _ ⟨⟨i, b⟩, rfl⟩
    rw [h]
    by_cases hi : i = 2
    · subst hi
      exact .inr ⟨1 + if b then 1 else 0, by split_ifs <;> simp, by simp⟩
    · exact .inl ⟨(if i = 1 then 3 else 1) + if b then 1 else 0, by split_ifs <;> simp,
        by rw [if_neg hi]⟩
  · rintro _ (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
    · interval_cases j
      exacts [⟨(0, false), by rw [h]; simp⟩, ⟨(0, true), by rw [h]; simp⟩,
        ⟨(1, false), by rw [h]; simp⟩, ⟨(1, true), by rw [h]; simp⟩]
    · interval_cases j
      exacts [⟨(2, false), by rw [h]; simp⟩, ⟨(2, true), by rw [h]; simp⟩]

/-- The two arcs of an arch that is crossed by a strand. -/
def crossedCurves : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![fun t => (1 + t, 0, 3 * (t * (1 - t))), fun t => (3 - 2 * t, -(t * (1 - t)), t)]

theorem deriv_crossedCurves (t : ℝ) : deriv (crossedCurves 0) t = (1, 0, 3 * (1 - 2 * t)) ∧
    deriv (crossedCurves 1) t = (-2, -(1 - 2 * t), 1) := by
  have h : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * t) t :=
    ((hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by ring)
  constructor
  · exact (((hasDerivAt_id t).const_add 1).prodMk
      ((hasDerivAt_const t 0).prodMk (h.const_mul 3))).deriv
  · refine HasDerivAt.deriv (HasDerivAt.prodMk ?_ (h.neg.prodMk (hasDerivAt_id t)))
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 3

theorem crossed_ne {t t' : ℝ} (ht : 0 ≤ t)
    (h : ((1 + t, 0, 3 * (t * (1 - t))) : ℝ × ℝ × ℝ) = (3 - 2 * t', -(t' * (1 - t')), t'))
    (ht1 : t ≤ 1) : False := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  rcases mul_eq_zero.1 (neg_eq_zero.1 h2.symm) with h4 | h4
  · linarith
  · have h5 : t = 0 := by linarith
    rw [h5] at h3
    linarith

/-- An arch from the place `1` to the place `2` below, and a strand from `3` below to `1` above that
passes in front of it. -/
def crossedArch : TangleB 2 0 where
  width := 4
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  arc := crossedCurves
  circle j := j.elim0
  arc_contDiff i := by
    fin_cases i
    · exact (contDiff_const.add contDiff_id).prodMk (contDiff_const.prodMk
        (contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id))))
    · exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).prodMk
        ((contDiff_id.mul (contDiff_const.sub contDiff_id)).neg.prodMk contDiff_id)
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ h := by
    fin_cases i
    · exact one_ne_zero (congrArg Prod.fst ((deriv_crossedCurves t).1.symm.trans h))
    · exact one_ne_zero (congrArg (fun p => p.2.2) ((deriv_crossedCurves t).2.symm.trans h))
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t ht t' ht' h := by
    fin_cases i <;> fin_cases i'
    · exact ⟨rfl, add_left_cancel (a := (1 : ℝ)) (congrArg Prod.fst h)⟩
    · exact (crossed_ne ht.1 h ht.2).elim
    · exact (crossed_ne ht'.1 h.symm ht'.2).elim
    · exact ⟨rfl, congrArg (fun p => p.2.2) h⟩
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox i t ht := by
    obtain ⟨h0, h1⟩ := ht
    have h2 : 0 < t * (1 - t) := mul_pos h0 (sub_pos.2 h1)
    have h3 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
    fin_cases i
    · exact ⟨show 0 < 1 + t by linarith, show 1 + t < 4 by linarith,
        show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num,
        show 0 < 3 * (t * (1 - t)) by linarith, show 3 * (t * (1 - t)) < 1 by linarith⟩
    · exact ⟨show 0 < 3 - 2 * t by linarith, show 3 - 2 * t < 4 by linarith,
        show -1 < -(t * (1 - t)) by linarith, show -(t * (1 - t)) < 1 by linarith, h0, h1⟩
  circle_mem_openBox j := j.elim0
  arc_zero_mem i := by
    fin_cases i
    · simp [TangleB.endLines, crossedCurves]
    · simp [TangleB.endLines, crossedCurves]
      norm_num
  arc_one_mem i := by fin_cases i <;> (simp [TangleB.endLines, crossedCurves]; norm_num)

theorem range_endPoint_crossedArch : range crossedArch.endPoint =
    (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 3 ∪
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 1 := by
  have h00 : crossedArch.endPoint (0, false) = (((1 : ℕ) : ℝ), 0, 0) := by
    simp [TangleB.endPoint, crossedArch, crossedCurves]
  have h01 : crossedArch.endPoint (0, true) = (((2 : ℕ) : ℝ), 0, 0) := by
    simp [TangleB.endPoint, crossedArch, crossedCurves]
    norm_num
  have h10 : crossedArch.endPoint (1, false) = (((3 : ℕ) : ℝ), 0, 0) := by
    simp [TangleB.endPoint, crossedArch, crossedCurves]
  have h11 : crossedArch.endPoint (1, true) = (((1 : ℕ) : ℝ), 0, 1) := by
    simp [TangleB.endPoint, crossedArch, crossedCurves]
    norm_num
  apply Subset.antisymm
  · rintro _ ⟨⟨i, b⟩, rfl⟩
    fin_cases i <;> rcases b with _ | _
    exacts [.inl ⟨1, ⟨le_rfl, by omega⟩, h00.symm⟩, .inl ⟨2, ⟨by omega, by omega⟩, h01.symm⟩,
      .inl ⟨3, ⟨by omega, le_rfl⟩, h10.symm⟩, .inr ⟨1, ⟨le_rfl, le_rfl⟩, h11.symm⟩]
  · rintro _ (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
    · interval_cases j
      exacts [⟨_, h00⟩, ⟨_, h01⟩, ⟨_, h10⟩]
    · interval_cases j
      exact ⟨_, h11⟩

/-- An arch between the places `i` and `i + 1` of the bottom line, with `n` straight strands. -/
def arch (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n + 1) : OrientedTangle (n + 2) n :=
  ⟨n + 1, 0, (capArcs n i h1 h2).tangle, rfl, range_endPoint_capArcs n i h1 h2⟩

/-- Two arches on the bottom line and one on the top line. -/
def turnback : OrientedTangle 4 2 :=
  ⟨3, 0, turnbackArcs.tangle, rfl, range_endPoint_turnbackArcs⟩

/-- An arch between the places `1` and `2` of the bottom line, and a strand from `3` below to `1`
above that passes in front of it. -/
def crossed : OrientedTangle 3 1 :=
  ⟨2, 0, crossedArch, rfl, range_endPoint_crossedArch⟩

end PlanarArcs

end Published3
