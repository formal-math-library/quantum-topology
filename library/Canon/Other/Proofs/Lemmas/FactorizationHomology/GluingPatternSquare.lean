import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternCrossing

/-!
# Crossings of two bands by two points

A point climbing a band off its middle, while the others stand off its two columns, is the crossing
of the middle up to lifts: the others rise vertically into the half plane while the point slides to
the middle, and no two points change their order. Two points climbing different bands, or one band
side by side, span a square, so the two orders of the crossings, and the simultaneous crossing,
agree. The lifts keep the order of the ends, which is that of their places.

## Main definitions

* `Canon.GluingPattern.column`: the real part of the position of a band point on one of the legs.
* `Canon.GluingPattern.IsDoubleTuple`: two climbing points and others off their columns.
* `Canon.GluingPattern.doubleFamily`: the two climbing points at given heights.
* `Canon.GluingPattern.doubleLift`: the lift of one side of the square.

## Main results

* `Canon.GluingPattern.homotopic_doubleSide`: a side of the square is a crossing between lifts.
* `Canon.GluingPattern.homotopic_doubleSquare`: the two orders of the crossings agree.
* `Canon.GluingPattern.homotopic_doubleDiagonal`: the simultaneous crossing agrees with them.
* `Canon.GluingPattern.order_doubleLift`: lifts keep the order.
* `Canon.GluingPattern.re_position_doubleFamily_lt_iff`: at a corner the two points are in the order
  of the places of their ends.
-/

open Set Topology Complex Function
open scoped unitInterval

noncomputable section

namespace Canon

/-- A continuous function on the interval which avoids a value stays on one side of it. -/
theorem lt_iff_lt_of_forall_ne {f : I → ℝ} (hf : Continuous f) {c : ℝ} (hc : ∀ t, f t ≠ c)
    (a b : I) : f a < c ↔ f b < c := by
  have key : ∀ a b, f a < c → f b < c := fun a b ha => by
    by_contra hb
    obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
      hf.continuousOn ⟨ha.le, not_lt.1 hb⟩
    exact hc t ht
  exact ⟨key a b, key b a⟩

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The horizontal place of a point in a band, on its way from `u` to the middle. -/
def slideOffset (u : Ioo (0 : ℝ) 1) (t : I) : ℝ := (1 - t) * u + t * (1 / 2)

theorem slideOffset_mem (u : Ioo (0 : ℝ) 1) (t : I) : slideOffset u t ∈ Ioo (0 : ℝ) 1 :=
  convex_Ioo 0 1 u.2 (by norm_num) (by linarith [t.2.2]) t.2.1 (by ring)

@[simp]
theorem slideOffset_zero (u : Ioo (0 : ℝ) 1) : slideOffset u 0 = u := by simp [slideOffset]

@[simp]
theorem slideOffset_one (u : Ioo (0 : ℝ) 1) : slideOffset u 1 = 1 / 2 := by simp [slideOffset]

/-- The point of a band at the horizontal place of `slideOffset u t` and height `s / 2`. -/
def slidePoint (u : Ioo (0 : ℝ) 1) (t s : I) : handleBand :=
  ⟨(slideOffset u t : ℂ) + ((s : ℝ) / 2 : ℝ) * Complex.I, by simpa using slideOffset_mem u t, by
    have := s.2.1
    have := s.2.2
    simp
    constructor <;> linarith⟩

theorem slidePoint_one (u : Ioo (0 : ℝ) 1) (s : I) : slidePoint u 1 s = bandMiddle s :=
  Subtype.ext (by simp [slidePoint, bandMiddle])

theorem continuous_slidePoint (u : Ioo (0 : ℝ) 1) :
    Continuous fun x : I × I => slidePoint u x.1 x.2 := by
  refine Continuous.subtype_mk ?_ _
  simp only [slideOffset]
  fun_prop

/-- The real part of the position of a band point with horizontal place `u` on the leg of an
end. -/
def column (e : Fin n × Bool) (u : ℝ) : ℝ :=
  2 * (P.place e : ℕ) + if e.2 then u else 1 - u

theorem column_mem (e : Fin n × Bool) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    P.column e u ∈ Ioo (2 * (P.place e : ℕ) : ℝ) (2 * (P.place e : ℕ) + 1) := by
  obtain ⟨h₁, h₂⟩ := hu
  unfold column
  split_ifs <;> constructor <;> linarith

/-- Different legs are in the order of their places. -/
theorem column_lt_column_iff {e e' : Fin n × Bool} (h : e ≠ e') {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    P.column e u < P.column e' v ↔ P.place e < P.place e' := by
  obtain ⟨h₁, h₂⟩ := P.column_mem e hu
  obtain ⟨h₃, h₄⟩ := P.column_mem e' hv
  rcases lt_or_gt_of_ne (P.place.injective.ne h) with hlt | hlt
  · have : ((P.place e : ℕ) : ℝ) + 1 ≤ (P.place e' : ℕ) := by exact_mod_cast hlt
    exact iff_of_true (by linarith) hlt
  · have : ((P.place e' : ℕ) : ℝ) + 1 ≤ (P.place e : ℕ) := by exact_mod_cast hlt
    exact iff_of_false (by linarith) (not_lt.2 hlt.le)

theorem column_ne_column {e e' : Fin n × Bool} (h : e ≠ e') {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) : P.column e u ≠ P.column e' v := by
  intro he
  rcases lt_or_gt_of_ne (P.place.injective.ne h) with hlt | hlt
  · exact ((P.column_lt_column_iff h hu hv).2 hlt).ne he
  · exact ((P.column_lt_column_iff h.symm hv hu).2 hlt).ne he.symm

/-- The side of the leg on which a point at height `s / 2` of a band stands: the lower one at the
start, the upper one later. -/
def climbSide (s : I) : Bool := decide ((s : ℝ) ≠ 0)

/-- The position of a climbing point: on the lower leg at the start, on the upper one later. -/
theorem position_slidePoint (a : Fin n) (u : Ioo (0 : ℝ) 1) (t s : I) :
    P.position (P.bandMap (a, slidePoint u t s)) =
      (P.column (a, climbSide s) (slideOffset u t) : ℝ) +
        ((s : ℝ) / 2 - 2 : ℝ) * Complex.I := by
  rw [position_bandMap]
  by_cases hs : (s : ℝ) = 0
  · rw [P.bandPosition_of_nonpos (by simp [slidePoint, hs])]
    apply Complex.ext <;> simp [slidePoint, lowerEnd, column, climbSide, hs]
    ring
  · rw [P.bandPosition_of_pos (by simpa [slidePoint] using s.2.1.lt_of_ne' hs)]
    apply Complex.ext <;> simp [slidePoint, upperEnd, column, climbSide, hs] <;> ring

/-- A point is off the two columns swept by a climbing point on its slide to the middle. -/
def IsClearOf (a : Fin n) (u : Ioo (0 : ℝ) 1) (x : P.Surface) : Prop :=
  ∀ (t : I) (side : Bool), (P.position x).re ≠ P.column (a, side) (slideOffset u t)

/-- A point of another band is off the columns of a band. -/
theorem isClearOf_slidePoint {a b : Fin n} (h : a ≠ b) (u v : Ioo (0 : ℝ) 1) (t s : I) :
    P.IsClearOf a u (P.bandMap (b, slidePoint v t s)) := fun t' side => by
  rw [position_slidePoint]
  simpa using (P.column_ne_column (e := (a, side)) (e' := (b, climbSide s)) (by simp [h])
    (slideOffset_mem u t') (slideOffset_mem v t)).symm

/-- A point of the same band is off the columns when it is not between the climbing point and the
middle. -/
theorem isClearOf_slidePoint_self (a : Fin n) {u v : Ioo (0 : ℝ) 1}
    (h : (v : ℝ) ∉ uIcc (u : ℝ) (1 / 2)) (s : I) :
    P.IsClearOf a u (P.bandMap (a, slidePoint v 0 s)) := fun t' side => by
  rw [position_slidePoint]
  rcases eq_or_ne side (climbSide s) with rfl | hside
  · intro e
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, sub_zero,
      add_zero, slideOffset_zero, column] at e
    refine h ?_
    have : (v : ℝ) = slideOffset u t' := by split_ifs at e <;> linarith
    rw [this, ← segment_eq_uIcc]
    exact ⟨1 - t', t', by linarith [t'.2.2], t'.2.1, by ring, by simp [slideOffset]⟩
  · simpa using (P.column_ne_column (e := (a, side)) (e' := (a, climbSide s))
      (by simpa using hside) (slideOffset_mem u t') v.2).symm

/-- Two points climbing bands at given horizontal places, the others standing off their columns. -/
structure IsDoubleTuple (a : Fin n) (u : Ioo (0 : ℝ) 1) (j : Fin r) (b : Fin n)
    (v : Ioo (0 : ℝ) 1) (l : Fin r) (y : Fin r → P.Surface) : Prop where
  ne : j ≠ l
  injOn : InjOn y {i | i ≠ j ∧ i ≠ l}
  clear_left : ∀ i, i ≠ j → i ≠ l → P.IsClearOf a u (y i)
  clear_right : ∀ i, i ≠ j → i ≠ l → P.IsClearOf b v (y i)
  clear_left_right : ∀ s, P.IsClearOf a u (P.bandMap (b, slidePoint v 0 s))
  clear_right_left : ∀ s, P.IsClearOf b v (P.bandMap (a, slidePoint u 0 s))

/-- The points other than the first climbing one: the second at height `t / 2`. -/
def doublePlace (b : Fin n) (v : Ioo (0 : ℝ) 1) (l : Fin r) (y : Fin r → P.Surface) (t : I) :
    Fin r → P.Surface :=
  update y l (P.bandMap (b, slidePoint v 0 t))

variable {P} {a b : Fin n} {u v : Ioo (0 : ℝ) 1} {j l : Fin r} {y : Fin r → P.Surface}
  (h : P.IsDoubleTuple a u j b v l y)

namespace IsDoubleTuple

include h

/-- The two points can be exchanged. -/
theorem symm : P.IsDoubleTuple b v l a u j y where
  ne := h.ne.symm
  injOn := h.injOn.mono fun i hi => show i ≠ j ∧ i ≠ l from ⟨hi.2, hi.1⟩
  clear_left i hi hi' := h.clear_right i hi' hi
  clear_right i hi hi' := h.clear_left i hi' hi
  clear_left_right := h.clear_right_left
  clear_right_left := h.clear_left_right

/-- The others are off the columns of the first point. -/
theorem isClearOf_doublePlace (t : I) {i : Fin r} (hi : i ≠ j) :
    P.IsClearOf a u (P.doublePlace b v l y t i) := by
  rcases eq_or_ne i l with rfl | hil
  · simpa [doublePlace] using h.clear_left_right t
  · simpa [doublePlace, hil] using h.clear_left i hi hil

theorem injOn_doublePlace (t : I) : InjOn (P.doublePlace b v l y t) {i | i ≠ j} := by
  have hne : ∀ i, i ≠ j → i ≠ l → y i ≠ P.bandMap (b, slidePoint v 0 t) := fun i hij hil e => by
    refine h.clear_right i hij hil 0 (climbSide t) ?_
    rw [e, position_slidePoint]
    simp
  intro i hi i' hi' e
  rcases eq_or_ne i l with rfl | hil <;> rcases eq_or_ne i' i with rfl | hne'
  · rfl
  · simp only [doublePlace, update_self, update_of_ne hne'] at e
    exact absurd e.symm (hne i' hi' hne')
  · rfl
  · rcases eq_or_ne i' l with rfl | hil'
    · simp only [doublePlace, update_self, update_of_ne hil] at e
      exact absurd e (hne i hi hil)
    · simp only [doublePlace, update_of_ne hil, update_of_ne hil'] at e
      exact h.injOn ⟨hi, hil⟩ ⟨hi', hil'⟩ e

end IsDoubleTuple

variable (P) in
/-- The place of a point which has been lifted by three times `x`. -/
def liftedPoint (z : P.Surface) (x : I) : P.Surface :=
  P.unfold (P.position z + ((3 * (x : ℝ) : ℝ) : ℂ) * Complex.I)

theorem position_liftedPoint (z : P.Surface) (x : I) :
    P.position (P.liftedPoint z x) = P.position z + ((3 * (x : ℝ) : ℝ) : ℂ) * Complex.I :=
  P.position_unfold (P.add_mul_I_mem_range_position _ (mul_nonneg (by norm_num) x.2.1))

@[simp]
theorem liftedPoint_zero (z : P.Surface) : P.liftedPoint z 0 = z := by simp [liftedPoint]

/-- The first point at height `s / 2`, slid to the middle by `x`, and the others lifted by `3 x`,
the second from height `t / 2`. -/
def doubleSweep (t s x : I) : P.PointFamily r :=
  ⟨fun i => (if i = j then P.bandMap (a, slidePoint u x s)
      else P.liftedPoint (P.doublePlace b v l y t i) x, 1), fun i i' e => by
    have e' := congrArg P.position e
    dsimp only at e'
    split_ifs at e' with hi hi' hi'
    · exact hi.trans hi'.symm
    · exfalso
      refine h.isClearOf_doublePlace t hi' x (climbSide s) ?_
      rw [position_slidePoint, position_liftedPoint] at e'
      simpa using (congrArg Complex.re e').symm
    · exfalso
      refine h.isClearOf_doublePlace t hi x (climbSide s) ?_
      rw [position_slidePoint, position_liftedPoint] at e'
      simpa using congrArg Complex.re e'
    · rw [position_liftedPoint, position_liftedPoint] at e'
      exact h.injOn_doublePlace t hi hi' (P.injective_position (add_right_cancel e')),
    fun _ => one_ne_zero⟩

/-- Where the others stand while the first point crosses. -/
def doubleBystanders (b : Fin n) (v : Ioo (0 : ℝ) 1) (l : Fin r) (y : Fin r → P.Surface) (t : I)
    (i : Fin r) : ℂ :=
  P.position (P.doublePlace b v l y t i) + 3 * Complex.I

include h in
theorem isBystander_doubleBystanders (t : I) : IsBystander j (P.doubleBystanders b v l y t) :=
  ⟨fun _ hi _ hi' e => h.injOn_doublePlace t hi hi' (P.injective_position (add_right_cancel e)),
    fun _ _ => P.im_position_add_pos _⟩

theorem doubleSweep_one (t s : I) :
    doubleSweep h t s 1 = P.crossingFamily a (isBystander_doubleBystanders h t) s := by
  refine Subtype.ext (funext fun i => Prod.ext ?_ rfl)
  simp only [doubleSweep, crossingFamily, slidePoint_one, doubleBystanders, liftedPoint]
  split_ifs <;> simp

/-- The two points at heights `s / 2` and `t / 2`, the others standing. -/
def doubleFamily (s t : I) : P.PointFamily r := doubleSweep h t s 0

theorem point_doubleFamily (s t : I) (i : Fin r) :
    (doubleFamily h s t).point i = if i = j then P.bandMap (a, slidePoint u 0 s)
      else if i = l then P.bandMap (b, slidePoint v 0 t) else y i := by
  simp [doubleFamily, doubleSweep, PointFamily.point, doublePlace, update_apply]

/-- Exchanging the two points exchanges the heights. -/
theorem doubleFamily_symm (s t : I) : doubleFamily h.symm t s = doubleFamily h s t := by
  refine Subtype.ext (funext fun i => Prod.ext ?_ rfl)
  show (doubleFamily h.symm t s).point i = (doubleFamily h s t).point i
  rw [point_doubleFamily, point_doubleFamily]
  by_cases hi : i = j
  · simp [hi, h.ne]
  · simp [hi]

theorem continuous_doubleFamily : Continuous fun x : I × I => doubleFamily h x.1 x.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => Continuous.prodMk ?_ continuous_const) _
  rcases eq_or_ne i j with rfl | hi
  · simp only [if_true]
    exact P.bandMap.continuous.comp (continuous_const.prodMk
      ((continuous_slidePoint u).comp (continuous_const.prodMk continuous_fst)))
  · simp only [if_neg hi, liftedPoint_zero, doublePlace, update_apply]
    split_ifs
    · exact P.bandMap.continuous.comp (continuous_const.prodMk
        ((continuous_slidePoint v).comp (continuous_const.prodMk continuous_snd)))
    · exact continuous_const

theorem continuous_doubleSweep (t : I) : Continuous fun x : I × I => doubleSweep h t x.1 x.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => Continuous.prodMk ?_ continuous_const) _
  rcases eq_or_ne i j with rfl | hi
  · simp only [if_true]
    exact P.bandMap.continuous.comp (continuous_const.prodMk
      ((continuous_slidePoint u).comp (continuous_snd.prodMk continuous_fst)))
  · simp only [if_neg hi, liftedPoint]
    exact P.continuousOn_unfold.comp_continuous (by fun_prop) fun x =>
      P.add_mul_I_mem_range_position _ (mul_nonneg (by norm_num) x.2.2.1)

/-- The crossing by the first point while the second rests at height `t / 2`. -/
def doubleSide (t : I) : Path (doubleFamily h 0 t) (doubleFamily h 1 t) where
  toFun s := doubleFamily h s t
  continuous_toFun := (continuous_doubleFamily h).comp (f := fun s : I => (s, t)) (by fun_prop)
  source' := rfl
  target' := rfl

/-- The lift of the others, with the slide of the first point to the middle. -/
def doubleLift (s t : I) :
    Path (doubleFamily h s t) (P.crossingFamily a (isBystander_doubleBystanders h t) s) where
  toFun := doubleSweep h t s
  continuous_toFun := (continuous_doubleSweep h t).comp (f := fun x : I => (s, x)) (by fun_prop)
  source' := rfl
  target' := doubleSweep_one h t s

/-- A side of the square is a crossing between two lifts. -/
theorem homotopic_doubleSide (t : I) :
    ((doubleSide h t).trans (doubleLift h 1 t)).Homotopic
      ((doubleLift h 0 t).trans (P.crossingPath a (isBystander_doubleBystanders h t))) :=
  trans_homotopic_trans_of_square ⟨_, continuous_doubleSweep h t⟩ _ _ _ _ (fun _ => rfl)
    (fun s => (doubleSweep_one h t s).symm) (fun _ => rfl) fun _ => rfl

/-- The crossing by the second point while the first rests at height `s / 2`. -/
def doubleSideRight (s : I) : Path (doubleFamily h s 0) (doubleFamily h s 1) :=
  (doubleSide h.symm s).cast (doubleFamily_symm h s 0).symm (doubleFamily_symm h s 1).symm

/-- The two orders of the crossings agree. -/
theorem homotopic_doubleSquare :
    ((doubleSide h 0).trans (doubleSideRight h 1)).Homotopic
      ((doubleSideRight h 0).trans (doubleSide h 1)) :=
  trans_homotopic_trans_of_square ⟨_, continuous_doubleFamily h⟩ _ _ _ _ (fun _ => rfl)
    (fun _ => rfl) (fun t => doubleFamily_symm h 0 t) fun t => doubleFamily_symm h 1 t

/-- Both points climb at once. -/
def doubleDiagonal : Path (doubleFamily h 0 0) (doubleFamily h 1 1) where
  toFun s := doubleFamily h s s
  continuous_toFun := (continuous_doubleFamily h).comp (f := fun s : I => (s, s)) (by fun_prop)
  source' := rfl
  target' := rfl

/-- The simultaneous crossing is one crossing after the other. -/
theorem homotopic_doubleDiagonal :
    (doubleDiagonal h).Homotopic ((doubleSide h 0).trans (doubleSideRight h 1)) := by
  have e₀ : ∀ x : I, (0 : I) * x = 0 := fun x => zero_mul x
  have e₁ : ∀ x : I, (1 : I) * x = x := fun x => one_mul x
  have := trans_homotopic_trans_of_square ⟨fun x : I × I => doubleFamily h x.1 (x.1 * x.2),
      (continuous_doubleFamily h).comp (f := fun x : I × I => (x.1, x.1 * x.2)) (by fun_prop)⟩
    (doubleSide h 0) (doubleDiagonal h) (Path.refl _) (doubleSideRight h 1)
    (fun s => by simp [doubleSide]) (fun s => by simp [doubleDiagonal])
    (fun s => by simp [e₀]) fun s => by
      simpa [doubleSideRight, doubleSide, e₁] using doubleFamily_symm h 1 s
  exact (this.trans ⟨Path.Homotopy.reflTrans _⟩).symm

/-- The positions move continuously along a lift. -/
theorem continuous_position_doubleLift (s t : I) (i : Fin r) :
    Continuous fun x => P.position ((doubleLift h s t x).point i) := by
  change Continuous fun x => P.position (if i = j then P.bandMap (a, slidePoint u x s)
    else P.liftedPoint (P.doublePlace b v l y t i) x)
  split_ifs
  · simp_rw [position_slidePoint, column, slideOffset]
    split_ifs <;> fun_prop
  · simp only [position_liftedPoint]
    fun_prop

/-- A lift keeps the order. -/
theorem order_doubleLift (s t x : I) :
    P.order (doubleLift h s t x) = P.order (doubleFamily h s t) := by
  have hpos : ∀ z i, (i ≠ j → P.position ((doubleSweep h t s z).point i) =
      P.position (P.doublePlace b v l y t i) + ((3 * (z : ℝ) : ℝ) : ℂ) * Complex.I) :=
    fun z i hi => by simp [doubleSweep, PointFamily.point, hi, position_liftedPoint]
  have hj : ∀ z, (P.position ((doubleSweep h t s z).point j)).re =
      P.column (a, climbSide s) (slideOffset u z) := fun z => by
    rw [show (doubleSweep h t s z).point j = P.bandMap (a, slidePoint u z s) by
      simp [doubleSweep, PointFamily.point], position_slidePoint]
    simp
  have hcmp : ∀ z z' i, i ≠ j →
      ((P.position ((doubleSweep h t s z).point j)).re <
          (P.position ((doubleSweep h t s z).point i)).re ↔
        (P.position ((doubleSweep h t s z').point j)).re <
          (P.position ((doubleSweep h t s z').point i)).re) := fun z z' i hi => by
    have hre : ∀ z, (P.position ((doubleSweep h t s z).point i)).re =
        (P.position (P.doublePlace b v l y t i)).re := fun z => by simp [hpos z i hi]
    rw [hj, hj, hre, hre]
    refine lt_iff_lt_of_forall_ne (f := fun z => P.column (a, climbSide s)
      (slideOffset u z)) ?_ (fun z => (h.isClearOf_doublePlace t hi z _).symm) z z'
    simp only [column, slideOffset]
    split_ifs <;> fun_prop
  have hne : ∀ z i, i ≠ j → (P.position ((doubleSweep h t s z).point j)).re ≠
      (P.position ((doubleSweep h t s z).point i)).re := fun z i hi => by
    rw [hj, hpos z i hi]
    simpa using (h.isClearOf_doublePlace t hi z _).symm
  have key : ∀ z z' i i', P.key (doubleSweep h t s z) i < P.key (doubleSweep h t s z) i' →
      P.key (doubleSweep h t s z') i < P.key (doubleSweep h t s z') i' := by
    intro z z' i i' hlt
    simp only [key, lexKey_lt_lexKey] at hlt ⊢
    rcases eq_or_ne i j with rfl | hi <;> rcases eq_or_ne i' i with rfl | hii'
    · exact absurd hlt (by simp)
    · have := hlt.resolve_right fun e => hne z i' hii' e.1
      exact .inl ((hcmp z z' i' hii').1 this)
    · exact absurd hlt (by simp)
    · rcases eq_or_ne i' j with rfl | hi'
      · have h₁ := hlt.resolve_right fun e => hne z i hi e.1.symm
        refine .inl ((not_lt.1 fun h₂ => ?_).lt_of_ne (hne z' i hi).symm)
        exact ((hcmp z z' i hi).2 h₂).asymm h₁
      · simp only [hpos _ i hi, hpos _ i' hi', add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
          I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, add_lt_add_iff_right]
          at hlt ⊢
        exact hlt
  exact P.order_eq_order fun i i' => key _ _ i i'

include h in
/-- At a corner two points of different bands are in the order of the places of their ends. -/
theorem re_position_doubleFamily_lt_iff (hab : a ≠ b) (s t : I) :
    (P.position ((doubleFamily h s t).point j)).re <
        (P.position ((doubleFamily h s t).point l)).re ↔
      P.place (a, climbSide s) < P.place (b, climbSide t) := by
  rw [point_doubleFamily, point_doubleFamily, if_pos rfl, if_neg h.ne.symm, if_pos rfl,
    position_slidePoint, position_slidePoint]
  simpa using P.column_lt_column_iff (e := (a, climbSide s)) (e' := (b, climbSide t))
    (by simp [hab]) u.2 v.2

end GluingPattern

end Canon

end
