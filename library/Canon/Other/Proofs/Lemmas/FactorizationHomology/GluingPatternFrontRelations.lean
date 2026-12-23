import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternConjugate

/-!
# Relations of the loops of three points round the handles

Among three points, the first two climb bands while the third waits to the right of all bands. Read
between standard families, each side of the square of the two crossings is a loop of a front point
round a handle between half turns, according to the order of the four ends. So the loops of
unlinked, nested and linked handles commute up to these half turns, and the simultaneous crossing
of one band by both points is the loop of the second beneath the first followed by that of the
first.

## Main definitions

* `Canon.GluingPattern.frontTurn`: the half turn of the first two of three standard points.
* `Canon.GluingPattern.secondLoop`: the loop of the second point, standing first.
* `Canon.GluingPattern.beneathPointLoop`: the second point goes beneath the first, round, and back.

## Main results

* `Canon.GluingPattern.frontLoop_comp_beneathPointLoop`: unlinked handles.
* `Canon.GluingPattern.frontLoop_frontTurn_secondLoop`: nested handles.
* `Canon.GluingPattern.frontLoop_frontTurn_secondLoop_frontTurn`: linked handles.
* `Canon.GluingPattern.conjugateClass_doubleDiagonal`: two points in one band.
-/

open Set Topology Complex CategoryTheory Function
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The points to the right of all bands. -/
def frontPoints (r : ℕ) (i : Fin (r + 1)) : P.Surface :=
  P.unfold (frontBystanders n r i)

/-- The position of a point to the right of all bands. -/
theorem position_frontPoints (i : Fin (r + 1)) :
    P.position (P.frontPoints r i) = frontBystanders n r i :=
  P.position_unfold_of_im_pos (by simp [frontBystanders])

/-- The columns of all legs are left of `4 n`. -/
theorem column_lt_four_mul (e : Fin n × Bool) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    P.column e u < 4 * n := by
  obtain ⟨-, h⟩ := P.column_mem e hu
  have : ((P.place e : ℕ) : ℝ) + 1 ≤ (2 * n : ℕ) := by exact_mod_cast (P.place e).2
  push_cast at this
  linarith

/-- The points to the right of all bands are off the columns. -/
theorem isClearOf_frontPoints (a : Fin n) (u : Ioo (0 : ℝ) 1) (i : Fin (r + 1)) :
    P.IsClearOf a u (P.frontPoints r i) := fun t side => by
  have := P.column_lt_four_mul (a, side) (slideOffset_mem u t)
  rw [position_frontPoints]
  refine (this.trans_le ?_).ne'
  simp [frontBystanders]

/-- The points to the right of all bands are distinct. -/
theorem injective_frontPoints : Injective (P.frontPoints r) := fun i l h => by
  have h' := congrArg P.position h
  simp only [position_frontPoints, frontBystanders] at h'
  exact Fin.ext (by simpa using h')

/-- Points in two bands, the others to the right of all bands. -/
theorem isDoubleTuple_frontPoints {a b : Fin n} (hab : a ≠ b) (u v : Ioo (0 : ℝ) 1) :
    P.IsDoubleTuple a u (0 : Fin 3) b v 1 (P.frontPoints 2) where
  ne := by decide
  injOn := P.injective_frontPoints.injOn
  clear_left i _ _ := P.isClearOf_frontPoints a u i
  clear_right i _ _ := P.isClearOf_frontPoints b v i
  clear_left_right s := P.isClearOf_slidePoint hab u v 0 s
  clear_right_left s := P.isClearOf_slidePoint hab.symm v u 0 s

/-- Points on either side of the middle of one band, the others to the right of all bands. -/
theorem isDoubleTuple_frontPoints_self (a : Fin n) {u v : Ioo (0 : ℝ) 1} (hu : 1 / 2 < (u : ℝ))
    (hv : (v : ℝ) < 1 / 2) :
    P.IsDoubleTuple a u (0 : Fin 3) a v 1 (P.frontPoints 2) where
  ne := by decide
  injOn := P.injective_frontPoints.injOn
  clear_left i _ _ := P.isClearOf_frontPoints a u i
  clear_right i _ _ := P.isClearOf_frontPoints a v i
  clear_left_right s := P.isClearOf_slidePoint_self a (u := u) (v := v)
    (by rw [uIcc_of_ge hu.le]; exact fun h => hv.not_ge h.1) s
  clear_right_left s := P.isClearOf_slidePoint_self a (u := v) (v := u)
    (by rw [uIcc_of_le hv.le]; exact fun h => hu.not_ge h.2) s

/-- The half turn of the first two of three standard points, the left one passing below. -/
def frontTurn (ν : Equiv.Perm (Fin 3)) {ν' : Equiv.Perm (Fin 3)} (h : ν * Equiv.swap 0 1 = ν') :
    FundamentalGroupoid.mk (P.standardFamily ν) ⟶ FundamentalGroupoid.mk (P.standardFamily ν') :=
  pathHom (((HalfPlaneTuple.halfTurn ν 0 1 rfl).cast rfl
    (congrArg HalfPlaneTuple.standard h).symm).map P.ofTuple.continuous)

/-- The renumbering which exchanges the first two of three points. -/
abbrev exchangeFirst : C(P.PointFamily 3, P.PointFamily 3) :=
  P.subfamily (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 1).injective

/-- The loop of the second point, standing first, round a handle. -/
def secondLoop (a : Fin n) :
    FundamentalGroupoid.mk (P.standardFamily (Equiv.swap (0 : Fin 3) 1)) ⟶
      FundamentalGroupoid.mk (P.standardFamily (Equiv.swap (0 : Fin 3) 1)) :=
  (FundamentalGroupoid.map P.exchangeFirst).map (pathHom (P.frontLoop a 2))

/-- The second point passes beneath the first to the front, goes round the handle and comes back
beneath. -/
def beneathPointLoop (a : Fin n) :
    FundamentalGroupoid.mk (P.standardFamily (1 : Equiv.Perm (Fin 3))) ⟶
      FundamentalGroupoid.mk (P.standardFamily (1 : Equiv.Perm (Fin 3))) :=
  inv (P.frontTurn (Equiv.swap 0 1) (Equiv.swap_mul_self _ _)) ≫ P.secondLoop a ≫
    P.frontTurn (Equiv.swap 0 1) (Equiv.swap_mul_self _ _)

/-- The bystanders of a crossing go straight to their places to the right of all bands. -/
def toFront (b : Fin n) (v : Ioo (0 : ℝ) 1) (t : I) :
    Path (P.doubleBystanders b v (1 : Fin 3) (P.frontPoints 2) t) (frontBystanders n 2) where
  toFun x i :=
    lineMapPoint (P.doubleBystanders b v 1 (P.frontPoints 2) t i) (frontBystanders n 2 i) x
  continuous_toFun := by
    simp only [lineMapPoint]
    fun_prop
  source' := by funext i; simp [lineMapPoint]
  target' := by funext i; simp [lineMapPoint]

/-- On its way to the right the second point stays in the half plane. -/
theorem toFront_apply_one (b : Fin n) (v : Ioo (0 : ℝ) 1) (t x : I) :
    (P.toFront b v t x 1).re =
        (1 - (x : ℝ)) * P.column (b, climbSide t) v + (x : ℝ) * (4 * n + 1) ∧
      0 < (P.toFront b v t x 1).im := by
  refine ⟨?_, im_lineMapPoint_pos (P.im_position_add_pos _) (by simp [frontBystanders]) x⟩
  simp only [toFront, Path.coe_mk', ContinuousMap.coe_mk, doubleBystanders, doublePlace,
    update_self, lineMapPoint]
  rw [position_slidePoint]
  simp [frontBystanders]

/-- The third point stays right of all bands in the half plane. -/
theorem toFront_apply_two (b : Fin n) (v : Ioo (0 : ℝ) 1) (t x : I) :
    (P.toFront b v t x 2).re = (4 * n + 2 : ℕ) ∧
      0 < (P.toFront b v t x 2).im := by
  refine ⟨?_, im_lineMapPoint_pos (P.im_position_add_pos _) (by simp [frontBystanders]) x⟩
  simp [toFront, doubleBystanders, doublePlace, lineMapPoint, position_frontPoints,
    frontBystanders]
  ring

/-- The second point stays left of the third. -/
theorem toFront_apply_one_lt (b : Fin n) (v : Ioo (0 : ℝ) 1) (t x : I) :
    (P.toFront b v t x 1).re <
      (P.toFront b v t x 2).re := by
  rw [(P.toFront_apply_one b v t x).1, (P.toFront_apply_two b v t x).1]
  have := P.column_lt_four_mul (b, climbSide t) v.2
  push_cast
  nlinarith [x.2.1, x.2.2]

/-- On their way the others are bystanders of the crossing. -/
theorem isBystander_toFront (b : Fin n) (v : Ioo (0 : ℝ) 1) (t x : I) :
    IsBystander (0 : Fin 3) (P.toFront b v t x) := by
  refine ⟨fun i hi l hl e => ?_, fun i hi => ?_⟩
  · have hlt := P.toFront_apply_one_lt b v t x
    fin_cases i <;> fin_cases l <;> simp at hi hl ⊢
    · exact hlt.ne (congrArg Complex.re e)
    · exact hlt.ne (congrArg Complex.re e).symm
  · fin_cases i <;> simp at hi ⊢
    · exact (P.toFront_apply_one b v t x).2
    · exact (P.toFront_apply_two b v t x).2

/-- The crossing of the front point, read between standard families, is its loop. -/
theorem conjugateClass_crossingPath (a : Fin n) (r : ℕ) :
    P.conjugateClass (P.crossingPath a (isBystander_frontBystanders n r))
        (P.order_crossingFamily_front a 0) (P.order_crossingFamily_front a 1) =
      pathHom (P.frontLoop a r) :=
  (IsIso.inv_comp_eq _).2 (P.crossingPath_comp_canonicalHom a r)

variable {P}

/-- Reading a path between equal ends. -/
theorem conjugateClass_cast {c c' d d' : P.PointFamily r} (p : Path c c') (ha : d = c)
    (hb : d' = c') {ν ν' : Equiv.Perm (Fin r)} (h : P.order d = ν) (h' : P.order d' = ν') :
    P.conjugateClass (p.cast ha hb) h h' = P.conjugateClass p (ha ▸ h) (hb ▸ h') := by
  subst ha hb
  rfl

variable {a b : Fin n} {u v : Ioo (0 : ℝ) 1}
  (h : P.IsDoubleTuple a u (0 : Fin 3) b v 1 (P.frontPoints 2))

namespace IsDoubleTuple

include h in
/-- The same points with their numbers exchanged. -/
theorem exchange : P.IsDoubleTuple b v (0 : Fin 3) a u 1 (P.frontPoints 2) where
  ne := h.ne
  injOn := h.injOn
  clear_left := h.clear_right
  clear_right := h.clear_left
  clear_left_right := h.clear_right_left
  clear_right_left := h.clear_left_right

end IsDoubleTuple

/-- Exchanging the numbers of the two climbing points. -/
theorem exchangeFirst_doubleFamily (s t : I) :
    P.exchangeFirst (doubleFamily h.exchange t s) = doubleFamily h s t := by
  refine Subtype.ext (funext fun i => Prod.ext ?_ rfl)
  show (doubleFamily h.exchange t s).point (Equiv.swap 0 1 i) = (doubleFamily h s t).point i
  rw [point_doubleFamily, point_doubleFamily]
  fin_cases i <;> simp [Equiv.swap_apply_def]

/-- The first point stands on the column of its end. -/
theorem re_position_doubleFamily_zero (s t : I) :
    (P.position ((doubleFamily h s t).point 0)).re = P.column (a, climbSide s) u := by
  rw [point_doubleFamily, if_pos rfl, position_slidePoint]
  simp

/-- The second point stands on the column of its end. -/
theorem re_position_doubleFamily_one (s t : I) :
    (P.position ((doubleFamily h s t).point 1)).re = P.column (b, climbSide t) v := by
  rw [point_doubleFamily, if_neg (by decide), if_pos rfl, position_slidePoint]
  simp

/-- The third point stands right of all bands. -/
theorem re_position_doubleFamily_two (s t : I) :
    (P.position ((doubleFamily h s t).point 2)).re = (4 * n + 2 : ℕ) := by
  rw [point_doubleFamily, if_neg (by decide), if_neg (by decide), position_frontPoints]
  simp [frontBystanders]

/-- A corner with the first point left of the second. -/
theorem strictlyOrdered_doubleFamily_one {s t : I}
    (hlt : P.column (a, climbSide s) u < P.column (b, climbSide t) v) :
    HalfPlaneTuple.StrictlyOrdered 1 (raisedTuple (doubleFamily h s t)).1 := by
  have h₂ := P.column_lt_four_mul (b, climbSide t) v.2
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;>
    simp [raisedTuple, re_position_doubleFamily_zero, re_position_doubleFamily_one,
      re_position_doubleFamily_two] <;> linarith

/-- A corner with the first point right of the second. -/
theorem strictlyOrdered_doubleFamily_swap {s t : I}
    (hlt : P.column (b, climbSide t) v < P.column (a, climbSide s) u) :
    HalfPlaneTuple.StrictlyOrdered (Equiv.swap 0 1)
      (raisedTuple (doubleFamily h s t)).1 := by
  have h₂ := P.column_lt_four_mul (a, climbSide s) u.2
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;>
    simp [raisedTuple, re_position_doubleFamily_zero, re_position_doubleFamily_one,
      re_position_doubleFamily_two, Equiv.swap_apply_def] <;> linarith

/-- The point 0 at height `s / 2` slides to the middle of its band, the others rise and then go to
their places to the right of all bands. -/
def doubleApproach (s t : I) :
    Path (doubleFamily h s t) (P.crossingFamily a (isBystander_frontBystanders n 2) s) :=
  (doubleLift h s t).trans (P.bystanderPath a (P.toFront b v t) (P.isBystander_toFront b v t) s)

/-- A side of the square is a crossing between two approaches. -/
theorem homotopic_doubleApproach (t : I) :
    ((doubleSide h t).trans (doubleApproach h 1 t)).Homotopic
      ((doubleApproach h 0 t).trans (P.crossingPath a (isBystander_frontBystanders n 2))) := by
  have h₁ := homotopic_doubleSide h t
  have h₂ := P.homotopic_crossingPath a (P.toFront b v t) (P.isBystander_toFront b v t)
  refine ((Path.Homotopic.trans_assoc _ _ _).symm.trans
    (h₁.hcomp (Path.Homotopic.refl _))).trans ?_
  refine ((Path.Homotopic.trans_assoc _ _ _).trans
    ((Path.Homotopic.refl _).hcomp h₂)).trans ?_
  exact (Path.Homotopic.trans_assoc _ _ _).symm

/-- The crossing point is left of the waiting ones. -/
theorem strictlyOrdered_crossingFamily (s : I) :
    HalfPlaneTuple.StrictlyOrdered 1
      (raisedTuple (P.crossingFamily a (isBystander_frontBystanders n 2) s)).1 := by
  have h₀ := P.re_position_bandMiddle_lt a s
  rw [position_bandMap] at h₀
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  all_goals simp [raisedTuple, point_crossingFamily_self, P.position_crossingFamily_of_ne,
    frontBystanders]
  linarith

/-- Along an approach the first point, when it is under the second, is below it. -/
theorem doubleApproach_mem_crossingCell (s t x : I) :
    (raisedTuple (doubleApproach h s t x)).1 ∈
      HalfPlaneTuple.crossingCell (1 : Equiv.Perm (Fin 3)) 0 1 := by
  suffices hs : ∀ c : P.PointFamily 3, (P.position (c.point 0)).re < (P.position (c.point 2)).re →
      (P.position (c.point 1)).re < (P.position (c.point 2)).re →
      ((P.position (c.point 0)).re = (P.position (c.point 1)).re →
        (P.position (c.point 0)).im < (P.position (c.point 1)).im) →
      (raisedTuple c).1 ∈ HalfPlaneTuple.crossingCell (1 : Equiv.Perm (Fin 3)) 0 1 by
    rw [doubleApproach, Path.trans_apply]
    split_ifs
    · generalize (⟨2 * (x : ℝ), _⟩ : I) = z
      show (raisedTuple (doubleSweep h t s z)).1 ∈ _
      have e₀ : P.position ((doubleSweep h t s z).point 0) =
          P.position (P.bandMap (a, slidePoint u z s)) := by
        simp [doubleSweep, PointFamily.point]
      have e₁ : P.position ((doubleSweep h t s z).point 1) =
          P.position (P.bandMap (b, slidePoint v 0 t)) +
            ((3 * (z : ℝ) : ℝ) : ℂ) * Complex.I := by
        simp [doubleSweep, PointFamily.point, doublePlace, position_liftedPoint]
      have e₂ : (P.position ((doubleSweep h t s z).point 2)).re = (4 * n + 2 : ℕ) := by
        simp [doubleSweep, PointFamily.point, doublePlace, position_liftedPoint,
          position_frontPoints, frontBystanders]
      have hcl := h.clear_left_right t z (climbSide s)
      rw [position_slidePoint] at e₀ hcl
      rw [position_slidePoint] at e₁
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, sub_zero,
        add_zero, slideOffset_zero] at hcl
      have h₀ := P.column_lt_four_mul (a, climbSide s) (slideOffset_mem u z)
      have h₁ := P.column_lt_four_mul (b, climbSide t) v.2
      refine hs _ ?_ ?_ fun e => absurd ?_ hcl
      · rw [e₂, e₀]; simp; linarith
      · rw [e₂, e₁]; simp; linarith
      · simpa [e₀, e₁] using e.symm
    · generalize (⟨2 * (x : ℝ) - 1, _⟩ : I) = z
      have hlt := P.toFront_apply_one_lt b v t z
      have h₂ := P.toFront_apply_two b v t z
      have h₁ := P.toFront_apply_one b v t z
      have hm := P.re_position_bandMiddle_lt a s
      have him := P.im_position_bandMiddle a s
      have e₀ : (P.bystanderPath a (P.toFront b v t) (P.isBystander_toFront b v t) s z).point 0 =
          P.bandMap (a, bandMiddle s) :=
        P.point_crossingFamily_self a (P.isBystander_toFront b v t z) s
      have e : ∀ i : Fin 3, i ≠ 0 → P.position
          ((P.bystanderPath a (P.toFront b v t) (P.isBystander_toFront b v t) s z).point i) =
            P.toFront b v t z i := fun i hi =>
        P.position_crossingFamily_of_ne a (P.isBystander_toFront b v t z) s hi
      refine hs _ ?_ ?_ fun _ => ?_
      · rw [e₀, e 2 (by decide), h₂.1]; push_cast; linarith
      · rw [e 1 (by decide), e 2 (by decide)]; exact hlt
      · rw [e₀, e 1 (by decide)]; linarith [h₁.2]
  intro c h₀ h₁ h₂
  refine ⟨(raisedTuple c).2.2, fun i l hil hp => ?_, fun e => ?_⟩
  · fin_cases i <;> fin_cases l <;> simp [raisedTuple] at hil hp ⊢ <;> linarith
  · simpa [raisedTuple] using h₂ (by simpa [raisedTuple] using e)

/-- Positions move continuously along an approach. -/
theorem continuous_position_doubleApproach (s t : I) (i : Fin 3) :
    Continuous fun x => P.position ((doubleApproach h s t x).point i) := by
  have h₁ : Continuous fun x =>
      P.position ((P.bystanderPath a
        (P.toFront b v t) (P.isBystander_toFront b v t) s x).point i) := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact (continuous_const (y := P.position (P.bandMap (a, bandMiddle s)))).congr fun x =>
        congrArg P.position
          (P.point_crossingFamily_self a (P.isBystander_toFront b v t x) s).symm
    · exact ((continuous_apply i).comp (P.toFront b v t).continuous).congr fun x =>
        (P.position_crossingFamily_of_ne a (P.isBystander_toFront b v t x) s hi).symm
  let p₁ : Path (P.position ((doubleFamily h s t).point i)) _ :=
    ⟨⟨_, continuous_position_doubleLift h s t i⟩, by simp, rfl⟩
  let p₂ : Path (P.position ((doubleLift h s t 1).point i)) _ :=
    ⟨⟨_, h₁⟩, by simp, rfl⟩
  refine (p₁.trans p₂).continuous.congr fun x => ?_
  simp only [doubleApproach, Path.trans_apply]
  split_ifs <;> rfl

/-- Framings stay `1` along an approach. -/
theorem framing_doubleApproach (s t x : I) (i : Fin 3) :
    (doubleApproach h s t x).framing i = 1 := by
  rw [doubleApproach, Path.trans_apply]
  split_ifs <;> rfl

/-- The approach from a corner where the first point is left of the second is trivial. -/
theorem conjugateClass_doubleApproach_one (s t : I)
    (hlt : P.column (a, climbSide s) u < P.column (b, climbSide t) v) :
    P.conjugateClass (doubleApproach h s t)
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h hlt))
        (P.order_crossingFamily_front a s) = 𝟙 _ :=
  (conjugateClass_eq_ofTuple (μ := 1) (m := 0) (m' := 1) rfl _
    (continuous_position_doubleApproach h s t) (framing_doubleApproach h s t)
    (doubleApproach_mem_crossingCell h s t) (strictlyOrdered_doubleFamily_one h hlt)
    (strictlyOrdered_crossingFamily s) (.inl rfl) (.inl rfl) (Path.refl _)
    (fun _ => (HalfPlaneTuple.strictlyOrdered_standard _).mem_crossingCell
      (HalfPlaneTuple.standard _).2.2 (by decide)) _ _).trans rfl

/-- The approach from a corner where the first point is right of the second is the half turn back,
the first passing below. -/
theorem conjugateClass_doubleApproach_swap (s t : I)
    (hlt : P.column (b, climbSide t) v < P.column (a, climbSide s) u) :
    P.conjugateClass (doubleApproach h s t)
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_swap h hlt))
        (P.order_crossingFamily_front a s) = inv (P.frontTurn 1 (one_mul _)) := by
  rw [← Groupoid.inv_eq_inv]
  exact conjugateClass_eq_ofTuple (μ := 1) (m := 0) (m' := 1) rfl _
    (continuous_position_doubleApproach h s t) (framing_doubleApproach h s t)
    (doubleApproach_mem_crossingCell h s t) (strictlyOrdered_doubleFamily_swap h hlt)
    (strictlyOrdered_crossingFamily s) (.inr (one_mul _).symm) (.inl rfl)
    ((HalfPlaneTuple.halfTurn 1 0 1 rfl).cast rfl
      (congrArg HalfPlaneTuple.standard (one_mul _)).symm).symm
    (fun x => HalfPlaneTuple.halfTurnPoint_mem rfl (σ x)) _ _

/-- A side of the square read between standard families. -/
theorem conjugateClass_doubleSide (t : I) {ν ν' : Equiv.Perm (Fin 3)}
    (h₀ : P.order (doubleFamily h 0 t) = ν) (h₁ : P.order (doubleFamily h 1 t) = ν') :
    P.conjugateClass (doubleSide h t) h₀ h₁ ≫
        P.conjugateClass (doubleApproach h 1 t) h₁ (P.order_crossingFamily_front a 1) =
      P.conjugateClass (doubleApproach h 0 t) h₀ (P.order_crossingFamily_front a 0) ≫
        pathHom (P.frontLoop a 2) := by
  rw [conjugateClass_comp_eq (homotopic_doubleApproach h t) h₀ h₁
    (P.order_crossingFamily_front a 1) (P.order_crossingFamily_front a 0),
    conjugateClass_crossingPath]

/-- Left of the second at both ends: the loop. -/
theorem conjugateClass_doubleSide_one_one (t : I)
    (h₀ : P.column (a, climbSide 0) u < P.column (b, climbSide t) v)
    (h₁ : P.column (a, climbSide 1) u < P.column (b, climbSide t) v) :
    P.conjugateClass (doubleSide h t)
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h₀))
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h₁)) =
      pathHom (P.frontLoop a 2) := by
  have := conjugateClass_doubleSide h t
    (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h₀))
    (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h₁))
  rw [conjugateClass_doubleApproach_one h 1 t h₁,
    conjugateClass_doubleApproach_one h 0 t h₀] at this
  simpa using this

/-- Left of the second at the start and right of it at the end: the loop and a half turn. -/
theorem conjugateClass_doubleSide_one_swap (t : I)
    (h₀ : P.column (a, climbSide 0) u < P.column (b, climbSide t) v)
    (h₁ : P.column (b, climbSide t) v < P.column (a, climbSide 1) u) :
    P.conjugateClass (doubleSide h t)
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h₀))
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_swap h h₁)) =
      pathHom (P.frontLoop a 2) ≫ P.frontTurn 1 (one_mul _) := by
  have := conjugateClass_doubleSide h t
    (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h₀))
    (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_swap h h₁))
  rw [conjugateClass_doubleApproach_swap h 1 t h₁,
    conjugateClass_doubleApproach_one h 0 t h₀, Category.id_comp, IsIso.comp_inv_eq] at this
  exact this

/-- Right of the second at both ends: the loop between half turns. -/
theorem conjugateClass_doubleSide_swap_swap (t : I)
    (h₀ : P.column (b, climbSide t) v < P.column (a, climbSide 0) u)
    (h₁ : P.column (b, climbSide t) v < P.column (a, climbSide 1) u) :
    P.conjugateClass (doubleSide h t)
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_swap h h₀))
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_swap h h₁)) =
      inv (P.frontTurn 1 (one_mul _)) ≫ pathHom (P.frontLoop a 2) ≫
        P.frontTurn 1 (one_mul _) := by
  have := conjugateClass_doubleSide h t
    (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_swap h h₀))
    (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_swap h h₁))
  rw [conjugateClass_doubleApproach_swap h 1 t h₁,
    conjugateClass_doubleApproach_swap h 0 t h₀, IsIso.comp_inv_eq, Category.assoc] at this
  exact this

variable (P) in
/-- Exchanging the points carries half turns to half turns. -/
theorem map_exchangeFirst_frontTurn (ν : Equiv.Perm (Fin 3)) {ν' : Equiv.Perm (Fin 3)}
    (e : ν * Equiv.swap 0 1 = ν') :
    (FundamentalGroupoid.map P.exchangeFirst).map (P.frontTurn ν e) =
      P.frontTurn ((Equiv.swap (0 : Fin 3) 1)⁻¹ * ν)
        (ν' := (Equiv.swap (0 : Fin 3) 1)⁻¹ * ν') (by rw [mul_assoc, e]) := by
  have hpoint (x : I) (i : Fin 3) :
      HalfPlaneTuple.halfTurnPoint ν 0 1 x (Equiv.swap 0 1 i) =
        HalfPlaneTuple.halfTurnPoint ((Equiv.swap (0 : Fin 3) 1)⁻¹ * ν) 0 1 x i :=
    rfl
  subst e
  simp only [frontTurn]
  refine (map_pathHom _ _).trans ?_
  refine congrArg pathHom (Path.ext (funext fun x => Subtype.ext (funext fun i => ?_)))
  show (P.unfold (HalfPlaneTuple.halfTurnPoint ν 0 1 x (Equiv.swap 0 1 i)), (1 : ℂ)) =
    (P.unfold (HalfPlaneTuple.halfTurnPoint ((Equiv.swap (0 : Fin 3) 1)⁻¹ * ν) 0 1 x i),
      (1 : ℂ))
  rw [hpoint]

/-- The side of the second point is that of the first with the numbers exchanged. -/
theorem doubleSideRight_eq_map (s : I) :
    doubleSideRight h s = ((doubleSide h.exchange s).map P.exchangeFirst.continuous).cast
      (exchangeFirst_doubleFamily h s 0).symm (exchangeFirst_doubleFamily h s 1).symm :=
  Path.ext (funext fun t =>
    (doubleFamily_symm h s t).trans (exchangeFirst_doubleFamily h s t).symm)

/-- The second point left of the first at both ends: its loop. -/
theorem conjugateClass_doubleSideRight_swap_swap (s : I)
    (h₀ : P.column (b, climbSide 0) v < P.column (a, climbSide s) u)
    (h₁ : P.column (b, climbSide 1) v < P.column (a, climbSide s) u) :
    P.conjugateClass (doubleSideRight h s)
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_swap h h₀))
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_swap h h₁)) =
      P.secondLoop b := by
  simp only [doubleSideRight_eq_map h s, conjugateClass_cast]
  rw [secondLoop, ← conjugateClass_doubleSide_one_one h.exchange s h₀ h₁,
    map_subfamily_conjugateClass]
  rfl

/-- The second point left of the first at the start and right of it at the end. -/
theorem conjugateClass_doubleSideRight_swap_one (s : I)
    (h₀ : P.column (b, climbSide 0) v < P.column (a, climbSide s) u)
    (h₁ : P.column (a, climbSide s) u < P.column (b, climbSide 1) v) :
    P.conjugateClass (doubleSideRight h s)
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_swap h h₀))
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h₁)) =
      P.secondLoop b ≫ P.frontTurn (Equiv.swap 0 1) (Equiv.swap_mul_self _ _) := by
  suffices ∀ (μ : Equiv.Perm (Fin 3)) (e : (Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 0 1 = μ)
      (g₁ : P.order (doubleFamily h s 1) = μ) (k : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 1 = μ),
      P.conjugateClass (doubleSideRight h s)
          (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_swap h h₀)) g₁ =
        P.secondLoop b ≫ P.frontTurn (Equiv.swap 0 1) k from
    this 1 (by decide) _ _
  rintro μ rfl g₁ k
  have key := congrArg (FundamentalGroupoid.map P.exchangeFirst).map
    (conjugateClass_doubleSide_one_swap h.exchange s h₀ h₁)
  rw [map_subfamily_conjugateClass, Functor.map_comp, map_exchangeFirst_frontTurn] at key
  simp only [doubleSideRight_eq_map h s, conjugateClass_cast]
  exact key

/-- The second point right of the first at both ends: its loop beneath the first. -/
theorem conjugateClass_doubleSideRight_one_one (s : I)
    (h₀ : P.column (a, climbSide s) u < P.column (b, climbSide 0) v)
    (h₁ : P.column (a, climbSide s) u < P.column (b, climbSide 1) v) :
    P.conjugateClass (doubleSideRight h s)
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h₀))
        (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h₁)) =
      P.beneathPointLoop b := by
  suffices ∀ (μ : Equiv.Perm (Fin 3)) (e : (Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 0 1 = μ)
      (g₀ : P.order (doubleFamily h s 0) = μ) (g₁ : P.order (doubleFamily h s 1) = μ)
      (k : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 1 = μ),
      P.conjugateClass (doubleSideRight h s) g₀ g₁ =
        inv (P.frontTurn (Equiv.swap 0 1) k) ≫ P.secondLoop b ≫
          P.frontTurn (Equiv.swap 0 1) k from
    this 1 (by decide) _ _ _
  rintro μ rfl g₀ g₁ k
  have key := congrArg (FundamentalGroupoid.map P.exchangeFirst).map
    (conjugateClass_doubleSide_swap_swap h.exchange s h₀ h₁)
  rw [map_subfamily_conjugateClass, Functor.map_comp, Functor.map_comp, Functor.map_inv] at key
  simp only [map_exchangeFirst_frontTurn] at key
  simp only [doubleSideRight_eq_map h s, conjugateClass_cast]
  exact key

/-- A climb starts on the lower leg. -/
theorem climbSide_zero : climbSide 0 = false := by simp [climbSide]

/-- A climb ends on the upper leg. -/
theorem climbSide_one : climbSide 1 = true := by simp [climbSide]

/-- Columns are in the order of their places. -/
theorem column_lt_of_place_lt {e e' : Fin n × Bool} (hlt : P.place e < P.place e')
    (u v : Ioo (0 : ℝ) 1) : P.column e u < P.column e' v :=
  (P.column_lt_column_iff (fun h => hlt.ne (congrArg P.place h)) u.2 v.2).2 hlt

variable (P) in
/-- The loops round unlinked handles commute, the second point passing beneath. -/
theorem frontLoop_comp_beneathPointLoop {i j : Fin n} (hij : P.IsUnlinked i j) :
    pathHom (P.frontLoop i 2) ≫ P.beneathPointLoop j =
      P.beneathPointLoop j ≫ pathHom (P.frontLoop i 2) := by
  have hne : i ≠ j := by
    rintro rfl
    exact lt_asymm (P.lt i) hij
  let u : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h := P.isDoubleTuple_frontPoints hne u u
  have hlt (s t : I) : P.column (i, climbSide s) u < P.column (j, climbSide t) u := by
    refine column_lt_of_place_lt ?_ u u
    have h₁ : P.place (i, climbSide s) ≤ P.snd i := by
      cases climbSide s
      exacts [(P.lt i).le, le_rfl]
    have h₂ : P.fst j ≤ P.place (j, climbSide t) := by
      cases climbSide t
      exacts [le_rfl, (P.lt j).le]
    exact h₁.trans_lt (hij.trans_le h₂)
  rw [← conjugateClass_doubleSide_one_one h 0 (hlt 0 0) (hlt 1 0),
    ← conjugateClass_doubleSideRight_one_one h 1 (hlt 1 0) (hlt 1 1),
    conjugateClass_comp_eq (homotopic_doubleSquare h) _ _ _
      (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h (hlt 0 1))),
    conjugateClass_doubleSideRight_one_one h 0 (hlt 0 0) (hlt 0 1),
    conjugateClass_doubleSide_one_one h 1 (hlt 0 1) (hlt 1 1),
    conjugateClass_doubleSideRight_one_one h 1 (hlt 1 0) (hlt 1 1),
    conjugateClass_doubleSide_one_one h 0 (hlt 0 0) (hlt 1 0)]

variable (P) in
/-- The loops round nested handles: the loop of the first, a half turn and the loop of the second,
now first, agree with the loop of the second beneath, that of the first and the half turn. -/
theorem frontLoop_frontTurn_secondLoop {i j : Fin n} (hij : P.IsNested i j) :
    pathHom (P.frontLoop i 2) ≫ P.frontTurn 1 (one_mul _) ≫ P.secondLoop j =
      P.beneathPointLoop j ≫ pathHom (P.frontLoop i 2) ≫ P.frontTurn 1 (one_mul _) := by
  obtain ⟨hf, hs⟩ := hij
  have hne : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hf
  let u : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h := P.isDoubleTuple_frontPoints hne u u
  have hjj := P.lt j
  have h00 : P.column (i, climbSide 0) u < P.column (j, climbSide 0) u := by
    simpa only [climbSide_zero] using column_lt_of_place_lt hf u u
  have h01 : P.column (i, climbSide 0) u < P.column (j, climbSide 1) u := by
    simpa only [climbSide_zero, climbSide_one] using column_lt_of_place_lt (hf.trans hjj) u u
  have h10 : P.column (j, climbSide 0) u < P.column (i, climbSide 1) u := by
    simpa only [climbSide_zero, climbSide_one] using column_lt_of_place_lt (hjj.trans hs) u u
  have h11 : P.column (j, climbSide 1) u < P.column (i, climbSide 1) u := by
    simpa only [climbSide_one] using column_lt_of_place_lt hs u u
  rw [← Category.assoc, ← conjugateClass_doubleSide_one_swap h 0 h00 h10,
    ← conjugateClass_doubleSideRight_swap_swap h 1 h10 h11,
    conjugateClass_comp_eq (homotopic_doubleSquare h) _ _ _
      (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h01)),
    conjugateClass_doubleSideRight_one_one h 0 h00 h01,
    conjugateClass_doubleSide_one_swap h 1 h01 h11,
    conjugateClass_doubleSide_one_swap h 0 h00 h10]

variable (P) in
/-- The loops round linked handles: the loop of the first, a half turn, the loop of the second,
now first, and the half turn back agree with the loop of the second beneath and that of the
first. -/
theorem frontLoop_frontTurn_secondLoop_frontTurn {i j : Fin n} (hij : P.IsLinked i j) :
    pathHom (P.frontLoop i 2) ≫ P.frontTurn 1 (one_mul _) ≫ P.secondLoop j ≫
        P.frontTurn (Equiv.swap 0 1) (Equiv.swap_mul_self _ _) =
      P.beneathPointLoop j ≫ pathHom (P.frontLoop i 2) := by
  obtain ⟨hf, hm, hs⟩ := hij
  have hne : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hf
  let u : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h := P.isDoubleTuple_frontPoints hne u u
  have h00 : P.column (i, climbSide 0) u < P.column (j, climbSide 0) u := by
    simpa only [climbSide_zero] using column_lt_of_place_lt hf u u
  have h01 : P.column (i, climbSide 0) u < P.column (j, climbSide 1) u := by
    simpa only [climbSide_zero, climbSide_one] using column_lt_of_place_lt (hf.trans (P.lt j)) u u
  have h10 : P.column (j, climbSide 0) u < P.column (i, climbSide 1) u := by
    simpa only [climbSide_zero, climbSide_one] using column_lt_of_place_lt hm u u
  have h11 : P.column (i, climbSide 1) u < P.column (j, climbSide 1) u := by
    simpa only [climbSide_one] using column_lt_of_place_lt hs u u
  rw [← Category.assoc, ← conjugateClass_doubleSide_one_swap h 0 h00 h10,
    ← conjugateClass_doubleSideRight_swap_one h 1 h10 h11,
    conjugateClass_comp_eq (homotopic_doubleSquare h) _ _ _
      (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h01)),
    conjugateClass_doubleSideRight_one_one h 0 h00 h01,
    conjugateClass_doubleSide_one_one h 1 h01 h11]

variable (P) in
/-- Two points climbing one band at once, then turned back: the loop of the second beneath the
first, followed by that of the first. -/
theorem conjugateClass_doubleDiagonal {a : Fin n} {u v : Ioo (0 : ℝ) 1}
    (h : P.IsDoubleTuple a u (0 : Fin 3) a v 1 (P.frontPoints 2)) (hvu : (v : ℝ) < u)
    (h₀ : P.order (doubleFamily h 0 0) = 1)
    (h₁ : P.order (doubleFamily h 1 1) = Equiv.swap 0 1) :
    P.conjugateClass (doubleDiagonal h) h₀ h₁ ≫ inv (P.frontTurn 1 (one_mul _)) =
      P.beneathPointLoop a ≫ pathHom (P.frontLoop a 2) := by
  have h00 : P.column (a, climbSide 0) u < P.column (a, climbSide 0) v := by
    simp [column, climbSide_zero, hvu]
  have h01 : P.column (a, climbSide 0) u < P.column (a, climbSide 1) v := by
    simpa only [climbSide_zero, climbSide_one] using column_lt_of_place_lt (P.lt a) u v
  have h11 : P.column (a, climbSide 1) v < P.column (a, climbSide 1) u := by
    simp [column, climbSide_one, hvu]
  rw [conjugateClass_eq ((homotopic_doubleDiagonal h).trans (homotopic_doubleSquare h)) h₀ h₁,
    conjugateClass_trans _ _ h₀
      (order_eq_of_strictlyOrdered (strictlyOrdered_doubleFamily_one h h01)) h₁,
    conjugateClass_doubleSideRight_one_one h 0 h00 h01,
    conjugateClass_doubleSide_one_swap h 1 h01 h11]
  simp

end Canon.GluingPattern

end
