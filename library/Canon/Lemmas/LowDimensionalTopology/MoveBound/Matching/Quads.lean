/-
The squares of a sheet with the bigons collapsed.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.FirstReturn
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.SquareWindow
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.EulerCount

/-!
# The squares of a sheet

When the bigons are collapsed, turning around a point goes to the next polygon there that is not a
bigon.  Turning within a polygon and around a point then satisfy the relation of a surface, and both
have order four at a quadrilateral whose points are interior of valence four, the good flags.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.InBigon`: the flag is one of a bigon.
* `LowDimensionalTopology.Matching.Sheet.pointTurn`, `polyTurn`: the two turns.
* `LowDimensionalTopology.Matching.Sheet.IsGood`: the good flags.

## Main results

* `LowDimensionalTopology.Matching.Sheet.pointTurn_polyTurn`: the relation.
* `LowDimensionalTopology.Matching.Sheet.iterate_valence`: the order around an interior point.
* `LowDimensionalTopology.Matching.Sheet.IsGood.right_windowAt`: good windows are pieces of a grid.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ} {R : Rim n}

namespace Sheet

variable (S : Sheet R)

/-- The polygon at the flag has two chords. -/
def InBigon (x : R.Flag S.pts) : Prop :=
  S.changeEnd (R.changeSide S.pts x) = R.changeSide S.pts (S.changeEnd x)

variable {S}

/-- The change of the side changes the side of the level. -/
theorem changeSide_fst (x : R.Flag S.pts) : (R.changeSide S.pts x).1.2.2 = !x.1.2.2 := by
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  cases b <;> rfl

/-- Being in a bigon does not change with the end. -/
theorem inBigon_changeEnd (x : R.Flag S.pts) : S.InBigon (S.changeEnd x) ↔ S.InBigon x := by
  have h₀ := S.isBorderedSurface.invol₀
  unfold InBigon
  rw [h₀]
  constructor <;> intro h <;> conv_lhs => rw [← h]
  all_goals simp [h₀]

/-- Being in a bigon does not change with the side. -/
theorem inBigon_changeSide (x : R.Flag S.pts) :
    S.InBigon (R.changeSide S.pts x) ↔ S.InBigon x := by
  have h₁ := S.isBorderedSurface.invol₁
  unfold InBigon
  rw [h₁]
  constructor <;> intro h
  · rw [h, h₁]
  · rw [h, h₁]

/-- A corner is in a bigon when its two chords are parallel. -/
theorem inBigon_iff (x : R.Flag S.pts) (hx : x.1.2.2 = true) :
    S.InBigon x ↔ S.IsBigon x.1.1 x.1.2.1 :=
  S.comm_iff_isBigon x hx

variable (S)

/-- The flags away from the bigons. -/
abbrev Saddle : Type := {x : R.Flag S.pts // ¬ S.InBigon x}

/-- One step around a point, bigons included. -/
def flagTurn : Perm (R.Flag S.pts) := R.changePolygon S.pts * R.changeSide S.pts

/-- The other side at a flag away from the bigons. -/
def saddleSide : Perm S.Saddle :=
  (R.changeSide S.pts).subtypePerm fun x => not_congr (S.inBigon_changeSide x)

/-- One step within a polygon. -/
def polyTurn : Perm S.Saddle :=
  (S.changeEnd * R.changeSide S.pts).subtypePerm fun x =>
    not_congr ((S.inBigon_changeEnd _).trans (S.inBigon_changeSide x))

variable [NeZero n]

/-- One step around a point from a polygon that is not a bigon to the next one. -/
noncomputable def pointTurn : Perm S.Saddle :=
  returnPerm S.flagTurn fun x => ¬ S.InBigon x

/-- A flag is good when its polygon is a quadrilateral of interior points of valence four. -/
def IsGood (x : S.Saddle) : Prop :=
  S.polyTurn^[4] x = x ∧
    ∀ i, ∃ q : {q // q ∈ S.pts}, S.pointOf (S.polyTurn^[i] x).1 = .inl q ∧ S.valence q = 4

variable {S}

omit [NeZero n] in
/-- Turning back along the same way. -/
theorem iterate_flagTurn_changeSide (j : ℕ) (u : R.Flag S.pts) :
    S.flagTurn^[j] (R.changeSide S.pts (S.flagTurn^[j] u)) = R.changeSide S.pts u := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply' S.flagTurn j u, Function.iterate_succ_apply]
    simp only [flagTurn, Perm.mul_apply, S.isBorderedSurface.invol₁, S.isBorderedSurface.invol₂]
    exact ih

/-- The turn around a point twice, the side changed in between, gives the flag back. -/
theorem pointTurn_saddleSide (x : S.Saddle) :
    S.pointTurn (S.saddleSide (S.pointTurn (S.saddleSide x))) = x := by
  set u := S.saddleSide x
  obtain ⟨m, hm, hu, hlt⟩ := exists_returnTo S.flagTurn (fun x => ¬ S.InBigon x) u
  have hz : (S.pointTurn u).1 = S.flagTurn^[m] u := hu
  have hback : S.flagTurn^[m] (S.saddleSide (S.pointTurn u)).1 = x.1 := by
    change S.flagTurn^[m] (R.changeSide S.pts (S.pointTurn u).1) = x.1
    rw [hz, iterate_flagTurn_changeSide]
    exact S.isBorderedSurface.invol₁ x.1
  apply Subtype.ext
  refine (returnPerm_eq S.flagTurn _ (S.saddleSide (S.pointTurn u)) hm
    (hback.symm ▸ x.2) ?_).trans hback
  intro j hj hjm hj'
  change ¬ S.InBigon (S.flagTurn^[j] (R.changeSide S.pts (S.pointTurn u).1)) at hj'
  obtain ⟨i, rfl⟩ : ∃ i, m = j + i := ⟨m - j, by omega⟩
  rw [hz, Function.iterate_add_apply, iterate_flagTurn_changeSide, inBigon_changeSide] at hj'
  exact hlt i (by omega) (by omega) hj'

/-- The change of the end commutes with the turn around a point. -/
theorem pointTurn_changeEnd (x y : S.Saddle) (hy : y.1 = R.changeSide S.pts (S.changeEnd x.1)) :
    (S.pointTurn y).1 = S.changeEnd (S.pointTurn (S.saddleSide x)).1 := by
  have hb := S.isBorderedSurface
  obtain ⟨m, hm, hu, hlt⟩ := exists_returnTo S.flagTurn (fun x => ¬ S.InBigon x) (S.saddleSide x)
  have hu' : (S.pointTurn (S.saddleSide x)).1 = S.flagTurn^[m] (R.changeSide S.pts x.1) := hu
  have step : ∀ j, 0 < j → j ≤ m →
      S.flagTurn^[j] y.1 = S.changeEnd (S.flagTurn^[j] (R.changeSide S.pts x.1)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      simp only [Function.iterate_one, hy, flagTurn, Perm.mul_apply, hb.invol₁, hb.comm]
    | succ j hj ih =>
      intro hjm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      have hbig : S.InBigon (S.flagTurn^[j] (R.changeSide S.pts x.1)) :=
        not_not.1 (hlt j hj (by omega))
      simp only [flagTurn, Perm.mul_apply] at hbig ⊢
      rw [← hbig, hb.comm]
  rw [hu', ← step m hm le_rfl, pointTurn]
  refine returnPerm_eq S.flagTurn _ y hm ?_ fun j hj hjm => ?_
  · rw [step m hm le_rfl, inBigon_changeEnd]
    exact hu' ▸ (S.pointTurn (S.saddleSide x)).2
  · rw [step j hj hjm.le, inBigon_changeEnd]
    exact hlt j hj hjm

/-- **The relation between the two turns.** -/
theorem pointTurn_polyTurn (x : S.Saddle) :
    S.pointTurn (S.polyTurn.symm (S.pointTurn (S.polyTurn.symm x))) = x := by
  have hb := S.isBorderedSurface
  have hsymm : ∀ y : S.Saddle,
      (S.polyTurn.symm y).1 = R.changeSide S.pts (S.changeEnd y.1) := by
    intro y
    obtain ⟨z, rfl⟩ := S.polyTurn.surjective y
    rw [Equiv.symm_apply_apply]
    simp [polyTurn, hb.invol₀, hb.invol₁]
  set w := S.pointTurn (S.saddleSide x)
  have h₁ : (S.pointTurn (S.polyTurn.symm x)).1 = S.changeEnd w.1 :=
    pointTurn_changeEnd x _ (hsymm x)
  have h₂ : S.polyTurn.symm (S.pointTurn (S.polyTurn.symm x)) = S.saddleSide w := by
    apply Subtype.ext
    rw [hsymm, h₁, hb.invol₀]
    rfl
  rw [h₂]
  exact pointTurn_saddleSide x

omit [NeZero n] in
/-- A flag of an interior point is met on both sides. -/
theorem meets_of_pointOf {x : R.Flag S.pts} {q} (h : S.pointOf x = .inl q) (b : Bool) :
    R.Meets x.1.2.1 b := by
  obtain ⟨⟨k, p, c⟩, hx⟩ := x
  rcases p with p | p
  · exact R.meets_inl p b
  · exact absurd h (by rw [pointOf_inr]; simp)

omit [NeZero n] in
/-- The turn stays at an interior point and on its side of the levels. -/
theorem flagTurn_interior {x : R.Flag S.pts} {q} (h : S.pointOf x = .inl q) :
    S.pointOf (S.flagTurn x) = .inl q ∧ (S.flagTurn x).1.2.2 = x.1.2.2 := by
  have h' : S.pointOf (R.changeSide S.pts x) = .inl q := (S.pointOf_changeSide x).trans h
  refine ⟨(S.pointOf_changePolygon _).trans h', ?_⟩
  simp only [flagTurn, Perm.mul_apply, Rim.changePolygon_val, if_pos (meets_of_pointOf h' _),
    changeSide_fst, Bool.not_not]

/-- The corners at an interior point away from bigons are counted by its valence. -/
theorem card_corners_inl (q : {q // q ∈ S.pts}) :
    Nat.card {y : R.Flag S.pts // S.pointOf y = .inl q ∧ ¬ S.InBigon y ∧ y.1.2.2 = true} =
      S.valence q := by
  classical
  rw [valence, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  let f : {k : ZMod n // ¬ S.IsBigon k (.inl q.1)} →
      {y : R.Flag S.pts // S.pointOf y = .inl q ∧ ¬ S.InBigon y ∧ y.1.2.2 = true} := fun k =>
    ⟨⟨(k.1, .inl q.1, true), (R.inl_mem_levelPts S.pts _).2 q.2, R.meets_inl _ _⟩, rfl,
      fun h => k.2 ((inBigon_iff _ rfl).1 h), rfl⟩
  refine Nat.card_eq_of_bijective f ⟨fun k k' e => Subtype.ext ?_, ?_⟩
  · exact congrArg (fun y : {y : R.Flag S.pts // S.pointOf y = .inl q ∧ ¬ S.InBigon y ∧
      y.1.2.2 = true} => y.1.1.1) e
  · rintro ⟨⟨⟨k, p, b⟩, hx⟩, hp, hbig, rfl : b = true⟩
    rcases p with p | p
    · rw [pointOf_inl] at hp
      obtain rfl : p = q.1 := congrArg Subtype.val (Sum.inl_injective hp)
      exact ⟨⟨k, fun h => hbig ((inBigon_iff _ rfl).2 h)⟩, rfl⟩
    · exact absurd hp (by rw [pointOf_inr]; simp)

/-- **Around an interior point the turn has the valence as order.** -/
theorem iterate_valence (x : S.Saddle) {q : {q // q ∈ S.pts}} (h : S.pointOf x.1 = .inl q) :
    S.pointTurn^[S.valence q] x = x := by
  have hb := S.isBorderedSurface
  set P : S.Saddle → Prop := fun y => S.pointOf y.1 = .inl q ∧ y.1.1.2.2 = x.1.1.2.2 with hP
  have hcard : Nat.card {y // P y} = S.valence q := by
    rw [← card_corners_inl]
    refine Nat.card_congr
      { toFun := fun y => if hb' : x.1.1.2.2 = true then ⟨y.1.1, y.2.1, y.1.2, y.2.2.trans hb'⟩
          else ⟨R.changeSide S.pts y.1.1, (S.pointOf_changeSide _).trans y.2.1,
            fun hh => y.1.2 ((inBigon_changeSide _).1 hh),
            by simp [changeSide_fst, y.2.2, hb']⟩
        invFun := fun y => if hb' : x.1.1.2.2 = true
          then ⟨⟨y.1, y.2.2.1⟩, y.2.1, y.2.2.2.trans hb'.symm⟩
          else ⟨⟨R.changeSide S.pts y.1, fun hh => y.2.2.1 ((inBigon_changeSide _).1 hh)⟩,
            (S.pointOf_changeSide _).trans y.2.1, by simp [changeSide_fst, y.2.2.2, hb']⟩
        left_inv := fun y => by by_cases hb' : x.1.1.2.2 = true <;> simp [hb', hb.invol₁]
        right_inv := fun y => by by_cases hb' : x.1.1.2.2 = true <;> simp [hb', hb.invol₁] }
  have horb : ∀ j, S.pointOf (S.flagTurn^[j] x.1) = .inl q ∧
      (S.flagTurn^[j] x.1).1.2.2 = x.1.1.2.2 := by
    intro j
    induction j with
    | zero => exact ⟨h, rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(flagTurn_interior ih.1).1, (flagTurn_interior ih.1).2.trans ih.2⟩
  rw [← hcard]
  refine iterate_card_eq_self S.pointTurn (fun i => ?_) fun y hy => ?_
  · have : ∃ j, S.flagTurn^[j] x.1 = (S.pointTurn^[i] x).1 := by
      induction i with
      | zero => exact ⟨0, rfl⟩
      | succ i ih =>
        obtain ⟨j, hj⟩ := ih
        obtain ⟨m, -, hm, -⟩ :=
          exists_returnTo S.flagTurn (fun x => ¬ S.InBigon x) (S.pointTurn^[i] x)
        refine ⟨m + j, ?_⟩
        rw [Function.iterate_add_apply, hj, Function.iterate_succ_apply']
        exact hm.symm
    obtain ⟨j, hj⟩ := this
    simp only [hP, ← hj]
    exact horb j
  · have hc := S.circle_of_pointOf_eq (h.trans hy.1.symm)
    rcases (circleSetoid_iff_sameCycle hb.invol₁ hb.invol₂ x.1 y.1).1 hc with e | e
    · obtain ⟨j, hj⟩ := e.exists_nat_pow_eq
      rw [Perm.coe_pow] at hj
      exact exists_iterate_returnPerm S.flagTurn _ hj
    · exfalso
      obtain ⟨j, hj⟩ := e.exists_nat_pow_eq
      rw [Perm.coe_pow] at hj
      have key : ∀ j, S.pointOf (S.flagTurn^[j] (R.changeSide S.pts x.1)) = .inl q ∧
          (S.flagTurn^[j] (R.changeSide S.pts x.1)).1.2.2 = !x.1.1.2.2 := by
        intro j
        induction j with
        | zero => exact ⟨(S.pointOf_changeSide _).trans h, changeSide_fst _⟩
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact ⟨(flagTurn_interior ih.1).1, (flagTurn_interior ih.1).2.trans ih.2⟩
      have := (key j).2
      rw [show S.flagTurn^[j] (R.changeSide S.pts x.1) = y.1 from hj, hy.2] at this
      exact Bool.not_ne_self _ this.symm

/-- A polygon of a good flag consists of good flags. -/
theorem IsGood.polyTurn {x : S.Saddle} (h : S.IsGood x) : S.IsGood (S.polyTurn x) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', h.1]
  · rw [← Function.iterate_succ_apply]
    exact h.2 (i + 1)

/-- The turn around the point of a good flag has order four. -/
theorem IsGood.pointTurn_four {x : S.Saddle} (h : S.IsGood x) : (S.pointTurn ^ 4) x = x := by
  obtain ⟨q, hq, hv⟩ := h.2 0
  rw [Perm.coe_pow]
  exact hv ▸ iterate_valence x hq

/-- **A good window is a piece of a grid of squares.** -/
theorem IsGood.right_windowAt {r : ℕ} {x : S.Saddle}
    (hx : IsWindow S.pointTurn S.polyTurn S.IsGood r x) {z : ℤ × ℤ} (hz₁ : |z.1| ≤ r)
    (hz₂ : |z.2| ≤ r) :
    stepRight S.pointTurn S.polyTurn (windowAt S.pointTurn S.polyTurn x z) =
      windowAt S.pointTurn S.polyTurn x (z.1 + 1, z.2) :=
  IsWindow.right_windowAt pointTurn_polyTurn (fun y h => by rw [Perm.coe_pow]; exact h.1)
    (fun _ h => h.polyTurn) (fun _ h => h.pointTurn_four) hx hz₁ hz₂

end Sheet

end LowDimensionalTopology.Matching
