/-
H-triangulations of the 3-sphere before and after a bubble move, a 2–3 move and a lune move.
-/
import Canon.Lemmas.SpineCalculus.MoveModels.Charts
import Canon.SpineCalculus.BubbleMove

/-!
# States of the examples of H-moves

The square `0 1 2 3` of the double becomes, by a bubble on the face `0 1 2` at the edge `1 2`, the
pentagon `0 1 4 2 3`, which a 2–3 move keeps. On the other double the square has the edge `0 1`
which a lune move splits in two, and the square `0 2 1 3` avoids both split edges. The moves are
given on the gluings, with what makes them H-moves proved beside them.

## Main definitions

* `SpineCalculus.MoveModels.doubleBH`, `SpineCalculus.MoveModels.bubbledH`,
  `SpineCalculus.MoveModels.exchangedH`, `SpineCalculus.MoveModels.openedH`: the states.
* `SpineCalculus.MoveModels.bubbleBase`, `SpineCalculus.MoveModels.exchangeBase`,
  `SpineCalculus.MoveModels.openMove`: the moves on the gluings.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveModels

/-- An edge of a tetrahedron given by its ends. -/
def side2 (a b : Fin 4) (h : a ≠ b := by decide) : TetEdge :=
  ⟨{a, b}, Finset.card_pair h⟩

/-! ### Edge keys -/

/-- In the double the labels tell the edges apart. -/
theorem isKey_doubleB : doubleB.IsKey fun _ => false := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- In the other double the labels tell the edges apart. -/
theorem isKey_doubleL : doubleL.IsKey fun _ => false := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- After the bubble the labels tell the edges apart. -/
theorem isKey_bubbled : bubbled.IsKey fun _ => false := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- After the exchange the labels tell the edges apart. -/
theorem isKey_exchanged : exchanged.IsKey fun _ => false := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- After the lune move the edges `0 1` and `2 3` come in two sheets. -/
def openedSheet (x : (Bool × Bool) × TetEdge) : Bool :=
  if x.2.1 = {0, 1} then x.1.2 else if x.2.1 = {2, 3} then x.1.1 else false

/-- After the lune move labels and sheets tell the edges apart. -/
theorem isKey_opened : opened.IsKey openedSheet := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-! ### The H-triangulations -/

/-- The vertices with one label go to one point in the doubles and after the moves. -/
theorem vec_single : (∀ t a u b, doubleB.lab t a = doubleB.lab u b →
      doubleB.vec t (Pi.single (doubleB.lab t a) 1) =
        doubleB.vec u (Pi.single (doubleB.lab t a) 1)) ∧
    (∀ t a u b, doubleL.lab t a = doubleL.lab u b →
      doubleL.vec t (Pi.single (doubleL.lab t a) 1) =
        doubleL.vec u (Pi.single (doubleL.lab t a) 1)) ∧
    (∀ t a u b, bubbled.lab t a = bubbled.lab u b →
      bubbled.vec t (Pi.single (bubbled.lab t a) 1) =
        bubbled.vec u (Pi.single (bubbled.lab t a) 1)) ∧
    (∀ t a u b, exchanged.lab t a = exchanged.lab u b →
      exchanged.vec t (Pi.single (exchanged.lab t a) 1) =
        exchanged.vec u (Pi.single (exchanged.lab t a) 1)) ∧
    ∀ t a u b, opened.lab t a = opened.lab u b →
      opened.vec t (Pi.single (opened.lab t a) 1) =
        opened.vec u (Pi.single (opened.lab t a) 1) := by
  have h : ∀ k : Fin 5, low (Pi.single k 1) = 0 ∧
      min ((Pi.single k (1 : ℝ) : Fin 5 → ℝ) 0) ((Pi.single k (1 : ℝ) : Fin 5 → ℝ) 1) = 0 ∧
      min ((Pi.single k (1 : ℝ) : Fin 5 → ℝ) 2) ((Pi.single k (1 : ℝ) : Fin 5 → ℝ) 3) = 0 := by
    intro k
    fin_cases k <;> simp [low]
  refine ⟨fun t a u b _ => ?_, fun t a u b _ => ?_, fun t a u b _ => ?_, fun t a u b _ => rfl,
    fun t a u b _ => ?_⟩
  all_goals simp [(h _).1, (h _).2.1, (h _).2.2]
  right
  rw [Pi.single_apply]
  split_ifs <;> norm_num

/-- The square `0 1 2 3` on a double. -/
def square : Finset (Bool × TetEdge) :=
  {(false, side2 0 1), (false, side2 1 2), (false, side2 2 3), (false, side2 0 3)}

/-- The square `0 2 1 3` on a double. -/
def crossedSquare : Finset (Bool × TetEdge) :=
  {(false, side2 0 2), (false, side2 1 2), (false, side2 1 3), (false, side2 0 3)}

/-- The pentagon `0 1 4 2 3` after the bubble. -/
def bubbledPentagon : Finset ((Bool × Bool) × TetEdge) :=
  {((false, false), side2 0 1), ((false, false), side2 2 3), ((false, false), side2 0 3),
    ((true, false), side2 0 3), ((true, false), side2 2 3)}

/-- The pentagon `0 1 4 2 3` after the exchange. -/
def exchangedPentagon : Finset (Fin 5 × TetEdge) :=
  {(3, side2 0 1), (3, side2 2 3), (3, side2 0 3), (4, side2 0 3), (4, side2 2 3)}

/-- The square `0 1 2 3` after the lune move, through the first copies of the split edges. -/
def openedSquare : Finset ((Bool × Bool) × TetEdge) :=
  {((false, false), side2 0 1), ((false, false), side2 1 2), ((false, false), side2 2 3),
    ((false, false), side2 0 3)}

/-- The square `0 2 1 3` after the lune move. -/
def openedCrossed : Finset ((Bool × Bool) × TetEdge) :=
  {((false, false), side2 0 2), ((false, false), side2 1 2), ((false, false), side2 1 3),
    ((false, false), side2 0 3)}

/-- The double with the square. -/
@[reducible] def doubleBH : HTriangulation Sphere (doubleB.carrier square) :=
  SphereChart.hTri isKey_doubleB square vec_single.1 (by decide +kernel)

/-- The other double with the square. -/
@[reducible] def doubleLH : HTriangulation Sphere (doubleL.carrier square) :=
  SphereChart.hTri isKey_doubleL square vec_single.2.1 (by decide +kernel)

/-- The other double with the crossed square. -/
@[reducible] def doubleLC : HTriangulation Sphere (doubleL.carrier crossedSquare) :=
  SphereChart.hTri isKey_doubleL crossedSquare vec_single.2.1 (by decide +kernel)

/-- The four tetrahedra after the bubble with the pentagon. -/
@[reducible] def bubbledH : HTriangulation Sphere (bubbled.carrier bubbledPentagon) :=
  SphereChart.hTri isKey_bubbled bubbledPentagon vec_single.2.2.1 (by decide +kernel)

/-- The five tetrahedra after the exchange with the pentagon. -/
@[reducible] def exchangedH : HTriangulation Sphere (exchanged.carrier exchangedPentagon) :=
  SphereChart.hTri isKey_exchanged exchangedPentagon vec_single.2.2.2.1 (by decide +kernel)

/-- The four tetrahedra after the lune move with the square. -/
@[reducible] def openedH : HTriangulation Sphere (opened.carrier openedSquare) :=
  SphereChart.hTri isKey_opened openedSquare vec_single.2.2.2.2 (by decide +kernel)

/-- The four tetrahedra after the lune move with the crossed square. -/
@[reducible] def openedC : HTriangulation Sphere (opened.carrier openedCrossed) :=
  SphereChart.hTri isKey_opened openedCrossed vec_single.2.2.2.2 (by decide +kernel)

/-- Equal vectors up to the crushing give equal points. -/
theorem crush_point {T T' F F' : Type} [Fintype T] [Fintype T'] [Fintype F] [Fintype F']
    (C : SphereChart T F) (C' : SphereChart T' F') (t : T) (t' : T') (x x' : Tetra)
    (h : crush 1 (C'.vec t' (push (C'.lab t') x')) = C.vec t (push (C.lab t) x)) :
    crushFamily (1, C'.point t' x') = C.point t x := by
  have hv := C'.vec_ne_zero t' x'.2.1
  refine direction_eq_of_smul (C.vec_ne_zero t x.2.1)
    (crush_ne_zero zero_le_one le_rfl (coe_ne_zero (C'.point t' x')))
    (inv_pos.2 (norm_pos_iff.2 hv)) ?_
  show crush ((1 : unitInterval) : ℝ) (‖C'.vec t' (push (C'.lab t') x')‖⁻¹ • _) = _
  rw [crush_smul _ _ _ (inv_nonneg.2 (norm_nonneg _)),
    show ((1 : unitInterval) : ℝ) = 1 from rfl, h]

/-- The new tetrahedra of the bubble and lune moves. -/
def pillows (i : Fin 2) : Bool × Bool :=
  (true, i = 1)

/-- The old tetrahedra after the bubble and lune moves. -/
def keepSheet : Bool ≃ {t : Bool × Bool // t ∉ Set.range pillows} where
  toFun c := ⟨(false, c), by rintro ⟨i, hi⟩; simp [pillows] at hi⟩
  invFun t := t.1.2
  left_inv _ := rfl
  right_inv t := by
    obtain ⟨⟨a, c⟩, h⟩ := t
    cases a
    · rfl
    · exact absurd (show (true, c) ∈ Set.range pillows by
        cases c
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩) h

/-! ### The bubble -/

/-- The crushing takes a kept tetrahedron of the bubble to the old one. -/
theorem crush_vec_bubbled (c : Bool) (p p' : Tetra) (hp : (p' : Fin 4 → ℝ) = p) :
    crush 1 (bubbled.vec (false, c) (push (bubbledLab (false, c)) p')) =
      doubleB.vec c (push fourLabels p) := by
  have h4 : push fourLabels (p : Fin 4 → ℝ) 4 = 0 := push_eq_zero _ (by decide)
  have h3 : 0 ≤ push fourLabels (p : Fin 4 → ℝ) 3 := push_nonneg p.2.1.1 _
  have hl : 0 ≤ low (push fourLabels (p : Fin 4 → ℝ)) :=
    le_min (push_nonneg p.2.1.1 _) (le_min (push_nonneg p.2.1.1 _) (push_nonneg p.2.1.1 _))
  rw [hp]
  ext i
  fin_cases i <;>
    simp [bubbledLab, crush, h4, abs_sheetSign_mul _ hl, clamp, h3]
  all_goals cases c <;> simp [sheetSign, min_comm, h3]
  all_goals first
    | linarith
    | (simp only [_root_.min_def, _root_.max_def]; split_ifs <;> linarith)

/-- The bubble on the double. -/
@[reducible] def bubbleBase : BubbleMove doubleBH.tri bubbledH.tri where
  pillow := pillows
  pillow_injective := fun a b => by revert a b; decide
  keep := keepSheet
  label := ![swap 0 1, swap 0 1]
  outerSide := (false, 3)
  outerMap := 1
  outerMap_apex := rfl
  glue_inner := by decide +kernel
  glue_first := by decide +kernel
  glue_second := by decide +kernel
  glue_keep := by decide +kernel
  ideal_keep _ _ := Iff.rfl
  ideal_centre := id

/-- The rerouted edge is in the square. -/
theorem bubble_old_mem : doubleBH.tri.edge bubbleBase.outerSide.1
    ⟨{bubbleBase.outerMap 1, bubbleBase.outerMap 2},
      Finset.card_pair (bubbleBase.outerMap.injective.ne (by decide))⟩ ∈ doubleBH.linkEdges :=
  (SphereChart.edge_mem_chosen_iff isKey_doubleB square (false, side2 1 2)).2
    (by decide +kernel)

/-- The old edges in the pentagon are those of the square but the rerouted one. -/
theorem bubble_link_iff (t : doubleBH.tri.Tet) (s : TetEdge) :
    bubbledH.tri.edge (bubbleBase.keep t).1 s ∈ bubbledH.linkEdges ↔
      doubleBH.tri.edge t s ∈ doubleBH.linkEdges ∧
        doubleBH.tri.edge t s ≠ doubleBH.tri.edge bubbleBase.outerSide.1
          ⟨{bubbleBase.outerMap 1, bubbleBase.outerMap 2},
            Finset.card_pair (bubbleBase.outerMap.injective.ne (by decide))⟩ := by
  have key : ∀ (t : Bool) (s : TetEdge),
      (∃ r ∈ bubbledPentagon, bubbled.key (fun _ => false) r =
          bubbled.key (fun _ => false) ((false, t), s)) ↔
        (∃ r ∈ square, doubleB.key (fun _ => false) r = doubleB.key (fun _ => false) (t, s)) ∧
          doubleB.key (fun _ => false) (t, s) ≠
            doubleB.key (fun _ => false) (false, side2 1 2) := by
    decide +kernel
  refine (SphereChart.edge_mem_chosen_iff isKey_bubbled _ ((false, t), s)).trans
    ((key t s).trans (and_congr ?_ (not_congr ?_)))
  · exact (SphereChart.edge_mem_chosen_iff isKey_doubleB _ (t, s)).symm
  · exact (SphereChart.edge_eq_iff isKey_doubleB (t, s) (false, side2 1 2)).symm

/-- At the new vertex the pentagon goes to the two ends of the rerouted edge. -/
theorem bubble_rerouted (a : Fin 4) (ha : a ≠ 3) : bubbledH.tri.edge (bubbleBase.pillow 0)
      ⟨{bubbleBase.label 0 3, bubbleBase.label 0 a},
        Finset.card_pair ((bubbleBase.label 0).injective.ne ha.symm)⟩ ∈ bubbledH.linkEdges ↔
    a ≠ 0 := by
  have key : ∀ (a : Fin 4) (ha : a ≠ 3), (∃ r ∈ bubbledPentagon,
      bubbled.key (fun _ => false) r = bubbled.key (fun _ => false)
        ((true, false), ⟨{(swap 0 1 : Perm (Fin 4)) 3, (swap 0 1 : Perm (Fin 4)) a},
          Finset.card_pair ((swap 0 1 : Perm (Fin 4)).injective.ne ha.symm)⟩)) ↔ a ≠ 0 := by
    decide +kernel
  exact (SphereChart.edge_mem_chosen_iff isKey_bubbled _ ((true, false),
    ⟨{(swap 0 1 : Perm (Fin 4)) 3, (swap 0 1 : Perm (Fin 4)) a},
      Finset.card_pair ((swap 0 1 : Perm (Fin 4)).injective.ne ha.symm)⟩)).trans (key a ha)

/-! ### The 2–3 move -/

/-- The tetrahedra of the bipyramid. -/
def exchangeOld : Fin 2 → Bool × Bool :=
  ![(false, false), (true, false)]

/-- The three new tetrahedra. -/
def exchangeNew (k : Fin 3) : Fin 5 :=
  ![0, 1, 2] k

/-- The other tetrahedra before and after the exchange. -/
def exchangeKeep : {t : Bool × Bool // t ∉ Set.range exchangeOld} ≃
    {t : Fin 5 // t ∉ Set.range exchangeNew} where
  toFun t := ⟨if t.1.1 then 4 else 3, by
    rintro ⟨k, hk⟩
    revert hk
    cases t.1.1 <;> revert k <;> decide⟩
  invFun t := ⟨(decide (t.1 = 4), true), by rintro ⟨k, hk⟩; revert hk k; decide +revert⟩
  left_inv t := by
    obtain ⟨⟨a, c⟩, h⟩ := t
    cases c
    · exact absurd (show (a, false) ∈ Set.range exchangeOld by
        cases a
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩) h
    · cases a <;> rfl
  right_inv t := by
    obtain ⟨t, h⟩ := t
    fin_cases t
    · exact absurd ⟨0, rfl⟩ h
    · exact absurd ⟨1, rfl⟩ h
    · exact absurd ⟨2, rfl⟩ h
    · rfl
    · rfl

/-- The orders of the old vertices among those of the bipyramid. -/
def exchangeOldOrder : Fin 2 → Perm (Fin 4) :=
  ![permOfValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide), 1]

/-- The orders of the new vertices among those of the bipyramid. -/
def exchangeNewOrder : Fin 3 → Perm (Fin 4) :=
  ![1, swap 0 1, 1]

/-- The side after the exchange that corresponds to an outer side, with the map of vertices. -/
def afterExchange (x : (Bool × Bool) × Fin 4) : (Fin 5 × Fin 4) × Perm (Fin 4) :=
  if x.1.2 then ((if x.1.1 then 4 else 3, x.2), 1)
  else if x.1.1 then
    ![((0, 0), 1), ((1, 1), 1),
      ((2, 0), permOfValues ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide)), ((0, 0), 1)] x.2
  else
    ![((1, 3), permOfValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)),
      ((0, 3), permOfValues ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide)),
      ((2, 3), permOfValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)), ((0, 0), 1)] x.2

/-- Corresponding sides are given by the table. -/
theorem afterExchange_eq {x : (Bool × Bool) × Fin 4} {x' : Fin 5 × Fin 4} {φ : Perm (Fin 4)}
    (h : SidesCorrespond (T := bubbled.tri) (T' := exchanged.tri) exchangeOld exchangeNew
      exchangeKeep exchangeOldOrder exchangeNewOrder x x' φ) :
    (x.1.2 = true ∨ x.2 ≠ 3) ∧ (x', φ) = afterExchange x := by
  rcases h with ⟨hx, rfl, rfl⟩ | ⟨j, k, h₁, h₂, h₃, h₄, h₅, h₆⟩
  · obtain ⟨⟨a, c⟩, o⟩ := x
    cases c
    · exact absurd (show (a, false) ∈ Set.range exchangeOld by
        cases a
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩) hx
    · exact ⟨Or.inl rfl, by cases a <;> rfl⟩
  · revert x x' φ j k
    decide +kernel

/-- The 2–3 move after the bubble. -/
@[reducible] def exchangeBase : TwoThreeMove bubbledH.tri exchangedH.tri where
  oldTet := exchangeOld
  oldTet_injective := fun a b => by revert a b; decide
  newTet := exchangeNew
  newTet_injective := fun a b => by revert a b; decide
  keep := exchangeKeep
  oldOrder := exchangeOldOrder
  sign_oldOrder := by decide
  newOrder := exchangeNewOrder
  sign_newOrder := by decide
  glue_old := by decide +kernel
  glue_new := by decide +kernel
  glue_outer := by
    have key : ∀ x : (Bool × Bool) × Fin 4, (x.1.2 = true ∨ x.2 ≠ 3) →
        exchanged.tri.neighbourSide (afterExchange x).1.1 (afterExchange x).1.2 =
            (afterExchange (bubbled.tri.neighbourSide x.1 x.2)).1 ∧
          exchanged.tri.gluingPerm (afterExchange x).1.1 (afterExchange x).1.2 =
            (afterExchange (bubbled.tri.neighbourSide x.1 x.2)).2 *
              bubbled.tri.gluingPerm x.1 x.2 * (afterExchange x).2⁻¹ := by
      decide +kernel
    intro x x' φ hx y' ψ hy
    obtain ⟨hx0, hx'⟩ := afterExchange_eq hx
    obtain ⟨-, hy'⟩ := afterExchange_eq hy
    have h := key x hx0
    rw [← hx', ← hy'] at h
    exact h
  ideal_keep _ _ := Iff.rfl
  ideal_bipyramid _ _ _ _ _ := Iff.rfl

/-- The two other tetrahedra have the same maps. -/
theorem exchange_map_keep (t : {t : bubbledH.tri.Tet // t ∉ Set.range exchangeBase.oldTet})
    (p : TuraevViro.truncatedTetrahedron (bubbledH.tri.ideal t))
    (p' : TuraevViro.truncatedTetrahedron (exchangedH.tri.ideal (exchangeBase.keep t)))
    (hp : (p' : Fin 4 → ℝ) = p) :
    exchangedH.tri.tetrahedronMap (exchangeBase.keep t) p' = bubbledH.tri.tetrahedronMap t p := by
  obtain ⟨⟨a, c⟩, h⟩ := t
  cases c
  · exact absurd (show (a, false) ∈ Set.range exchangeOld by
      cases a
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩) h
  have hmin : min (push (bubbledLab (a, true)) (p : Fin 4 → ℝ) 3)
      (push (bubbledLab (a, true)) (p : Fin 4 → ℝ) 4) = 0 := by
    cases a
    · rw [push_eq_zero _ (k := 4) (by decide), min_eq_right (push_nonneg p.2.1.1 _)]
    · rw [push_eq_zero _ (k := 3) (by decide), min_eq_left (push_nonneg p.2.1.1 _)]
  have hlab : exchangedLab (exchangeKeep ⟨(a, true), h⟩).1 = bubbledLab (a, true) := by
    funext i
    cases a <;> fin_cases i <;> rfl
  refine Subtype.ext ?_
  simp only [SphereChart.tetrahedronMap_eq, SphereChart.point, direction, hp, hlab]
  simp [hmin, sheetSign]

/-- The outer sides have the same maps. -/
theorem exchange_map_outer (x : bubbledH.tri.Tet × Fin 4) (x' : exchangedH.tri.Tet × Fin 4)
    (φ : Perm (Fin 4)) (hx : SidesCorrespond exchangeBase.oldTet exchangeBase.newTet
      exchangeBase.keep exchangeBase.oldOrder exchangeBase.newOrder x x' φ)
    (p : TuraevViro.truncatedTetrahedron (bubbledH.tri.ideal x.1))
    (p' : TuraevViro.truncatedTetrahedron (exchangedH.tri.ideal x'.1))
    (hp0 : (p : Fin 4 → ℝ) x.2 = 0) (hp : ∀ a, (p' : Fin 4 → ℝ) (φ a) = (p : Fin 4 → ℝ) a) :
    exchangedH.tri.tetrahedronMap x'.1 p' = bubbledH.tri.tetrahedronMap x.1 p := by
  obtain ⟨hx0, hx'⟩ := afterExchange_eq hx
  obtain rfl : x' = (afterExchange x).1 := congrArg Prod.fst hx'
  obtain rfl : φ = (afterExchange x).2 := congrArg Prod.snd hx'
  have hlab : ∀ x : (Bool × Bool) × Fin 4, (x.1.2 = true ∨ x.2 ≠ 3) →
      ∀ a, a ≠ x.2 → exchangedLab (afterExchange x).1.1 ((afterExchange x).2 a) =
        bubbledLab x.1 a := by
    decide +kernel
  have hzero : ∀ x : (Bool × Bool) × Fin 4, x.1.2 = false → x.2 ≠ 3 →
      bubbledLab x.1 x.2 ≠ 3 ∧ bubbledLab x.1 x.2 ≠ 4 := by
    decide +kernel
  refine Subtype.ext ?_
  simp only [SphereChart.tetrahedronMap_eq, SphereChart.point, direction]
  have hpush : push (exchangedLab (afterExchange x).1.1) p' = push (bubbledLab x.1) p := by
    funext k
    simp only [push]
    refine (Equiv.sum_comp (afterExchange x).2 fun b => if exchangedLab _ b = k then
      (p' : Fin 4 → ℝ) b else 0).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [hp]
    by_cases hb : b = x.2
    · subst hb; simp [hp0]
    · rw [hlab x hx0 b hb]
  have hn := fun k => push_nonneg (l := bubbledLab x.1) p.2.1.1 k
  have hl : 0 ≤ low (push (bubbledLab x.1) (p : Fin 4 → ℝ)) := le_min (hn 0) (le_min (hn 1) (hn 2))
  have h34 : push (bubbledLab x.1) (p : Fin 4 → ℝ) 3 = 0 ∨
      push (bubbledLab x.1) (p : Fin 4 → ℝ) 4 = 0 := by
    cases hc : x.1.1
    · exact Or.inr (push_eq_zero _ (by simp only [bubbledLab, hc]; decide))
    · exact Or.inl (push_eq_zero _ (by simp only [bubbledLab, hc]; decide))
  have hmin : min (push (bubbledLab x.1) (p : Fin 4 → ℝ) 3)
      (push (bubbledLab x.1) (p : Fin 4 → ℝ) 4) = 0 := by
    rcases h34 with h | h <;> simp [h, hn 3, hn 4]
  have hz : sheetSign x.1.2 * low (push (bubbledLab x.1) (p : Fin 4 → ℝ)) =
      -low (push (bubbledLab x.1) (p : Fin 4 → ℝ)) := by
    cases hc : x.1.2
    · have : low (push (bubbledLab x.1) (p : Fin 4 → ℝ)) = 0 := by
        obtain ⟨h3, h4⟩ := hzero x hc (hx0.resolve_left (by simp [hc]))
        have h0 : push (bubbledLab x.1) (p : Fin 4 → ℝ) (bubbledLab x.1 x.2) = 0 := by
          rw [push_apply (bubbled.lab_injective x.1), hp0]
        obtain ⟨a, b, c⟩ := low_le (push (bubbledLab x.1) (p : Fin 4 → ℝ))
        refine le_antisymm ?_ hl
        generalize bubbledLab x.1 x.2 = k at h0 h3 h4
        fin_cases k <;> simp_all
      simp [this]
    · simp [sheetSign]
  simp [hpush, hmin, hz]

/-- The edges on the outer sides are in the pentagon as before. -/
theorem exchange_link_iff (x : bubbledH.tri.Tet × Fin 4) (x' : exchangedH.tri.Tet × Fin 4)
    (φ : Perm (Fin 4)) (hx : SidesCorrespond exchangeBase.oldTet exchangeBase.newTet
      exchangeBase.keep exchangeBase.oldOrder exchangeBase.newOrder x x' φ)
    (s s' : TetEdge) (hs : x.2 ∉ s.1) (hs' : s'.1 = s.1.image φ) :
    exchangedH.tri.edge x'.1 s' ∈ exchangedH.linkEdges ↔
      bubbledH.tri.edge x.1 s ∈ bubbledH.linkEdges := by
  obtain ⟨hx0, hx'⟩ := afterExchange_eq hx
  obtain rfl : x' = (afterExchange x).1 := congrArg Prod.fst hx'
  obtain rfl : φ = (afterExchange x).2 := congrArg Prod.snd hx'
  have key : ∀ x : (Bool × Bool) × Fin 4, (x.1.2 = true ∨ x.2 ≠ 3) → ∀ s : TetEdge,
      x.2 ∉ s.1 →
        ((∃ r ∈ exchangedPentagon, exchanged.key (fun _ => false) r =
            exchanged.key (fun _ => false) ((afterExchange x).1.1,
              ⟨s.1.image (afterExchange x).2,
                (Finset.card_image_of_injective _ (Equiv.injective _)).trans s.2⟩)) ↔
          ∃ r ∈ bubbledPentagon,
            bubbled.key (fun _ => false) r = bubbled.key (fun _ => false) (x.1, s)) := by
    decide +kernel
  obtain rfl : s' = ⟨s.1.image (afterExchange x).2,
      (Finset.card_image_of_injective _ (Equiv.injective _)).trans s.2⟩ := Subtype.ext hs'
  exact ((SphereChart.edge_mem_chosen_iff isKey_exchanged _ (_, _)).trans (key x hx0 s hs)).trans
    (SphereChart.edge_mem_chosen_iff isKey_bubbled _ (x.1, s)).symm

/-- The new edge is not in the pentagon. -/
theorem exchange_axis (k : Fin 3) (a b : Fin 4) (hab : a ≠ b)
    (ha : IsPole ((missedNew k).succAbove (exchangeBase.newOrder k a)))
    (hb : IsPole ((missedNew k).succAbove (exchangeBase.newOrder k b))) :
    exchangedH.tri.edge (exchangeBase.newTet k) ⟨{a, b}, Finset.card_pair hab⟩ ∉
      exchangedH.linkEdges := by
  have key : ∀ (k : Fin 3) (a b : Fin 4) (hab : a ≠ b),
      ((missedNew k).succAbove (exchangeNewOrder k a) = 0 ∨
        (missedNew k).succAbove (exchangeNewOrder k a) = 4) →
      ((missedNew k).succAbove (exchangeNewOrder k b) = 0 ∨
        (missedNew k).succAbove (exchangeNewOrder k b) = 4) →
      ¬∃ r ∈ exchangedPentagon, exchanged.key (fun _ => false) r =
        exchanged.key (fun _ => false) (exchangeNew k, ⟨{a, b}, Finset.card_pair hab⟩) := by
    decide +kernel
  exact fun h => key k a b hab ha hb
    ((SphereChart.edge_mem_chosen_iff isKey_exchanged _ (_, _)).1 h)

/-! ### The lune move -/

/-- The 0–2 move on the other double. -/
@[reducible] def openMove : ZeroTwoMove doubleL.tri opened.tri where
  pillow := pillows
  pillow_injective := fun a b => by revert a b; decide
  keep := keepSheet
  label _ := 1
  outerSide := ![(false, 3), (false, 2)]
  outerMap _ := 1
  outerMap_apex := by decide
  faces_ne := by decide +kernel
  common_ends := rfl
  split h := absurd ((SphereChart.edge_eq_iff isKey_opened
    (pillows 0, leadingEdge 1) (pillows 1, leadingEdge 1)).1 h) (by decide +kernel)
  glue_inner := by decide +kernel
  glue_first := by decide +kernel
  glue_second := by decide +kernel
  glue_keep := by decide +kernel
  ideal_keep _ _ := Iff.rfl

/-- The crushing takes a kept tetrahedron of the lune move to the old one. -/
theorem crush_vec_opened (c : Bool) (p p' : Tetra) (hp : (p' : Fin 4 → ℝ) = p) :
    crush 1 (opened.vec (false, c) (push fourLabels p')) =
      doubleL.vec c (push fourLabels p) := by
  have hn := fun k => push_nonneg (l := fourLabels) p.2.1.1 k
  have hE := le_min (hn 0) (hn 1)
  have hF := le_min (hn 2) (hn 3)
  rw [hp]
  ext i
  fin_cases i <;> simp [crush, abs_sheetSign_mul _ hE, clamp]
  · simp [sheetSign]
  · cases c <;> simp [sheetSign, hn]
    all_goals
      generalize min (push fourLabels (p : Fin 4 → ℝ) 0) (push fourLabels (p : Fin 4 → ℝ) 1) = E
        at hE ⊢
      generalize min (push fourLabels (p : Fin 4 → ℝ) 2) (push fourLabels (p : Fin 4 → ℝ) 3) = F
        at hF ⊢
      simp only [_root_.min_def, _root_.max_def]
      split_ifs <;> linarith

/-- The edges of the square are images of those after the lune move. -/
theorem lune_link_iff (t : doubleLH.tri.Tet) (s : TetEdge) :
    doubleLH.tri.edge t s ∈ doubleLH.linkEdges ↔
      ∃ t' s', doubleLH.tri.edge t' s' = doubleLH.tri.edge t s ∧
        openedH.tri.edge (openMove.keep t').1 s' ∈ openedH.linkEdges := by
  have key : ∀ (t : Bool) (s : TetEdge),
      (∃ r ∈ square, doubleL.key (fun _ => false) r = doubleL.key (fun _ => false) (t, s)) ↔
        ∃ (t' : Bool) (s' : TetEdge),
          doubleL.key (fun _ => false) (t', s') = doubleL.key (fun _ => false) (t, s) ∧
            ∃ r ∈ openedSquare,
              opened.key openedSheet r = opened.key openedSheet ((false, t'), s') := by
    decide +kernel
  refine (SphereChart.edge_mem_chosen_iff isKey_doubleL _ (t, s)).trans ((key t s).trans ?_)
  exact exists_congr fun t' => exists_congr fun s' => and_congr
    (SphereChart.edge_eq_iff isKey_doubleL (t', s') (t, s)).symm
    (SphereChart.edge_mem_chosen_iff isKey_opened _ ((false, t'), s')).symm

/-- The edge of valence two is not in the square. -/
theorem lune_new_notMem : openedH.tri.edge (openMove.pillow 0)
    ⟨{openMove.label 0 2, openMove.label 0 3},
      Finset.card_pair ((openMove.label 0).injective.ne (by decide))⟩ ∉ openedH.linkEdges :=
  fun h => absurd
    ((SphereChart.edge_mem_chosen_iff isKey_opened _ (pillows 0, side2 2 3)).1 h)
    (by decide +kernel)

/-- The edges of the crossed square are images of those after the lune move. -/
theorem lune_link_iff_crossed (t : doubleLC.tri.Tet) (s : TetEdge) :
    doubleLC.tri.edge t s ∈ doubleLC.linkEdges ↔
      ∃ t' s', doubleLC.tri.edge t' s' = doubleLC.tri.edge t s ∧
        openedC.tri.edge (openMove.keep t').1 s' ∈ openedC.linkEdges := by
  have key : ∀ (t : Bool) (s : TetEdge),
      (∃ r ∈ crossedSquare,
          doubleL.key (fun _ => false) r = doubleL.key (fun _ => false) (t, s)) ↔
        ∃ (t' : Bool) (s' : TetEdge),
          doubleL.key (fun _ => false) (t', s') = doubleL.key (fun _ => false) (t, s) ∧
            ∃ r ∈ openedCrossed,
              opened.key openedSheet r = opened.key openedSheet ((false, t'), s') := by
    decide +kernel
  refine (SphereChart.edge_mem_chosen_iff isKey_doubleL _ (t, s)).trans ((key t s).trans ?_)
  exact exists_congr fun t' => exists_congr fun s' => and_congr
    (SphereChart.edge_eq_iff isKey_doubleL (t', s') (t, s)).symm
    (SphereChart.edge_mem_chosen_iff isKey_opened _ ((false, t'), s')).symm

/-- The edge of valence two is not in the crossed square. -/
theorem lune_new_notMem_crossed : openedC.tri.edge (openMove.pillow 0)
    ⟨{openMove.label 0 2, openMove.label 0 3},
      Finset.card_pair ((openMove.label 0).injective.ne (by decide))⟩ ∉ openedC.linkEdges :=
  fun h => absurd
    ((SphereChart.edge_mem_chosen_iff isKey_opened _ (pillows 0, side2 2 3)).1 h)
    (by decide +kernel)

end SpineCalculus.MoveModels
