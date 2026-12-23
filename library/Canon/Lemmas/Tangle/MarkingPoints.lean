/-
The points and the directed velocities of the darts of a code placed on a tangle.
-/
import Canon.Lemmas.Tangle.Raw.Presents
import Canon.Lemmas.Tangle.CodeMoves
import Canon.Lemmas.Tangle.Components
import Canon.Lemmas.Tangle.EndWord
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Tangle.LocalChangeWindows

/-!
# The darts of a code on a tangle

A placement `comp`, `par` of the darts of a code `P` on a tangle `T` (`TangleB.RawPD.IsMarking`)
puts every dart at a point of `T`.  This file restates the conditions of a marking in terms of
this point and of the velocity of the tangle there, directed along the dart.

## Main definitions

* `TangleB.RawPD.markPoint`: the point of the tangle at which a dart sits.
* `TangleB.RawPD.markDir`: the projected velocity of the tangle at that point, directed away from
  the crossing or end point along the dart.

## Main results

* `TangleB.RawPD.IsMarking.det2_markDir_rot_pos`: the next end counterclockwise at a crossing lies
  on the other branch, to the left.
* `TangleB.RawPD.IsMarking.eq_of_markPoint_eq`: a dart is determined by its point and its direction.
* `TangleB.RawPD.IsMarking.exists_markPoint_eq`: every end of a branch at a crossing is a dart.
* `TangleB.RawPD.IsMarking.edge_eq_of`: the arc from a dart ends at the first marked point after it.
* `TangleB.RawPD.IsMarking.markPoint_inr_eq`, `TangleB.RawPD.IsMarking.out_inr_eq`: the end point
  darts of codes of two tangles with the same end points sit at the same points and are directed
  alike.
-/

open Set

namespace TangleB

variable {a b k l : ℕ}

/-! ### Parameters and points of a tangle -/

/-- Two parameters of components of a tangle that give the same point belong to the same
component and are the same parameter, on a closed component up to an integer. -/
theorem curve_eq_imp (T : TangleB k l) {x y : Fin k ⊕ Fin l} {s t : ℝ}
    (hs : s ∈ familyDomain x) (ht : t ∈ familyDomain y) (h : T.curve x s = T.curve y t) :
    x = y ∧ SameParam x s t := by
  rcases x with i | j <;> rcases y with i' | j'
  · obtain ⟨rfl, rfl⟩ := T.arc_injective i i' s hs t ht h
    exact ⟨rfl, rfl⟩
  · exact absurd h (T.arc_ne_circle i j' s hs t)
  · exact absurd h.symm (T.arc_ne_circle i' j t ht s)
  · obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp h
    exact ⟨rfl, n, hn⟩

/-- Parameters that are the same give the same velocity. -/
theorem deriv_curve_eq_of_sameParam (T : TangleB k l) {x : Fin k ⊕ Fin l} {s t : ℝ}
    (h : SameParam x s t) : deriv (T.curve x) s = deriv (T.curve x) t := by
  rcases x with i | j
  · have h' : s = t := h
    rw [h']
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, s - t = z := h
    have hs : s = t + z := by linarith
    rw [hs]
    exact deriv_add_intCast_of_periodic (T.circle_periodic j) t z

/-- Shifting two parameters that are the same by the same amount. -/
theorem SameParam.add_right {x : Fin k ⊕ Fin l} {s t : ℝ} (h : SameParam x s t) (δ : ℝ) :
    SameParam x (s + δ) (t + δ) := by
  rcases x with i | j
  · have h' : s = t := h
    show s + δ = t + δ
    rw [h']
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, s - t = z := h
    exact ⟨z, by linarith⟩

/-- The point of a component at a parameter of its parameter set is a point of the tangle. -/
theorem curve_mem_carrier_of_mem_familyDomain (T : TangleB k l) {x : Fin k ⊕ Fin l} {t : ℝ}
    (ht : t ∈ familyDomain x) : T.curve x t ∈ T.carrier := by
  rcases x with i | j
  · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- An end point of an arc of a tangle does not lie over a crossing: it is the only point of the
tangle over its projection. -/
theorem proj_endPoint_notMem_crossings (T : TangleB k l) (e : Fin k × Bool) :
    proj (T.endPoint e) ∉ T.crossings := by
  rintro ⟨p, hp, q, hq, hne, hpc, hqc⟩
  obtain ⟨i, s⟩ := e
  have ht : (if s = true then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases s <;> simp
  have key : ∀ r ∈ T.carrier, proj r = proj (T.endPoint (i, s)) → r = T.endPoint (i, s) := by
    intro r hr hproj
    by_contra hner
    have h1 := T.mem_Ioo_of_proj_arc_eq (i := i) ht hr (fun h => hner h.symm) hproj.symm
    cases s <;> simp at h1
  exact hne ((key p hp hpc).trans (key q hq hqc).symm)

/-- The determinant of two vectors changes sign when the first is reversed. -/
theorem det2_neg_left (u v : ℝ × ℝ) : det2 (-u) v = -det2 u v := by
  simp only [det2, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The determinant of two vectors changes sign when the second is reversed. -/
theorem det2_neg_right (u v : ℝ × ℝ) : det2 u (-v) = -det2 u v := by
  simp only [det2, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The determinant of two vectors changes sign when they are exchanged. -/
theorem det2_antisymm (u v : ℝ × ℝ) : det2 v u = -det2 u v := by
  simp only [det2]
  ring

namespace RawPD

variable {P : RawPD a b} {o : P.Orientation} {T : TangleB k l} {comp : P.Dart → Fin k ⊕ Fin l}
  {par : P.Dart → ℝ}

/-- The point of the tangle `T` at which the placement `comp`, `par` puts the dart `d`. -/
def markPoint (T : TangleB k l) (comp : P.Dart → Fin k ⊕ Fin l) (par : P.Dart → ℝ)
    (d : P.Dart) : ℝ × ℝ × ℝ :=
  T.curve (comp d) (par d)

/-- The directed velocity of the dart `d`: the projected velocity of the tangle at the point of
`d` if the tangle runs out of the crossing or end point along `d`, and its opposite otherwise.
It points along the dart, away from the crossing or end point. -/
noncomputable def markDir (o : P.Orientation) (T : TangleB k l) (comp : P.Dart → Fin k ⊕ Fin l)
    (par : P.Dart → ℝ) (d : P.Dart) : ℝ × ℝ :=
  if o.out d = true then proj (deriv (T.curve (comp d)) (par d))
  else -proj (deriv (T.curve (comp d)) (par d))

/-- The four labels of the ends at a crossing. -/
theorem zmod_four_cases (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  revert j
  decide

/-- The directed velocity of a dart is the projected velocity of the tangle, multiplied by `1` if
the tangle runs out along the dart and by `-1` otherwise. -/
theorem markDir_eq_smul (o : P.Orientation) (T : TangleB k l) (comp : P.Dart → Fin k ⊕ Fin l)
    (par : P.Dart → ℝ) (d : P.Dart) :
    markDir o T comp par d =
      (if o.out d = true then (1 : ℝ) else -1) • proj (deriv (T.curve (comp d)) (par d)) := by
  unfold markDir
  split_ifs <;> simp

namespace IsMarking

/-- The parameter of a dart is a parameter of its component. -/
theorem par_mem_familyDomain (hm : P.IsMarking o T comp par) (d : P.Dart) :
    par d ∈ familyDomain (comp d) := by
  have h := hm.2.1 d
  generalize comp d = x
  rcases x with i | j
  · exact h
  · exact mem_univ _

/-- The point of a dart is a point of the tangle. -/
theorem markPoint_mem_carrier (hm : P.IsMarking o T comp par) (d : P.Dart) :
    markPoint T comp par d ∈ T.carrier :=
  T.comp_mem_carrier (κ := comp d) (t := par d) fun _ _ => hm.2.1 d

/-- The point of a dart, with the velocity of the tangle there, is a jet of the tangle. -/
theorem markPoint_mem_jets (hm : P.IsMarking o T comp par) (d : P.Dart) :
    (markPoint T comp par d, deriv (T.curve (comp d)) (par d)) ∈ T.jets :=
  T.mem_jets_iff_comp.2 ⟨comp d, par d, hm.2.1 d, rfl⟩

/-- The two ends of a strand through a crossing sit at the same point. -/
theorem markPoint_opp (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4) :
    markPoint T comp par (Sum.inl (P.opp x)) = markPoint T comp par (Sum.inl x) := by
  unfold markPoint
  rw [(hm.1 x).1, (hm.1 x).2]

/-- The two ends of a strand through a crossing point in opposite directions. -/
theorem markDir_opp (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4) :
    markDir o T comp par (Sum.inl (P.opp x)) = -markDir o T comp par (Sum.inl x) := by
  unfold markDir
  rw [(hm.1 x).1, (hm.1 x).2, o.out_opp x]
  cases o.out (Sum.inl x) <;> simp

/-- The points of the ends `0` and `1` at a crossing are different and lie over the same point of
the plane. -/
theorem markPoint_zero_one (hm : P.IsMarking o T comp par) (c : P.Crossing) :
    markPoint T comp par (Sum.inl (c, 0)) ≠ markPoint T comp par (Sum.inl (c, 1)) ∧
      proj (markPoint T comp par (Sum.inl (c, 0))) =
        proj (markPoint T comp par (Sum.inl (c, 1))) :=
  hm.2.2.1 c

/-- The next end counterclockwise at a crossing sits over the same point of the plane. -/
theorem proj_markPoint_rot (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4) :
    proj (markPoint T comp par (Sum.inl (P.rot x))) = proj (markPoint T comp par (Sum.inl x)) := by
  obtain ⟨c, j⟩ := x
  have h01 := (hm.markPoint_zero_one c).2
  have h2 : markPoint T comp par (Sum.inl (c, 2)) = markPoint T comp par (Sum.inl (c, 0)) :=
    hm.markPoint_opp (c, 0)
  have h3 : markPoint T comp par (Sum.inl (c, 3)) = markPoint T comp par (Sum.inl (c, 1)) :=
    hm.markPoint_opp (c, 1)
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl
  · exact h01.symm
  · show proj (markPoint T comp par (Sum.inl (c, 2))) = _
    rw [h2, h01]
  · show proj (markPoint T comp par (Sum.inl (c, 3))) = _
    rw [h3, h2, h01]
  · show proj (markPoint T comp par (Sum.inl (c, 0))) = _
    rw [h3, h01]

/-- The next end counterclockwise at a crossing sits at the other point of the tangle over the
crossing. -/
theorem markPoint_rot_ne (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4) :
    markPoint T comp par (Sum.inl (P.rot x)) ≠ markPoint T comp par (Sum.inl x) := by
  obtain ⟨c, j⟩ := x
  have h01 := (hm.markPoint_zero_one c).1
  have h2 : markPoint T comp par (Sum.inl (c, 2)) = markPoint T comp par (Sum.inl (c, 0)) :=
    hm.markPoint_opp (c, 0)
  have h3 : markPoint T comp par (Sum.inl (c, 3)) = markPoint T comp par (Sum.inl (c, 1)) :=
    hm.markPoint_opp (c, 1)
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl
  · exact h01.symm
  · show markPoint T comp par (Sum.inl (c, 2)) ≠ _
    rw [h2]
    exact h01
  · show markPoint T comp par (Sum.inl (c, 3)) ≠ _
    rw [h3, h2]
    exact h01.symm
  · show markPoint T comp par (Sum.inl (c, 0)) ≠ _
    rw [h3]
    exact h01

/-- All four ends at a crossing sit over the point of the plane under the end `0`. -/
theorem proj_markPoint_eq (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4) :
    proj (markPoint T comp par (Sum.inl x)) = proj (markPoint T comp par (Sum.inl (x.1, 0))) := by
  obtain ⟨c, j⟩ := x
  have h01 := (hm.markPoint_zero_one c).2
  have h2 : markPoint T comp par (Sum.inl (c, 2)) = markPoint T comp par (Sum.inl (c, 0)) :=
    hm.markPoint_opp (c, 0)
  have h3 : markPoint T comp par (Sum.inl (c, 3)) = markPoint T comp par (Sum.inl (c, 1)) :=
    hm.markPoint_opp (c, 1)
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl
  · rfl
  · exact h01.symm
  · show proj (markPoint T comp par (Sum.inl (c, 2))) = _
    rw [h2]
  · show proj (markPoint T comp par (Sum.inl (c, 3))) = _
    rw [h3]
    exact h01.symm

/-- A dart at a crossing of the code sits over a crossing of the diagram of the tangle. -/
theorem proj_markPoint_mem_crossings (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4) :
    proj (markPoint T comp par (Sum.inl x)) ∈ T.crossings := by
  rw [hm.proj_markPoint_eq x]
  exact hm.2.2.2.2.2.1.mapsTo (mem_univ x.1)

/-- The crossing of a dart is determined by the point of the plane under the dart. -/
theorem fst_eq_of_proj_markPoint_eq (hm : P.IsMarking o T comp par) {x y : P.Crossing × ZMod 4}
    (h : proj (markPoint T comp par (Sum.inl x)) = proj (markPoint T comp par (Sum.inl y))) :
    x.1 = y.1 := by
  rw [hm.proj_markPoint_eq x, hm.proj_markPoint_eq y] at h
  exact hm.2.2.2.2.2.1.injOn (mem_univ x.1) (mem_univ y.1) h

/-- **The four ends at a crossing leave it counterclockwise.**  The next end at a crossing is
directed to the left of the given one. -/
theorem det2_markDir_rot_pos (hm : P.IsMarking o T comp par) (hT : T.HasGenericProjection)
    (x : P.Crossing × ZMod 4) :
    0 < det2 (markDir o T comp par (Sum.inl x)) (markDir o T comp par (Sum.inl (P.rot x))) := by
  obtain ⟨c, j⟩ := x
  -- the ends `0` and `1`
  have key : 0 < det2 (markDir o T comp par (Sum.inl (c, 0)))
      (markDir o T comp par (Sum.inl (c, 1))) := by
    have h5 := hm.2.2.2.2.1 c
    have hne : det2 (proj (deriv (T.curve (comp (Sum.inl (c, 0)))) (par (Sum.inl (c, 0)))))
        (proj (deriv (T.curve (comp (Sum.inl (c, 1)))) (par (Sum.inl (c, 1))))) ≠ 0 :=
      hT.2.1 _ (hm.markPoint_mem_jets (Sum.inl (c, 0))) _ (hm.markPoint_mem_jets (Sum.inl (c, 1)))
        (hm.markPoint_zero_one c).1 (hm.markPoint_zero_one c).2
    unfold markDir
    rcases h0 : o.out (Sum.inl (c, 0)) with _ | _ <;> rcases h1 : o.out (Sum.inl (c, 1)) with _ | _
    · rw [h0, h1] at h5
      simp only [Bool.false_eq_true, if_false, det2_neg_left, det2_neg_right, neg_neg]
      exact h5.1 rfl
    · rw [h0, h1] at h5
      simp only [Bool.false_eq_true, if_false, if_true, det2_neg_left]
      have h6 := mt h5.2 (by simp)
      have h7 := lt_of_le_of_ne (not_lt.1 h6) hne
      linarith
    · rw [h0, h1] at h5
      simp only [Bool.false_eq_true, if_false, if_true, det2_neg_right]
      have h6 := mt h5.2 (by simp)
      have h7 := lt_of_le_of_ne (not_lt.1 h6) hne
      linarith
    · rw [h0, h1] at h5
      simp only [if_true]
      exact h5.1 rfl
  have h2 : markDir o T comp par (Sum.inl (c, 2)) = -markDir o T comp par (Sum.inl (c, 0)) :=
    hm.markDir_opp (c, 0)
  have h3 : markDir o T comp par (Sum.inl (c, 3)) = -markDir o T comp par (Sum.inl (c, 1)) :=
    hm.markDir_opp (c, 1)
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl
  · exact key
  · show 0 < det2 (markDir o T comp par (Sum.inl (c, 1))) (markDir o T comp par (Sum.inl (c, 2)))
    rw [h2, det2_neg_right, det2_antisymm, neg_neg]
    exact key
  · show 0 < det2 (markDir o T comp par (Sum.inl (c, 2))) (markDir o T comp par (Sum.inl (c, 3)))
    rw [h2, h3, det2_neg_right, det2_neg_left, neg_neg]
    exact key
  · show 0 < det2 (markDir o T comp par (Sum.inl (c, 3))) (markDir o T comp par (Sum.inl (c, 0)))
    rw [h3, det2_neg_left, det2_antisymm, neg_neg]
    exact key

/-- Of two different points over the same point of the plane exactly one is in front. -/
theorem not_inFront_iff {p q : ℝ × ℝ × ℝ} (hne : p ≠ q) (hproj : proj p = proj q) :
    ¬ InFront q p ↔ InFront p q := by
  have h1 : p.1 = q.1 := by
    have := congrArg Prod.fst hproj
    exact this
  have h2 : p.2.2 = q.2.2 := by
    have := congrArg Prod.snd hproj
    exact this
  have h3 : p.2.1 ≠ q.2.1 := fun h => hne (Prod.ext h1 (Prod.ext h h2))
  constructor
  · intro h
    refine ⟨hproj, lt_of_le_of_ne (not_lt.1 fun hlt => h ⟨hproj.symm, hlt⟩) h3⟩
  · rintro ⟨-, h⟩ ⟨-, h'⟩
    exact lt_asymm h h'

/-- An end at a crossing lies on the strand in front exactly when its point is in front of the
point of the next end. -/
theorem isOver_iff (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4) :
    P.isOver x = true ↔
      InFront (markPoint T comp par (Sum.inl x)) (markPoint T comp par (Sum.inl (P.rot x))) := by
  obtain ⟨c, j⟩ := x
  have h4 : P.oddOver c = true ↔ InFront (markPoint T comp par (Sum.inl (c, 1)))
      (markPoint T comp par (Sum.inl (c, 0))) := hm.2.2.2.1 c
  have hno := not_inFront_iff (hm.markPoint_zero_one c).1 (hm.markPoint_zero_one c).2
  have h2 : markPoint T comp par (Sum.inl (c, 2)) = markPoint T comp par (Sum.inl (c, 0)) :=
    hm.markPoint_opp (c, 0)
  have h3 : markPoint T comp par (Sum.inl (c, 3)) = markPoint T comp par (Sum.inl (c, 1)) :=
    hm.markPoint_opp (c, 1)
  have heven : ∀ i : ZMod 4, ¬ (i = 1 ∨ i = 3) → (P.isOver (c, i) = true ↔
      InFront (markPoint T comp par (Sum.inl (c, 0))) (markPoint T comp par (Sum.inl (c, 1)))) := by
    intro i hi
    rw [← hno, ← h4]
    unfold isOver
    rw [decide_eq_false hi]
    cases P.oddOver c <;> simp
  have hodd : ∀ i : ZMod 4, (i = 1 ∨ i = 3) → (P.isOver (c, i) = true ↔
      InFront (markPoint T comp par (Sum.inl (c, 1))) (markPoint T comp par (Sum.inl (c, 0)))) := by
    intro i hi
    rw [← h4]
    unfold isOver
    rw [decide_eq_true hi]
    cases P.oddOver c <;> simp
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl
  · exact heven 0 (by decide)
  · rw [hodd 1 (by decide)]
    show _ ↔ InFront _ (markPoint T comp par (Sum.inl (c, 2)))
    rw [h2]
  · rw [heven 2 (by decide)]
    show _ ↔ InFront (markPoint T comp par (Sum.inl (c, 2))) (markPoint T comp par (Sum.inl (c, 3)))
    rw [h2, h3]
  · rw [hodd 3 (by decide)]
    show _ ↔ InFront (markPoint T comp par (Sum.inl (c, 3))) (markPoint T comp par (Sum.inl (c, 0)))
    rw [h3]

/-- An end at a crossing lies on the strand in front exactly when its point has a smaller second
coordinate than the point of the next end. -/
theorem isOver_iff_lt (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4) :
    P.isOver x = true ↔
      (markPoint T comp par (Sum.inl x)).2.1 < (markPoint T comp par (Sum.inl (P.rot x))).2.1 := by
  rw [hm.isOver_iff]
  exact ⟨fun h => h.2, fun h => ⟨(hm.proj_markPoint_rot x).symm, h⟩⟩

/-- **The end on the other branch that points to the left is the next end.**  If two ends at
crossings sit at different points over the same point of the plane and the second is directed
to the left of the first, the second is the next end counterclockwise after the first. -/
theorem eq_rot_of_det2_pos (hm : P.IsMarking o T comp par) (hT : T.HasGenericProjection)
    {x y : P.Crossing × ZMod 4}
    (hp : proj (markPoint T comp par (Sum.inl x)) = proj (markPoint T comp par (Sum.inl y)))
    (hne : markPoint T comp par (Sum.inl x) ≠ markPoint T comp par (Sum.inl y))
    (hdet : 0 < det2 (markDir o T comp par (Sum.inl x)) (markDir o T comp par (Sum.inl y))) :
    y = P.rot x := by
  have hc : x.1 = y.1 := hm.fst_eq_of_proj_markPoint_eq hp
  obtain ⟨c, j⟩ := x
  obtain ⟨c', j'⟩ := y
  have hc' : c = c' := hc
  subst hc'
  have hjj : ∀ i i' : ZMod 4, i' = i ∨ i' = i + 2 ∨ i' = i + 1 ∨ i' = i + 1 + 2 := by decide
  rcases hjj j j' with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact absurd (hm.markPoint_opp (c, j)).symm hne
  · rfl
  · exfalso
    have h1 : markDir o T comp par (Sum.inl (c, j + 1 + 2)) =
        -markDir o T comp par (Sum.inl (c, j + 1)) := hm.markDir_opp (c, j + 1)
    rw [h1, det2_neg_right] at hdet
    have h2 : 0 < det2 (markDir o T comp par (Sum.inl (c, j)))
        (markDir o T comp par (Sum.inl (c, j + 1))) := hm.det2_markDir_rot_pos hT (c, j)
    linarith

/-- An end point dart sits at an end point of an arc of the tangle, on the bottom face for a
bottom end point of the code and on the top face for a top one: at the initial point of the arc
if the tangle starts along the dart, at the final point otherwise. -/
theorem exists_endPoint (hm : P.IsMarking o T comp par) (p : Fin a ⊕ Fin b) :
    ∃ e : Fin k × Bool, comp (Sum.inr p) = Sum.inl e.1 ∧
      par (Sum.inr p) = (if e.2 then 1 else 0) ∧ o.out (Sum.inr p) = !e.2 ∧
      markPoint T comp par (Sum.inr p) = T.endPoint e ∧
      (T.endPoint e).2.2 = Sum.elim (fun _ => 0) (fun _ => T.height) p := by
  rcases p with i | i
  · obtain ⟨e, hc, hp, ho, hz⟩ := hm.2.2.2.2.2.2.1 i
    refine ⟨e, hc, hp, ho, ?_, hz⟩
    unfold markPoint
    rw [hc, hp]
    rfl
  · obtain ⟨e, hc, hp, ho, hz⟩ := hm.2.2.2.2.2.2.2.2.2.1 i
    refine ⟨e, hc, hp, ho, ?_, hz⟩
    unfold markPoint
    rw [hc, hp]
    rfl

/-- An end point dart does not sit over a crossing. -/
theorem proj_markPoint_inr_notMem_crossings (hm : P.IsMarking o T comp par) (p : Fin a ⊕ Fin b) :
    proj (markPoint T comp par (Sum.inr p)) ∉ T.crossings := by
  obtain ⟨e, -, -, -, he, -⟩ := hm.exists_endPoint p
  rw [he]
  exact T.proj_endPoint_notMem_crossings e

/-- **A dart is determined by its point and its direction.** -/
theorem eq_of_markPoint_eq (hm : P.IsMarking o T comp par) {d d' : P.Dart}
    (h : markPoint T comp par d = markPoint T comp par d') (ho : o.out d = o.out d') : d = d' := by
  rcases d with x | p <;> rcases d' with y | p'
  · have hc : x.1 = y.1 := hm.fst_eq_of_proj_markPoint_eq (congrArg proj h)
    obtain ⟨c, j⟩ := x
    obtain ⟨c', j'⟩ := y
    have hc' : c = c' := hc
    subst hc'
    have hjj : ∀ i i' : ZMod 4, i' = i ∨ i' = i + 2 ∨ i' = i + 1 ∨ i' = i + 1 + 2 := by decide
    rcases hjj j j' with rfl | rfl | rfl | rfl
    · rfl
    · exfalso
      have h1 : o.out (Sum.inl (c, j + 2)) = !o.out (Sum.inl (c, j)) := o.out_opp (c, j)
      rw [h1] at ho
      cases hb : o.out (Sum.inl (c, j)) <;> rw [hb] at ho <;> simp at ho
    · exact absurd h.symm (hm.markPoint_rot_ne (c, j))
    · exfalso
      have h1 : markPoint T comp par (Sum.inl (c, j + 1 + 2)) =
          markPoint T comp par (Sum.inl (c, j + 1)) := hm.markPoint_opp (c, j + 1)
      rw [h1] at h
      exact hm.markPoint_rot_ne (c, j) h.symm
  · exfalso
    apply hm.proj_markPoint_inr_notMem_crossings p'
    rw [← h]
    exact hm.proj_markPoint_mem_crossings x
  · exfalso
    apply hm.proj_markPoint_inr_notMem_crossings p
    rw [h]
    exact hm.proj_markPoint_mem_crossings y
  · obtain ⟨e, -, -, -, he, hz⟩ := hm.exists_endPoint p
    obtain ⟨e', -, -, -, he', hz'⟩ := hm.exists_endPoint p'
    have hee : T.endPoint e = T.endPoint e' := by rw [← he, ← he', h]
    rw [hee, hz'] at hz
    have hpos := T.height_pos
    rcases p with i | i <;> rcases p' with i' | i'
    · have h8 := hm.2.2.2.2.2.2.2.1
      have : i = i' := h8.injective (congrArg Prod.fst h)
      rw [this]
    · simp only [Sum.elim_inl, Sum.elim_inr] at hz
      exact absurd hz hpos.ne'
    · simp only [Sum.elim_inl, Sum.elim_inr] at hz
      exact absurd hz hpos.ne
    · have h11 := hm.2.2.2.2.2.2.2.2.2.2.1
      have : i = i' := h11.injective (congrArg Prod.fst h)
      rw [this]

/-- **Every end of a branch at a crossing is a dart.**  At a point of the tangle over a crossing
sit a dart along which the tangle runs out of the crossing and a dart along which it runs in. -/
theorem exists_markPoint_eq (hm : P.IsMarking o T comp par) (hT : T.HasGenericProjection)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) (hc : proj p ∈ T.crossings) (s : Bool) :
    ∃ x : P.Crossing × ZMod 4, markPoint T comp par (Sum.inl x) = p ∧ o.out (Sum.inl x) = s := by
  obtain ⟨c, -, hcq⟩ := hm.2.2.2.2.2.1.surjOn hc
  have hcq' : proj (markPoint T comp par (Sum.inl (c, 0))) = proj p := hcq
  obtain ⟨hne, h01⟩ := hm.markPoint_zero_one c
  -- a dart at the point `p`
  have hx : ∃ x : P.Crossing × ZMod 4, markPoint T comp par (Sum.inl x) = p := by
    rcases hT.2.2 _ (hm.markPoint_mem_carrier (Sum.inl (c, 0))) _
      (hm.markPoint_mem_carrier (Sum.inl (c, 1))) p hp h01 (h01.symm.trans hcq') with h | h | h
    · exact absurd h hne
    · exact ⟨(c, 1), h⟩
    · exact ⟨(c, 0), h⟩
  obtain ⟨x, hx⟩ := hx
  by_cases hs : o.out (Sum.inl x) = s
  · exact ⟨x, hx, hs⟩
  · refine ⟨P.opp x, (hm.markPoint_opp x).trans hx, ?_⟩
    rw [o.out_opp x]
    cases hb : o.out (Sum.inl x) <;> cases s <;> simp_all

/-- The arc of the code from a dart along which the tangle runs out: it ends at a dart of the
same component, at a later parameter, on an arc not beyond its final point, and the tangle passes
over no crossing in between. -/
theorem exists_edge (hm : P.IsMarking o T comp par) {d : P.Dart} (hd : o.out d = true) :
    ∃ δ > 0, comp (P.edge d) = comp d ∧
      markPoint T comp par (P.edge d) = T.curve (comp d) (par d + δ) ∧
      (∀ i, comp d = Sum.inl i → par d + δ ≤ 1) ∧
      ∀ θ ∈ Ioo 0 δ, proj (T.curve (comp d) (par d + θ)) ∉ T.crossings := by
  obtain ⟨δ, hδ, hce, hsp, hfree⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.2.1 d hd
  refine ⟨δ, hδ, hce, ?_, ?_, hfree⟩
  · unfold markPoint
    rw [hce]
    exact T.curve_eq_of_sameParam hsp
  · intro i hi
    rw [hi] at hsp
    have h1 : par (P.edge d) = par d + δ := hsp
    rw [← h1]
    exact (hm.2.1 (P.edge d)).2

/-- **The arc from a dart ends at the first marked point after it.**  If the tangle runs out
along the dart `d` and, a time `δ` later, without passing over a crossing in between and, on an
arc, without running beyond the final point, is at the point of a dart `d'` along which it runs
in, then the arc of the code that starts at `d` ends at `d'`. -/
theorem edge_eq_of (hm : P.IsMarking o T comp par) {d d' : P.Dart} (hd : o.out d = true)
    (hd' : o.out d' = false) {δ : ℝ} (hδ : 0 < δ)
    (hpt : markPoint T comp par d' = T.curve (comp d) (par d + δ))
    (harc : ∀ i, comp d = Sum.inl i → par d + δ ≤ 1)
    (hfree : ∀ θ ∈ Ioo 0 δ, proj (T.curve (comp d) (par d + θ)) ∉ T.crossings) :
    P.edge d = d' := by
  obtain ⟨δ₀, hδ₀, hce, hpt₀, harc₀, hfree₀⟩ := hm.exists_edge hd
  have hpar := hm.2.1 d
  -- a dart that sits, later on the component of `d`, at a point that is not over a crossing is
  -- an end point dart, at the final point of an arc
  have hend : ∀ (d₁ : P.Dart) (η : ℝ), 0 < η →
      markPoint T comp par d₁ = T.curve (comp d) (par d + η) →
      (∀ i, comp d = Sum.inl i → par d + η ≤ 1) →
      proj (T.curve (comp d) (par d + η)) ∉ T.crossings →
      ∃ i, comp d = Sum.inl i ∧ par d + η = 1 := by
    intro d₁ η hη hp₁ ha₁ hn₁
    rcases d₁ with x | p
    · exact absurd (hp₁ ▸ hm.proj_markPoint_mem_crossings x) hn₁
    · obtain ⟨e, -, -, -, he, -⟩ := hm.exists_endPoint p
      rw [he] at hp₁
      have hdom : par d + η ∈ familyDomain (comp d) := by
        have hpd := hm.par_mem_familyDomain d
        generalize comp d = x at ha₁ hpd ⊢
        rcases x with i | j
        · exact ⟨by linarith [hpar.1], ha₁ i rfl⟩
        · exact mem_univ _
      have hdom' : (if e.2 = true then (1 : ℝ) else 0) ∈ familyDomain (a := k) (c := l)
          (Sum.inl e.1) := by
        show _ ∈ Icc (0 : ℝ) 1
        cases e.2 <;> simp
      have hp₂ : T.curve (Sum.inl e.1) (if e.2 = true then 1 else 0) =
          T.curve (comp d) (par d + η) := hp₁
      obtain ⟨hx, hs⟩ := T.curve_eq_imp hdom' hdom hp₂
      refine ⟨e.1, hx.symm, ?_⟩
      have hs' : (if e.2 = true then (1 : ℝ) else 0) = par d + η := hs
      cases he2 : e.2
      · rw [he2] at hs'
        simp only [Bool.false_eq_true, if_false] at hs'
        linarith [hpar.1]
      · rw [he2] at hs'
        simp only [if_true] at hs'
        exact hs'.symm
  have hδδ : δ₀ = δ := by
    rcases lt_trichotomy δ₀ δ with hlt | heq | hgt
    · exfalso
      obtain ⟨i, hi, h1⟩ := hend (P.edge d) δ₀ hδ₀ hpt₀ harc₀ (hfree δ₀ ⟨hδ₀, hlt⟩)
      have := harc i hi
      linarith
    · exact heq
    · exfalso
      obtain ⟨i, hi, h1⟩ := hend d' δ hδ hpt harc (hfree₀ δ ⟨hδ, hgt⟩)
      have := harc₀ i hi
      linarith
  subst hδδ
  refine hm.eq_of_markPoint_eq (hpt₀.trans hpt.symm) ?_
  rw [o.out_edge, hd, hd']
  rfl

/-- The arc from a dart ends at the first marked point after it, in terms of parameters: if the
tangle runs out along `d` and in along a dart `e` of the same component, whose parameter is that
of `d` advanced by `δ`, and passes over no crossing in between, then the arc of the code that
starts at `d` ends at `e`. -/
theorem edge_eq_of_next (hm : P.IsMarking o T comp par) {d e : P.Dart} (hd : o.out d = true)
    (he : o.out e = false) (hc : comp e = comp d) {δ : ℝ} (hδ : 0 < δ)
    (hpar : SameParam (comp d) (par e) (par d + δ))
    (hfree : ∀ θ ∈ Ioo 0 δ, proj (T.curve (comp d) (par d + θ)) ∉ T.crossings) :
    P.edge d = e := by
  refine hm.edge_eq_of hd he hδ ?_ ?_ hfree
  · unfold markPoint
    rw [hc]
    exact T.curve_eq_of_sameParam hpar
  · intro i hi
    rw [hi] at hpar
    have h1 : par e = par d + δ := hpar
    rw [← h1]
    exact (hm.2.1 e).2

/-- The directed velocity of a dart in terms of any parameter of its point. -/
theorem markDir_eq_of_markPoint_eq_curve (hm : P.IsMarking o T comp par) {d : P.Dart}
    {y : Fin k ⊕ Fin l} {t : ℝ} (ht : t ∈ familyDomain y)
    (h : markPoint T comp par d = T.curve y t) :
    markDir o T comp par d =
      if o.out d = true then proj (deriv (T.curve y) t) else -proj (deriv (T.curve y) t) := by
  obtain ⟨hx, hs⟩ := T.curve_eq_imp (hm.par_mem_familyDomain d) ht h
  unfold markDir
  rw [hx] at hs
  rw [hx, T.deriv_curve_eq_of_sameParam hs]

/-- The next end at a crossing sits at the other point of the tangle over the crossing: at any
point of the tangle, different from the point of the given end, over the same point of the
plane. -/
theorem markPoint_rot_eq_of_proj_eq (hm : P.IsMarking o T comp par) (hT : T.HasGenericProjection)
    {x : P.Crossing × ZMod 4} {q : ℝ × ℝ × ℝ} (hq : q ∈ T.carrier)
    (hne : q ≠ markPoint T comp par (Sum.inl x))
    (hproj : proj q = proj (markPoint T comp par (Sum.inl x))) :
    markPoint T comp par (Sum.inl (P.rot x)) = q := by
  rcases hT.2.2 _ (hm.markPoint_mem_carrier (Sum.inl x)) _
    (hm.markPoint_mem_carrier (Sum.inl (P.rot x))) q hq (hm.proj_markPoint_rot x).symm
    ((hm.proj_markPoint_rot x).trans hproj.symm) with h | h | h
  · exact absurd h.symm (hm.markPoint_rot_ne x)
  · exact h
  · exact absurd h.symm hne

/-- The arc from a dart ends at the first marked point after it, in terms of any parameter of
the point of the dart: if the tangle runs out along the dart `d`, which sits at the parameter `t`
of the component `y`, and in along the dart `d'`, which sits at the parameter `t + δ`, and
passes over no crossing in between, then the arc of the code that starts at `d` ends at `d'`. -/
theorem edge_eq_of_curve (hm : P.IsMarking o T comp par) {d d' : P.Dart} {y : Fin k ⊕ Fin l}
    {t δ : ℝ} (ht : t ∈ familyDomain y) (hpd : markPoint T comp par d = T.curve y t)
    (hd : o.out d = true) (hd' : o.out d' = false) (hδ : 0 < δ)
    (hpt : markPoint T comp par d' = T.curve y (t + δ)) (harc : ∀ i, y = Sum.inl i → t + δ ≤ 1)
    (hfree : ∀ θ ∈ Ioo 0 δ, proj (T.curve y (t + θ)) ∉ T.crossings) : P.edge d = d' := by
  obtain ⟨hx, hs⟩ := T.curve_eq_imp (hm.par_mem_familyDomain d) ht hpd
  rw [hx] at hs
  have hcurve : ∀ θ, T.curve (comp d) (par d + θ) = T.curve y (t + θ) := by
    intro θ
    rw [hx]
    exact T.curve_eq_of_sameParam (hs.add_right θ)
  refine hm.edge_eq_of hd hd' hδ ?_ ?_ ?_
  · rw [hpt, hcurve]
  · intro i hi
    rw [hx] at hi
    rw [hi] at hs
    have h1 : par d = t := hs
    rw [h1]
    exact harc i hi
  · intro θ hθ
    rw [hcurve]
    exact hfree θ hθ

/-! ### The end point darts of codes of two tangles with the same end points -/

section TwoTangles

variable {T' : TangleB k l} {P' : RawPD a b} {o' : P'.Orientation}
  {comp' : P'.Dart → Fin k ⊕ Fin l} {par' : P'.Dart → ℝ}

/-- For codes of two tangles with the same end points, the first coordinate of a bottom end
point dart of one code is that of a bottom end point dart of the other. -/
theorem exists_fst_markPoint_inl_eq (hm : P.IsMarking o T comp par)
    (hm' : P'.IsMarking o' T' comp' par') (hE : ∀ e, T'.endPoint e = T.endPoint e) (i : Fin a) :
    ∃ i' : Fin a, (markPoint T' comp' par' (Sum.inr (Sum.inl i'))).1 =
      (markPoint T comp par (Sum.inr (Sum.inl i))).1 := by
  obtain ⟨e, -, -, -, he, hz⟩ := hm.exists_endPoint (Sum.inl i)
  have hz' : (T'.endPoint e).2.2 = 0 := by
    rw [hE]
    exact hz
  obtain ⟨i', hi'⟩ := hm'.2.2.2.2.2.2.2.2.1 e hz'
  refine ⟨i', ?_⟩
  show (T'.curve (comp' (Sum.inr (Sum.inl i'))) (par' (Sum.inr (Sum.inl i')))).1 = _
  rw [hi', he, hE]

/-- For codes of two tangles with the same end points in boxes of the same height, the first
coordinate of a top end point dart of one code is that of a top end point dart of the other. -/
theorem exists_fst_markPoint_inr_eq (hm : P.IsMarking o T comp par)
    (hm' : P'.IsMarking o' T' comp' par') (hE : ∀ e, T'.endPoint e = T.endPoint e)
    (hh : T'.height = T.height) (i : Fin b) :
    ∃ i' : Fin b, (markPoint T' comp' par' (Sum.inr (Sum.inr i'))).1 =
      (markPoint T comp par (Sum.inr (Sum.inr i))).1 := by
  obtain ⟨e, -, -, -, he, hz⟩ := hm.exists_endPoint (Sum.inr i)
  have hz' : (T'.endPoint e).2.2 = T'.height := by
    rw [hE, hh]
    exact hz
  obtain ⟨i', hi'⟩ := hm'.2.2.2.2.2.2.2.2.2.2.2.1 e hz'
  refine ⟨i', ?_⟩
  show (T'.curve (comp' (Sum.inr (Sum.inr i'))) (par' (Sum.inr (Sum.inr i')))).1 = _
  rw [hi', he, hE]

/-- **The end points of codes of two tangles with the same end points sit at the same points.**
In each code the end point darts of a face are the end points of its tangle on that face, from
left to right. -/
theorem markPoint_inr_eq (hm : P.IsMarking o T comp par) (hm' : P'.IsMarking o' T' comp' par')
    (hE : ∀ e, T'.endPoint e = T.endPoint e) (hh : T'.height = T.height) (p : Fin a ⊕ Fin b) :
    markPoint T' comp' par' (Sum.inr p) = markPoint T comp par (Sum.inr p) := by
  have hE' : ∀ e, T.endPoint e = T'.endPoint e := fun e => (hE e).symm
  -- the first coordinates agree
  have hx : (markPoint T' comp' par' (Sum.inr p)).1 = (markPoint T comp par (Sum.inr p)).1 := by
    rcases p with i | i
    · have h := (StrictMono.range_inj hm'.2.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.1).1 (by
        ext v
        constructor
        · rintro ⟨j, rfl⟩
          obtain ⟨j', hj'⟩ := hm'.exists_fst_markPoint_inl_eq hm hE' j
          exact ⟨j', hj'⟩
        · rintro ⟨j, rfl⟩
          obtain ⟨j', hj'⟩ := hm.exists_fst_markPoint_inl_eq hm' hE j
          exact ⟨j', hj'⟩)
      exact congrFun h i
    · have h := (StrictMono.range_inj hm'.2.2.2.2.2.2.2.2.2.2.1
        hm.2.2.2.2.2.2.2.2.2.2.1).1 (by
        ext v
        constructor
        · rintro ⟨j, rfl⟩
          obtain ⟨j', hj'⟩ := hm'.exists_fst_markPoint_inr_eq hm hE' hh.symm j
          exact ⟨j', hj'⟩
        · rintro ⟨j, rfl⟩
          obtain ⟨j', hj'⟩ := hm.exists_fst_markPoint_inr_eq hm' hE hh j
          exact ⟨j', hj'⟩)
      exact congrFun h i
  obtain ⟨e, -, -, -, he, hz⟩ := hm.exists_endPoint p
  obtain ⟨e', -, -, -, he', hz'⟩ := hm'.exists_endPoint p
  rw [hE, hh] at hz'
  rw [he, he', hE] at hx ⊢
  have hl := T.endPoint_mem_endLines e
  have hl' := T.endPoint_mem_endLines e'
  exact Prod.ext hx (Prod.ext (hl'.2.2.1.trans hl.2.2.1.symm) (hz'.trans hz.symm))

/-- The end points of codes of two tangles with the same end points are directed alike. -/
theorem out_inr_eq (hm : P.IsMarking o T comp par) (hm' : P'.IsMarking o' T' comp' par')
    (hE : ∀ e, T'.endPoint e = T.endPoint e) (hh : T'.height = T.height) (p : Fin a ⊕ Fin b) :
    o'.out (Sum.inr p) = o.out (Sum.inr p) := by
  have hp := hm.markPoint_inr_eq hm' hE hh p
  obtain ⟨e, -, -, ho, he, -⟩ := hm.exists_endPoint p
  obtain ⟨e', -, -, ho', he', -⟩ := hm'.exists_endPoint p
  have hee : e' = e := T.endPoint_injective (by rw [← hE, ← he', ← he, hp])
  rw [ho, ho', hee]

end TwoTangles

end IsMarking

end RawPD

end TangleB
