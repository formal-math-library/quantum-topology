import Canon.Other.Proofs.Lemmas.Knot.Tangle.MirrorOutside
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledLoops
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.CloseUp
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSweep
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleBracket

/-!
# The curves of a state beside its mirror image outside

An arc diagram that mirrors a tangle code has a hole for the tangle and one for each crossing. If
the crossings outside have the smoothings that mirror those of a state, then filling the hole of
the tangle with any smoothing gives one circle for each curve bounding the cobordisms from the
state to that smoothing.

## Main definitions

* `Canon.BarNatan.IsMirrorState`: smoothings outside mirror those of a state;
* `Canon.BarNatan.mirrorCurve`: the curve of a circle of the filled mirror image.
-/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Canon

open BarNatan Sum

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {B : Finset (Fin D.numCrossings)}

theorem stateAtom_eq_of_stateSetoid (hD : D.IsPlanar) {x y : D.Place}
    (h : D.stateSetoid B x y) : stateAtom hD B x = stateAtom hD B y := by
  have key : ∀ (P Q : Fin b → Prop) (hP : ∃ i, P i) (hQ : ∃ i, Q i),
      P = Q → hP.choose = hQ.choose := by
    rintro P Q hP hQ rfl
    rfl
  have heq : (fun i => D.stateSetoid B x (inr i)) = fun i => D.stateSetoid B y (inr i) :=
    funext fun i => propext
      ⟨fun hi => .trans _ _ _ (.symm _ _ h) hi, fun hi => .trans _ _ _ h hi⟩
  by_cases hx : ∃ i, D.stateSetoid B x (inr i)
  · have hy : ∃ i, D.stateSetoid B y (inr i) := hx.imp fun i hi => (congrFun heq i).mp hi
    rw [stateAtom, dif_pos hx, stateAtom, dif_pos hy]
    exact congrArg inr (key _ _ hx hy heq)
  · have hy : ¬∃ i, D.stateSetoid B y (inr i) :=
      fun hy => hx (hy.imp fun i hi => (congrFun heq i).mpr hi)
    rw [stateAtom, dif_neg hx, stateAtom, dif_neg hy]
    exact congrArg (fun K => inl (inl K)) (Subtype.ext (closure_eq_of_stateSetoid h))

/-- The atom of a place is an end of its class, or the circle that is its class. -/
theorem stateAtom_spec (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings)) (x : D.Place) :
    (∃ i, stateAtom hD B x = inr i ∧ D.stateSetoid B x (inr i)) ∨
      ∃ K, stateAtom hD B x = inl (inl K) ∧ K.1 = closureUnder D.edge (D.smoothPartner B) x ∧
        ∀ i, ¬D.stateSetoid B x (inr i) := by
  by_cases hx : ∃ i, D.stateSetoid B x (inr i)
  · exact .inl ⟨hx.choose, by rw [stateAtom, dif_pos hx], hx.choose_spec⟩
  · exact .inr ⟨_, (dif_neg hx : stateAtom hD B x = _), rfl, not_exists.1 hx⟩

end UnorientedVirtualTangleDiagram

namespace BarNatan

open UnorientedVirtualTangleDiagram ArcCode

variable {b N : ℕ}

/-- A smoothing in the hole of the tangle beside smoothings in the holes of crossings. -/
def mirrorFamily {N : ℕ} (S : Smoothing b) (E : Fin N → Smoothing 4) :
    ∀ i : Fin (N + 1), Smoothing ((Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) i) :=
  Fin.cases S E

/-- The curve through an atom. -/
def curveOf {n : ℕ} {S T : Smoothing n} : Atom S T → BoundaryCurve S T :=
  Sum.map id (Sum.map id fun i =>
    ⟨closureUnder S.arc T.arc i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

theorem curveLabel_eq {n : ℕ} {S T : Smoothing n} (a : Atom S T) :
    curveLabel a = inl (curveOf a) :=
  rfl

theorem curveOf_surjective {n : ℕ} {S T : Smoothing n} :
    Function.Surjective (curveOf (S := S) (T := T)) := fun c =>
  (exists_curveLabel_eq c).imp fun _ h => inl_injective h

theorem curveOf_wall_eq {n : ℕ} {S T : Smoothing n} {i j : Fin n}
    (h : generatedSetoid S.arc T.arc i j) :
    curveOf (inr (inr i) : Atom S T) = curveOf (inr (inr j)) :=
  congrArg (fun c => inr (inr c))
    (Subtype.ext (closureUnder_eq_of_rel S.arc.injective T.arc.injective h))

variable {W : VirtualTangleDiagram b} (hW : W.IsPlanar) {e : Fin W.numCrossings ≃ Fin N}
  {A : ArcCode (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0}
  {B : Finset (Fin W.numCrossings)} {E : Fin N → Smoothing 4} {T : Smoothing b}

variable (W e) in
/-- The point of the mirror outside at a place of the code. -/
def mirrorPoint (z : W.Place) : Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0 :=
  W.mirrorPlace e ((crossingPointEquiv _ b).symm z)

theorem arc_mirrorPoint (hA : W.IsMirrorAlong e A) (z : W.Place) :
    A.arc (mirrorPoint W e z) = mirrorPoint W e (W.edge z) := by
  rw [mirrorPoint, hA.arc_mirrorPlace, tangleArc, Equiv.apply_symm_apply]
  rfl

theorem mirrorPoint_bijective : Function.Bijective (mirrorPoint W e) := by
  refine Function.Bijective.comp ?_ (crossingPointEquiv _ b).symm.bijective
  constructor
  · rintro (⟨x, j⟩ | o) (⟨y, i⟩ | u) h <;> have h' := inl_injective h
    · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h'
      obtain rfl := e.injective (Fin.succ_injective _ h₁)
      exact congrArg (fun t : Fin 4 => (inl ⟨x, t⟩ : Point (fun _ : Fin W.numCrossings => 4) b))
        ((Equiv.swap (0 : Fin 4) 2).injective (eq_of_heq h₂))
    · exact absurd (Sigma.mk.inj h').1 (Fin.succ_ne_zero _)
    · exact absurd (Sigma.mk.inj h').1.symm (Fin.succ_ne_zero _)
    · exact congrArg inr (eq_of_heq (Sigma.mk.inj h').2)
  · rintro (⟨i, j⟩ | o)
    · revert j
      refine Fin.cases (fun j => ⟨inr j, rfl⟩) (fun x => ?_) i
      obtain ⟨x, rfl⟩ := e.surjective x
      suffices ∀ t : Fin 4, ∃ p : Point (fun _ : Fin W.numCrossings => 4) b,
          W.mirrorPlace e p = inl ⟨(e x).succ, t⟩ from this
      intro t
      refine ⟨inl ⟨x, Equiv.swap (0 : Fin 4) 2 t⟩, ?_⟩
      show (inl ⟨(e x).succ, Equiv.swap (0 : Fin 4) 2 (Equiv.swap (0 : Fin 4) 2 t)⟩ :
          Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0) = _
      rw [Equiv.swap_apply_self]
    · exact o.elim0

/-- The smoothings outside mirror the state along a bijection of crossings: no circles, and the
arcs of the state at each crossing with the slots `0` and `2` exchanged. -/
structure IsMirrorState (W : VirtualTangleDiagram b) (e : Fin W.numCrossings ≃ Fin N)
    (B : Finset (Fin W.numCrossings)) (E : Fin N → Smoothing 4) : Prop where
  isEmpty : ∀ y, IsEmpty (E y).Circle
  arc : ∀ x (j : Fin 4), (E (e x)).arc (Equiv.swap (0 : Fin 4) 2 j) =
    Equiv.swap (0 : Fin 4) 2 (if x ∈ B then ![3, 2, 1, 0] j else ![1, 0, 3, 2] j)

theorem IsMirrorState.holePartner_mirrorPoint (hE : IsMirrorState W e B E)
    (x : Fin W.numCrossings) (j : Fin 4) :
    holePartner (mirrorFamily T E) (mirrorPoint W e (inl (x, j))) =
      mirrorPoint W e (W.smoothPartner B (inl (x, j))) :=
  congrArg (fun t : Fin 4 =>
    (inl ⟨(e x).succ, t⟩ : Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0)) (hE.arc x j)

variable (W e) in
/-- The place of a point outside. -/
def placeAt : Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0 ≃ W.Place :=
  (Equiv.ofBijective _ (mirrorPoint_bijective (W := W) (e := e))).symm

@[simp] theorem placeAt_mirrorPoint (z : W.Place) : placeAt W e (mirrorPoint W e z) = z :=
  (Equiv.ofBijective _ (mirrorPoint_bijective (W := W) (e := e))).symm_apply_apply z

variable (e B T) in
/-- The atom at a point outside of the cobordisms from the state to a smoothing. -/
def pointAtom (x : Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0) :
    Atom (stateSmoothing hW B) T :=
  Sum.map id inr (stateAtom hW B (placeAt W e x))

theorem pointAtom_mirrorPoint (z : W.Place) :
    pointAtom hW e B T (mirrorPoint W e z) = Sum.map id inr (stateAtom hW B z) := by
  rw [pointAtom, placeAt_mirrorPoint]

theorem curveOf_pointAtom_end (i : Fin b) :
    curveOf (pointAtom hW e B T (mirrorPoint W e (inr i))) = curveOf (inr (inr i)) := by
  rw [pointAtom_mirrorPoint]
  rcases stateAtom_spec hW B (inr i) with ⟨j, hj, hij⟩ | ⟨K, -, -, h⟩
  · rw [hj]
    refine curveOf_wall_eq ?_
    rcases (W.stateSetoid_inr_iff B).1 hij with rfl | rfl
    · exact .refl _
    · exact .symm _ _ (.rel _ _ (.inl rfl))
  · exact absurd (.refl _) (h i)

section curves

variable (hA : W.IsMirrorAlong e A) (hE : IsMirrorState W e B E)
include hA hE

theorem eqvGen_mirrorPoint_of_stateSetoid {u v : W.Place} (h : W.stateSetoid B u v) :
    Relation.EqvGen (Step [holePartner (mirrorFamily T E), A.arc]) (mirrorPoint W e u)
      (mirrorPoint W e v) := by
  induction h with
  | rel u v h =>
    rcases h with rfl | rfl
    · exact .rel _ _ ⟨A.arc, by simp, arc_mirrorPoint hA u⟩
    · rcases u with ⟨x, j⟩ | i
      · exact .rel _ _ ⟨holePartner (mirrorFamily T E), by simp, hE.holePartner_mirrorPoint x j⟩
      · exact .refl _
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Points lie on one circle of the filled mirror exactly when their atoms are on one curve. -/
theorem eqvGen_iff_curveOf {x y : Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0} :
    Relation.EqvGen (Step [holePartner (mirrorFamily T E), A.arc]) x y ↔
      curveOf (pointAtom hW e B T x) = curveOf (pointAtom hW e B T y) := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨σ, hσ, rfl⟩ := h
      obtain ⟨z, rfl⟩ := (mirrorPoint_bijective (W := W) (e := e)).2 x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · rcases z with ⟨c, j⟩ | i
        · rw [hE.holePartner_mirrorPoint, pointAtom_mirrorPoint, pointAtom_mirrorPoint]
          exact congrArg (fun a => curveOf (Sum.map id inr a))
            (stateAtom_eq_of_stateSetoid hW (.rel _ _ (.inr rfl)))
        · rw [show holePartner (mirrorFamily T E) (mirrorPoint W e (inr i)) =
              mirrorPoint W e (inr (T.arc i)) from rfl,
            curveOf_pointAtom_end, curveOf_pointAtom_end]
          exact curveOf_wall_eq (.rel _ _ (.inr rfl))
      · rw [arc_mirrorPoint hA, pointAtom_mirrorPoint, pointAtom_mirrorPoint]
        exact congrArg (fun a => curveOf (Sum.map id inr a))
          (stateAtom_eq_of_stateSetoid hW (.rel _ _ (.inl rfl)))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro h
    obtain ⟨u, rfl⟩ := (mirrorPoint_bijective (W := W) (e := e)).2 x
    obtain ⟨v, rfl⟩ := (mirrorPoint_bijective (W := W) (e := e)).2 y
    rw [pointAtom_mirrorPoint, pointAtom_mirrorPoint] at h
    rcases stateAtom_spec hW B u with ⟨i, hi, hui⟩ | ⟨K, hK, hKu, -⟩ <;>
      rcases stateAtom_spec hW B v with ⟨j, hj, hvj⟩ | ⟨K', hK', hKv, -⟩
    · rw [hi, hj] at h
      replace h : closureUnder (stateSmoothing hW B).arc T.arc i =
          closureUnder (stateSmoothing hW B).arc T.arc j :=
        congrArg Subtype.val (inr_injective (inr_injective h))
      have hij : generatedSetoid (stateSmoothing hW B).arc T.arc i j := by
        rw [← mem_closureUnder_iff (Equiv.injective _) T.arc.injective, h,
          mem_closureUnder_iff (Equiv.injective _) T.arc.injective]
      refine .trans _ _ _ (eqvGen_mirrorPoint_of_stateSetoid hA hE hui) (.trans _ _ _ ?_
        (.symm _ _ (eqvGen_mirrorPoint_of_stateSetoid hA hE hvj)))
      clear h hi hj hui hvj
      induction hij with
      | rel p q hpq =>
        rcases hpq with rfl | rfl
        · exact eqvGen_mirrorPoint_of_stateSetoid hA hE ((W.stateSetoid_inr_iff B).2 (.inr rfl))
        · exact .rel _ _ ⟨holePartner (mirrorFamily T E), by simp, rfl⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    · rw [hi, hK'] at h
      nomatch h
    · rw [hK, hj] at h
      nomatch h
    · rw [hK, hK'] at h
      refine eqvGen_mirrorPoint_of_stateSetoid hA hE ((W.mem_stateClass_iff B).1 ?_)
      rw [← hKu, inl_injective (inl_injective h), hKv]
      exact (W.mem_stateClass_iff B).2 (.refl _)

omit hA hE

variable (A T) in
/-- The atom standing for a circle of the filled mirror. -/
def circleAtom (hA : W.IsMirrorAlong e A) (hE : IsMirrorState W e B E) :
    (A.fillSmoothing (mirrorFamily T E)).Circle → Atom (stateSmoothing hW B) T :=
  Sum.elim
    (fun z => Fin.cases
      (motive := fun i => (mirrorFamily T E i).Circle → Atom (stateSmoothing hW B) T)
      (fun c => inr (inl c)) (fun y c => ((hE.isEmpty y).false c).elim) z.1 z.2)
    (Sum.elim (fun C => pointAtom hW e B T (A.loopPoints_nonempty C).choose)
      fun z => inl (inr (Fin.cast hA.numFreeCircles_eq z)))

variable (A T) in
/-- The curve of a circle of the filled mirror. -/
def mirrorCurve (z : (A.fillSmoothing (mirrorFamily T E)).Circle) :
    BoundaryCurve (stateSmoothing hW B) T :=
  curveOf (circleAtom hW A T hA hE z)

include hA hE

theorem curveOf_loop {C : A.HoleLoop (mirrorFamily T E)} {x : Point _ 0}
    (hx : x ∈ A.loopPoints (mirrorFamily T E) C) :
    mirrorCurve hW A T hA hE (inr (inl C)) = curveOf (pointAtom hW e B T x) := by
  refine (eqvGen_iff_curveOf hW hA hE).1 (mem_orbitSet.1 ?_)
  rwa [← loopPoints_eq_orbitSet (A.loopPoints_nonempty C).choose_spec]

omit hE in
theorem exists_mirrorCurve_eq_pointAtom (hE : IsMirrorState W e B E) (z : W.Place) :
    ∃ C, mirrorCurve hW A T hA hE (inr (inl C)) =
      curveOf (pointAtom hW e B T (mirrorPoint W e z)) := by
  obtain ⟨C, hC⟩ := exists_loopPoints_eq (D := A) (S := mirrorFamily T E)
    (x := mirrorPoint W e z) fun o => o.elim0
  exact ⟨C, curveOf_loop hW hA hE (hC ▸ mem_orbitSet_self)⟩

theorem mirrorCurve_bijective : Function.Bijective (mirrorCurve hW A T hA hE) := by
  have hloop : ∀ x, (∃ K, curveOf (pointAtom hW e B T x) = inl (inl K)) ∨
      ∃ C, curveOf (pointAtom hW e B T x) = inr (inr C) := fun x => by
    obtain ⟨z, rfl⟩ := (mirrorPoint_bijective (W := W) (e := e)).2 x
    rw [pointAtom_mirrorPoint]
    rcases stateAtom_spec hW B z with ⟨i, hi, -⟩ | ⟨K, hK, -⟩
    · exact .inr ⟨_, by rw [hi]; rfl⟩
    · exact .inl ⟨K, by rw [hK]; rfl⟩
  constructor
  · have hzero : ∀ z : Σ i, (mirrorFamily T E i).Circle, ∃ c₀ : T.Circle,
        z = ⟨0, c₀⟩ := by
      rintro ⟨i, c⟩
      induction i using Fin.cases with
      | zero => exact ⟨c, rfl⟩
      | succ y => exact ((hE.isEmpty y).false c).elim
    rintro (y | C | z) (y' | C' | z') h
    · obtain ⟨c, rfl⟩ := hzero y
      obtain ⟨c', rfl⟩ := hzero y'
      have := inl_injective (inr_injective h)
      subst this
      rfl
    · obtain ⟨c, rfl⟩ := hzero y
      obtain ⟨x, hx⟩ := A.loopPoints_nonempty C'
      rw [curveOf_loop hW hA hE hx] at h
      rcases hloop x with ⟨K, hK⟩ | ⟨K, hK⟩ <;> rw [hK] at h <;> nomatch h
    · obtain ⟨c, rfl⟩ := hzero y
      nomatch h
    · obtain ⟨c, rfl⟩ := hzero y'
      obtain ⟨x, hx⟩ := A.loopPoints_nonempty C
      rw [curveOf_loop hW hA hE hx] at h
      rcases hloop x with ⟨K, hK⟩ | ⟨K, hK⟩ <;> rw [hK] at h <;> nomatch h
    · obtain ⟨x, hx⟩ := A.loopPoints_nonempty C
      obtain ⟨y, hy⟩ := A.loopPoints_nonempty C'
      rw [curveOf_loop hW hA hE hx, curveOf_loop hW hA hE hy] at h
      refine congrArg (fun C => inr (inl C)) (loopPoints_injective ?_)
      rw [loopPoints_eq_orbitSet hx, loopPoints_eq_orbitSet hy]
      exact orbitSet_eq_iff.2 ((eqvGen_iff_curveOf hW hA hE).2 h)
    · obtain ⟨x, hx⟩ := A.loopPoints_nonempty C
      rw [curveOf_loop hW hA hE hx] at h
      rcases hloop x with ⟨K, hK⟩ | ⟨K, hK⟩ <;> rw [hK] at h <;> nomatch h
    · obtain ⟨c, rfl⟩ := hzero y'
      nomatch h
    · obtain ⟨x, hx⟩ := A.loopPoints_nonempty C'
      rw [curveOf_loop hW hA hE hx] at h
      rcases hloop x with ⟨K, hK⟩ | ⟨K, hK⟩ <;> rw [hK] at h <;> nomatch h
    · exact congrArg (fun z => inr (inr z))
        (Fin.cast_injective _ (inr_injective (inl_injective h)))
  · rintro ((⟨K, hK⟩ | z) | c | ⟨C, hC⟩)
    · obtain ⟨x, rfl, hx⟩ := mem_circleSet_iff.1 hK
      obtain ⟨C, hC⟩ := exists_mirrorCurve_eq_pointAtom hW hA hE (T := T) x
      refine ⟨_, hC.trans ?_⟩
      rw [pointAtom_mirrorPoint, stateAtom, dif_neg (not_exists.2 hx)]
      rfl
    · exact ⟨inr (inr (Fin.cast hA.numFreeCircles_eq.symm z)), rfl⟩
    · exact ⟨inl ⟨0, c⟩, rfl⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨C, hC⟩ := exists_mirrorCurve_eq_pointAtom hW hA hE (T := T) (inr i)
      exact ⟨_, hC.trans (curveOf_pointAtom_end hW i)⟩

end curves

end BarNatan

end Canon
