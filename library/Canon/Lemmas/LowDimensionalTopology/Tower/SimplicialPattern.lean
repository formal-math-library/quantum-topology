/-
The complex of cells of a list of coherently ordered tetrahedra, without truncation.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitGraph
import Canon.Lemmas.NormalSurfaces.Knottedness.Stage

/-!
# The complex of cells of ordered tetrahedra

Tetrahedra given by their ordered vertices are the cells of a patterned complex with twelve darts
each: a dart is an ordered pair of corners, running in one of the two faces at their edge. Common
faces are glued and the other faces are lakes; there are no caps and no marks.

## Main definitions

* `Simplicial.EdgeDart`, `Simplicial.far`, `Simplicial.apex`: the darts of one tetrahedron.
* `IsStageData.simplicialComplex`: the complex.
* `IsStageData.vertexLabel`: the vertex of the tetrahedra at a vertex of the complex.

## Main results

* `IsStageData.isSpherical_simplicialComplex`: every cell is bounded by a sphere.
* `IsStageData.exists_corners_of_cellFill`: the vertices of a face are corners of one tetrahedron.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

namespace Simplicial

open TruncatedTetrahedron (otherIndex turnAbout)

/-- A dart of a tetrahedron: its tail and the number of its head among the other corners. -/
abbrev EdgeDart : Type := Fin 4 × Fin 3

/-- The head of a dart. -/
def far (x : EdgeDart) : Fin 4 := x.1.succAbove x.2

/-- The same edge from its other end. -/
def flipFun (x : EdgeDart) : EdgeDart := (far x, otherIndex (far x) x.1)

/-- The next dart at the same tail. -/
def rotFun (x : EdgeDart) : EdgeDart := (x.1, otherIndex x.1 (turnAbout x.1 (far x)))

/-- The corner opposite to the face of a dart. -/
def apex (x : EdgeDart) : Fin 4 := turnAbout (far x) (turnAbout (far x) x.1)

/-- The darts carried by a relabelling of the corners. -/
def mapEdge (f : Fin 4 → Fin 4) (x : EdgeDart) : EdgeDart :=
  (f x.1, otherIndex (f x.1) (f (far x)))

/-- Flipping twice does nothing. -/
theorem flipFun_flipFun : ∀ x, flipFun (flipFun x) = x := by decide +kernel

/-- Three turns come back. -/
theorem rotFun_rotFun_rotFun : ∀ x, rotFun (rotFun (rotFun x)) = x := by decide +kernel

/-- The flip of a tetrahedron. -/
def flip : Perm EdgeDart := ⟨flipFun, flipFun, flipFun_flipFun, flipFun_flipFun⟩

/-- The turn at the corners of a tetrahedron. -/
def rot : Perm EdgeDart :=
  ⟨rotFun, fun x => rotFun (rotFun x), rotFun_rotFun_rotFun, rotFun_rotFun_rotFun⟩

/-- A dart stays in its face along the rim, which has three. -/
theorem apex_rot_flip : ∀ x, apex (rot (flip x)) = apex x ∧
    rot (flip (rot (flip (rot (flip x))))) = x := by decide +kernel

/-- The turn and the flip move every dart. -/
theorem rot_ne_flip_ne : ∀ x, rot x ≠ x ∧ flip x ≠ x := by decide +kernel

/-- The ends of a dart and the opposite corner are different. -/
theorem ends_ne : ∀ x, x.1 ≠ far x ∧ x.1 ≠ apex x ∧ far x ≠ apex x := by decide +kernel

/-- The ends of the neighbours of a dart. -/
theorem ends_flip_rot : ∀ x, (flip x).1 = far x ∧ far (flip x) = x.1 ∧ (rot x).1 = x.1 := by
  decide +kernel

/-- The ends of a relabelled dart. -/
theorem ends_mapEdge : ∀ (π : Perm (Fin 4)) (x : EdgeDart),
    (mapEdge π x).1 = π x.1 ∧ far (mapEdge π x) = π (far x) := by
  decide +kernel

/-- An odd relabelling carries a dart seen from its other end to the face of the image. -/
theorem apex_mapEdge : ∀ (π : Perm (Fin 4)), Perm.sign π = -1 → ∀ x : EdgeDart,
    apex (mapEdge π (flip x)) = π (apex x) ∧
      rot (flip (mapEdge π (flip (rot (flip x))))) = mapEdge π (flip x) := by
  decide +kernel

/-- Relabelling back. -/
theorem mapEdge_symm : ∀ (π : Perm (Fin 4)) (x : EdgeDart),
    mapEdge π.symm (flip (mapEdge π (flip x))) = x := by decide +kernel

/-- Darts with one tail are joined by turns. -/
theorem exists_rot_pow_eq : ∀ x y : EdgeDart, x.1 = y.1 →
    ∃ k : Fin 3, (⇑rot)^[k.1] x = y := by decide +kernel

/-- Darts of one face are joined along its rim. -/
theorem exists_next_pow_eq : ∀ x y : EdgeDart, apex x = apex y →
    ∃ k : Fin 3, (⇑(rot * flip))^[k.1] x = y := by decide +kernel

/-- All darts are reached from one of them by turns and flips. -/
theorem exists_word : ∀ x : EdgeDart, ∃ p q r : Fin 3,
    x = (⇑rot)^[p.1] (flip ((⇑rot)^[q.1] (flip ((⇑rot)^[r.1] (0, 0))))) := by
  decide +kernel

/-- The number of a dart. -/
def code (x : EdgeDart) : ℕ := 3 * x.1.1 + x.2.1

/-- A tetrahedron has six edges. -/
theorem card_lower :
    (Finset.univ.filter fun x : EdgeDart => code x < code (flip x)).card = 6 ∧
      ∀ x, code x < code (flip x) ∨ code (flip x) < code x := by
  decide +kernel

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V}

open Stage (Matched partner matchFun matchPerm matchFun_spec sign_matchPerm partner_eq_some_iff)

/-- The dart glued to a dart. -/
def glueFun (v : Fin n → Fin 4 → V) (d : Fin n × EdgeDart) : Fin n × EdgeDart :=
  match partner v (d.1, apex d.2) with
  | none => d
  | some q => (q.1, mapEdge (matchFun v (d.1, apex d.2) q) (flip d.2))

/-- The kind of the face of a dart. -/
def kindOf (v : Fin n → Fin 4 → V) (d : Fin n × EdgeDart) : RegionKind :=
  if (partner v (d.1, apex d.2)).isSome then .glued else .lake

/-- A glued dart lies in a face with a partner. -/
theorem exists_matched_of_kind (h : IsStageData v) {d : Fin n × EdgeDart}
    (hd : kindOf v d = .glued) : ∃ q, Matched v (d.1, apex d.2) q := by
  simp only [kindOf, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at hd
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hd
  exact ⟨q, (partner_eq_some_iff h).1 hq⟩

/-- The glue at a matched face. -/
theorem glueFun_of_matched (h : IsStageData v) {d : Fin n × EdgeDart} {q : Fin n × Fin 4}
    (e : Matched v (d.1, apex d.2) q) :
    kindOf v d = .glued ∧ glueFun v d = (q.1, mapEdge (matchPerm h e) (flip d.2)) ∧
      apex (mapEdge (matchPerm h e) (flip d.2)) = q.2 := by
  have hp := (partner_eq_some_iff h).2 e
  refine ⟨by simp [kindOf, hp], by simp [glueFun, hp, matchPerm], ?_⟩
  rw [(apex_mapEdge _ (sign_matchPerm h e) d.2).1]
  exact Stage.matchFun_opposite (v := v) (p := (d.1, apex d.2)) (q := q)

/-- Darts that are not glued are fixed. -/
theorem glueFun_eq_self {d : Fin n × EdgeDart} (hd : kindOf v d ≠ .glued) :
    glueFun v d = d := by
  cases hp : partner v (d.1, apex d.2) with
  | none => simp [glueFun, hp]
  | some q => simp [kindOf, hp] at hd

/-- The glued dart is glued back. -/
theorem glueFun_back (h : IsStageData v) {d : Fin n × EdgeDart} (hd : kindOf v d = .glued) :
    kindOf v (glueFun v d) = .glued ∧ glueFun v (glueFun v d) = d := by
  obtain ⟨q, e⟩ := exists_matched_of_kind h hd
  obtain ⟨-, h₂, h₃⟩ := glueFun_of_matched h e
  rw [h₂]
  set y := mapEdge (matchPerm h e) (flip d.2)
  have e' : Matched v (q.1, apex y) (d.1, apex d.2) := by rw [h₃]; exact e.symm
  obtain ⟨k, g, -⟩ := glueFun_of_matched h (d := (q.1, y)) e'
  refine ⟨k, g.trans (Prod.ext rfl ?_)⟩
  have hπ : matchPerm h e' = (matchPerm h e).symm := Equiv.ext fun b =>
    show matchFun v (q.1, apex y) _ b = matchFun v q _ b by rw [h₃]
  simp only [hπ]
  exact mapEdge_symm _ _

/-- Gluing twice does nothing. -/
theorem glueFun_glueFun (h : IsStageData v) (d : Fin n × EdgeDart) :
    glueFun v (glueFun v d) = d := by
  by_cases hd : kindOf v d = .glued
  · exact (glueFun_back h hd).2
  · rw [glueFun_eq_self hd, glueFun_eq_self hd]

/-- A dart of the complex as a dart of a tetrahedron. -/
def edgeDartEquiv (n : ℕ) : Fin (n * 12) ≃ Fin n × EdgeDart :=
  finProdFinEquiv.symm.trans
    (prodCongr (Equiv.refl _) (finProdFinEquiv.symm : Fin (4 * 3) ≃ _))

/-- A permutation of the darts of one tetrahedron on the darts of the complex. -/
def lift (n : ℕ) (f : Perm EdgeDart) : Perm (Fin (n * 12)) :=
  (edgeDartEquiv n).trans ((prodCongr (Equiv.refl _) f).trans (edgeDartEquiv n).symm)

/-- A lifted permutation in coordinates. -/
theorem edgeDartEquiv_lift (f : Perm EdgeDart) (d : Fin (n * 12)) :
    edgeDartEquiv n (lift n f d) = ((edgeDartEquiv n d).1, f (edgeDartEquiv n d).2) := by
  simp [lift, Prod.ext_iff]

/-- The gluing of the complex. -/
def gluePerm (h : IsStageData v) : Perm (Fin (n * 12)) :=
  (edgeDartEquiv n).trans (Equiv.trans
    ⟨glueFun v, glueFun v, glueFun_glueFun h, glueFun_glueFun h⟩ (edgeDartEquiv n).symm)

/-- The gluing in coordinates. -/
theorem edgeDartEquiv_gluePerm (h : IsStageData v) (d : Fin (n * 12)) :
    edgeDartEquiv n (gluePerm h d) = glueFun v (edgeDartEquiv n d) := by
  simp [gluePerm]

/-- The classes of lifted generators are counted in one tetrahedron, by a map that they keep and
whose fibres they join. -/
theorem numCircles_lift {β : Type*} {f g : Perm EdgeDart} (φ : EdgeDart → β)
    (hφ : Function.Surjective φ) (hf : ∀ x, φ (f x) = φ x) (hg : ∀ x, φ (g x) = φ x)
    (hfib : ∀ x y, φ x = φ y → circleSetoid f g x y) :
    numCircles (lift n f) (lift n g) = n * Nat.card β := by
  let F : Fin (n * 12) → Fin n × β := fun d => ((edgeDartEquiv n d).1, φ (edgeDartEquiv n d).2)
  have hF : Function.Surjective F := fun ⟨i, b⟩ =>
    let ⟨x, hx⟩ := hφ b
    ⟨(edgeDartEquiv n).symm (i, x), by simp [F, hx]⟩
  have e : circleSetoid (lift n f) (lift n g) = Setoid.ker F := by
    refine le_antisymm (circleSetoid_le (fun d => ?_) fun d => ?_) fun a b hab => ?_
    · exact (Setoid.ker_def.2 (by simp [F, edgeDartEquiv_lift, hf]))
    · exact (Setoid.ker_def.2 (by simp [F, edgeDartEquiv_lift, hg]))
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Setoid.ker_def.1 hab)
      have key : ∀ x y, circleSetoid f g x y → circleSetoid (lift n f) (lift n g)
          ((edgeDartEquiv n).symm ((edgeDartEquiv n a).1, x))
          ((edgeDartEquiv n).symm ((edgeDartEquiv n a).1, y)) := by
        intro x y hxy
        induction hxy with
        | rel x y h =>
          refine Relation.EqvGen.rel _ _ (h.imp ?_ ?_) <;>
            exact fun e => e ▸ (edgeDartEquiv n).injective (by simp [edgeDartEquiv_lift])
        | refl => exact Setoid.refl' _ _
        | symm _ _ _ ih => exact Setoid.symm' _ ih
        | trans _ _ _ _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂
      have := key _ _ (hfib _ _ h₂)
      rwa [Prod.mk.eta, symm_apply_apply,
        show (edgeDartEquiv n a).1 = (edgeDartEquiv n b).1 from h₁,
        Prod.mk.eta, symm_apply_apply] at this
  rw [numCircles, e, Nat.card_congr (Setoid.quotientKerEquivOfSurjective F hF), Nat.card_prod,
    Nat.card_fin]

/-- The cycles of a permutation are the classes that it generates. -/
theorem natCard_sameCycle {X : Type*} [Finite X] (g : Perm X) :
    Nat.card (Quotient (Perm.SameCycle.setoid g)) = numCircles g g := by
  have e : Perm.SameCycle.setoid g = circleSetoid g g := by
    refine le_antisymm (fun a b hab => ?_)
      (circleSetoid_le (fun x => ⟨1, by simp⟩) fun x => ⟨1, by simp⟩)
    obtain ⟨k, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hab
    induction k with
    | zero => exact Setoid.refl' _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact Setoid.trans' _ (ih ⟨k, by simp⟩) (circleSetoid_left g g _)
  rw [numCircles, e]

/-- Iterates stay in one class. -/
theorem circleSetoid_iterate {X : Type*} (f g : X → X) (k : ℕ) (x : X) :
    circleSetoid f g x (f^[k] x) := by
  induction k with
  | zero => exact Setoid.refl' _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Setoid.trans' _ ih (circleSetoid_left f g _)

/-- A dart is known from its two corners. -/
theorem eq_of_fst_eq_far_eq : ∀ x y : EdgeDart, x.1 = y.1 → far x = far y → x = y := by
  decide +kernel

/-- The faces at an edge are those of its two darts. -/
theorem apex_or_apex_flip : ∀ (x : EdgeDart) (p : Fin 4), x.1 ≠ p → far x ≠ p →
    apex x = p ∨ apex (flip x) = p := by decide +kernel

end Simplicial

open Simplicial PatternedComplex

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V}

/-- **The complex of cells of coherently ordered tetrahedra.** -/
def IsStageData.simplicialComplex (h : IsStageData v) : PatternedComplex where
  size := n * 12
  rot := lift n Simplicial.rot
  flip := lift n Simplicial.flip
  kind d := kindOf v (edgeDartEquiv n d)
  glue := gluePerm h
  mark _ := false
  rot_rot_rot d := (edgeDartEquiv n).injective <| by
    simp only [edgeDartEquiv_lift]
    exact Prod.ext rfl (rotFun_rotFun_rotFun _)
  rot_ne d e := by
    have := congrArg (fun d => (edgeDartEquiv n d).2) e
    simp only [edgeDartEquiv_lift] at this
    exact (rot_ne_flip_ne _).1 this
  flip_flip d := (edgeDartEquiv n).injective <| by
    simp only [edgeDartEquiv_lift]
    exact Prod.ext rfl (flipFun_flipFun _)
  flip_ne d e := by
    have := congrArg (fun d => (edgeDartEquiv n d).2) e
    simp only [edgeDartEquiv_lift] at this
    exact (rot_ne_flip_ne _).2 this
  kind_next d := by simp only [kindOf, edgeDartEquiv_lift, (apex_rot_flip _).1]
  glue_glue d := (edgeDartEquiv n).injective <| by
    simp only [edgeDartEquiv_gluePerm, glueFun_glueFun h]
  glue_ne_iff d := by
    refine ⟨fun e => by_contra fun hk => e ((edgeDartEquiv n).injective ?_), fun hk e => ?_⟩
    · rw [edgeDartEquiv_gluePerm, glueFun_eq_self hk]
    · obtain ⟨q, e'⟩ := exists_matched_of_kind h hk
      have := congrArg Prod.fst (edgeDartEquiv_gluePerm h d)
      rw [e, (glueFun_of_matched h e').2.1] at this
      exact e'.1 this.symm
  kind_glue d := by
    by_cases hk : kindOf v (edgeDartEquiv n d) = .glued
    · rw [edgeDartEquiv_gluePerm, (glueFun_back h hk).1, hk]
    · rw [edgeDartEquiv_gluePerm, glueFun_eq_self hk]
  next_glue_next d hk := (edgeDartEquiv n).injective <| by
    obtain ⟨q, e⟩ := exists_matched_of_kind h hk
    set z := edgeDartEquiv n d
    have e' : Stage.Matched v (z.1, apex (Simplicial.rot (Simplicial.flip z.2))) q := by
      rwa [(apex_rot_flip _).1]
    simp only [edgeDartEquiv_lift, edgeDartEquiv_gluePerm]
    rw [(glueFun_of_matched h e).2.1,
      (glueFun_of_matched h (d := (z.1, Simplicial.rot (Simplicial.flip z.2))) e').2.1]
    refine Prod.ext rfl ?_
    have hπ : Stage.matchPerm h e' = Stage.matchPerm h e := Equiv.ext fun b =>
      show Stage.matchFun v (z.1, apex (Simplicial.rot (Simplicial.flip z.2))) q b =
          Stage.matchFun v _ q b by
        rw [(apex_rot_flip _).1]
    simp only [hπ]
    exact (apex_mapEdge _ (Stage.sign_matchPerm h e) z.2).2
  glue_not_sameCycle d hk hc := by
    have step : ∀ k : ℕ, (edgeDartEquiv n
        (((lift n Simplicial.rot * lift n Simplicial.flip) ^ k) d)).1 = (edgeDartEquiv n d).1 :=
      fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Perm.mul_apply, Perm.mul_apply, edgeDartEquiv_lift,
          edgeDartEquiv_lift, ih]
    obtain ⟨k, hc⟩ := hc.exists_nat_pow_eq
    obtain ⟨q, e⟩ := exists_matched_of_kind h hk
    have := step k
    rw [hc, edgeDartEquiv_gluePerm, (glueFun_of_matched h e).2.1] at this
    exact e.1 this
  mark_flip _ := rfl
  mark_glue _ := rfl
  kind_ne_cap_of_mark _ e := by simp at e

namespace IsStageData

variable (h : IsStageData v)

/-- There are no caps. -/
theorem kind_simplicialComplex_ne_cap (d : Fin h.simplicialComplex.size) :
    h.simplicialComplex.kind d ≠ .cap := by
  show kindOf v (edgeDartEquiv n d) ≠ .cap
  unfold kindOf
  split_ifs <;> simp

/-- Every region is a triangle. -/
theorem next_next_next_simplicialComplex (d : Fin h.simplicialComplex.size) :
    h.simplicialComplex.next (h.simplicialComplex.next (h.simplicialComplex.next d)) = d := by
  revert d
  show ∀ d : Fin (n * 12), lift n Simplicial.rot (lift n Simplicial.flip
    (lift n Simplicial.rot (lift n Simplicial.flip
    (lift n Simplicial.rot (lift n Simplicial.flip d))))) = d
  exact fun d => (edgeDartEquiv n).injective (by
    simp only [edgeDartEquiv_lift, (apex_rot_flip _).2, Prod.mk.eta])

/-- Every cell is bounded by a sphere. -/
theorem isSpherical_simplicialComplex : h.simplicialComplex.IsSpherical := by
  show (Nat.card (Quotient (Perm.SameCycle.setoid (lift n Simplicial.rot))) : ℤ) +
      Nat.card (Quotient (Perm.SameCycle.setoid (lift n Simplicial.rot * lift n Simplicial.flip))) =
    2 * numCircles (lift n Simplicial.rot) (lift n Simplicial.flip) +
      numCircles (lift n Simplicial.flip) (lift n Simplicial.flip)
  have hnext : lift n Simplicial.rot * lift n Simplicial.flip =
      lift n (Simplicial.rot * Simplicial.flip) :=
    Perm.ext fun d => (edgeDartEquiv n).injective <| by
      simp only [Perm.mul_apply, edgeDartEquiv_lift]
  let low : EdgeDart → {x : EdgeDart // code x < code (Simplicial.flip x)} := fun x =>
    if hx : code x < code (Simplicial.flip x) then ⟨x, hx⟩
    else ⟨Simplicial.flip x, by
      rw [show Simplicial.flip (Simplicial.flip x) = x from flipFun_flipFun x]
      exact (card_lower.2 x).resolve_left hx⟩
  have hlow : ∀ x, (low x).1 = x ∨ (low x).1 = Simplicial.flip x := fun x => by
    simp only [low]; split <;> simp
  have hlow' : ∀ x, low (Simplicial.flip x) = low x := fun x => by
    have := card_lower.2 x
    simp only [low, show Simplicial.flip (Simplicial.flip x) = x from flipFun_flipFun x]
    split <;> split <;> first | rfl | (exfalso; omega)
  rw [hnext, natCard_sameCycle, natCard_sameCycle,
    numCircles_lift (f := Simplicial.rot) (g := Simplicial.rot) (fun x : EdgeDart => x.1)
      (fun a => ⟨(a, 0), rfl⟩)
      (fun x => (ends_flip_rot x).2.2) (fun x => (ends_flip_rot x).2.2) (fun x y e => by
        obtain ⟨k, rfl⟩ := exists_rot_pow_eq x y e
        exact circleSetoid_iterate _ _ _ _),
    numCircles_lift (f := Simplicial.rot * Simplicial.flip)
      (g := Simplicial.rot * Simplicial.flip) apex (fun a => by revert a; decide +kernel)
      (fun x => (apex_rot_flip x).1) (fun x => (apex_rot_flip x).1) (fun x y e => by
        obtain ⟨k, rfl⟩ := exists_next_pow_eq x y e
        exact circleSetoid_iterate _ _ _ _),
    numCircles_lift (f := Simplicial.rot) (g := Simplicial.flip) (fun _ : EdgeDart => ())
      (fun _ => ⟨(0, 0), rfl⟩) (fun _ => rfl) (fun _ => rfl)
      (fun x y _ => ?_),
    numCircles_lift (f := Simplicial.flip) (g := Simplicial.flip) low
      (fun a => ⟨a.1, by simp [low, a.2]⟩) hlow' hlow' (fun x y e => ?_)]
  · simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_unit,
      Fintype.card_subtype, card_lower.1]
    push_cast
    ring
  · have hx : ∀ z, circleSetoid Simplicial.flip Simplicial.flip z (low z).1 := fun z => by
      rcases hlow z with e' | e'
      · exact e'.symm ▸ Setoid.refl' _ _
      · exact e'.symm ▸ circleSetoid_left _ _ _
    exact Setoid.trans' _ (hx x) (e ▸ Setoid.symm' _ (hx y))
  · have hbase : ∀ z, circleSetoid Simplicial.rot Simplicial.flip ((0, 0) : EdgeDart) z :=
        fun z => by
      obtain ⟨p, q, r, rfl⟩ := exists_word z
      exact Setoid.trans' _ (circleSetoid_iterate _ _ _ _) (Setoid.trans' _
        (circleSetoid_right _ _ _) (Setoid.trans' _ (circleSetoid_iterate _ _ _ _) (Setoid.trans' _
          (circleSetoid_right _ _ _) (circleSetoid_iterate _ _ _ _))))
    exact Setoid.trans' _ (Setoid.symm' _ (hbase x)) (hbase y)

/-- The tail of a dart in the tetrahedra. -/
def tailLabel (h : IsStageData v) (d : Fin h.simplicialComplex.size) : V :=
  v (edgeDartEquiv n d).1 (edgeDartEquiv n d).2.1

/-- Darts at one vertex of the complex have one tail. -/
theorem tailLabel_eq_of_vertexSetoid {d e : Fin h.simplicialComplex.size}
    (hde : h.simplicialComplex.vertexSetoid d e) : h.tailLabel d = h.tailLabel e := by
  refine eq_of_vertexSetoid (g := h.tailLabel) ?_ ?_ hde
  · show ∀ d : Fin (n * 12), h.tailLabel (lift n Simplicial.rot d) = h.tailLabel d
    intro d
    simp [tailLabel, edgeDartEquiv_lift, (ends_flip_rot _).2.2]
  · show ∀ d : Fin (n * 12), kindOf v (edgeDartEquiv n d) = .glued →
      h.tailLabel (lift n Simplicial.rot (lift n Simplicial.flip (gluePerm h d))) = h.tailLabel d
    intro d hd
    obtain ⟨q, e'⟩ := exists_matched_of_kind h hd
    simp only [tailLabel, edgeDartEquiv_lift, edgeDartEquiv_gluePerm,
      (glueFun_of_matched h e').2.1, (ends_flip_rot _).2.2, (ends_flip_rot _).1,
      (ends_mapEdge _ _).2, (ends_flip_rot _).2.1]
    exact (Stage.matchFun_spec h e' (ends_ne _).2.1).2

/-- The vertex of the tetrahedra at a vertex of the complex. -/
def vertexLabel (h : IsStageData v) : h.simplicialComplex.Vertex → V :=
  Quotient.lift h.tailLabel fun _ _ => h.tailLabel_eq_of_vertexSetoid

/-- The label of the tail of a dart. -/
theorem vertexLabel_vertexOf (d : Fin h.simplicialComplex.size) :
    h.vertexLabel (h.simplicialComplex.vertexOf d) =
      v (edgeDartEquiv n d).1 (edgeDartEquiv n d).2.1 :=
  rfl

/-- The label of the head of a dart. -/
theorem vertexLabel_vertexOf_flip (d : Fin h.simplicialComplex.size) :
    h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip d)) =
      v (edgeDartEquiv n d).1 (far (edgeDartEquiv n d).2) := by
  revert d
  show ∀ d : Fin (n * 12), h.tailLabel (lift n Simplicial.flip d) = _
  intro d
  simp [tailLabel, edgeDartEquiv_lift, (ends_flip_rot _).1]

/-- Darts of one cell lie in one tetrahedron. -/
theorem fst_eq_of_cellSetoid {d e : Fin h.simplicialComplex.size}
    (hde : h.simplicialComplex.cellSetoid d e) :
    (edgeDartEquiv n d).1 = (edgeDartEquiv n e).1 := by
  have hle : h.simplicialComplex.cellSetoid ≤ Setoid.ker fun d => (edgeDartEquiv n d).1 := by
    refine circleSetoid_le ?_ ?_ <;>
      exact fun d : Fin (n * 12) => Setoid.ker_def.2
        (congrArg Prod.fst (edgeDartEquiv_lift _ d)).symm
  exact hle hde

/-- **The vertices of a face are corners of one tetrahedron.** -/
theorem exists_corners_of_cellFill {a b c : h.simplicialComplex.Vertex}
    (hf : h.simplicialComplex.CellFill a b c) :
    ∃ t i j k, h.vertexLabel a = v t i ∧ h.vertexLabel b = v t j ∧ h.vertexLabel c = v t k := by
  obtain ⟨d, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, z, hz, rfl⟩ := hf
  refine ⟨(edgeDartEquiv n d).1, (edgeDartEquiv n x).2.1, (edgeDartEquiv n y).2.1,
    (edgeDartEquiv n z).2.1, ?_, ?_, ?_⟩
  · rw [vertexLabel_vertexOf, h.fst_eq_of_cellSetoid hx]
  · rw [vertexLabel_vertexOf, h.fst_eq_of_cellSetoid hy]
  · rw [vertexLabel_vertexOf, h.fst_eq_of_cellSetoid hz]

end IsStageData

end NormalSurfaces.Knottedness
