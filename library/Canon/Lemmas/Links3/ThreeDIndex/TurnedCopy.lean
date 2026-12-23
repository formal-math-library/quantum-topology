/-
A 2–3 move on one of two copies of the figure-eight triangulation, and the turns of the copies.
-/
import Canon.Lemmas.Links3.ThreeDIndex.BipyramidSpaces
import Canon.Lemmas.TuraevViro.GluingExamples

/-!
# Turning one of two copies

The figure-eight triangulation has a symmetry that keeps both tetrahedra. On two copies of the
triangulation each copy can be turned by it, while the other stays as it is.

* `eq_of_mk_eq`: a point inside a tetrahedron is not glued to others.
* `TwoCopies.bipyramid`: the two tetrahedra of the first copy.
* `TwoCopies.move`: the 2–3 move on them.
* `TwoCopies.turn`: the symmetry of one copy.
* `TwoCopies.insidePoint`, `TwoCopies.sidePoint`: points that it moves.
-/

noncomputable section

namespace TuraevViro

open GluedTetrahedra

/-- A point inside a tetrahedron is not glued to any other point. -/
theorem eq_of_mk_eq {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4}
    {perm : Face → Equiv.Perm (Fin 4)} {ideal : Tet → Fin 4 → Prop}
    {p q : Σ t : Tet, truncatedTetrahedron (ideal t)} (hp : ∀ a, (p.2 : Fin 4 → ℝ) a ≠ 0)
    (h : Quot.mk (GlueStep side perm ideal) p = Quot.mk _ q) : q = p := by
  have key : ∀ r s, GlueStep side perm ideal r s → (r = p) = (s = p) := by
    rintro r s ⟨f, -, h0, -, hs⟩
    refine propext (iff_of_false ?_ ?_)
    · rintro rfl
      exact hp _ h0
    · rintro rfl
      exact hp (perm f (side (f, false)).2) (by simp [hs, h0])
  exact (congrArg (Quot.lift (· = p) key) h).mp rfl

namespace GluedTetrahedra.TwoCopies

open IdealExamples SpineCalculus

/-- The two tetrahedra of the first copy, as a bipyramid. -/
def bipyramid : Bipyramid gluing where
  tet := ![(false, false), (false, true)]
  tet_injective := by decide
  order := ![1, Equiv.swap 0 1 * Equiv.swap 0 3]
  sign_order := by decide
  glue := by decide +kernel

/-- The 2–3 move on the first copy, in the same space. -/
abbrev move : TwoThreeMove gluing (bipyramid.subdivide fun _ _ => trivial) :=
  bipyramid.twoThreeMove fun _ _ => trivial

/-- The permutations of the vertices of both tetrahedra in the symmetry. -/
def turnPerm (t : Bool) : Equiv.Perm (Fin 4) :=
  if t then Equiv.swap 0 1 * Equiv.swap 2 3 else Equiv.swap 0 2 * Equiv.swap 1 3

/-- Turning twice changes nothing. -/
theorem turnPerm_mul_self (t : Bool) : turnPerm t * turnPerm t = 1 := by
  revert t
  decide

/-- The symmetry respects the gluings. -/
theorem turnPerm_figureEightPerm (f : Fin 4) :
    turnPerm true * figureEightPerm f = figureEightPerm (turnPerm false f) * turnPerm false := by
  revert f
  decide

/-- The image of a point when the copy `c` is turned. -/
def turnPoint (c : Bool) (p : Σ _ : Bool × Bool, IdealPiece) : Σ _ : Bool × Bool, IdealPiece :=
  ⟨p.1, if p.1.1 = c then permPoint (turnPerm p.1.2) p.2 else p.2⟩

theorem turnPoint_turnPoint (c : Bool) (p : Σ _ : Bool × Bool, IdealPiece) :
    turnPoint c (turnPoint c p) = p := by
  obtain ⟨⟨b, t⟩, x⟩ := p
  by_cases h : b = c
  · simp [turnPoint, h, permPoint_permPoint, turnPerm_mul_self, permPoint_one]
  · simp [turnPoint, h]

theorem continuous_turnPoint (c : Bool) : Continuous (turnPoint c) := by
  refine continuous_sigma fun t => continuous_sigmaMk.comp ?_
  by_cases h : t.1 = c
  · simp only [h, if_true]
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact (continuous_apply _).comp continuous_subtype_val
  · simp only [h, if_false]
    exact continuous_id

/-- Turning a copy respects the gluings. -/
theorem glueStep_turnPoint (c : Bool) (p q : Σ _ : Bool × Bool, IdealPiece)
    (h : GlueStep gluing.side gluing.perm gluing.ideal p q) :
    GlueStep gluing.side gluing.perm gluing.ideal (turnPoint c p) (turnPoint c q) := by
  obtain ⟨⟨b, t⟩, x⟩ := p
  obtain ⟨⟨b', t'⟩, y⟩ := q
  obtain ⟨⟨d, f⟩, hp, h0, hq, hy⟩ := h
  obtain rfl : b = d := congrArg Prod.fst hp
  obtain rfl : t = false := congrArg Prod.snd hp
  obtain rfl : b' = b := congrArg Prod.fst hq
  obtain rfl : t' = true := congrArg Prod.snd hq
  by_cases hd : b' = c
  · subst hd
    refine ⟨(b', turnPerm false f), rfl, ?_, rfl, ?_⟩
    · simp only [turnPoint, if_true]
      exact (permPoint_apply_apply _ _ _).trans h0
    · have hy' : ∀ a, y.1 a = x.1 ((figureEightPerm f).symm a) := congrFun hy
      funext a
      simp only [turnPoint, if_true, Function.comp_apply, permPoint_apply, hy']
      have h := congrArg Equiv.symm (turnPerm_figureEightPerm f)
      exact congrArg x.1 (congrFun (congrArg DFunLike.coe h) a)
  · refine ⟨(b', f), rfl, ?_, rfl, ?_⟩
    · simpa [turnPoint, hd] using h0
    · simpa [turnPoint, hd] using hy

/-- The space of two copies of the triangulation with the copy `c` turned. -/
def turn (c : Bool) : GluedSpace gluing.side gluing.perm gluing.ideal ≃ₜ
    GluedSpace gluing.side gluing.perm gluing.ideal where
  toFun := Quot.map (turnPoint c) (glueStep_turnPoint c)
  invFun := Quot.map (turnPoint c) (glueStep_turnPoint c)
  left_inv := by
    rintro ⟨p⟩
    exact congrArg (Quot.mk _) (turnPoint_turnPoint c p)
  right_inv := by
    rintro ⟨p⟩
    exact congrArg (Quot.mk _) (turnPoint_turnPoint c p)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_turnPoint c))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_turnPoint c))

/-- Turning a copy does not move the other copy. -/
theorem turn_apply {c : Bool} {t : Bool × Bool} (h : t.1 ≠ c) (x : IdealPiece) :
    turn c (Quot.mk _ ⟨t, x⟩) = Quot.mk _ ⟨t, x⟩ :=
  congrArg (Quot.mk _) (congrArg (Sigma.mk t) (if_neg h))

/-- A point inside a tetrahedron. -/
def insidePoint : IdealPiece :=
  ⟨![1 / 2, 1 / 4, 1 / 8, 1 / 8], ⟨fun a => by fin_cases a <;> norm_num, by
    simp [Fin.sum_univ_four]; norm_num⟩, fun a _ => by fin_cases a <;> norm_num⟩

/-- Turning a copy moves a point inside its first tetrahedron. -/
theorem turn_insidePoint_ne (c : Bool) :
    turn c (Quot.mk _ ⟨(c, false), insidePoint⟩) ≠ Quot.mk _ ⟨(c, false), insidePoint⟩ := by
  intro h
  have h' := eq_of_mk_eq (p := ⟨(c, false), insidePoint⟩)
    (q := turnPoint c ⟨(c, false), insidePoint⟩)
    (fun a => by fin_cases a <;> simp [insidePoint]) h.symm
  simp only [turnPoint, if_true] at h'
  have e := congrFun (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h').2)) 0
  have e' : (1 / 8 : ℝ) = 1 / 2 := e
  norm_num at e'

/-- The product of the coordinates on the face `1` of the first copy, zero at all other points that
lie on a side. -/
def faceProduct (p : Σ _ : Bool × Bool, IdealPiece) : ℝ :=
  if p.1.1 then 0 else
    if p.1.2 then p.2.1 0 * p.2.1 1 * p.2.1 3 else p.2.1 0 * p.2.1 2 * p.2.1 3

/-- The product is the same at glued points. -/
theorem faceProduct_eq (p q : Σ _ : Bool × Bool, IdealPiece)
    (h : GlueStep gluing.side gluing.perm gluing.ideal p q) : faceProduct p = faceProduct q := by
  obtain ⟨⟨b, t⟩, x⟩ := p
  obtain ⟨⟨b', t'⟩, y⟩ := q
  obtain ⟨⟨d, f⟩, hp, h0, hq, hy⟩ := h
  obtain rfl : b = d := congrArg Prod.fst hp
  obtain rfl : t = false := congrArg Prod.snd hp
  obtain rfl : b' = b := congrArg Prod.fst hq
  obtain rfl : t' = true := congrArg Prod.snd hq
  have hy' : ∀ a, y.1 a = x.1 ((figureEightPerm f).symm a) := congrFun hy
  have h0' : x.1 f = 0 := h0
  cases b'
  · simp only [faceProduct, if_true, Bool.false_eq_true, if_false, hy']
    fin_cases f <;> simp [figureEightPerm] at h0' ⊢
    · simp [h0']
    · ring
    · simp [h0']
    · exact .inr h0'
  · rfl

/-- A point on the side opposite to the vertex `1`. -/
def sidePoint : IdealPiece :=
  ⟨![1 / 2, 0, 1 / 4, 1 / 4], ⟨fun a => by fin_cases a <;> norm_num, by
    simp [Fin.sum_univ_four]; norm_num⟩, fun a _ => by fin_cases a <;> norm_num⟩

/-- Turning the first copy moves a point on a side of its first tetrahedron. -/
theorem turn_sidePoint_ne :
    turn false (Quot.mk _ ⟨(false, false), sidePoint⟩) ≠ Quot.mk _ ⟨(false, false), sidePoint⟩ := by
  intro e
  have e' := congrArg (Quot.lift faceProduct faceProduct_eq) e
  have h' : faceProduct (turnPoint false ⟨(false, false), sidePoint⟩) = 0 := by
    simp only [faceProduct, turnPoint, if_true, Bool.false_eq_true, if_false]
    have : (permPoint (turnPerm false) sidePoint).1 3 = 0 := rfl
    rw [this, mul_zero]
  have h : (1 / 2 * (1 / 4) * (1 / 4) : ℝ) = 0 := e'.symm.trans h'
  norm_num at h

/-- The same coordinates in the two tetrahedra of the first copy give different points. -/
theorem sidePoint_ne :
    (Quot.mk _ ⟨(false, false), sidePoint⟩ : GluedSpace gluing.side gluing.perm gluing.ideal) ≠
      Quot.mk _ ⟨(false, true), sidePoint⟩ := by
  intro e
  have e' := congrArg (Quot.lift faceProduct faceProduct_eq) e
  have h : (1 / 2 * (1 / 4) * (1 / 4) : ℝ) = 1 / 2 * 0 * (1 / 4) := e'
  norm_num at h

end GluedTetrahedra.TwoCopies

end TuraevViro

end
