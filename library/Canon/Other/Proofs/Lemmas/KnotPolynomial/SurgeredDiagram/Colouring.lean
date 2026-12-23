import Canon.Other.Proofs.Lemmas.Braid.Burau.Coloured
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Longitude
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Colourings of a diagram with one component of degree one

The arcs of a distinguished component have degree one and the others degree zero. Labellings by
the semidirect product of a module over the Laurent polynomials and the integers with these
degrees are colourings by the module; the Wirtinger relations become linear, and the longitudes
linear forms.

## Main definitions

* `Canon.LinkDiagram.visitColouring`
* `Canon.LinkDiagram.relationDefect`
* `Canon.LinkDiagram.surgeredMatrix`

## Main results

* `Canon.LinkDiagram.relationDefect_visitColouring`
* `Canon.LinkDiagram.isWirtingerLabelling_visitColouring_iff`
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open Multiplicative (ofAdd toAdd)

namespace Canon

namespace LinkDiagram

/-- The powers of the variable, as units. -/
def variablePower : Multiplicative ℤ →* ℤ[T;T⁻¹]ˣ where
  toFun n := ⟨T n.toAdd, T (-n.toAdd), by rw [← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero], by rw [← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero]⟩
  map_one' := Units.ext (by simp)
  map_mul' m n := Units.ext (LaurentPolynomial.T_add m.toAdd n.toAdd)

variable {Q Q' : Type} [AddCommGroup Q] [Module ℤ[T;T⁻¹] Q] [AddCommGroup Q']
  [Module ℤ[T;T⁻¹] Q']

variable (Q) in
/-- The integers acting on a module through the powers of the variable. -/
abbrev ColourGroup : Type :=
  Multiplicative Q ⋊[BraidWord.unitAction variablePower Q] Multiplicative ℤ

/-- The element of linear part `x` and degree `n`. -/
def degreeColour (x : Q) (n : ℤ) : ColourGroup Q := ⟨ofAdd x, ofAdd n⟩

@[simp]
theorem degreeColour_left (x : Q) (n : ℤ) : (degreeColour x n).left.toAdd = x := rfl

theorem degreeColour_inj {x y : Q} {m n : ℤ} :
    degreeColour x m = degreeColour y n ↔ x = y ∧ m = n :=
  ⟨fun h => ⟨congrArg (fun a => a.left.toAdd) h, congrArg (fun a => a.right.toAdd) h⟩,
    fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩

theorem degreeColour_zero : degreeColour (0 : Q) 0 = 1 := rfl

theorem degreeColour_mul (x y : Q) (m n : ℤ) :
    degreeColour x m * degreeColour y n = degreeColour (x + (T m : ℤ[T;T⁻¹]) • y) (m + n) := rfl

theorem degreeColour_inv (x : Q) (m : ℤ) :
    (degreeColour x m)⁻¹ = degreeColour (-((T (-m) : ℤ[T;T⁻¹]) • x)) (-m) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [degreeColour_mul, smul_neg, smul_smul, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, one_smul, add_neg_cancel, degreeColour_zero]

theorem degreeColour_zpow_zero (x : Q) (k : ℤ) : degreeColour x 0 ^ k = degreeColour (k • x) 0 := by
  induction k with
  | zero => rw [zpow_zero, zero_smul, degreeColour_zero]
  | succ k ih =>
    rw [zpow_add_one, ih, degreeColour_mul, LaurentPolynomial.T_zero, one_smul, add_smul, one_smul,
      add_zero]
  | pred k ih =>
    rw [zpow_sub_one, ih, degreeColour_inv, degreeColour_mul, neg_zero, LaurentPolynomial.T_zero,
      one_smul,
      one_smul, sub_smul, one_smul, add_zero, sub_eq_add_neg]

/-- A linear map acts on the colours. -/
def mapColour (L : Q →ₗ[ℤ[T;T⁻¹]] Q') : ColourGroup Q →* ColourGroup Q' :=
  SemidirectProduct.map L.toAddMonoidHom.toMultiplicative (MonoidHom.id _) fun n =>
    MonoidHom.ext fun x => Multiplicative.toAdd.injective (L.map_smul (T n.toAdd) x.toAdd)

variable (D : LinkDiagram) (K : D.Component)

/-- The degree of the component of a visit: one on `K`, zero off it. -/
def knotDegree (v : Fin D.numCrossings × Bool) : ℤ := if D.componentAt v = K then 1 else 0

/-- The visit at which the edge through a slot starts. -/
def edgeStart (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Bool :=
  if D.isOutgoing x then D.visitOfSlot x else D.nextVisit.symm (D.visitOfSlot x)

theorem edgeStart_outSlot (v : Fin D.numCrossings × Bool) :
    D.edgeStart (v.1, D.outSlot v.1 v.2) = v := by
  rw [edgeStart, isOutgoing_outSlot, if_pos rfl, visitOfSlot_outSlot]

theorem edgeStart_inSlot (v : Fin D.numCrossings × Bool) :
    D.edgeStart (v.1, D.inSlot v.1 v.2) = D.nextVisit.symm v := by
  rw [edgeStart, isOutgoing_inSlot, if_neg Bool.false_ne_true, visitOfSlot_inSlot]

theorem nextVisit_visitOfSlot {x : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = true) :
    D.nextVisit (D.visitOfSlot x) = D.visitOfSlot (D.edge x) :=
  congrArg (fun s => D.visitOfSlot (D.edge s)) (D.outSlot_visitOfSlot hx)

theorem edgeStart_edge (x : Fin D.numCrossings × Fin 4) :
    D.edgeStart (D.edge x) = D.edgeStart x := by
  have key : ∀ y, D.isOutgoing y = true → D.edgeStart (D.edge y) = D.edgeStart y := fun y hy => by
    rw [edgeStart, edgeStart, if_neg (by simp [isOutgoing_edge, hy]), if_pos hy,
      Equiv.symm_apply_eq, D.nextVisit_visitOfSlot hy]
  cases h : D.isOutgoing x
  · have := key (D.edge x) (by rw [isOutgoing_edge, h]; rfl)
    rw [D.edge_edge] at this
    exact this.symm
  · exact key x h

theorem componentAt_symm_nextVisit (v : Fin D.numCrossings × Bool) :
    D.componentAt (D.nextVisit.symm v) = D.componentAt v := by
  conv_rhs => rw [← D.nextVisit.apply_symm_apply v, componentAt_nextVisit]

theorem componentAt_edgeStart (x : Fin D.numCrossings × Fin 4) :
    D.componentAt (D.edgeStart x) = D.componentOf x := by
  rw [edgeStart, ← D.componentAt_visitOfSlot]
  split_ifs
  · rfl
  · exact D.componentAt_symm_nextVisit _

variable {D} in
/-- A labelling is given by its values where the edges start. -/
theorem IsWirtingerLabelling.apply_edgeStart {G : Type*} [Group G]
    {g : Fin D.numCrossings × Fin 4 → G} (hg : D.IsWirtingerLabelling g)
    (x : Fin D.numCrossings × Fin 4) :
    g x = g ((D.edgeStart x).1, D.outSlot (D.edgeStart x).1 (D.edgeStart x).2) := by
  cases h : D.isOutgoing x
  · have h' : D.isOutgoing (D.edge x) = true := by rw [isOutgoing_edge, h]; rfl
    rw [← D.edgeStart_edge x, edgeStart, if_pos h', D.outSlot_visitOfSlot h', hg.edge]
  · rw [edgeStart, if_pos h, D.outSlot_visitOfSlot h]

/-- The colouring with linear part `X v` on the edge that starts at `v`. -/
def visitColouring (X : Fin D.numCrossings × Bool → Q) (x : Fin D.numCrossings × Fin 4) :
    ColourGroup Q :=
  degreeColour (X (D.edgeStart x)) (D.knotDegree K (D.edgeStart x))

theorem mapColour_comp_visitColouring (L : Q →ₗ[ℤ[T;T⁻¹]] Q')
    (X : Fin D.numCrossings × Bool → Q) :
    (fun x => mapColour L (D.visitColouring K X x)) = D.visitColouring K (L ∘ X) := rfl

/-- The element that the arc leaving a visit must be, from the arcs that reach the crossing. -/
def arriving {G : Type*} [Group G] (g : Fin D.numCrossings × Fin 4 → G)
    (w : Fin D.numCrossings × Bool) : G :=
  g (w.1, 1) ^ D.longitudeExponent w * g (w.1, D.inSlot w.1 w.2) *
    (g (w.1, 1) ^ D.longitudeExponent w)⁻¹

/-- The failure of the relation at a visit, in the module. -/
def relationDefect (g : Fin D.numCrossings × Fin 4 → ColourGroup Q)
    (w : Fin D.numCrossings × Bool) : Q :=
  (g (w.1, D.outSlot w.1 w.2)).left.toAdd - (D.arriving g w).left.toAdd

/-- The visit at which the upper edge used by the relation of a crossing starts. -/
def upperStart (c : Fin D.numCrossings) : Fin D.numCrossings × Bool := D.edgeStart (c, 1)

theorem componentAt_upperStart (c : Fin D.numCrossings) :
    D.componentAt (D.upperStart c) = D.componentAt (c, true) := by
  rw [upperStart, componentAt_edgeStart, ← componentAt_visitOfSlot]
  rfl

/-- The degree by which the relation at a visit shifts the colour that arrives. -/
def levelStep (w : Fin D.numCrossings × Bool) : ℤ :=
  D.longitudeExponent w * D.knotDegree K (w.1, true)

/-- The coefficient of the upper edge in the linear part of a power `±1` of its colour. -/
def upperCoeff (w : Fin D.numCrossings × Bool) : ℤ[T;T⁻¹] :=
  if w.2 then 0 else if D.isPositive w.1 then 1 else -T (-D.knotDegree K (w.1, true))

theorem zpow_longitudeExponent_visitColouring (X : Fin D.numCrossings × Bool → Q)
    (w : Fin D.numCrossings × Bool) :
    D.visitColouring K X (w.1, 1) ^ D.longitudeExponent w =
      degreeColour (D.upperCoeff K w • X (D.upperStart w.1)) (D.levelStep K w) := by
  have hdeg : D.knotDegree K (D.edgeStart (w.1, 1)) = D.knotDegree K (w.1, true) := by
    rw [knotDegree, knotDegree, ← upperStart, componentAt_upperStart]
  obtain ⟨c, _ | _⟩ := w
  · cases h : D.isPositive c <;>
      simp [longitudeExponent, sign, upperCoeff, levelStep, upperStart, visitColouring, h, hdeg,
        degreeColour_inv]
  · simp [longitudeExponent, upperCoeff, levelStep, degreeColour_zero]

theorem knotDegree_symm_nextVisit (v : Fin D.numCrossings × Bool) :
    D.knotDegree K (D.nextVisit.symm v) = D.knotDegree K v := by
  rw [knotDegree, knotDegree, componentAt_symm_nextVisit]

theorem arriving_visitColouring (X : Fin D.numCrossings × Bool → Q)
    (w : Fin D.numCrossings × Bool) :
    D.arriving (D.visitColouring K X) w =
      degreeColour ((T (D.levelStep K w) : ℤ[T;T⁻¹]) • X (D.nextVisit.symm w) +
        (D.upperCoeff K w * (1 - T (D.knotDegree K w))) • X (D.upperStart w.1))
        (D.knotDegree K w) := by
  rw [arriving, zpow_longitudeExponent_visitColouring]
  show degreeColour _ _ * degreeColour (X (D.edgeStart (w.1, D.inSlot w.1 w.2)))
    (D.knotDegree K (D.edgeStart (w.1, D.inSlot w.1 w.2))) * (degreeColour _ _)⁻¹ = _
  rw [edgeStart_inSlot, knotDegree_symm_nextVisit, degreeColour_inv, degreeColour_mul,
    degreeColour_mul, degreeColour_inj]
  refine ⟨?_, by ring⟩
  rw [smul_neg, smul_smul, ← LaurentPolynomial.T_add,
    show D.levelStep K w + D.knotDegree K w + -D.levelStep K w = D.knotDegree K w by ring]
  module

/-- The relation at a visit, in the module. -/
theorem relationDefect_visitColouring (X : Fin D.numCrossings × Bool → Q)
    (w : Fin D.numCrossings × Bool) :
    D.relationDefect (D.visitColouring K X) w =
      X w - (T (D.levelStep K w) : ℤ[T;T⁻¹]) • X (D.nextVisit.symm w) -
        (D.upperCoeff K w * (1 - T (D.knotDegree K w))) • X (D.upperStart w.1) := by
  rw [relationDefect, arriving_visitColouring, degreeColour_left, sub_sub]
  show X (D.edgeStart (w.1, D.outSlot w.1 w.2)) - _ = _
  rw [edgeStart_outSlot]

/-- A colouring is a Wirtinger labelling exactly when all the relations hold in the module. -/
theorem isWirtingerLabelling_visitColouring_iff (X : Fin D.numCrossings × Bool → Q) :
    D.IsWirtingerLabelling (D.visitColouring K X) ↔
      ∀ w, D.relationDefect (D.visitColouring K X) w = 0 := by
  have hout : ∀ w : Fin D.numCrossings × Bool,
      D.visitColouring K X (w.1, D.outSlot w.1 w.2) = degreeColour (X w) (D.knotDegree K w) :=
    fun w => by rw [visitColouring, edgeStart_outSlot]
  refine ⟨fun h w => ?_, fun h => ?_⟩
  · rw [relationDefect, arriving, ← h.outSlot_eq_conj, sub_self]
  · have key : ∀ w : Fin D.numCrossings × Bool,
        D.visitColouring K X (w.1, D.outSlot w.1 w.2) = D.arriving (D.visitColouring K X) w :=
      fun w => by
        have e := h w
        rw [relationDefect, hout, degreeColour_left, sub_eq_zero] at e
        rw [hout, e, arriving_visitColouring]
        rfl
    refine ⟨fun x => by rw [visitColouring, visitColouring, edgeStart_edge], fun c => ?_,
      fun c => ?_⟩
    · have e := key (c, true)
      cases hp : D.isPositive c <;>
        simp only [arriving, longitudeExponent, outSlot, inSlot, hp, if_true, if_false,
          Bool.false_eq_true, zpow_zero, one_mul, inv_one, mul_one] at e
      · exact e.symm
      · exact e
    · have e := key (c, false)
      cases hp : D.isPositive c <;>
        simpa [arriving, longitudeExponent, outSlot, inSlot, sign, hp] using e

/-- The row of the relation at a visit. -/
def relationRow (w : Fin D.numCrossings × Bool) : Fin D.numCrossings × Bool → ℤ[T;T⁻¹] :=
  D.relationDefect (D.visitColouring K fun v => Pi.single v 1) w

theorem relationRow_eq (w : Fin D.numCrossings × Bool) :
    D.relationRow K w =
      Pi.single w 1 - (T (D.levelStep K w) : ℤ[T;T⁻¹]) • Pi.single (D.nextVisit.symm w) 1 -
        (D.upperCoeff K w * (1 - T (D.knotDegree K w))) • Pi.single (D.upperStart w.1) 1 :=
  D.relationDefect_visitColouring K _ w

/-- The row of a longitude. -/
def longitudeRow (f : D.Component → ℤ) (v : Fin D.numCrossings × Bool) :
    Fin D.numCrossings × Bool → ℤ[T;T⁻¹] :=
  (D.framedLongitude (D.visitColouring K fun u => Pi.single u 1) f v).left.toAdd

theorem sum_relationRow_smul (X : Fin D.numCrossings × Bool → Q)
    (w : Fin D.numCrossings × Bool) :
    ∑ j, D.relationRow K w j • X j = D.relationDefect (D.visitColouring K X) w := by
  rw [relationRow, relationDefect_visitColouring, relationDefect_visitColouring,
    ← Fintype.linearCombination_apply ℤ[T;T⁻¹] X, map_sub, map_sub, map_smul, map_smul]
  simp [Fintype.linearCombination_apply_single]

theorem sum_longitudeRow_smul (f : D.Component → ℤ) (X : Fin D.numCrossings × Bool → Q)
    (v : Fin D.numCrossings × Bool) :
    ∑ j, D.longitudeRow K f v j • X j =
      (D.framedLongitude (D.visitColouring K X) f v).left.toAdd := by
  set L := Fintype.linearCombination ℤ[T;T⁻¹] X
  have hX : L ∘ (fun u => Pi.single u 1) = X := funext fun u => by
    simp [L, Fintype.linearCombination_apply_single]
  rw [← Fintype.linearCombination_apply ℤ[T;T⁻¹] X]
  conv_rhs => rw [← hX, ← D.mapColour_comp_visitColouring K L, ← D.map_framedLongitude]
  rfl

/-- The relations of a diagram cut at one visit `b i` of each component `i`, with the colour there
zero for the components in `S` and the longitude in place of the relation for the others. -/
def surgeredMatrix (f : D.Component → ℤ) (b : D.Component → Fin D.numCrossings × Bool)
    (S : Finset D.Component) :
    Matrix (Fin D.numCrossings × Bool) (Fin D.numCrossings × Bool) ℤ[T;T⁻¹] :=
  Matrix.of fun w =>
    if b (D.componentAt w) ≠ w then D.relationRow K w
    else if D.componentAt w ∈ S then Pi.single w 1 else D.longitudeRow K f w

theorem surgeredMatrix_apply_of_ne (f : D.Component → ℤ)
    (b : D.Component → Fin D.numCrossings × Bool) (S : Finset D.Component)
    {w : Fin D.numCrossings × Bool} (h : b (D.componentAt w) ≠ w) :
    D.surgeredMatrix K f b S w = D.relationRow K w :=
  if_pos h

theorem surgeredMatrix_apply_of_mem (f : D.Component → ℤ)
    (b : D.Component → Fin D.numCrossings × Bool) (S : Finset D.Component)
    {w : Fin D.numCrossings × Bool} (h : b (D.componentAt w) = w) (hS : D.componentAt w ∈ S) :
    D.surgeredMatrix K f b S w = Pi.single w 1 :=
  (if_neg (not_not.2 h)).trans (if_pos hS)

theorem surgeredMatrix_apply_of_notMem (f : D.Component → ℤ)
    (b : D.Component → Fin D.numCrossings × Bool) (S : Finset D.Component)
    {w : Fin D.numCrossings × Bool} (h : b (D.componentAt w) = w) (hS : D.componentAt w ∉ S) :
    D.surgeredMatrix K f b S w = D.longitudeRow K f w :=
  (if_neg (not_not.2 h)).trans (if_neg hS)

end LinkDiagram

end Canon
