/-
The circles of a state in the variables of the designed grid, over the field with two elements.
-/
import Canon.Lemmas.Dowlin.DesignedCircles
import Canon.Lemmas.Dowlin.CircleAlgebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The kernel of the designed grid in the algebra of the circles, modulo two

Over the field with two elements the variable of a column goes to the variable of the circle of
its arc, without a sign.  Following columns generate the kernel together with the differences of
the squares, as the circles are the classes of following columns
(`FarTopology.KH.comap_squareIdeal_le_of_joins`).

## Main results

* `FarTopology.KH.circleHom`, `FarTopology.KH.circleHom_surjective`.
* `FarTopology.KH.comap_squareIdeal_le_of_joins`.
* `FarTopology.KH.circleHom_outside`, `FarTopology.KH.circleHom_oriented`,
  `FarTopology.KH.circleHom_incoming`, `FarTopology.KH.circleHom_outgoing`.
-/

open MvPolynomial Function Relation Grid Grid.BraidGrid Dowlin

noncomputable section

namespace FarTopology.KH

variable {m : ℕ} (w v : List (Fin (m - 1) × Bool))

/-- The variables of the columns in the variables of the circles of a state, modulo two. -/
def circleHom (s : (Braid.closureDiagram v).State) :
    MvPolynomial (Fin (size w)) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial ((Braid.closureDiagram v).Circle s) (ZMod 2) :=
  rename fun i => (Braid.closureDiagram v).circleOf s (colArc w v i)

/-- The image of the variable of a column. -/
theorem circleHom_X (s : (Braid.closureDiagram v).State) (i : Fin (size w)) :
    circleHom w v s (X i) = X ((Braid.closureDiagram v).circleOf s (colArc w v i)) :=
  rename_X _ _

/-- The variables go to linear forms. -/
theorem isHomogeneous_circleHom_X (s : (Braid.closureDiagram v).State) (i : Fin (size w)) :
    (circleHom w v s (X i)).IsHomogeneous 1 := by
  rw [circleHom_X]
  exact isHomogeneous_X _ _

/-- Every polynomial in the circles comes from the columns. -/
theorem circleHom_surjective (hv : v.length = w.length)
    (s : (Braid.closureDiagram v).State) : Surjective (circleHom w v s) :=
  rename_surjective _
    (((Braid.closureDiagram v).circleOf_surjective s).comp (colArc_surjective w v hv))

variable (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)
  (s : (Braid.closureDiagram v).State)

include hpos

/-- **The kernel in terms of following columns.**  An ideal containing the sums of the two
columns across the rows outside the blocks, across the oriented blocks and at both ends of the
others, and the differences of the squares, contains the preimage of the ideal of the squares. -/
theorem comap_squareIdeal_le_of_joins {I : Ideal (MvPolynomial (Fin (size w)) (ZMod 2))}
    (hout : ∀ a c, (∀ t, c ≠ colW w t ∧ c ≠ colE w t) →
      (diagram w (crossings w)).O a = (diagram w (crossings w)).X c → X a + X c ∈ I)
    (hor : ∀ t e, smoothingChoice w v hv s t = true →
      X (colIdx w (.step t (side w t (!(sgn w t ^^ e))))) + X (colIdx w (.exit t e)) ∈ I)
    (hin : ∀ t, smoothingChoice w v hv s t = false →
      X (colIdx w (.step t (lo w t))) + X (colIdx w (.step t (hi w t))) ∈ I)
    (hgo : ∀ t, smoothingChoice w v hv s t = false → X (colW w t) + X (colE w t) ∈ I)
    (hsq : ∀ a c : Fin (size w), X a ^ 2 - X c ^ 2 ∈ I) :
    (squareIdeal (ZMod 2) ((Braid.closureDiagram v).Circle s)).comap (circleHom w v s) ≤ I := by
  set q := Ideal.Quotient.mk I
  have hjoin : ∀ a c, (diagram w (crossings w)).SmoothingJoin (colW w) (colE w)
      (smoothingChoice w v hv s) a c → q (X a) = q (X c) := by
    intro a c h
    refine Ideal.Quotient.eq.2 ?_
    rw [CharTwo.sub_eq_add]
    cases h with
    | outside hc h => exact hout a c hc h
    | @orientedW t a hr h =>
      obtain rfl := eq_colO_rowX w h
      rw [colE, (colIdx w).symm_apply_apply, colO_rowX_exit, colW]
      simpa using hor t false hr
    | @orientedE t a hr h =>
      obtain rfl := eq_colO_rowX w h
      rw [colW, (colIdx w).symm_apply_apply, colO_rowX_exit, colE]
      simpa using hor t true hr
    | @incoming t a b hr ha hb =>
      obtain rfl := eq_colO_rowX w ha
      obtain rfl := eq_colO_rowX w hb
      simp only [colE, colW, OrderIso.symm_apply_apply, colO_rowX_exit]
      have h := hin t hr
      cases sgn w t <;> simp [side] at h ⊢ <;> first | exact h | (rw [add_comm]; exact h)
    | @outgoing t hr => exact hgo t hr
  have hgen : ∀ a c, EqvGen ((diagram w (crossings w)).SmoothingJoin (colW w) (colE w)
      (smoothingChoice w v hv s)) a c → q (X a) = q (X c) := by
    intro a c h
    induction h with
    | rel a c h => exact hjoin a c h
    | refl a => rfl
    | symm a c _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  choose rep hrep using fun p => ((Braid.closureDiagram v).circleOf_surjective s).comp
    (colArc_surjective w v hv) p
  let θ : MvPolynomial ((Braid.closureDiagram v).Circle s) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial (Fin (size w)) (ZMod 2) := rename rep
  have hθ : (Ideal.Quotient.mkₐ (ZMod 2) I).comp (θ.comp (circleHom w v s)) =
      Ideal.Quotient.mkₐ (ZMod 2) I := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, circleHom_X, show θ (X _) = _ from rename_X _ _]
    exact hgen _ _ ((eqvGen_smoothingJoin_iff w v hv hpos s _ _).2 (hrep _))
  have hθI : squareIdeal (ZMod 2) ((Braid.closureDiagram v).Circle s) ≤ I.comap θ := by
    rw [squareIdeal, Ideal.span_le]
    rintro _ ⟨⟨p, p'⟩, rfl⟩
    simpa [θ] using hsq (rep p) (rep p')
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h := AlgHom.congr_fun hθ x
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  rw [← h, Ideal.Quotient.eq_zero_iff_mem]
  exact hθI hx

variable {s}

/-- Columns following one another in the smoothing go to one circle. -/
theorem circleHom_join {a c : Fin (size w)}
    (h : (diagram w (crossings w)).SmoothingJoin (colW w) (colE w)
      (smoothingChoice w v hv s) a c) :
    circleHom w v s (X a) = circleHom w v s (X c) := by
  rw [circleHom_X, circleHom_X, circleOf_colArc_of_smoothingJoin w v hv hpos h]

include hv in
/-- Outside the blocks following columns have the same image. -/
theorem circleHom_outside {a c : Fin (size w)} (hc : ∀ t, c ≠ colW w t ∧ c ≠ colE w t)
    (h : (diagram w (crossings w)).O a = (diagram w (crossings w)).X c) :
    circleHom w v s (X a) = circleHom w v s (X c) :=
  circleHom_join w v hv hpos (.outside hc h)

/-- At a block that respects the orientation a strand coming in and the one leaving at its
position have the same image. -/
theorem circleHom_oriented {t : Fin w.length} (hr : smoothingChoice w v hv s t = true)
    (e : Bool) :
    circleHom w v s (X (colIdx w (.step t (side w t (!(sgn w t ^^ e)))))) =
      circleHom w v s (X (colIdx w (.exit t e))) := by
  have hO : (diagram w (crossings w)).O (colIdx w (.step t (side w t (!(sgn w t ^^ e))))) =
      (diagram w (crossings w)).X (colIdx w (.exit t !e)) := by
    rw [diagram_O, diagram_X]
    refine congrArg (rowIdx w) ((rowO_colO w (.block t (!(sgn w t ^^ e)))).trans ?_)
    simp only [rowX, crossings]
    cases sgn w t <;> cases e <;> rfl
  refine circleHom_join w v hv hpos ?_
  cases e
  · exact .orientedW hr hO
  · exact .orientedE hr hO

/-- At a block against the orientation the two strands coming in have the same image. -/
theorem circleHom_incoming {t : Fin w.length} (hr : smoothingChoice w v hv s t = false) :
    circleHom w v s (X (colIdx w (.step t (lo w t)))) =
      circleHom w v s (X (colIdx w (.step t (hi w t)))) := by
  have hO : ∀ e, (diagram w (crossings w)).O (colIdx w (.step t (side w t (sgn w t ^^ e)))) =
      (diagram w (crossings w)).X (colIdx w (.exit t e)) := fun e => by
    rw [diagram_O, diagram_X]
    refine congrArg (rowIdx w) ((rowO_colO w (.block t (sgn w t ^^ e))).trans ?_)
    simp [rowX, crossings]
  have h := circleHom_join w v hv hpos (s := s) (.incoming hr (hO false) (hO true))
  cases hb : sgn w t <;> simp [hb, side] at h ⊢ <;> first | exact h | exact h.symm

/-- At a block against the orientation the two strands going out have the same image. -/
theorem circleHom_outgoing {t : Fin w.length} (hr : smoothingChoice w v hv s t = false) :
    circleHom w v s (X (colW w t)) = circleHom w v s (X (colE w t)) :=
  circleHom_join w v hv hpos (.outgoing hr)

end FarTopology.KH

end
