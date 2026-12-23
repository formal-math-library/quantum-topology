/-
The complexes of a tangle diagram and of its mirror image with projectors on the arcs are dual.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedEquiv
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness
import Canon.Lemmas.BarNatan.MovieLocal
import Canon.Models.FurtherTheory.CobordismDual.Crossing
import Canon.Lemmas.Homology.SummandPart

/-!
# The dual of the complex of a tangle diagram with projectors

With projectors on its arcs a tangle diagram has a complex with falling differentials, in which the
projectors are Cooper and Krushkal's, and one with rising differentials, in which they are
Rozansky's, the duals of theirs.  The two are linked: the complex of a diagram with rising
differentials is the dual of the complex of its mirror image with falling ones.

## Main definitions

* `FurtherTheory.CobordismDual.projectorComplex`: the complex with projectors on the arcs.

## Main results

* `FurtherTheory.CobordismDual.nonempty_homotopyEquiv_dualComplex_mirror`: this equivalence.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan CategoryTheory

variable {R : Type} [CommRing R] {k : ℕ} {c : ComplexShape ℤ}

/-- The dual of a moved complex is the dual, moved as far in degree and back in its shifts. -/
theorem nonempty_dualComplex_shiftedComplex_iso (s a : ℤ) (hc : StepsByOne c)
    (hc' : StepsByOne c.symm) (K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c) :
    Nonempty (dualComplex (shiftedComplex (ShiftedDotted.shiftBy R k s) a hc K) ≅
      shiftedComplex (ShiftedDotted.shiftBy R k (-s)) a hc' (dualComplex K)) := by
  have h : ∀ X : ShiftedDotted R k, dualObj ((ShiftedDotted.shiftBy R k s).obj X) =
      (ShiftedDotted.shiftBy R k (-s)).obj (dualObj X) := fun X =>
    ShiftedDotted.eq_of_obj_eq rfl (neg_add X.obj.shift s)
  exact ⟨HomologicalComplex.isoOfSummandEquiv (fun _ => Equiv.refl _) (fun p x => eqToIso (h _))
    fun p q _ x y => ShiftedDotted.eqToHom_square (h _) (h _) _ _ HEq.rfl⟩

/-- The dual of the dual of a complex is the complex. -/
theorem nonempty_dualComplex_dualComplex_iso
    (K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c) :
    Nonempty (dualComplex (dualComplex K) ≅ K) := by
  have h : ∀ X : ShiftedDotted R k, dualObj (dualObj X) = X := fun X =>
    ShiftedDotted.eq_of_obj_eq rfl (neg_neg _)
  exact ⟨HomologicalComplex.isoOfSummandEquiv (fun _ => Equiv.refl _) (fun p x => eqToIso (h _))
    fun p q _ x y => ShiftedDotted.eqToHom_square (h _) (h _) _ _
      (heq_of_eq (dualHom_dualHom (K.d p q x y).hom))⟩

/-- A complex moved twice is moved by the sums. -/
theorem nonempty_shiftedComplex_shiftedComplex_iso (s t a b : ℤ) (hc : StepsByOne c)
    (K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c) :
    Nonempty (shiftedComplex (ShiftedDotted.shiftBy R k s) a hc
        (shiftedComplex (ShiftedDotted.shiftBy R k t) b hc K) ≅
      shiftedComplex (ShiftedDotted.shiftBy R k (t + s)) (a + b) hc K) := by
  let Φ := ShiftedDotted.shiftBy R k t
  let Ψ := ShiftedDotted.shiftBy R k s
  have := additive_mapMat Ψ
  let e : shiftedComplex Ψ a hc (shiftedComplex Φ b hc K) ≅
      (Ψ.mapMat_.mapHomologicalComplex c).obj (shiftedComplex Φ (a + b) hc K) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun p => (Φ.mapMat_ ⋙ Ψ.mapMat_).mapIso (K.XIsoOfEq (sub_sub p a b)))
      fun p q _ => ((Φ.mapMat_ ⋙ Ψ.mapMat_).map_comp _ _).symm.trans
        ((congrArg (Φ.mapMat_ ⋙ Ψ.mapMat_).map (show (K.XIsoOfEq (sub_sub p a b)).hom ≫
          K.d (p - (a + b)) (q - (a + b)) = K.d (p - a - b) (q - a - b) ≫
            (K.XIsoOfEq (sub_sub q a b)).hom by simp)).trans
          ((Φ.mapMat_ ⋙ Ψ.mapMat_).map_comp _ _))
  exact ⟨e ≪≫ mapShiftedComplexIso (shiftByAddIso R k t s) (a + b) hc K⟩

/-- The dual of the projector with falling differentials is the projector with rising ones. -/
theorem nonempty_homotopyEquiv_dualComplex_categorifiedProjector (hc : StepsByOne c)
    (hc' : StepsByOne c.symm) (n : ℕ) :
    Nonempty (HomotopyEquiv (dualComplex (categorifiedProjector R hc n))
      (categorifiedProjector R hc' n)) :=
  (isCategorifiedProjector_dualComplex hc'
    (isCategorifiedProjector_categorifiedProjector R hc n)).nonempty_homotopyEquiv
      (isCategorifiedProjector_categorifiedProjector R hc' n)

variable {s : List Bool} (T : OrientedTangleDiagram s)

/-- The mirror image of a diagram: every crossing is changed. -/
abbrev mirror : OrientedTangleDiagram s := { T with oddOver := fun i => !T.oddOver i }

/-- The signs of the crossings of the mirror image are the opposite ones. -/
theorem sign_mirror (i : Fin T.numCrossings) : (mirror T).sign i = -T.sign i := by
  have h : ∀ a b o : Bool, (if ((a == b) != !o) = true then (1 : ℤ) else -1) =
      -(if ((a == b) != o) = true then (1 : ℤ) else -1) := by decide
  exact h _ _ _

/-- The positive crossings of the mirror image are the negative ones of the diagram. -/
theorem numPositive_mirror : (mirror T).numPositive = T.numNegative := by
  change (Finset.univ.filter fun i : Fin T.numCrossings => (mirror T).sign i = 1).card = _
  simp only [sign_mirror, neg_eq_iff_eq_neg]
  rfl

/-- The negative crossings of the mirror image are the positive ones of the diagram. -/
theorem numNegative_mirror : (mirror T).numNegative = T.numPositive := by
  change (Finset.univ.filter fun i : Fin T.numCrossings => (mirror T).sign i = -1).card = _
  simp only [sign_mirror, neg_inj]
  rfl

/-- How far the dual of a hole of the mirror image is moved. -/
def holeShift (m : ℕ) : Fin T.numCrossings ⊕ₗ T.ArcBox → ℤ
  | Sum.inl _ => -(m * m)
  | Sum.inr _ => 0

/-- All holes together move the dual by `m * m` for every crossing. -/
theorem sum_holeShift (m : ℕ) : ∑ x, holeShift T m x = -(m * m * T.numCrossings) := by
  rw [← (toLex : Fin T.numCrossings ⊕ T.ArcBox ≃ _).sum_comp, Fintype.sum_sum_type]
  change ∑ _i : Fin T.numCrossings, (-(m * m) : ℤ) + ∑ _j : T.ArcBox, (0 : ℤ) = _
  simp [mul_comm]

variable (R) in
/-- What is put into the holes of the mirror image has as its dual what is put into the holes of the
diagram, moved. -/
theorem nonempty_homotopyEquiv_dualComplex_colouredHoles
    (hd : StepsByOne (ComplexShape.down ℤ)) (hu : StepsByOne (ComplexShape.up ℤ)) (m : ℕ)
    (x : Fin T.numCrossings ⊕ₗ T.ArcBox) :
    Nonempty (HomotopyEquiv
      (dualComplex ((mirror T).colouredHoles R m (fun ov => readAlong hd (cabledCrossing R m ov))
        (categorifiedProjector R hd m) x) :
          CochainComplex (Mat_ (ShiftedDotted R (T.colouredSizes m x))) ℤ)
      (shiftedComplex (ShiftedDotted.shiftBy R (T.colouredSizes m x) (holeShift T m x))
        (holeShift T m x) hu
        (T.colouredHoles R m (cabledCrossing R m) (categorifiedProjector R hu m) x))) := by
  rcases x with i | j
  · obtain ⟨e⟩ := nonempty_dualComplex_readAlong_cabledCrossing_iso (R := R) hd m (T.oddOver i)
    exact ⟨HomotopyEquiv.ofIso e⟩
  · obtain ⟨e⟩ := nonempty_homotopyEquiv_dualComplex_categorifiedProjector (R := R) hd hu m
    obtain ⟨z⟩ := nonempty_shiftedComplex_zero (m + m) hu (categorifiedProjector R hu m)
    exact ⟨e.trans (HomotopyEquiv.ofIso z.symm)⟩

/-- The complex of the cable of a tangle diagram with the projector on every arc, with differentials
of either direction. -/
noncomputable abbrev projectorComplex (R : Type) [CommRing R] {s : List Bool}
    (T : OrientedTangleDiagram s) (m : ℕ) {c : ComplexShape ℤ} (hc : StepsByOne c) :
    HomologicalComplex (Mat_ (ShiftedDotted R (s.length * m))) c :=
  T.boxedTangleComplexAlong R m hc (categorifiedProjector R hc m)
    (boundedAbove_categorifiedProjector R hc m)

/-- The complex with rising differentials is the dual of the complex of the mirror image with falling
ones. -/
theorem nonempty_homotopyEquiv_dualComplex_mirror_down (hd : StepsByOne (ComplexShape.down ℤ))
    (hu : StepsByOne (ComplexShape.up ℤ)) (m : ℕ) :
    Nonempty (HomotopyEquiv (projectorComplex R T m hu)
      (dualComplex (projectorComplex R (mirror T) m hd))) := by
  let D := T.colouredArcs m
  have hD := T.isDrawable_colouredArcs m
  have hF := ArcDiagram.isSlotAdditive_shiftedDotOp R D hD
  let Ω := T.colouredHoles R m (cabledCrossing R m) (categorifiedProjector R hu m)
  have hΩ : ∀ x, boundedAbove (Ω x) := T.boundedAbove_colouredHoles R m _ _
    (boundedAbove_cabledCrossing R m) (boundedAbove_categorifiedProjector R hu m)
  let Ω' := (mirror T).colouredHoles R m (fun ov => readAlong hd (cabledCrossing R m ov))
    (categorifiedProjector R hd m)
  have hΩ' : ∀ x, boundedAbove (Ω' x) := (mirror T).boundedAbove_colouredHoles R m _ _
    (boundedAbove_readAlong_cabledCrossing R hd m) (boundedAbove_categorifiedProjector R hd m)
  let σ := holeShift T m
  let B := D.aboveComplexOp hD hu Ω hΩ
  let B' := D.aboveComplexOp hD hd Ω' hΩ'
  obtain ⟨e₂⟩ := nonempty_dualComplex_aboveComplexOp_iso D hD hd hu Ω' hΩ'
  obtain ⟨e₃⟩ := nonempty_homotopyEquiv_boundedAboveOperation
    (fun x => boundedAbove_dualComplex (hΩ' x))
    (fun x => boundedAbove_shiftedComplex (ShiftedDotted.shiftBy R _ (σ x)) (σ x) hu (hΩ x)) hF hu
    (nonempty_homotopyEquiv_dualComplex_colouredHoles R T hd hu m)
  obtain ⟨e₄⟩ := nonempty_boundedAboveOperation_shift
    (fun x => ShiftedDotted.shiftBy R (T.colouredSizes m x) (σ x))
    (ShiftedDotted.shiftBy R (s.length * m) (∑ x, σ x)) (D.shiftedDotOpShiftIso hD σ) hF hF hu σ
    Ω hΩ
  have e : HomotopyEquiv (dualComplex B' : CochainComplex _ ℤ)
      (shiftedComplex (ShiftedDotted.shiftBy R (s.length * m) (∑ x, σ x)) (∑ x, σ x) hu B) :=
    (HomotopyEquiv.ofIso e₂.symm).trans (e₃.trans (HomotopyEquiv.ofIso e₄))
  let s₀ : ℤ := (m * m : ℤ) * ((mirror T).numPositive - 2 * (mirror T).numNegative)
  let a₀ : ℤ := (ComplexShape.down ℤ).next 0 * -((m * m : ℤ) * (mirror T).numNegative)
  obtain ⟨e₁⟩ := nonempty_dualComplex_shiftedComplex_iso s₀ a₀ hd hu B'
  obtain ⟨e₅⟩ := nonempty_homotopyEquiv_shiftedComplex
    (ShiftedDotted.shiftBy R (s.length * m) (-s₀)) a₀ hu ⟨e⟩
  obtain ⟨e₆⟩ := nonempty_shiftedComplex_shiftedComplex_iso (-s₀) (∑ x, σ x) a₀ (∑ x, σ x) hu B
  have hσ : ∑ x, σ x = -(m * m * (T.numPositive + T.numNegative : ℤ)) :=
    (sum_holeShift T m).trans (by rw [← T.numPositive_add_numNegative, Nat.cast_add])
  have hs : ∑ x, σ x + -s₀ = (m * m : ℤ) * (T.numPositive - 2 * T.numNegative) := by
    rw [hσ, show s₀ = (m * m : ℤ) * (T.numNegative - 2 * T.numPositive) by
      rw [← numPositive_mirror T, ← numNegative_mirror T]]
    ring
  have ha : a₀ + ∑ x, σ x = -((m * m : ℤ) * T.numNegative) := by
    rw [hσ, show a₀ = (m * m : ℤ) * T.numPositive by
      rw [← numNegative_mirror T]
      simp [a₀]]
    ring
  rw [hs, ha] at e₆
  rw [projectorComplex, T.boxedTangleComplexAlong_up]
  exact ⟨((HomotopyEquiv.ofIso e₁).trans (e₅.trans (HomotopyEquiv.ofIso e₆))).symm⟩

/-- **The complex of a diagram with projectors is the dual of that of its mirror image** with
differentials of the other direction. -/
theorem nonempty_homotopyEquiv_dualComplex_mirror (hc : StepsByOne c) (hc' : StepsByOne c.symm)
    (m : ℕ) : Nonempty (HomotopyEquiv (projectorComplex R T m hc')
      (dualComplex (projectorComplex R (mirror T) m hc))) := by
  rcases hc with rfl | rfl
  · obtain ⟨e⟩ := nonempty_homotopyEquiv_dualComplex_mirror_down (R := R) (mirror T) hc'
      (Or.inl rfl) m
    have hT : mirror (mirror T) = T :=
      congrArg (fun o => ({ T with oddOver := o } : OrientedTangleDiagram s))
        (funext fun i => Bool.not_not (T.oddOver i))
    rw [hT] at e
    obtain ⟨d⟩ := nonempty_dualComplex_dualComplex_iso (projectorComplex R T m hc')
    exact ⟨(HomotopyEquiv.ofIso d.symm).trans (dualHomotopyEquiv e)⟩
  · exact nonempty_homotopyEquiv_dualComplex_mirror_down T (Or.inr rfl) hc' m

end CobordismDual

end FurtherTheory
