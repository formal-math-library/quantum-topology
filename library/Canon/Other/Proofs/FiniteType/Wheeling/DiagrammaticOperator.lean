import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Invariance

/-!
# Diagrammatic differential operators

An open diagram `W` acts on open diagrams by glueing all of its legs to legs of one colour, summed
over all ways of doing so that leave a leg in every component.

## Main definitions

* `Canon.FiniteType.diagrammaticOperator`: the operator `∂_W`.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

variable (R : Type*) [CommRing R] {C C' : Type*} [DecidableEq C]

/-- The ways of choosing, for the legs of `W`, different legs of colour `y` of `D`. -/
abbrev LegTargets (W : JacobiDiagram (Skeleton.circles 0) C')
    (D : JacobiDiagram (Skeleton.circles 0) C) (y : C) : Type :=
  {s : Fin W.numLegs ↪ Fin D.numLegs // ∀ j, D.colour (s j) = y}

open Classical in
/-- The term of a diagrammatic operator for one injection: the glued diagram if every component
keeps a leg, and zero otherwise. -/
def gluingTerm (W : JacobiDiagram (Skeleton.circles 0) C')
    (D : JacobiDiagram (Skeleton.circles 0) C) (s : Fin W.numLegs ↪ Fin D.numLegs) :
    OpenJacobiSpace R C :=
  if h : IsGluingWithLegs W D s then JacobiModule.mk (glueLegs W D s) h.2 else 0

/-- The value of a diagrammatic operator on a diagram. -/
def gluingSum (W : JacobiDiagram (Skeleton.circles 0) C') (y : C)
    (D : JacobiDiagram (Skeleton.circles 0) C) : OpenJacobiSpace R C :=
  ∑ s : LegTargets W D y, gluingTerm R W D s.1

variable {R} {W : JacobiDiagram (Skeleton.circles 0) C'} {y : C}
  {D : JacobiDiagram (Skeleton.circles 0) C}

omit [DecidableEq C] in
theorem gluingTerm_of {s : Fin W.numLegs ↪ Fin D.numLegs} (h : IsGluingWithLegs W D s) :
    gluingTerm R W D s = JacobiModule.mk (glueLegs W D s) h.2 := by
  rw [gluingTerm, dif_pos h]

omit [DecidableEq C] in
theorem gluingTerm_of_not {s : Fin W.numLegs ↪ Fin D.numLegs} (h : ¬IsGluingWithLegs W D s) :
    gluingTerm R W D s = 0 := by
  rw [gluingTerm, dif_neg h]

theorem gluingSum_eq_of_iso {D' : JacobiDiagram (Skeleton.circles 0) C} (e : D.Iso D') :
    gluingSum R W y D = gluingSum R W y D' := by
  let E : LegTargets W D y ≃ LegTargets W D' y :=
    (Equiv.embeddingCongr (Equiv.refl _) e.legEquiv).subtypeEquiv fun s ↦
      forall_congr' fun j ↦ by
        rw [show Equiv.embeddingCongr (Equiv.refl _) e.legEquiv s j = e.legEquiv (s j) from rfl,
          e.colour_comp]
  refine Fintype.sum_equiv E _ _ fun s ↦ ?_
  rw [show (E s).1 = e.transport s.1 from Function.Embedding.ext fun j ↦ rfl]
  by_cases h : IsGluingWithLegs W D s.1
  · rw [gluingTerm_of h, gluingTerm_of ((e.isGluingWithLegs_iff s.1).2 h)]
    exact JacobiModule.mk_eq_of_iso _ _ (e.glueLegs s.1)
  · rw [gluingTerm_of_not h, gluingTerm_of_not (mt (e.isGluingWithLegs_iff s.1).1 h)]

omit [DecidableEq C] in
theorem mk_congr {E E' : JacobiDiagram (Skeleton.circles 0) C} (h : E = E')
    (hE : E.HasNoClosedComponent) :
    (JacobiModule.mk E hE : OpenJacobiSpace R C) = JacobiModule.mk E' (h ▸ hE) := by
  subst h
  rfl

theorem gluingSum_add_flipVertex (D : JacobiDiagram (Skeleton.circles 0) C)
    (w : Fin D.numVertices) :
    gluingSum R W y D + gluingSum R W y (D.flipVertex w) = 0 := by
  change ∑ s : LegTargets W D y, gluingTerm R W D s.1 +
    ∑ s : LegTargets W D y, gluingTerm R W (D.flipVertex w) s.1 = 0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hiff := isGluingWithLegs_flipVertex s.1 w (W := W)
  by_cases h : IsGluingWithLegs W D s.1
  · rw [gluingTerm_of h, gluingTerm_of (hiff.2 h),
      mk_congr (glueLegs_flipVertex s.1 w) (hiff.2 h).2]
    exact JacobiModule.mk_add_mk_flipVertex (D := glueLegs W D s.1)
      (w.natAdd W.numVertices) h.2 _
  · rw [gluingTerm_of_not h, gluingTerm_of_not (mt hiff.1 h), add_zero]

theorem gluingSum_add_ihxCycle (D : JacobiDiagram (Skeleton.circles 0) C)
    {u : Fin D.numVertices} {i : Fin 3} {w : Fin D.numVertices} {j : Fin 3} (huw : u ≠ w)
    (he : D.mate (vertexEnd u i) = vertexEnd w j) :
    gluingSum R W y D + gluingSum R W y (D.rewire (D.ihxCycle u i w j ^ 1)) +
      gluingSum R W y (D.rewire (D.ihxCycle u i w j ^ 2)) = 0 := by
  change ∑ s : LegTargets W D y, gluingTerm R W D s.1 +
    ∑ s : LegTargets W D y, gluingTerm R W (D.rewire (D.ihxCycle u i w j ^ 1)) s.1 +
    ∑ s : LegTargets W D y, gluingTerm R W (D.rewire (D.ihxCycle u i w j ^ 2)) s.1 = 0
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hiff := isGluingWithLegs_ihxCycle_pow s.1 huw he (W := W)
  by_cases h : IsGluingWithLegs W D s.1
  · have heq := glueLegs_ihxCycle_pow s.1 u i w j (W := W)
    rw [gluingTerm_of h, gluingTerm_of ((hiff 1).2 h), gluingTerm_of ((hiff 2).2 h),
      mk_congr ((heq 1).trans (congrArg _ (pow_one _))) ((hiff 1).2 h).2,
      mk_congr ((heq 2).trans (congrArg _ (pow_two _))) ((hiff 2).2 h).2]
    exact JacobiModule.mk_add_mk_ihxCycle (D := glueLegs W D s.1)
      (u := u.natAdd W.numVertices) (i := i) (w := w.natAdd W.numVertices) (j := j)
      (fun h' ↦ huw (Fin.natAdd_injective _ _ h')) (glueLegs_mate_middle s.1 he) h.2 _ _
  · rw [gluingTerm_of_not h, gluingTerm_of_not (mt (hiff 1).1 h),
      gluingTerm_of_not (mt (hiff 2).1 h), add_zero, add_zero]

variable (R)

/-- The diagrammatic differential operator of an open diagram `W`, acting on the legs of colour
`y`: a diagram `D` goes to the sum, over all injections of the legs of `W` into the legs of
colour `y` of `D`, of the diagrams got by glueing each leg to its image, keeping those in which
every component has a leg. So a diagram with fewer legs of that colour than `W` goes to zero, as
does one all whose legs are used up when `W` is not empty.


-/
def diagrammaticOperator (W : JacobiDiagram (Skeleton.circles 0) C') (y : C) :
    OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C :=
  JacobiModule.lift (fun D ↦ gluingSum R W y D.1) fun r hr ↦
    linearCombination_relation_eq_zero isStablePredicate_hasNoClosedComponent
      (fun D ↦ gluingSum R W y D.1) (fun _ _ e ↦ gluingSum_eq_of_iso e)
      (fun D D' w h ↦ by
        simp only [h]
        exact gluingSum_add_flipVertex D.1 w)
      (fun D D₁ D₂ u i w j huw he h₁ h₂ ↦ by
        simp only [h₁, h₂]
        have := gluingSum_add_ihxCycle (R := R) (W := W) (y := y) D.1 huw he
        rwa [pow_one, pow_two] at this) r hr

@[simp]
theorem diagrammaticOperator_mk (D : JacobiDiagram (Skeleton.circles 0) C)
    (h : D.HasNoClosedComponent) :
    diagrammaticOperator R W y (JacobiModule.mk D h) = gluingSum R W y D :=
  JacobiModule.lift_mk _ _ D h

end Canon.FiniteType
