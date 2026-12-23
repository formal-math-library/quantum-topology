import Canon.Other.Proofs.FiniteType.Jacobi.Product
import Canon.Other.Proofs.FiniteType.Wheeling.DiagrammaticOperator
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Invariance
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.OpenPresentation

/-!
# Diagrammatic operators on different colours

Diagrammatic operators on different colours commute, and an operator on a colour commutes with the
disjoint union by a diagram that has no legs of that colour: in both cases the two results are
presented by the same points, arcs and glueings.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

set_option synthInstance.maxSize 512

variable {R : Type*} [CommRing R] {C C₁ C₂ : Type*}

namespace JacobiDiagram

/-- The exchange of the first two of three sets of points. -/
def swapFirst {α β γ : Type*} : α ⊕ (β ⊕ γ) ≃ β ⊕ (α ⊕ γ) where
  toFun := Sum.elim (fun a ↦ .inr (.inl a)) (Sum.map id Sum.inr)
  invFun := Sum.elim (fun b ↦ .inr (.inl b)) (Sum.map id Sum.inr)
  left_inv x := by rcases x with x | x | x <;> rfl
  right_inv x := by rcases x with x | x | x <;> rfl

/-- Exchanging the first two summands twice changes nothing. -/
theorem swapFirst_swapFirst {α β γ : Type*} (x : α ⊕ (β ⊕ γ)) :
    swapFirst (swapFirst x) = x := by
  rcases x with x | x | x <;> rfl

/-- A gluing of legs moves the legs of `W` and their images only. -/
theorem eq_legEnd_of_gluing_ne {W : JacobiDiagram (Skeleton.circles 0) C₁} {X : Skeleton}
    {D : JacobiDiagram X C} {s : Fin W.numLegs ↪ Fin D.numLegs} {x : W.Ends ⊕ D.Ends}
    (h : gluing W D s x ≠ x) : ∃ j, x = .inl (legEnd j) ∨ x = .inr (legEnd (s j)) := by
  rcases x with (⟨w, i⟩ | p | j) | (⟨w, i⟩ | p | b)
  · exact absurd rfl h
  · exact absurd rfl h
  · exact ⟨j, Or.inl rfl⟩
  · exact absurd rfl h
  · exact absurd rfl h
  · by_cases hb : b ∈ Set.range s
    · obtain ⟨j, rfl⟩ := hb
      exact ⟨j, Or.inr rfl⟩
    · simp [gluing_apply, gluingMap, hb, legEnd] at h

/-- A gluing joins a glued leg to its target. -/
theorem gluing_legEnd {W : JacobiDiagram (Skeleton.circles 0) C₁} {X : Skeleton}
    {D : JacobiDiagram X C} (s : Fin W.numLegs ↪ Fin D.numLegs) (j : Fin W.numLegs) :
    gluing W D s (.inl (legEnd j)) = .inr (legEnd (s j)) := rfl

/-- A gluing joins a target to its glued leg. -/
theorem gluing_legEnd_apply {W : JacobiDiagram (Skeleton.circles 0) C₁} {X : Skeleton}
    {D : JacobiDiagram X C} (s : Fin W.numLegs ↪ Fin D.numLegs) (j : Fin W.numLegs) :
    gluing W D s (.inr (legEnd (s j))) = .inl (legEnd j) :=
  (congrArg (gluing W D s) (gluing_legEnd s j).symm).trans (gluing_involutive W D s _)

variable {W₁ : JacobiDiagram (Skeleton.circles 0) C₁} {W₂ : JacobiDiagram (Skeleton.circles 0) C₂}
  {D : JacobiDiagram (Skeleton.circles 0) C} (s : Fin W₁.numLegs ↪ Fin D.numLegs)
  (t : Fin W₂.numLegs ↪ Fin D.numLegs) (h : ∀ j, t j ∉ Set.range s)

/-- Free legs of `D` as legs of the diagram glued along `s`. -/
def liftTarget : Fin W₂.numLegs ↪ Fin (glueLegs W₁ D s).numLegs :=
  ⟨fun j ↦ ((freeLegs W₁ D s).orderIsoOfFin rfl).symm
      ⟨t j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h j⟩⟩,
    fun _ _ e ↦ t.injective (congrArg Subtype.val
      (((freeLegs W₁ D s).orderIsoOfFin rfl).symm.injective e))⟩

/-- A lifted target is the free leg in that place. -/
theorem orderIsoOfFin_liftTarget (j : Fin W₂.numLegs) :
    (((freeLegs W₁ D s).orderIsoOfFin rfl) (liftTarget s t h j) : Fin D.numLegs) = t j :=
  congrArg Subtype.val (((freeLegs W₁ D s).orderIsoOfFin rfl).apply_symm_apply _)

/-- A lifted target keeps its colour. -/
theorem colour_liftTarget (j : Fin W₂.numLegs) :
    (glueLegs W₁ D s).colour (liftTarget s t h j) = D.colour (t j) :=
  congrArg D.colour (orderIsoOfFin_liftTarget s t h j)

/-- A lifted target is a free end. -/
theorem freeEnds_liftTarget (j : Fin W₂.numLegs) :
    (freeEnds W₁ D s (legEnd (liftTarget s t h j)) : W₁.Ends ⊕ D.Ends) = .inr (legEnd (t j)) :=
  congrArg (fun b ↦ (Sum.inr (legEnd b) : W₁.Ends ⊕ D.Ends)) (orderIsoOfFin_liftTarget s t h j)

/-- Both glueings at once, when legs glued along `t` are added to those glued along `s`. -/
def doubleGluing : Equiv.Perm (W₂.Ends ⊕ (W₁.Ends ⊕ D.Ends)) :=
  stageGluing (arcs_involutive W₁ D) (gluing_involutive W₁ D s) (liftTarget s t h)
    (presents_glueLegs s)

/-- The double gluing is an involution. -/
theorem doubleGluing_involutive : Function.Involutive (doubleGluing s t h) :=
  stageGluing_involutive _ _ _ _

/-- The double gluing on the glued legs of the outer diagram. -/
theorem doubleGluing_inl (j : Fin W₂.numLegs) :
    doubleGluing s t h (.inl (legEnd j)) = .inr (.inr (legEnd (t j))) :=
  (stageGluing_map _ _ _ _ (.inl (legEnd j))).trans
    (congrArg Sum.inr (freeEnds_liftTarget s t h j))

/-- The double gluing on the glued legs of the inner diagram. -/
theorem doubleGluing_inr (j : Fin W₁.numLegs) :
    doubleGluing s t h (.inr (.inl (legEnd j))) = .inr (.inr (legEnd (s j))) := by
  refine (stageGluing_inr _ _ _ _ ?_).trans (congrArg Sum.inr (gluing_legEnd s j))
  rw [gluing_legEnd]
  simp

/-- The glued points of two glueings at once. -/
theorem eq_legEnd_of_doubleGluing_ne {x : W₂.Ends ⊕ (W₁.Ends ⊕ D.Ends)}
    (hx : doubleGluing s t h x ≠ x) :
    (∃ j, x = .inl (legEnd j) ∨ x = .inr (.inr (legEnd (t j)))) ∨
      ∃ j, x = .inr (.inl (legEnd j)) ∨ x = .inr (.inr (legEnd (s j))) := by
  rcases x with x | x
  · have hg : gluing W₂ (glueLegs W₁ D s) (liftTarget s t h) (.inl x) ≠ .inl x := fun e ↦
      hx ((stageGluing_map _ _ _ _ (.inl x)).trans (congrArg _ e))
    obtain ⟨j, e | e⟩ := eq_legEnd_of_gluing_ne hg
    · exact Or.inl ⟨j, Or.inl (congrArg Sum.inl (Sum.inl_injective e))⟩
    · simp at e
  · by_cases hx' : gluing W₁ D s x = x
    · obtain ⟨a, ha⟩ := (presents_glueLegs s).exists_end x hx'
      subst ha
      have hg : gluing W₂ (glueLegs W₁ D s) (liftTarget s t h) (.inr a) ≠ .inr a := fun e ↦
        hx ((stageGluing_map _ _ _ _ (.inr a)).trans (congrArg _ e))
      obtain ⟨j, e | e⟩ := eq_legEnd_of_gluing_ne hg
      · simp at e
      · obtain rfl := Sum.inr_injective e
        exact Or.inl ⟨j, Or.inr (congrArg Sum.inr (freeEnds_liftTarget s t h j))⟩
    · obtain ⟨j, rfl | rfl⟩ := eq_legEnd_of_gluing_ne hx'
      · exact Or.inr ⟨j, Or.inl rfl⟩
      · exact Or.inr ⟨j, Or.inr rfl⟩

variable (h' : ∀ j, s j ∉ Set.range t)

/-- Where the double gluing moves an end, both orders of gluing agree. -/
theorem doubleGluing_swap_of_ne {x : W₂.Ends ⊕ (W₁.Ends ⊕ D.Ends)}
    (hx : doubleGluing s t h x ≠ x) :
    doubleGluing t s h' (swapFirst x) = swapFirst (doubleGluing s t h x) := by
  rcases eq_legEnd_of_doubleGluing_ne s t h hx with ⟨j, rfl | rfl⟩ | ⟨j, rfl | rfl⟩
  · rw [doubleGluing_inl]
    exact doubleGluing_inr t s h' j
  · rw [← doubleGluing_inl s t h j, doubleGluing_involutive s t h, doubleGluing_inl]
    exact (congrArg (doubleGluing t s h') (doubleGluing_inr t s h' j).symm).trans
      (doubleGluing_involutive t s h' _)
  · rw [doubleGluing_inr]
    exact doubleGluing_inl t s h' j
  · rw [← doubleGluing_inr s t h j, doubleGluing_involutive s t h, doubleGluing_inr]
    exact (congrArg (doubleGluing t s h') (doubleGluing_inl t s h' j).symm).trans
      (doubleGluing_involutive t s h' _)

/-- The two orders of glueing give one glueing of the points. -/
theorem doubleGluing_swap (x : W₂.Ends ⊕ (W₁.Ends ⊕ D.Ends)) :
    swapFirst (doubleGluing s t h x) = doubleGluing t s h' (swapFirst x) := by
  by_cases hx : doubleGluing s t h x = x
  · rw [hx]
    by_contra e
    have := doubleGluing_swap_of_ne t s h' h (Ne.symm e)
    rw [swapFirst_swapFirst, hx] at this
    exact e ((congrArg swapFirst this).trans (swapFirst_swapFirst _))
  · exact (doubleGluing_swap_of_ne s t h h' hx).symm

/-- The edges of three diagrams do not depend on their order. -/
theorem arcs_swapFirst (x : W₂.Ends ⊕ (W₁.Ends ⊕ D.Ends)) :
    swapFirst (stageArcs W₂ (arcs W₁ D) x) = stageArcs W₁ (arcs W₂ D) (swapFirst x) := by
  rcases x with x | x | x <;> rfl

/-- Lying at one vertex does not depend on the order of three diagrams. -/
theorem liftRel_swapFirst (x y : W₂.Ends ⊕ (W₁.Ends ⊕ D.Ends)) :
    Sum.LiftRel W₁.SameVertex (pairVertex W₂ D) (swapFirst x) (swapFirst y) ↔
      Sum.LiftRel W₂.SameVertex (pairVertex W₁ D) x y := by
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp [swapFirst, pairVertex]

/-- Being on the boundary does not depend on the order of three diagrams. -/
theorem elim_swapFirst (x : W₂.Ends ⊕ (W₁.Ends ⊕ D.Ends)) :
    Sum.elim W₁.IsBoundary (pairBoundary W₂ D) (swapFirst x) ↔
      Sum.elim W₂.IsBoundary (pairBoundary W₁ D) x := by
  rcases x with x | x | x <;> exact Iff.rfl

include h h' in
/-- Keeping a leg in every component does not depend on the order of two glueings. -/
theorem isGluingWithLegs_swap :
    IsGluingWithLegs W₁ D s ∧ IsGluingWithLegs W₂ (glueLegs W₁ D s) (liftTarget s t h) ↔
      IsGluingWithLegs W₂ D t ∧ IsGluingWithLegs W₁ (glueLegs W₂ D t) (liftTarget t s h') := by
  rw [isGluingWithLegs_iff (W := W₁) s, isGluingWithLegs_iff (W := W₂) t,
    ← glueReachesBoundary_stage _ _ (liftTarget s t h) (presents_glueLegs s) (arcs_ne W₁ D),
    ← glueReachesBoundary_stage _ _ (liftTarget t s h') (presents_glueLegs t) (arcs_ne W₂ D)]
  exact glueReachesBoundary_congr swapFirst arcs_swapFirst (doubleGluing_swap s t h h')
    liftRel_swapFirst elim_swapFirst

/-- A free end keeps its colour. -/
theorem endColour_freeEnds (j : Fin (glueLegs W₂ (glueLegs W₁ D s) (liftTarget s t h)).numLegs) :
    Sum.elim (fun _ ↦ none) (Sum.elim (fun _ ↦ none) D.endColour)
        (Sum.map id (fun a ↦ (freeEnds W₁ D s a : W₁.Ends ⊕ D.Ends))
          (freeEnds W₂ (glueLegs W₁ D s) (liftTarget s t h) (legEnd j) :
            W₂.Ends ⊕ (glueLegs W₁ D s).Ends)) =
      some ((glueLegs W₂ (glueLegs W₁ D s) (liftTarget s t h)).colour j) := rfl

/-- The vertices of three diagrams in two orders. -/
def swapVertices (n₂ n₁ n : ℕ) : Fin (n₂ + (n₁ + n)) ≃ Fin (n₁ + (n₂ + n)) :=
  finSumFinEquiv.symm.trans <| (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans <|
    swapFirst.trans <| (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

/-- The ends of a twice glued diagram as ends of the three diagrams. -/
abbrev doubleEnd (a : (glueLegs W₂ (glueLegs W₁ D s) (liftTarget s t h)).Ends) :
    W₂.Ends ⊕ (W₁.Ends ⊕ D.Ends) :=
  Sum.map id (freeEnd s) (freeEnd (liftTarget s t h) a)

/-- The ends of the outer diagram after gluing twice. -/
theorem doubleEnd_left (w : Fin W₂.numVertices) (i : Fin 3) :
    doubleEnd s t h (vertexEnd (w.castAdd _) i) = .inl (vertexEnd w i) :=
  congrArg (Sum.map id (freeEnd s)) (freeEnd_vertexEnd_castAdd _ w i)

/-- The ends of the inner diagram after gluing twice. -/
theorem doubleEnd_middle (w : Fin W₁.numVertices) (i : Fin 3) :
    doubleEnd s t h (vertexEnd ((w.castAdd D.numVertices).natAdd W₂.numVertices) i) =
      .inr (.inl (vertexEnd w i)) :=
  (congrArg (Sum.map id (freeEnd s)) (freeEnd_vertexEnd_natAdd _ (w.castAdd _) i)).trans
    (congrArg Sum.inr (freeEnd_vertexEnd_castAdd s w i))

/-- The ends of the target after gluing twice. -/
theorem doubleEnd_right (w : Fin D.numVertices) (i : Fin 3) :
    doubleEnd s t h (vertexEnd ((w.natAdd W₁.numVertices).natAdd W₂.numVertices) i) =
      .inr (.inr (vertexEnd w i)) :=
  (congrArg (Sum.map id (freeEnd s)) (freeEnd_vertexEnd_natAdd _ (w.natAdd _) i)).trans
    (congrArg Sum.inr (freeEnd_vertexEnd_natAdd s w i))

/-- The vertices of the first diagram after the exchange. -/
theorem swapVertices_left {n₂ n₁ n : ℕ} (w : Fin n₂) :
    swapVertices n₂ n₁ n (w.castAdd _) = (w.castAdd n).natAdd n₁ := by
  simp [swapVertices, swapFirst]

/-- The vertices of the second diagram after the exchange. -/
theorem swapVertices_middle {n₂ n₁ n : ℕ} (w : Fin n₁) :
    swapVertices n₂ n₁ n ((w.castAdd n).natAdd n₂) = w.castAdd _ := by
  simp [swapVertices, swapFirst]

/-- The vertices of the target after the exchange. -/
theorem swapVertices_right {n₂ n₁ n : ℕ} (w : Fin n) :
    swapVertices n₂ n₁ n ((w.natAdd n₁).natAdd n₂) = (w.natAdd n₂).natAdd n₁ := by
  simp [swapVertices, swapFirst]

include h h' in
/-- The two orders of glueing give isomorphic diagrams. -/
theorem nonempty_iso_glueLegs_swap :
    Nonempty ((glueLegs W₂ (glueLegs W₁ D s) (liftTarget s t h)).Iso
      (glueLegs W₁ (glueLegs W₂ D t) (liftTarget t s h'))) := by
  refine ((presents_stage _ _ (liftTarget s t h) (presents_glueLegs s) (arcs_ne W₁ D)).congr
    swapFirst (stageArcs_involutive (arcs_involutive W₂ D)) (doubleGluing_involutive t s h')
    arcs_swapFirst (doubleGluing_swap s t h h') liftRel_swapFirst elim_swapFirst).nonempty_iso
    (presents_stage _ _ (liftTarget t s h') (presents_glueLegs t) (arcs_ne W₂ D))
    (swapVertices _ _ _) ?_ (Sum.elim (fun _ ↦ none) (Sum.elim (fun _ ↦ none) D.endColour)) ?_
    (endColour_freeEnds t s h')
  · intro w i
    change doubleEnd t s h' (vertexEnd (swapVertices _ _ _ w) i) =
      swapFirst (doubleEnd s t h (vertexEnd w i))
    change Fin (W₂.numVertices + (W₁.numVertices + D.numVertices)) at w
    induction w using Fin.addCases with
    | left w =>
      exact (congrArg (fun v ↦ doubleEnd t s h' (vertexEnd v i)) (swapVertices_left w)).trans
        ((doubleEnd_middle t s h' w i).trans (congrArg swapFirst (doubleEnd_left s t h w i)).symm)
    | right w =>
      induction w using Fin.addCases with
      | left w =>
        exact (congrArg (fun v ↦ doubleEnd t s h' (vertexEnd v i)) (swapVertices_middle w)).trans
          ((doubleEnd_left t s h' w i).trans
            (congrArg swapFirst (doubleEnd_middle s t h w i)).symm)
      | right w =>
        exact (congrArg (fun v ↦ doubleEnd t s h' (vertexEnd v i)) (swapVertices_right w)).trans
          ((doubleEnd_right t s h' w i).trans
            (congrArg swapFirst (doubleEnd_right s t h w i)).symm)
  · intro j
    refine Eq.trans ?_ (endColour_freeEnds s t h j)
    exact (by rintro (x | x | x) <;> rfl : ∀ x : W₂.Ends ⊕ (W₁.Ends ⊕ D.Ends),
      Sum.elim (fun _ ↦ none) (Sum.elim (fun _ ↦ none) D.endColour) (swapFirst x) =
        Sum.elim (fun _ ↦ none) (Sum.elim (fun _ ↦ none) D.endColour) x) _

omit s t h h' in
/-- A leg of another colour is not a target. -/
theorem notMem_range_of_colour_ne [DecidableEq C] {y z : C} (hyz : y ≠ z)
    (u : LegTargets W₁ D z) (v : LegTargets W₂ D y) (j : Fin W₂.numLegs) :
    v.1 j ∉ Set.range u.1 :=
  fun ⟨i, hi⟩ ↦ hyz ((v.2 j).symm.trans (hi ▸ u.2 i))

/-- Free legs of one colour of a glued diagram are the legs of that colour off the glued ones. -/
def targetsEquiv [DecidableEq C] {y z : C} (hyz : y ≠ z) (u : LegTargets W₁ D z) :
    LegTargets W₂ D y ≃ LegTargets W₂ (glueLegs W₁ D u.1) y where
  toFun v := ⟨liftTarget u.1 v.1 (notMem_range_of_colour_ne hyz u v),
    fun j ↦ (colour_liftTarget _ _ _ j).trans (v.2 j)⟩
  invFun v := ⟨v.1.trans ((freeLegs W₁ D u.1).orderEmbOfFin rfl).toEmbedding, v.2⟩
  left_inv v := Subtype.ext (Function.Embedding.ext fun j ↦
    orderIsoOfFin_liftTarget u.1 v.1 (notMem_range_of_colour_ne hyz u v) j)
  right_inv v := by
    set w : LegTargets W₂ D y :=
      ⟨v.1.trans ((freeLegs W₁ D u.1).orderEmbOfFin rfl).toEmbedding, v.2⟩
    exact Subtype.ext (Function.Embedding.ext fun j ↦
      ((freeLegs W₁ D u.1).orderIsoOfFin rfl).injective
        (Subtype.ext (orderIsoOfFin_liftTarget u.1 w.1 (notMem_range_of_colour_ne hyz u w) j)))

end JacobiDiagram

open JacobiSpace

/-- A term of a gluing is the class of the glued diagram. -/
theorem gluingTerm_eq_cls (W : JacobiDiagram (Skeleton.circles 0) C₁)
    (D : JacobiDiagram (Skeleton.circles 0) C) (s : Fin W.numLegs ↪ Fin D.numLegs)
    [Decidable (IsGluingWithLegs W D s)] :
    gluingTerm R W D s = if IsGluingWithLegs W D s then cls R (glueLegs W D s) else 0 := by
  by_cases h : IsGluingWithLegs W D s
  · rw [gluingTerm_of h, if_pos h, cls_of h.2]
  · rw [gluingTerm_of_not h, if_neg h]

variable [DecidableEq C] {y z : C} {W₁ : JacobiDiagram (Skeleton.circles 0) C₁}
  {W₂ : JacobiDiagram (Skeleton.circles 0) C₂}

open Classical in
/-- The term of two operators for two families of legs glued at once. -/
def doubleTerm (D : JacobiDiagram (Skeleton.circles 0) C) (hyz : y ≠ z) (u : LegTargets W₁ D z)
    (v : LegTargets W₂ D y) : OpenJacobiSpace R C :=
  if IsGluingWithLegs W₁ D u.1 ∧
      IsGluingWithLegs W₂ (glueLegs W₁ D u.1) (targetsEquiv hyz u v).1 then
    cls R (glueLegs W₂ (glueLegs W₁ D u.1) (targetsEquiv hyz u v).1) else 0

/-- The terms of both orders agree. -/
theorem doubleTerm_swap (D : JacobiDiagram (Skeleton.circles 0) C) (hyz : y ≠ z)
    (u : LegTargets W₁ D z) (v : LegTargets W₂ D y) :
    doubleTerm (R := R) D hyz u v = doubleTerm (R := R) D hyz.symm v u := by
  classical
  have h := notMem_range_of_colour_ne hyz u v
  have h' := notMem_range_of_colour_ne hyz.symm v u
  obtain ⟨e⟩ := nonempty_iso_glueLegs_swap u.1 v.1 h h'
  have hiff := isGluingWithLegs_swap u.1 v.1 h h'
  simp only [doubleTerm]
  exact if_congr hiff (cls_eq_of_iso e) rfl

/-- Two operators in a row as a sum over pairs of targets. -/
theorem diagrammaticOperator_comp_mk (D : JacobiDiagram (Skeleton.circles 0) C)
    (hD : D.HasNoClosedComponent) (hyz : y ≠ z) :
    diagrammaticOperator R W₂ y (diagrammaticOperator R W₁ z (JacobiModule.mk D hD)) =
      ∑ u : LegTargets W₁ D z, ∑ v : LegTargets W₂ D y, doubleTerm D hyz u v := by
  classical
  rw [diagrammaticOperator_mk, gluingSum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : IsGluingWithLegs W₁ D u.1
  · rw [gluingTerm_of h, diagrammaticOperator_mk, gluingSum]
    refine (Fintype.sum_equiv (targetsEquiv hyz u) _ _ fun v ↦ ?_).symm
    simp only [doubleTerm, h, true_and, gluingTerm_eq_cls]
  · simp [gluingTerm_of_not h, doubleTerm, h]

/-- Diagrammatic operators on different colours commute. -/
theorem diagrammaticOperator_comm (hyz : y ≠ z) :
    Commute (diagrammaticOperator R W₂ y) (diagrammaticOperator R W₁ z) := by
  refine JacobiModule.linearMap_ext fun D hD ↦ ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, diagrammaticOperator_comp_mk D hD hyz,
    diagrammaticOperator_comp_mk D hD hyz.symm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ doubleTerm_swap D hyz v u

end Canon.FiniteType
