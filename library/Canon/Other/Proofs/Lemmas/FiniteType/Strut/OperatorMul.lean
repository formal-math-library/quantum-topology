import Canon.Other.Proofs.Lemmas.FiniteType.Strut.OperatorCommute

/-!
# Diagrammatic operators and the disjoint union

An operator on the legs of one colour commutes with the disjoint union by a diagram that has no
legs of that colour.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

set_option synthInstance.maxSize 512

variable {R : Type*} [CommRing R] {C C₁ : Type*} {W : JacobiDiagram (Skeleton.circles 0) C₁}
  {E D : JacobiDiagram (Skeleton.strands 0) C}

namespace JacobiDiagram

/-- The edges of a diagram as a permutation of its ends. -/
abbrev edgePerm {X : Skeleton} (D : JacobiDiagram X C) : Equiv.Perm D.Ends :=
  Function.Involutive.toPerm D.mate D.mate_involutive

/-- In a diagram without closed component every end leads to the boundary. -/
theorem glueReachesBoundary_self {X : Skeleton} {D : JacobiDiagram X C}
    (hD : D.HasNoClosedComponent) :
    GlueReachesBoundary D.edgePerm (Equiv.refl _) D.SameVertex D.IsBoundary :=
  (presents_self D).glueReachesBoundary_iff.2 ⟨hD, fun x ↦ ⟨x, rfl, Relation.ReflTransGen.refl⟩⟩

/-- The edges of two diagrams side by side form an involution. -/
theorem sumCongr_edgePerm_involutive (E D : JacobiDiagram (Skeleton.strands 0) C) :
    Function.Involutive (Equiv.sumCongr E.edgePerm D.edgePerm) := by
  rintro (x | x)
  · exact congrArg Sum.inl (E.mate_involutive x)
  · exact congrArg Sum.inr (D.mate_involutive x)

/-- The identity on a sum is an involution. -/
theorem sumCongr_refl_refl_involutive (α β : Type*) :
    Function.Involutive (Equiv.sumCongr (Equiv.refl α) (Equiv.refl β)) := by
  rintro (x | x) <;> rfl

/-- No edge of two diagrams side by side is a loop. -/
theorem sumCongr_edgePerm_ne (x : E.Ends ⊕ D.Ends) :
    Equiv.sumCongr E.edgePerm D.edgePerm x ≠ x := by
  rcases x with x | x
  · exact fun e ↦ E.mate_ne x (Sum.inl_injective e)
  · exact fun e ↦ D.mate_ne x (Sum.inr_injective e)

/-- The edges of three diagrams side by side form an involution. -/
theorem sumCongr_arcs_involutive (W : JacobiDiagram (Skeleton.circles 0) C₁)
    (E D : JacobiDiagram (Skeleton.strands 0) C) :
    Function.Involutive (Equiv.sumCongr E.edgePerm (arcs W D)) := by
  rintro (x | x)
  · exact congrArg Sum.inl (E.mate_involutive x)
  · exact congrArg Sum.inr (arcs_involutive W D x)

/-- A disjoint union is presented by the ends of its two parts. -/
theorem presents_stack_self (E D : JacobiDiagram (Skeleton.strands 0) C) :
    Presents (sumCongr_edgePerm_involutive E D) (sumCongr_refl_refl_involutive _ _)
      (Sum.LiftRel E.SameVertex D.SameVertex) (Sum.elim E.IsBoundary D.IsBoundary) (E.stack D)
      (stackEquiv E D).symm := by
  simpa using (presents_self E).stack (presents_self D) E.mate_ne D.mate_ne
    (sumCongr_edgePerm_involutive E D) (sumCongr_refl_refl_involutive _ _)

variable (s : Fin W.numLegs ↪ Fin D.numLegs)

/-- The same legs, in a disjoint union. -/
def rightTarget (E : JacobiDiagram (Skeleton.strands 0) C) :
    Fin W.numLegs ↪ Fin (E.stack D).numLegs :=
  s.trans ⟨Fin.natAdd E.numLegs, Fin.natAdd_injective _ _⟩

/-- No leg of the first part is met. -/
theorem notMem_range_rightTarget (j : Fin E.numLegs) :
    (j.castAdd D.numLegs : Fin (E.stack D).numLegs) ∉ Set.range (rightTarget s E) := by
  rintro ⟨i, hi⟩
  have h : E.numLegs + (s i : ℕ) = j := congrArg Fin.val hi
  omega

/-- A leg of the second part is met exactly if it is met there. -/
theorem natAdd_mem_range_rightTarget (b : Fin D.numLegs) :
    (b.natAdd E.numLegs : Fin (E.stack D).numLegs) ∈ Set.range (rightTarget s E) ↔
      b ∈ Set.range s :=
  ⟨fun ⟨i, hi⟩ ↦ ⟨i, Fin.natAdd_injective _ _ hi⟩, fun ⟨i, hi⟩ ↦
    ⟨i, congrArg (Fin.natAdd E.numLegs) hi⟩⟩

/-- A glueing beside an untouched diagram is an involution. -/
theorem sumCongr_gluing_involutive (E : JacobiDiagram (Skeleton.strands 0) C) :
    Function.Involutive (Equiv.sumCongr (Equiv.refl E.Ends) (gluing W D s)) := by
  rintro (x | x)
  · rfl
  · exact congrArg Sum.inr (gluing_involutive W D s x)

/-- Glueing into a disjoint union glues in the second part and fixes the first. -/
theorem gluing_rightTarget (x : W.Ends ⊕ (E.Ends ⊕ D.Ends)) :
    gluing W (E.stack D) (rightTarget s E) (Sum.map id (E.stackEnd D) x) =
      Sum.map id (E.stackEnd D)
        (swapFirst (Equiv.sumCongr (Equiv.refl E.Ends) (gluing W D s) (swapFirst x))) := by
  rcases x with (⟨w, i⟩ | p | j) | (⟨w, i⟩ | ⟨c, q⟩ | j) | (⟨w, i⟩ | ⟨c, q⟩ | b)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact c.elim (fun i ↦ i.elim0) fun i ↦ i.elim0
  · refine (dif_neg (notMem_range_rightTarget s j)).trans ?_
    rfl
  · rfl
  · exact c.elim (fun i ↦ i.elim0) fun i ↦ i.elim0
  · by_cases h : b ∈ Set.range s
    · obtain ⟨j, rfl⟩ := h
      refine (gluing_legEnd_apply (rightTarget s E) j).trans ?_
      exact (congrArg (fun y ↦ Sum.map id (E.stackEnd D) (swapFirst (Sum.inr y)))
        (gluing_legEnd_apply s j)).symm
    · refine (dif_neg (mt (natAdd_mem_range_rightTarget s b).1 h)).trans ?_
      exact (congrArg (fun y ↦ Sum.map id (E.stackEnd D) (swapFirst (Sum.inr y)))
        ((dif_neg h : gluing W D s (.inr (legEnd b)) = .inr (legEnd b)))).symm

/-- Glueing in a disjoint union glues in the second part. -/
theorem stageGluing_rightTarget (x : W.Ends ⊕ (E.Ends ⊕ D.Ends)) :
    swapFirst (stageGluing (sumCongr_edgePerm_involutive E D) (sumCongr_refl_refl_involutive _ _)
        (rightTarget s E) (presents_stack_self E D) x) =
      Equiv.sumCongr (Equiv.refl E.Ends) (gluing W D s) (swapFirst x) := by
  have hf : ∀ y : W.Ends ⊕ (E.Ends ⊕ D.Ends),
      Sum.map id (stackEquiv E D).symm (Sum.map id (E.stackEnd D) y) = y := by
    rintro (y | y)
    · rfl
    · exact congrArg Sum.inr ((stackEquiv E D).symm_apply_apply y)
  conv_lhs => rw [← hf x, stageGluing_map, gluing_rightTarget]
  exact (congrArg swapFirst (hf _)).trans (swapFirst_swapFirst _)

/-- The edges of the three diagrams, reordered. -/
theorem arcs_rightTarget (x : W.Ends ⊕ (E.Ends ⊕ D.Ends)) :
    swapFirst (stageArcs W (Equiv.sumCongr E.edgePerm D.edgePerm) x) =
      Equiv.sumCongr E.edgePerm (arcs W D) (swapFirst x) := by
  rcases x with x | x | x <;> rfl

/-- The vertices of the three diagrams, reordered. -/
theorem liftRel_rightTarget (x y : W.Ends ⊕ (E.Ends ⊕ D.Ends)) :
    Sum.LiftRel E.SameVertex (pairVertex W D) (swapFirst x) (swapFirst y) ↔
      Sum.LiftRel W.SameVertex (Sum.LiftRel E.SameVertex D.SameVertex) x y := by
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [swapFirst, pairVertex]

/-- The boundary of the three diagrams, reordered. -/
theorem boundary_rightTarget (x : W.Ends ⊕ (E.Ends ⊕ D.Ends)) :
    Sum.elim E.IsBoundary (pairBoundary W D) (swapFirst x) ↔
      Sum.elim W.IsBoundary (Sum.elim E.IsBoundary D.IsBoundary) x := by
  rcases x with x | x | x <;> exact Iff.rfl

/-- Glueing into the second part of a disjoint union keeps a leg in every component exactly if it
does so in that part. -/
theorem isGluingWithLegs_rightTarget (hE : E.HasNoClosedComponent) (hD : D.HasNoClosedComponent) :
    IsGluingWithLegs W (E.stack D) (rightTarget s E) ↔ IsGluingWithLegs W D s := by
  have hsum : GlueReachesBoundary (Equiv.sumCongr E.edgePerm D.edgePerm)
      (Equiv.sumCongr (Equiv.refl E.Ends) (Equiv.refl D.Ends))
      (Sum.LiftRel E.SameVertex D.SameVertex) (Sum.elim E.IsBoundary D.IsBoundary) :=
    glueReachesBoundary_sum.2 ⟨glueReachesBoundary_self hE, glueReachesBoundary_self hD⟩
  rw [isGluingWithLegs_iff (W := W) s, ← and_iff_right (glueReachesBoundary_self hE)
    (b := GlueReachesBoundary (arcs W D) (gluing W D s) _ _), ← glueReachesBoundary_sum]
  rw [← and_iff_right hsum (b := IsGluingWithLegs W (E.stack D) (rightTarget s E)),
    ← glueReachesBoundary_stage _ _ (rightTarget s E) (presents_stack_self E D)
      sumCongr_edgePerm_ne]
  exact glueReachesBoundary_congr swapFirst arcs_rightTarget (stageGluing_rightTarget s)
    liftRel_rightTarget boundary_rightTarget

/-- The colours at the ends of three diagrams, of which the first is only glued. -/
def lastColour (W : JacobiDiagram (Skeleton.circles 0) C₁)
    (E D : JacobiDiagram (Skeleton.strands 0) C) : E.Ends ⊕ (W.Ends ⊕ D.Ends) → Option C :=
  Sum.elim E.endColour (Sum.elim (fun _ ↦ none) D.endColour)

/-- An end of the first part of a disjoint union, read back. -/
theorem unstack_inl (a : E.Ends) :
    (stackEquiv E D).symm (E.stackEnd D (.inl a)) = .inl a :=
  (stackEquiv E D).symm_apply_apply _

/-- An end of the second part of a disjoint union, read back. -/
theorem unstack_inr (a : D.Ends) :
    (stackEquiv E D).symm (E.stackEnd D (.inr a)) = .inr a :=
  (stackEquiv E D).symm_apply_apply _

/-- The colours of legs of a disjoint union are those in the two parts. -/
theorem endColour_unstack (b : Fin (E.stack D).numLegs) :
    Sum.elim E.endColour D.endColour ((stackEquiv E D).symm (legEnd b)) =
      some ((E.stack D).colour b) := by
  change Fin (E.numLegs + D.numLegs) at b
  induction b using Fin.addCases with
  | left b =>
    exact (congrArg (Sum.elim E.endColour D.endColour) (unstack_inl (legEnd b))).trans
      (congrArg some (Fin.append_left E.colour D.colour b).symm)
  | right b =>
    exact (congrArg (Sum.elim E.endColour D.endColour) (unstack_inr (legEnd b))).trans
      (congrArg some (Fin.append_right E.colour D.colour b).symm)

/-- Glueing into the second part of a disjoint union gives the disjoint union with the glued
diagram. -/
theorem nonempty_iso_rightTarget :
    Nonempty ((glueLegs W (E.stack D) (rightTarget s E)).Iso
      (E.stack (glueLegs W D s : JacobiDiagram (Skeleton.strands 0) C))) := by
  refine ((presents_stage _ _ (rightTarget s E) (presents_stack_self E D)
    sumCongr_edgePerm_ne).congr swapFirst (sumCongr_arcs_involutive W E D)
    (sumCongr_gluing_involutive s E) arcs_rightTarget (stageGluing_rightTarget s)
    liftRel_rightTarget boundary_rightTarget).nonempty_iso
    ((presents_self E).stack (presents_glueLegs s) E.mate_ne (arcs_ne W D) _ _)
    (swapVertices _ _ _) ?_ (lastColour W E D) ?_ ?_
  · intro w i
    change Fin (W.numVertices + (E.numVertices + D.numVertices)) at w
    change Sum.map id (freeEnd s) ((stackEquiv E (glueLegs W D s)).symm
        (vertexEnd (swapVertices _ _ _ w) i)) =
      swapFirst (Sum.map id (stackEquiv E D).symm (freeEnd (rightTarget s E) (vertexEnd w i)))
    induction w using Fin.addCases with
    | left w =>
      refine (congrArg (fun v ↦ Sum.map id (freeEnd s) ((stackEquiv E (glueLegs W D s)).symm
        (vertexEnd v i))) (swapVertices_left w)).trans ?_
      refine (congrArg (Sum.map id (freeEnd s))
        (unstack_inr (E := E) (D := glueLegs W D s) (vertexEnd (w.castAdd _) i))).trans ?_
      refine (congrArg Sum.inr (freeEnd_vertexEnd_castAdd s w i)).trans ?_
      exact (congrArg (swapFirst ∘ Sum.map id (stackEquiv E D).symm)
        (freeEnd_vertexEnd_castAdd (rightTarget s E) w i)).symm
    | right w =>
      induction w using Fin.addCases with
      | left w =>
        refine (congrArg (fun v ↦ Sum.map id (freeEnd s) ((stackEquiv E (glueLegs W D s)).symm
          (vertexEnd v i))) (swapVertices_middle w)).trans ?_
        refine (congrArg (Sum.map id (freeEnd s))
          (unstack_inl (E := E) (D := glueLegs W D s) (vertexEnd w i))).trans ?_
        refine Eq.trans ?_ (congrArg (swapFirst ∘ Sum.map id (stackEquiv E D).symm)
          (freeEnd_vertexEnd_natAdd (rightTarget s E) (w.castAdd _) i)).symm
        exact (congrArg (swapFirst ∘ Sum.inr) (unstack_inl (D := D) (vertexEnd w i))).symm
      | right w =>
        refine (congrArg (fun v ↦ Sum.map id (freeEnd s) ((stackEquiv E (glueLegs W D s)).symm
          (vertexEnd v i))) (swapVertices_right w)).trans ?_
        refine (congrArg (Sum.map id (freeEnd s))
          (unstack_inr (E := E) (D := glueLegs W D s) (vertexEnd (w.natAdd _) i))).trans ?_
        refine (congrArg Sum.inr (freeEnd_vertexEnd_natAdd s w i)).trans ?_
        refine Eq.trans ?_ (congrArg (swapFirst ∘ Sum.map id (stackEquiv E D).symm)
          (freeEnd_vertexEnd_natAdd (rightTarget s E) (w.natAdd _) i)).symm
        exact (congrArg (swapFirst ∘ Sum.inr) (unstack_inr (E := E) (vertexEnd w i))).symm
  · intro j
    set b := ((freeLegs W (E.stack D) (rightTarget s E)).orderIsoOfFin rfl j).1 with hb
    refine Eq.trans ?_ (endColour_unstack (E := E) (D := D) b)
    exact (by rintro (x | x) <;> rfl : ∀ x : E.Ends ⊕ D.Ends,
      lastColour W E D (swapFirst (.inr x : W.Ends ⊕ (E.Ends ⊕ D.Ends))) =
        Sum.elim E.endColour D.endColour x) _
  · intro j
    change Fin (E.numLegs + (freeLegs W D s).card) at j
    induction j using Fin.addCases with
    | left j =>
      exact (congrArg (lastColour W E D ∘ Sum.map id (freeEnd s))
        (unstack_inl (E := E) (D := glueLegs W D s) (legEnd j))).trans
        (congrArg some (Fin.append_left E.colour (glueLegs W D s).colour j).symm)
    | right j =>
      exact (congrArg (lastColour W E D ∘ Sum.map id (freeEnd s))
        (unstack_inr (E := E) (D := glueLegs W D s) (legEnd j))).trans
        (congrArg some (Fin.append_right E.colour (glueLegs W D s).colour j).symm)

/-- In a disjoint union with a diagram without legs of colour `y`, legs of that colour lie in the
other part. -/
def rightTargetsEquiv [DecidableEq C] {y : C} (hE : ∀ j, E.colour j ≠ y) :
    LegTargets W D y ≃ LegTargets W (E.stack D) y :=
  Equiv.ofBijective
    (fun v ↦ ⟨rightTarget v.1 E, fun j ↦
      (Fin.append_right E.colour D.colour (v.1 j)).trans (v.2 j)⟩)
    ⟨fun v v' h ↦ Subtype.ext (Function.Embedding.ext fun j ↦ Fin.natAdd_injective _ _
      (congrArg (fun w : LegTargets W (E.stack D) y ↦ w.1 j) h)), fun w ↦ by
      have h : ∀ j, ∃ b : Fin D.numLegs, Fin.natAdd E.numLegs b = w.1 j := by
        intro j
        obtain ⟨b, hb⟩ | ⟨b, hb⟩ : (∃ b : Fin E.numLegs, w.1 j = b.castAdd D.numLegs) ∨
            ∃ b : Fin D.numLegs, w.1 j = b.natAdd E.numLegs := by
          generalize w.1 j = k
          change Fin (E.numLegs + D.numLegs) at k
          induction k using Fin.addCases with
          | left b => exact Or.inl ⟨b, rfl⟩
          | right b => exact Or.inr ⟨b, rfl⟩
        · exact absurd ((Fin.append_left E.colour D.colour b).symm.trans
            ((congrArg (E.stack D).colour hb).symm.trans (w.2 j))) (hE b)
        · exact ⟨b, hb.symm⟩
      choose b hb using h
      exact ⟨⟨⟨b, fun i j e ↦ w.1.injective
          ((hb i).symm.trans ((congrArg (Fin.natAdd E.numLegs) e).trans (hb j)))⟩,
        fun j ↦ (Fin.append_right E.colour D.colour (b j)).symm.trans
          ((congrArg (E.stack D).colour (hb j)).trans (w.2 j))⟩,
        Subtype.ext (Function.Embedding.ext hb)⟩⟩

end JacobiDiagram

/-- An operator on the legs of colour `y` commutes with the disjoint union by a diagram without
legs of that colour. -/
theorem diagrammaticOperator_mk_mul [DecidableEq C] {y : C} (hE : E.HasNoClosedComponent)
    (hEy : ∀ j, E.colour j ≠ y) (x : StarredSpace R (Skeleton.strands 0) C) :
    diagrammaticOperator R W y (JacobiModule.mk E hE * x) =
      JacobiModule.mk E hE *
        (diagrammaticOperator R W y x : StarredSpace R (Skeleton.strands 0) C) := by
  classical
  refine LinearMap.congr_fun
    (f := (diagrammaticOperator R W y : StarredSpace R (Skeleton.strands 0) C →ₗ[R] _) ∘ₗ
      LinearMap.mulLeft R (JacobiModule.mk E hE : StarredSpace R (Skeleton.strands 0) C))
    (g := LinearMap.mulLeft R (JacobiModule.mk E hE : StarredSpace R (Skeleton.strands 0) C) ∘ₗ
      (diagrammaticOperator R W y : StarredSpace R (Skeleton.strands 0) C →ₗ[R] _))
    (JacobiModule.linearMap_ext fun D hD ↦ ?_) x
  change diagrammaticOperator R W y (JacobiModule.mk E hE * JacobiModule.mk D hD :
      StarredSpace R (Skeleton.strands 0) C) = JacobiModule.mk E hE *
    (diagrammaticOperator R W y (JacobiModule.mk D hD) : StarredSpace R (Skeleton.strands 0) C)
  rw [mk_mul_mk, diagrammaticOperator_mk, gluingSum]
  refine Eq.trans ?_ (congrArg
    (fun v : StarredSpace R (Skeleton.strands 0) C ↦ JacobiModule.mk E hE * v)
    (diagrammaticOperator_mk (R := R) (W := W) (y := y) D hD).symm)
  rw [gluingSum, Finset.mul_sum]
  refine (Fintype.sum_equiv (rightTargetsEquiv hEy) _ _ fun v ↦ ?_).symm
  have hiff := isGluingWithLegs_rightTarget v.1 hE hD
  obtain ⟨e⟩ := nonempty_iso_rightTarget (E := E) v.1
  change JacobiModule.mk E hE * (gluingTerm R W D v.1 : StarredSpace R (Skeleton.strands 0) C) =
    gluingTerm R W (E.stack D) (rightTarget v.1 E)
  by_cases h : IsGluingWithLegs W D v.1
  · rw [gluingTerm_of h, gluingTerm_of (hiff.2 h)]
    refine (mk_mul_mk hE _).trans ?_
    exact (JacobiModule.mk_eq_of_iso _ _ e).symm
  · rw [gluingTerm_of_not h, gluingTerm_of_not (mt hiff.1 h)]
    exact mul_zero _

end Canon.FiniteType
