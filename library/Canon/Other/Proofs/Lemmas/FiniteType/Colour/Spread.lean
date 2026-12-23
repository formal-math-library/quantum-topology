import Canon.Other.Proofs.FiniteType.Wheeling.DiagrammaticOperator
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.AttachGraft
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Invariance
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.OpenPresentation
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Class
import Mathlib.Data.Fintype.Pi

/-!
# Spreading colours

Along a map of colours a diagram pulls back to the sum of all colourings of its legs that lie
over its own. Diagrammatic operators commute with this.

## Main definitions

* `Canon.FiniteType.OpenJacobiSpace.pullColour`: the pullback along a map of colours.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

set_option synthInstance.maxSize 512

variable {R : Type*} [CommRing R] {C C' C₁ : Type*} [Fintype C] [DecidableEq C']

namespace JacobiDiagram

/-- The colourings of the legs of `D` over its own. -/
abbrev Colourings (f : C → C') {X : Skeleton} (D : JacobiDiagram X C') : Type _ :=
  {σ : Fin D.numLegs → C // ∀ j, f (σ j) = D.colour j}

/-- An isomorphism stays one for corresponding colourings. -/
def Iso.recolour {X : Skeleton} {D D' : JacobiDiagram X C'} (e : D.Iso D')
    (σ : Fin D.numLegs → C) : (D.recolour σ).Iso (D'.recolour (σ ∘ e.legEquiv.symm)) where
  vertexEquiv := e.vertexEquiv
  rotation := e.rotation
  numPoints_eq := e.numPoints_eq
  pointPerm := e.pointPerm
  isRenumbering := e.isRenumbering
  legEquiv := e.legEquiv
  colour_comp j := congrArg σ (e.legEquiv.symm_apply_apply j)
  mate_comm := e.mate_comm

end JacobiDiagram

variable (R) in
/-- The sum of the colourings of one diagram. -/
def colouringSum (f : C → C') (D : JacobiDiagram (Skeleton.circles 0) C') : OpenJacobiSpace R C :=
  ∑ σ : Colourings f D, cls R (D.recolour σ.1)

variable (R) in
/-- The linear map that takes a diagram to the sum of the colourings of its legs over its own
along `f`. -/
def OpenJacobiSpace.pullColour (f : C → C') : OpenJacobiSpace R C' →ₗ[R] OpenJacobiSpace R C :=
  JacobiModule.lift (fun D ↦ colouringSum R f D.1) fun r hr ↦
    linearCombination_relation_eq_zero isStablePredicate_hasNoClosedComponent
      (fun D ↦ colouringSum R f D.1)
      (fun D D' e ↦ by
        refine Fintype.sum_equiv ((e.legEquiv.arrowCongr (Equiv.refl C)).subtypeEquiv fun σ ↦ ?_)
          _ _ fun σ ↦ cls_eq_of_iso (e.recolour σ.1)
        simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
        refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
        · rw [h, ← e.colour_comp, e.legEquiv.apply_symm_apply]
        · simpa [e.colour_comp] using h (e.legEquiv j))
      (by
        rintro ⟨D, hD⟩ ⟨_, hD'⟩ w rfl
        change ∑ σ : Colourings f D, cls R (D.recolour σ.1) +
          ∑ σ : Colourings f D, cls R ((D.recolour σ.1).flipVertex w) = 0
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun σ _ ↦
          (congrArg (cls R (D.recolour σ.1) + ·) (cls_flipVertex (D.recolour σ.1) w)).trans
            (add_neg_cancel _))
      (by
        rintro ⟨D, hD⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ u i w j huw he rfl rfl
        change ∑ σ : Colourings f D, cls R (D.recolour σ.1) +
          ∑ σ : Colourings f D,
            cls R ((D.recolour σ.1).rewire ((D.recolour σ.1).ihxCycle u i w j)) +
          ∑ σ : Colourings f D,
            cls R ((D.recolour σ.1).rewire ((D.recolour σ.1).ihxCycle u i w j *
              (D.recolour σ.1).ihxCycle u i w j)) = 0
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun σ _ ↦ cls_ihx (D.recolour σ.1) huw he) r hr

/-- The pull-back of colours on a diagram. -/
@[simp]
theorem OpenJacobiSpace.pullColour_mk (f : C → C') (D : JacobiDiagram (Skeleton.circles 0) C')
    (h : D.HasNoClosedComponent) :
    OpenJacobiSpace.pullColour R f (JacobiModule.mk D h) = colouringSum R f D :=
  JacobiModule.lift_mk _ _ D h

section Operator

variable [DecidableEq C] (f : C → C') (y : C) {W : JacobiDiagram (Skeleton.circles 0) C₁}
  (D : JacobiDiagram (Skeleton.circles 0) C')

open Classical in
/-- The colouring of `D` that is `y` on the legs met by `s` and `σ` on the free ones. -/
def extendColouring (s : Fin W.numLegs ↪ Fin D.numLegs)
    (σ : Fin (glueLegs W D s).numLegs → C) (b : Fin D.numLegs) : C :=
  if h : b ∈ freeLegs W D s then σ (((freeLegs W D s).orderIsoOfFin rfl).symm ⟨b, h⟩) else y

omit [Fintype C] [DecidableEq C'] [DecidableEq C] in
/-- A colouring with targets is determined by both parts. -/
theorem colouringTargets_ext {p q : Σ σ : Colourings f D, LegTargets W (D.recolour σ.1) y}
    (h₁ : p.1.1 = q.1.1) (h₂ : p.2.1 = q.2.1) : p = q := by
  obtain ⟨⟨σ, hσ⟩, s, hs⟩ := p
  obtain ⟨⟨σ', hσ'⟩, s', hs'⟩ := q
  cases h₁
  cases h₂
  rfl

/-- Choosing legs in a colouring is choosing legs and colouring the rest. -/
def colouringTargetsEquiv :
    (Σ σ : Colourings f D, LegTargets W (D.recolour σ.1) y) ≃
      Σ s : LegTargets W D (f y), Colourings f (glueLegs W D s.1) where
  toFun p := ⟨⟨p.2.1, fun j ↦ (p.1.2 _).symm.trans (congrArg f (p.2.2 j))⟩,
    ⟨fun k ↦ p.1.1 ((freeLegs W D p.2.1).orderIsoOfFin rfl k).1, fun k ↦ p.1.2 _⟩⟩
  invFun q := ⟨⟨extendColouring y D q.1.1 q.2.1, fun b ↦ by
      unfold extendColouring
      split_ifs with h
      · exact (q.2.2 _).trans (congrArg D.colour (congrArg Subtype.val
          (OrderIso.apply_symm_apply _ _)))
      · obtain ⟨j, rfl⟩ : b ∈ Set.range q.1.1 := by simpa [freeLegs, Set.mem_range] using h
        exact (q.1.2 j).symm⟩,
    ⟨q.1.1, fun j ↦ dif_neg (by intro h; exact (Finset.mem_filter.1 h).2 ⟨j, rfl⟩)⟩⟩
  left_inv p := by
    refine colouringTargets_ext f y D (funext fun b ↦ ?_) rfl
    change extendColouring y D p.2.1 _ b = p.1.1 b
    unfold extendColouring
    split_ifs with h
    · exact congrArg p.1.1 (congrArg Subtype.val (OrderIso.apply_symm_apply _ _))
    · obtain ⟨j, rfl⟩ : ∃ j : Fin W.numLegs, (p.2.1 j : Fin D.numLegs) = b := by
        simp only [freeLegs, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
        exact h
      exact (p.2.2 j).symm
  right_inv := by
    rintro ⟨⟨s, hs⟩, ⟨σ, hσ⟩⟩
    have h : (fun k ↦ extendColouring y D s σ ((freeLegs W D s).orderIsoOfFin rfl k).1) = σ := by
      funext k
      refine (dif_pos ((freeLegs W D s).orderIsoOfFin rfl k).2).trans ?_
      exact congrArg σ (OrderIso.symm_apply_apply _ _)
    exact congrArg (Sigma.mk _) (Subtype.ext h)

omit [Fintype C] [DecidableEq C'] [DecidableEq C] in
/-- Recolouring does not change a gluing. -/
theorem gluing_recolour (σ : Fin D.numLegs → C) (s : Fin W.numLegs ↪ Fin D.numLegs)
    (x : W.Ends ⊕ D.Ends) : gluing W (D.recolour σ) s x = gluing W D s x := by
  rcases x with (⟨w, i⟩ | p | j) | (⟨w, i⟩ | p | b) <;> rfl

omit [Fintype C] [DecidableEq C'] [DecidableEq C] in
/-- Recolouring does not change which gluings keep legs. -/
theorem isGluingWithLegs_recolour (σ : Fin D.numLegs → C) (s : Fin W.numLegs ↪ Fin D.numLegs) :
    IsGluingWithLegs W (D.recolour σ) s ↔ IsGluingWithLegs W D s := by
  refine (isGluingWithLegs_iff (D := D.recolour σ) s).trans
    (Iff.trans ?_ (isGluingWithLegs_iff (D := D) s).symm)
  exact glueReachesBoundary_congr (ι' := arcs W D) (g' := gluing W D s) (Equiv.refl _)
    (fun _ ↦ rfl) (fun x ↦ gluing_recolour D σ s x)
    (fun _ _ ↦ Iff.rfl) fun _ ↦ Iff.rfl

omit [Fintype C] [DecidableEq C'] [DecidableEq C] in
/-- Gluing commutes with recolouring. -/
theorem glueLegs_recolour (σ : Fin D.numLegs → C) (s : Fin W.numLegs ↪ Fin D.numLegs) :
    glueLegs W (D.recolour σ) s =
      (glueLegs W D s).recolour fun k ↦ σ ((freeLegs W D s).orderIsoOfFin rfl k).1 := by
  refine ext_of_mate rfl (funext fun a ↦ (presents_glueLegs (W := W) (D := D) s).injective ?_)
  refine Eq.trans ?_ ((presents_glueLegs (W := W) (D := D) s).mate a).symm
  have hP := (presents_glueLegs (W := W) (D := D.recolour σ) s).congr (Equiv.refl _)
    (arcs_involutive W D) (gluing_involutive W D s) (fun _ ↦ rfl) (gluing_recolour D σ s)
    (V' := pairVertex W D) (B' := pairBoundary W D) (fun _ _ ↦ Iff.rfl) fun _ ↦ Iff.rfl
  have hfree : ∀ b : (glueLegs W (D.recolour σ) s).Ends,
      (freeEnds W (D.recolour σ) s b).1 = (freeEnds W D s b).1 := by
    rintro (⟨w, i⟩ | p | j)
    · change Fin (W.numVertices + D.numVertices) at w
      induction w using Fin.addCases with
      | left w =>
        exact (freeEnd_vertexEnd_castAdd (D := D.recolour σ) s w i).trans
          (freeEnd_vertexEnd_castAdd (D := D) s w i).symm
      | right w =>
        exact (freeEnd_vertexEnd_natAdd (D := D.recolour σ) s w i).trans
          (freeEnd_vertexEnd_natAdd (D := D) s w i).symm
    · rfl
    · rfl
  refine ((hfree _).symm.trans (hP.mate a)).trans (congrArg Subtype.val ?_)
  exact congrArg (glueArcs (arcs_involutive W D) (gluing_involutive W D s))
    (Subtype.ext (hfree a))

/-- Diagrammatic operators commute with the spreading of colours. -/
theorem diagrammaticOperator_pullColour (x : OpenJacobiSpace R C') :
    diagrammaticOperator R W y (OpenJacobiSpace.pullColour R f x) =
      OpenJacobiSpace.pullColour R f (diagrammaticOperator R W (f y) x) := by
  classical
  refine LinearMap.congr_fun (f := diagrammaticOperator R W y ∘ₗ OpenJacobiSpace.pullColour R f)
    (g := OpenJacobiSpace.pullColour R f ∘ₗ diagrammaticOperator R W (f y))
    (JacobiModule.linearMap_ext fun D hD ↦ ?_) x
  simp only [LinearMap.comp_apply, OpenJacobiSpace.pullColour_mk, diagrammaticOperator_mk,
    colouringSum, gluingSum, map_sum]
  have hl : ∀ σ : Colourings f D, diagrammaticOperator R W y (cls R (D.recolour σ.1)) =
      ∑ s : LegTargets W (D.recolour σ.1) y, gluingTerm R W (D.recolour σ.1) s.1 := fun σ ↦ by
    rw [cls_of (show (D.recolour σ.1).HasNoClosedComponent from hD), diagrammaticOperator_mk]
    rfl
  have hr : ∀ s : LegTargets W D (f y),
      OpenJacobiSpace.pullColour R f (gluingTerm R W D s.1) =
        ∑ σ : Colourings f (glueLegs W D s.1),
          if IsGluingWithLegs W D s.1 then cls R ((glueLegs W D s.1).recolour σ.1) else 0 := by
    intro s
    by_cases h : IsGluingWithLegs W D s.1
    · rw [gluingTerm_of h, OpenJacobiSpace.pullColour_mk]
      simp [colouringSum, h]
    · simp [gluingTerm_of_not h, h]
  simp only [hl, hr, Finset.sum_sigma']
  refine Fintype.sum_equiv (colouringTargetsEquiv f y D) _ _ fun p ↦ ?_
  change _ = if IsGluingWithLegs W D p.2.1 then
    cls R ((glueLegs W D p.2.1).recolour
      fun k ↦ p.1.1 ((freeLegs W D p.2.1).orderIsoOfFin rfl k).1) else 0
  by_cases h : IsGluingWithLegs W D p.2.1
  · rw [gluingTerm_of ((isGluingWithLegs_recolour D p.1.1 p.2.1).2 h), if_pos h,
      ← glueLegs_recolour D p.1.1 p.2.1]
    exact (cls_of _).symm
  · rw [gluingTerm_of_not (mt (isGluingWithLegs_recolour D p.1.1 p.2.1).1 h), if_neg h]

end Operator

end Canon.FiniteType
