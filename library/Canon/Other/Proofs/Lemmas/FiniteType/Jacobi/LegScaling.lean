import Canon.Other.Proofs.Lemmas.FiniteType.Wheeling.Intertwine
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighting diagrams by their legs

A weight for each colour multiplies a diagram by the product of the weights of its legs. This is
multiplicative for the disjoint union, commutes with spreading colours, and with the diagrammatic
operators on a colour of weight one. With weight zero on one colour it deletes the diagrams that
have a leg of that colour.

## Main definitions

* `Canon.FiniteType.OpenJacobiSpace.legScale`: the weighting.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

variable {R : Type*} [CommRing R] {C C' : Type*}

namespace JacobiDiagram

/-- The product of the weights of the legs. -/
def legWeight {X : Skeleton} (c : C → R) (D : JacobiDiagram X C) : R :=
  ∏ j, c (D.colour j)

/-- Isomorphic diagrams have the same weight. -/
theorem Iso.legWeight_eq {X : Skeleton} {D D' : JacobiDiagram X C} (e : D.Iso D') (c : C → R) :
    D.legWeight c = D'.legWeight c :=
  Fintype.prod_equiv e.legEquiv _ _ fun j ↦ congrArg c (e.colour_comp j).symm

/-- The weight of a disjoint union is the product of the weights. -/
theorem legWeight_stack (c : C → R) (D D' : JacobiDiagram (Skeleton.strands 0) C) :
    (D.stack D').legWeight c = D.legWeight c * D'.legWeight c := by
  refine (Fin.prod_univ_add _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact Finset.prod_congr rfl fun j _ ↦ congrArg c (Fin.append_left D.colour D'.colour j)
  · exact Finset.prod_congr rfl fun j _ ↦ congrArg c (Fin.append_right D.colour D'.colour j)

/-- Gluing at a colour of weight one keeps the weight. -/
theorem legWeight_glueLegs [DecidableEq C] {C₁ : Type*}
    {W : JacobiDiagram (Skeleton.circles 0) C₁} {D : JacobiDiagram (Skeleton.circles 0) C}
    {y : C} {c : C → R} (hc : c y = 1) (s : LegTargets W D y) :
    (glueLegs W D s.1).legWeight c = D.legWeight c := by
  let ι : Fin (glueLegs W D s.1).numLegs ↪ Fin D.numLegs :=
    ((freeLegs W D s.1).orderEmbOfFin rfl).toEmbedding
  refine Eq.trans (Finset.prod_map Finset.univ ι fun b ↦ c (D.colour b)).symm
    (Finset.prod_subset (Finset.subset_univ _) fun b _ hb ↦ ?_)
  obtain ⟨j, rfl⟩ : b ∈ Set.range s.1 := by
    by_contra h
    refine hb ?_
    have hf : b ∈ freeLegs W D s.1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    exact Finset.mem_map.2 ⟨((freeLegs W D s.1).orderIsoOfFin rfl).symm ⟨b, hf⟩,
      Finset.mem_univ _,
      congrArg Subtype.val (((freeLegs W D s.1).orderIsoOfFin rfl).apply_symm_apply ⟨b, hf⟩)⟩
  rw [s.2 j, hc]

end JacobiDiagram

namespace OpenJacobiSpace

variable (c : C → R)

/-- The linear map that multiplies each diagram by the product of the weights of its legs. -/
def legScale : OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C :=
  JacobiModule.lift
    (fun D ↦ D.1.legWeight c • (JacobiModule.mk D.1 D.2 : OpenJacobiSpace R C)) fun r hr ↦
    linearCombination_relation_eq_zero isStablePredicate_hasNoClosedComponent
      (fun D ↦ D.1.legWeight c • (JacobiModule.mk D.1 D.2 : OpenJacobiSpace R C))
      (fun _ _ e ↦ congrArg₂ (· • ·) (e.legWeight_eq c) (JacobiModule.mk_eq_of_iso _ _ e))
      (by
        rintro ⟨D, hD⟩ ⟨_, hD'⟩ w rfl
        change D.legWeight c • _ + D.legWeight c • _ = (0 : OpenJacobiSpace R C)
        rw [← smul_add, JacobiModule.mk_add_mk_flipVertex w hD hD', smul_zero])
      (by
        rintro ⟨D, hD⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ u i w j huw he rfl rfl
        change D.legWeight c • _ + D.legWeight c • _ + D.legWeight c • _ =
          (0 : OpenJacobiSpace R C)
        rw [← smul_add, ← smul_add, JacobiModule.mk_add_mk_ihxCycle huw he hD h₁ h₂, smul_zero])
      r hr

/-- Scaling the legs on the class of a diagram. -/
@[simp]
theorem legScale_mk (D : JacobiDiagram (Skeleton.circles 0) C) (h : D.HasNoClosedComponent) :
    legScale c (JacobiModule.mk D h) = D.legWeight c • JacobiModule.mk D h :=
  JacobiModule.lift_mk _ _ D h

variable {c}

/-- Scaling the legs respects the product. -/
theorem legScale_mul (a b : StarredSpace R (Skeleton.strands 0) C) :
    (legScale c (a * b) : StarredSpace R (Skeleton.strands 0) C) =
      (legScale c a : StarredSpace R (Skeleton.strands 0) C) * legScale c b := by
  let L : StarredSpace R (Skeleton.strands 0) C →ₗ[R] StarredSpace R (Skeleton.strands 0) C :=
    legScale c
  refine LinearMap.congr_fun₂ (f := (LinearMap.mul R _).compr₂ L)
    (g := (LinearMap.mul R _).compl₁₂ L L)
    (JacobiModule.linearMap_ext fun D hD ↦ JacobiModule.linearMap_ext fun D' hD' ↦ ?_) a b
  have hl : ∀ (E : JacobiDiagram (Skeleton.strands 0) C) (hE : E.HasNoClosedComponent),
      L (JacobiModule.mk E hE) = E.legWeight c • JacobiModule.mk E hE := legScale_mk c
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    JacobiSpace.mk_mul_mk, hl, smul_mul_smul_comm, legWeight_stack]

/-- Scaling the legs keeps one. -/
theorem legScale_one :
    (legScale c (1 : StarredSpace R (Skeleton.strands 0) C) :
      StarredSpace R (Skeleton.strands 0) C) = 1 := by
  refine (legScale_mk c (bare 0 C) JacobiSpace.hasNoClosedComponent_bare).trans ?_
  rw [show (bare 0 C).legWeight c = 1 from Fintype.prod_empty (ι := Fin 0) _, one_smul]
  rfl

/-- Scalings compose by multiplying the scalars. -/
theorem legScale_legScale (c c' : C → R) (x : OpenJacobiSpace R C) :
    legScale c (legScale c' x) = legScale (c * c') x := by
  refine LinearMap.congr_fun (f := legScale c ∘ₗ legScale c') (g := legScale (c * c'))
    (JacobiModule.linearMap_ext fun D hD ↦ ?_) x
  simp only [LinearMap.comp_apply, legScale_mk, map_smul, smul_smul, legWeight, Pi.mul_apply,
    Finset.prod_mul_distrib, mul_comm]

/-- Spreading colours commutes with weights that agree. -/
theorem legScale_pullColour [Fintype C] [DecidableEq C'] (f : C → C') (c : C' → R)
    (x : OpenJacobiSpace R C') :
    legScale (c ∘ f) (pullColour R f x) = pullColour R f (legScale c x) := by
  refine LinearMap.congr_fun (f := legScale (c ∘ f) ∘ₗ pullColour R f)
    (g := pullColour R f ∘ₗ legScale c) (JacobiModule.linearMap_ext fun D hD ↦ ?_) x
  simp only [LinearMap.comp_apply, pullColour_mk, legScale_mk, map_smul, colouringSum, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [JacobiSpace.cls_of (show (D.recolour σ.1).HasNoClosedComponent from hD), legScale_mk]
  exact congrArg (· • _) (Finset.prod_congr rfl fun j _ ↦ congrArg c (σ.2 j))

variable [DecidableEq C] {y : C}

/-- A diagrammatic operator on a colour of weight one commutes with the weighting. -/
theorem diagrammaticOperator_legScale {C₁ : Type*} (W : JacobiDiagram (Skeleton.circles 0) C₁)
    (hc : c y = 1) (x : OpenJacobiSpace R C) :
    diagrammaticOperator R W y (legScale c x) = legScale c (diagrammaticOperator R W y x) := by
  refine LinearMap.congr_fun (f := diagrammaticOperator R W y ∘ₗ legScale c)
    (g := legScale c ∘ₗ diagrammaticOperator R W y)
    (JacobiModule.linearMap_ext fun D hD ↦ ?_) x
  simp only [LinearMap.comp_apply, legScale_mk, map_smul, diagrammaticOperator_mk, gluingSum,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : IsGluingWithLegs W D s.1
  · rw [gluingTerm_of h, legScale_mk, legWeight_glueLegs hc s]
  · simp [gluingTerm_of_not h]

/-- The wheeling map of a colour of weight one commutes with the weighting. -/
theorem wheelingMap_legScale [Algebra ℚ R] (hc : c y = 1) (x : OpenJacobiSpace R C) :
    wheelingMap R y (legScale c x) = legScale c (wheelingMap R y x) :=
  (map_wheelingMap (T := legScale c)
    (fun n v ↦ (diagrammaticOperator_legScale (wheel n) hc v).symm) x).symm

end OpenJacobiSpace

end Canon.FiniteType
