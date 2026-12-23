import Canon.DGGPR.CobordismFunctor
import Canon.Lemmas.DGGPR.EmptyCobordism
import Canon.Lemmas.DGGPR.EmptyTheory
import Canon.Lemmas.TensorCat.ScalarPoint
import Canon.TensorCat.DualCoend
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Admissible cobordisms of colours without projective objects

The category with one object and the polynomials as endomorphisms has no projective object, so an
admissible decorated cobordism coloured by it has no component away from the incoming boundary.
The line on the surfaces without points is then a symmetric monoidal functor on the admissible
cobordisms with values in finite-dimensional spaces.

## Main results

* `StatementNotions.DGGPR.ScalarColours.isDualCoend_unit`, `ScalarColours.projective`: scalar colours.
* `StatementNotions.DGGPR.PolynomialPoint.not_projective`: there is no projective object.
* `StatementNotions.DGGPR.PolynomialPoint.isEmpty_carrier`: the admissible fillings have no points.
* `StatementNotions.DGGPR.isGluing_of_isEmpty`: cobordisms without points glue by adding weights.
* `StatementNotions.DGGPR.EmptyLine.isAdmissibleTQFT`: the line on the surfaces without points, for
  any colours; its fillings span and its cofillings separate.
-/

open BordismB CategoryTheory MonoidalCategory DGGPR TensorCat.ScalarPoint

noncomputable section

universe v u

namespace StatementNotions.DGGPR

open BordismB AlgebraicTopology RibbonGraphB Set in
/-- A cobordism without points is a gluing of two such if the weights add. -/
theorem isGluing_of_isEmpty {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {R S T : DecoratedSurface C} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (X : DecoratedCobordism R T) [IsEmpty M.toBordismB.carrier] [IsEmpty N.toBordismB.carrier]
    [IsEmpty X.toBordismB.carrier] (h : X.weight = M.weight + N.weight) : M.IsGluing N X := by
  have : IsEmpty R.surface.carrier := EmptyTheory.isEmpty_in M inferInstance
  have : IsEmpty S.surface.carrier := EmptyTheory.isEmpty_in N inferInstance
  have : IsEmpty T.surface.carrier := EmptyTheory.isEmpty_out N inferInstance
  refine ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, ?_, ?_, ?_, ?_, ?_⟩
  · exact BordismB.IsGluing.mk continuous_of_discreteTopology continuous_of_discreteTopology
      (fun x => isEmptyElim x) (fun x => isEmptyElim x) (Subsingleton.elim _ _)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  · exact Subsingleton.elim _ _
  · ext z
    exact isEmptyElim z.1
  · ext w
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
  · obtain ⟨β, hβ, -⟩ := S.surface.exists_isIntersectionForm_isLagrangian_of_isEmpty ⊥
    have hsub : Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1) := by
      have := isEmpty_singularSimplex (X := S.surface.carrier) 1
      unfold singularCohomologyB
      infer_instance
    refine ⟨β, hβ, ?_⟩
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero, h]

/-- The category with one object whose endomorphisms are the complex polynomials. -/
abbrev PolynomialPoint : Type := TensorCat.ScalarPoint (Polynomial ℂ)

namespace ScalarColours

variable {R : Type} [CommRing R]

/-- The complex linear structure. -/
@[instance_reducible]
def linear [Algebra ℂ R] : Linear ℂ (TensorCat.ScalarPoint R) where
  homModule _ _ := inferInstanceAs (Module ℂ R)
  smul_comp _ _ _ r f g := smul_mul_assoc r (scalar f) (scalar g)
  comp_smul _ _ _ f r g := mul_smul_comm r (scalar f) (scalar g)

/-- The symmetry is the identity. -/
@[instance_reducible]
def braided : BraidedCategory (TensorCat.ScalarPoint R) where
  braiding _ _ := Iso.refl _
  braiding_naturality_right _ _ _ f :=
    (mul_one (scalar f)).trans (one_mul (scalar f)).symm
  braiding_naturality_left f _ :=
    (mul_one (scalar f)).trans (one_mul (scalar f)).symm
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

/-- The object is its own dual on both sides. -/
@[instance_reducible]
def rigid : RigidCategory (TensorCat.ScalarPoint R) :=
  let pairing : ∀ X : TensorCat.ScalarPoint R, ExactPairing X X := fun _ =>
    { coevaluation' := (1 : R)
      evaluation' := (1 : R)
      coevaluation_evaluation' := by
        exact congrArg ((1 : R) * ·) (mul_one (1 : R))
      evaluation_coevaluation' := by
        exact congrArg ((1 : R) * ·) (mul_one (1 : R)) }
  { rightDual := fun X => { rightDual := X, exact := pairing X }
    leftDual := fun X => { leftDual := X, exact := pairing X } }

attribute [local instance] rigid

/-- The unit with the identity legs is the coend. -/
theorem isDualCoend_unit :
    TensorCat.IsDualCoend (𝟭 (TensorCat.ScalarPoint R)) (𝟙_ (TensorCat.ScalarPoint R))
      (fun _ => (1 : R)) := by
  let P : TensorCat.ScalarPoint R := 𝟙_ _
  refine ⟨fun X Y f => hom_ext (P := P) (Q := P) ?_, fun Z g hg =>
    ⟨g (𝟙_ _), fun L => hom_ext (P := P) (Q := P) ?_, fun h hh => ?_⟩⟩
  · simp [leftAdjointMate]
    change scalar f * (1 : R) = 1 * (scalar f * (1 * (1 * 1)))
    simp
  · exact one_mul _
  · exact hom_ext (P := P) (Q := P)
      ((one_mul (scalar h)).symm.trans (congrArg scalar (hh (𝟙_ _))))

/-- Over a field every object is projective. -/
theorem projective {K : Type} [Field K] (P : TensorCat.ScalarPoint K) : Projective P := by
  refine ⟨fun {E X} f e he => ?_⟩
  have h0 : scalar e ≠ (0 : K) := fun h => by
    have hk : (show X ⟶ X from (0 : K)) = 𝟙 X := he.left_cancellation _ _ (hom_ext
      (show scalar e * (0 : K) = scalar e * 1 by simp [h]))
    exact zero_ne_one (congrArg scalar hk)
  exact ⟨(scalar f / scalar e : K), hom_ext (div_mul_cancel₀ (scalar f) h0)⟩

end ScalarColours

namespace PolynomialPoint

open ScalarColours

/-- No object is projective: multiplication by the variable is epi and is not split. -/
theorem not_projective (P : PolynomialPoint) : ¬ Projective P := fun h => by
  have : Epi (show P ⟶ P from (Polynomial.X : Polynomial ℂ)) :=
    ⟨fun g g' e => hom_ext (mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℂ)) (congrArg scalar e))⟩
  obtain ⟨g, hg⟩ := h.factors (𝟙 P) (show P ⟶ P from (Polynomial.X : Polynomial ℂ))
  have e := congrArg (Polynomial.eval (0 : ℂ))
    (show scalar g * Polynomial.X = 1 from congrArg scalar hg)
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_zero, Polynomial.eval_one] at e
  exact zero_ne_one e

attribute [local instance] rigid

/-- An admissible cobordism out of a surface without points has no points. -/
theorem isEmpty_carrier {R S : DecoratedSurface PolynomialPoint} [IsEmpty R.surface.carrier]
    (M : DecoratedCobordism R S) (h : M.IsAdmissible) : IsEmpty M.toBordismB.carrier := ⟨fun x => by
  obtain ⟨_, _, _, _, _, hP⟩ := h x (by
    rw [Set.range_eq_empty]
    exact Set.disjoint_empty _)
  exact not_projective _ hP⟩

end PolynomialPoint

namespace EmptyLine

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The line on a surface without points, nothing on the others. -/
def obj (S : DecoratedSurface C) : FGModuleCat.{0} ℂ :=
  FGModuleCat.of ℂ (EmptyTheory.Space S)

/-- The value is carried along the cobordisms without points. -/
def map {S T : DecoratedSurface C} (M : DecoratedCobordism S T)
    (_ : M.IsAdmissible) : obj S ⟶ obj T :=
  FGModuleCat.ofHom (EmptyTheory.linMap M)

/-- The product of values. -/
def mul (S T : DecoratedSurface C) : obj S ⊗ obj T ≅ obj (S.sum T) :=
  (EmptyTheory.tensor S T).toFGModuleCatIso

/-- The line of the empty surface. -/
def unit : 𝟙_ (FGModuleCat.{0} ℂ) ≅ obj (DecoratedSurface.empty : DecoratedSurface C) :=
  LinearEquiv.toFGModuleCatIso
    ({ toFun := fun z _ => z
       invFun := fun f => f ⟨inferInstance⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
      ℂ ≃ₗ[ℂ] EmptyTheory.Space (DecoratedSurface.empty : DecoratedSurface C))

/-- The line on the surfaces without points is a functor on the admissible cobordisms. -/
theorem isAdmissibleTQFT : IsAdmissibleTQFT (C := C) obj map mul unit where
  map_congr M M' _ _ h :=
    ObjectProperty.hom_ext _ (EmptyTheory.isGraphFunctor.map_congr M M' h)
  map_id S I _ h := ObjectProperty.hom_ext _ (EmptyTheory.isGraphFunctor.map_id S I h)
  map_comp M₁ M₂ X _ _ _ h :=
    ObjectProperty.hom_ext _ (EmptyTheory.isGraphFunctor.map_comp M₁ M₂ X h)
  μ_natural M M' X _ _ _ h :=
    ObjectProperty.hom_ext _ (EmptyTheory.isGraphFunctor.μ_natural M M' X h)
  associativity S T U A _ h :=
    ObjectProperty.hom_ext _ (EmptyTheory.isGraphFunctor.associativity S T U A h)
  left_unitality S L _ h :=
    ObjectProperty.hom_ext _ (EmptyTheory.isGraphFunctor.left_unitality S L h)
  right_unitality S R _ h :=
    ObjectProperty.hom_ext _ (EmptyTheory.isGraphFunctor.right_unitality S R h)
  braided S T B _ h := ObjectProperty.hom_ext _ (EmptyTheory.isGraphFunctor.braided S T B h)

/-- Equal maps have equal values. -/
theorem apply_eq {V W : FGModuleCat.{0} ℂ} {f g : V ⟶ W} (h : f = g) (x : V) :
    f.hom.hom x = g.hom.hom x :=
  h ▸ rfl

/-- The fillings without points span. -/
theorem eq_zero_of_fillings (S : DecoratedSurface C) (f : obj S ⟶ obj (DecoratedSurface.empty : DecoratedSurface C))
    (hf : ∀ (N : DecoratedCobordism DecoratedSurface.empty S) (hN : N.IsAdmissible),
      map N hN ≫ f = 0) : f = 0 := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  by_cases hS : IsEmpty S.surface.carrier
  · let N := DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C) S 0
    have hN : N.IsAdmissible := fun y => isEmptyElim y
    have h1 : x = x ⟨hS⟩ • (EmptyTheory.linMap N fun _ => (1 : ℂ)) := by
      funext h
      exact ((congrArg (x ⟨hS⟩ * ·) (EmptyTheory.linMap_of_isEmpty N inferInstance
        (fun _ => (1 : ℂ)) ⟨inferInstance⟩ h)).trans (mul_one _)).symm
    refine (congrArg f.hom.hom h1).trans ((LinearMap.map_smul f.hom.hom _ _).trans ?_)
    exact (congrArg (x ⟨hS⟩ • ·) (apply_eq (hf N hN) fun _ => (1 : ℂ))).trans (smul_zero _)
  · rw [show x = 0 from funext fun h => absurd h.down hS, map_zero]
    rfl

/-- The cofillings without points separate. -/
theorem eq_zero_of_cofillings (S : DecoratedSurface C) (x : obj (DecoratedSurface.empty : DecoratedSurface C) ⟶ obj S)
    (hx : ∀ (N : DecoratedCobordism S DecoratedSurface.empty) (hN : N.IsAdmissible),
      x ≫ map N hN = 0) : x = 0 := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun y => funext fun h => ?_)
  have := h.down
  let N := DecoratedCobordism.ofIsEmpty S (DecoratedSurface.empty : DecoratedSurface C) 0
  exact (EmptyTheory.linMap_of_isEmpty N inferInstance (x.hom.hom y) h ⟨inferInstance⟩).symm.trans
    (congrFun (apply_eq (hx N fun w => isEmptyElim w) y) ⟨inferInstance⟩)

/-- On a surface with points the line is zero, so the maps of fillings are. -/
theorem map_eq_zero_of_nonempty (S : DecoratedSurface C) [Nonempty S.surface.carrier]
    (N : DecoratedCobordism DecoratedSurface.empty S) (hN : N.IsAdmissible) : map N hN = 0 :=
  FGModuleCat.hom_ext (LinearMap.ext fun _ => funext fun h =>
    (not_isEmpty_of_nonempty S.surface.carrier h.down).elim)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A multiple of the identity of the line of the empty surface vanishes only with the factor. -/
theorem eq_zero_of_smul_eq_zero {c : ℂ}
    (h : c • 𝟙 (obj (DecoratedSurface.empty : DecoratedSurface C)) = 0) : c = 0 :=
  (mul_one c).symm.trans (congrFun (apply_eq h fun _ => (1 : ℂ)) ⟨inferInstance⟩)

/-- The fillings without points of one surface have one vector. -/
theorem map_eq_of_isEmpty {R S : DecoratedSurface C} (N N' : DecoratedCobordism R S)
    (hN : N.IsAdmissible) (hN' : N'.IsAdmissible) (he : IsEmpty N.toBordismB.carrier)
    (he' : IsEmpty N'.toBordismB.carrier) : map N hN = map N' hN' :=
  FGModuleCat.hom_ext (LinearMap.ext fun x => funext fun h =>
    (EmptyTheory.linMap_of_isEmpty N he x ⟨EmptyTheory.isEmpty_in N he⟩ h).trans
      (EmptyTheory.linMap_of_isEmpty N' he' x ⟨EmptyTheory.isEmpty_in N he⟩ h).symm)

/-- A filling without points followed by a cofilling without points is the identity. -/
theorem map_comp_map_of_isEmpty {S : DecoratedSurface C}
    (N : DecoratedCobordism DecoratedSurface.empty S)
    (N' : DecoratedCobordism S DecoratedSurface.empty) (hN : N.IsAdmissible)
    (hN' : N'.IsAdmissible) (he : IsEmpty N.toBordismB.carrier)
    (he' : IsEmpty N'.toBordismB.carrier) :
    map N hN ≫ map N' hN' = 𝟙 (obj (DecoratedSurface.empty : DecoratedSurface C)) :=
  FGModuleCat.hom_ext (LinearMap.ext fun x => funext fun h =>
    (EmptyTheory.linMap_of_isEmpty N' he' _ ⟨EmptyTheory.isEmpty_out N he⟩ h).trans
      (EmptyTheory.linMap_of_isEmpty N he x ⟨inferInstance⟩ _))

end EmptyLine

end StatementNotions.DGGPR

end
