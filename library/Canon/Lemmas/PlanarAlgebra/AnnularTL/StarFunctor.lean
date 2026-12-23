/-
Hilbert representations of annular Temperley–Lieb categories are their star functors.
-/
import Canon.Analysis.InnerProductSpace.Hil
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws
import Canon.PlanarAlgebra.AnnularTL.Representation

/-!
# Annular Temperley–Lieb categories and their star functors

The objects of an annular Temperley–Lieb category at the loop value `δ` are circles with marked
points.  Its morphisms are the combinations of annular diagrams up to isotopies that may turn either
circle through whole turns.  A Hilbert representation is the same as a linear functor from this
category to Hilbert spaces that takes the reflection of diagrams to adjoints.

## Main results

* `AnnularTL.AnnularCategory`: the category of a selection of diagrams.
* `AnnularTL.HilbertRep.exists_toFunctor_eq_iff`, `AnnularTL.HilbertRep.toFunctor_injective`: the
  Hilbert representations are the star functors.
* `AnnularTL.unshadedRep_iff_isStarFunctor`: all diagrams between circles with an even number of
  points.

This file contains lemmas and auxiliary definitions only.
-/

universe u

noncomputable section

namespace AnnularTL

open CategoryTheory Finsupp
open scoped ComplexConjugate

variable {X : Type} {size : X → ℕ} {A : ∀ x y, Diagram (size x) (size y) → Prop} {δ : ℝ} {x y z : X}

/-- The selected diagrams contain the radial ones and are closed under gluing and reflection. -/
class IsClosedSelection (size : X → ℕ) (A : ∀ x y, Diagram (size x) (size y) → Prop) : Prop where
  id (x : X) : A x x (Diagram.id (size x))
  comp {x y z : X} {E : Diagram (size y) (size z)} {D : Diagram (size x) (size y)} :
    A y z E → A x y D → A x z (E.comp D)
  adjoint {x y : X} {D : Diagram (size x) (size y)} : A x y D → A y x D.adjoint

instance : IsClosedSelection ShadedObj.size Diagram.IsShaded :=
  ⟨Diagram.isShaded_id, Diagram.IsShaded.comp, Diagram.IsShaded.adjoint⟩

instance {size : X → ℕ} : IsClosedSelection size fun _ _ _ => True :=
  ⟨fun _ => trivial, fun _ _ => trivial, fun _ => trivial⟩

/-- Diagrams that differ by whole turns of the circles are equivalent. -/
instance turns (A : ∀ x y, Diagram (size x) (size y) → Prop) (x y : X) :
    Setoid {D // A x y D} where
  r D D' := D.1.LooselyEquivalent D'.1
  iseqv := ⟨fun D => .refl D.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- An object of the annular Temperley–Lieb category of the selected diagrams at the loop value
`δ`. -/
structure AnnularCategory (size : X → ℕ) (A : ∀ x y, Diagram (size x) (size y) → Prop)
    (δ : ℝ) where
  /-- The circle with its marked points. -/
  circle : X

namespace AnnularCategory

variable [hA : IsClosedSelection size A]

/-- The composite of the classes of two diagrams, each erased circle counting `δ`. -/
def glue (δ : ℝ) (D : Quotient (turns A x y)) (E : Quotient (turns A y z)) :
    Quotient (turns A x z) →₀ ℂ :=
  Quotient.liftOn₂ D E
    (fun D E => single ⟦⟨E.1.comp D.1, hA.comp E.2 D.2⟩⟧ ((δ : ℂ) ^ E.1.circles D.1))
    fun _ _ _ _ hD hE => congrArg₂ single (Quotient.sound (hE.comp hD).1)
      (congrArg ((δ : ℂ) ^ ·) (hE.comp hD).2.symm)

/-- The composite of two combinations of diagrams. -/
def comp (δ : ℝ) : (Quotient (turns A x y) →₀ ℂ) →ₗ[ℂ]
    (Quotient (turns A y z) →₀ ℂ) →ₗ[ℂ] (Quotient (turns A x z) →₀ ℂ) :=
  linearCombination ℂ fun D => linearCombination ℂ fun E => glue δ D E

/-- The composite of two multiples of diagrams. -/
theorem comp_single (D : Quotient (turns A x y)) (E : Quotient (turns A y z)) (a b : ℂ) :
    comp δ (single D a) (single E b) = a • b • glue δ D E := by
  simp [comp]

/-- The annular Temperley–Lieb category. -/
instance : Category (AnnularCategory size A δ) where
  Hom x y := Quotient (turns A x.circle y.circle) →₀ ℂ
  id x := single ⟦⟨Diagram.id (size x.circle), hA.id x.circle⟩⟧ 1
  comp f g := comp δ f g
  id_comp f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg]
    | single D a =>
      induction D using Quotient.inductionOn with | _ D
      simp [comp_single, glue, Diagram.comp_id, Diagram.circles_id_right]
  comp_id f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg]
    | single D a =>
      induction D using Quotient.inductionOn with | _ D
      simp [comp_single, glue, Diagram.id_comp, Diagram.circles_id_left]
  assoc f g h := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
    | single D a =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
      | single E b =>
        induction h using Finsupp.induction_linear with
        | zero => simp
        | add h h' hh hh' => simp only [map_add, hh, hh']
        | single F c =>
          induction D using Quotient.inductionOn with | _ D
          induction E using Quotient.inductionOn with | _ E
          induction F using Quotient.inductionOn with | _ F
          simp only [comp_single, glue, Quotient.liftOn₂_mk, smul_single, smul_eq_mul]
          refine congrArg₂ single
            (congrArg _ (Subtype.ext (Diagram.comp_assoc F.1 E.1 D.1).symm)) ?_
          have h := congrArg (fun n : ℕ => (δ : ℂ) ^ n) (Diagram.circles_assoc F.1 E.1 D.1)
          simp only [pow_add] at h
          linear_combination (a * b * c) * h

/-- The reflection of a combination of diagrams, with conjugate coefficients. -/
def reflect (f : Quotient (turns A x y) →₀ ℂ) : Quotient (turns A y x) →₀ ℂ :=
  mapDomain (Quotient.map (fun D => ⟨D.1.adjoint, hA.adjoint D.2⟩) fun _ _ h =>
      Diagram.LooselyEquivalent.adjoint h)
    (mapRange conj (map_zero _) f)

/-- The reflection of a multiple of a diagram. -/
theorem reflect_single (D : {D // A x y D}) (a : ℂ) :
    reflect (single ⟦D⟧ a) = single ⟦⟨D.1.adjoint, hA.adjoint D.2⟩⟧ (conj a) := by
  simp [reflect]

/-- Reflection is additive. -/
theorem reflect_add (f g : Quotient (turns A x y) →₀ ℂ) :
    reflect (f + g) = reflect f + reflect g := by
  rw [reflect, mapRange_add (map_add conj), mapDomain_add, reflect, reflect]

/-- A diagram as a morphism. -/
def diagram (δ : ℝ) (D : {D // A x y D}) :
    (⟨x⟩ : AnnularCategory size A δ) ⟶ (⟨y⟩ : AnnularCategory size A δ) :=
  (single ⟦D⟧ 1 : Quotient (turns A x y) →₀ ℂ)

/-- A functor from an annular category to Hilbert spaces is a star functor if it is linear and takes
reflections to adjoints. -/
def IsStarFunctor (F : AnnularCategory size A δ ⥤ Hil.{u}) : Prop :=
  ∀ x y : AnnularCategory size A δ,
    (∃ L : (Quotient (turns A x.circle y.circle) →₀ ℂ) →ₗ[ℂ] (F.obj x →L[ℂ] F.obj y),
      ∀ f : x ⟶ y, F.map f = L f) ∧
    ∀ (f : x ⟶ y) (v : F.obj x) (w : F.obj y),
      inner ℂ (F.map f v) w = inner ℂ v (F.map (reflect f) w)

end AnnularCategory

namespace HilbertRep

open AnnularCategory

/-- The operator of a combination of diagrams. -/
def operator (V : HilbertRep.{u} size A δ) (x y : X) :
    (Quotient (turns A x y) →₀ ℂ) →ₗ[ℂ] (V.space x →L[ℂ] V.space y) :=
  linearCombination ℂ (Quotient.lift V.map V.map_eq_of_looselyEquivalent)

/-- The operator of a multiple of a diagram. -/
theorem operator_single (V : HilbertRep.{u} size A δ) (D : {D // A x y D}) (a : ℂ) :
    V.operator x y (single ⟦D⟧ a) = a • V.map D :=
  linearCombination_single ℂ a (⟦D⟧ : Quotient (turns A x y))

variable [hA : IsClosedSelection size A]

/-- The linear functor of a Hilbert representation. -/
def toFunctor (V : HilbertRep.{u} size A δ) : AnnularCategory size A δ ⥤ Hil.{u} where
  obj x := ⟨V.space x.circle⟩
  map {x y} f := V.operator x.circle y.circle f
  map_id x := (V.operator_single _ 1).trans ((one_smul ℂ _).trans (V.map_id x.circle _))
  map_comp {x y z} f g := by
    change V.operator x.circle z.circle (AnnularCategory.comp δ f g) =
      (V.operator y.circle z.circle g).comp (V.operator x.circle y.circle f)
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' =>
      rw [map_add, LinearMap.add_apply, map_add, hf, hf', map_add, ContinuousLinearMap.comp_add]
    | single D a =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g g' hg hg' => rw [map_add, map_add, hg, hg', map_add, ContinuousLinearMap.add_comp]
      | single E b =>
        induction D using Quotient.inductionOn with | _ D
        induction E using Quotient.inductionOn with | _ E
        rw [comp_single, map_smul, map_smul, glue, Quotient.liftOn₂_mk, operator_single,
          operator_single, operator_single, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, V.map_comp E D (hA.comp E.2 D.2), smul_comm a b]

/-- The Hilbert representation of a star functor. -/
def ofFunctor (F : AnnularCategory size A δ ⥤ Hil.{u}) (hF : IsStarFunctor F) :
    HilbertRep.{u} size A δ where
  space x := F.obj ⟨x⟩
  map D := F.map (diagram δ D)
  map_eq_of_looselyEquivalent D D' h := by
    rw [diagram, diagram, Quotient.sound (a := D) (b := D') h]
  map_id x _ := F.map_id ⟨x⟩
  map_comp {x y z} E D h := by
    obtain ⟨L, hL⟩ := (hF ⟨x⟩ ⟨z⟩).1
    refine (F.map_comp (diagram δ D) (diagram δ E)).symm.trans ?_
    rw [hL, hL]
    refine Eq.trans ?_ (L.map_smul _ _)
    refine congrArg L ((comp_single _ _ 1 1).trans ?_)
    simp [glue, diagram]
  inner_map {x y} D h v w := by
    refine ((hF ⟨x⟩ ⟨y⟩).2 (diagram δ D) v w).trans ?_
    rw [diagram, reflect_single, map_one]
    rfl

/-- The functor of a Hilbert representation gives it back. -/
theorem ofFunctor_toFunctor (V : HilbertRep.{u} size A δ) (h : IsStarFunctor V.toFunctor) :
    ofFunctor V.toFunctor h = V := by
  have hV : ∀ {x y : X} (D : {D // A x y D}), V.toFunctor.map (diagram δ D) = V.map D := fun D =>
    (V.operator_single D 1).trans (one_smul ℂ _)
  obtain ⟨S, m, _, _, _, _⟩ := V
  simp only [ofFunctor]
  congr
  funext x y D
  exact hV D

/-- The reflected combination acts as the adjoint. -/
theorem inner_operator (V : HilbertRep.{u} size A δ) (f : Quotient (turns A x y) →₀ ℂ)
    (v : V.space x) (w : V.space y) :
    inner ℂ (V.operator x y f v) w = inner ℂ v (V.operator y x (reflect f) w) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [reflect]
  | add f g hf hg =>
    rw [reflect_add, map_add, map_add, _root_.add_apply, _root_.add_apply, inner_add_left,
      inner_add_right, hf, hg]
  | single D a =>
    induction D using Quotient.inductionOn with | _ D
    rw [reflect_single, operator_single, operator_single, _root_.smul_apply, _root_.smul_apply,
      inner_smul_left, inner_smul_right, V.inner_map D (hA.adjoint D.2)]

/-- The functor of a Hilbert representation is a star functor. -/
theorem isStarFunctor_toFunctor (V : HilbertRep.{u} size A δ) : IsStarFunctor V.toFunctor :=
  fun x y => ⟨⟨V.operator x.circle y.circle, fun _ => rfl⟩, V.inner_operator⟩

/-- **Hilbert representations are star functors.** -/
theorem exists_toFunctor_eq_iff (F : AnnularCategory size A δ ⥤ Hil.{u}) :
    (∃ V : HilbertRep.{u} size A δ, V.toFunctor = F) ↔ IsStarFunctor F := by
  constructor
  · rintro ⟨V, rfl⟩
    exact V.isStarFunctor_toFunctor
  · intro h
    refine ⟨ofFunctor F h, Functor.hext (fun _ => rfl) fun x y f => heq_of_eq ?_⟩
    obtain ⟨⟨L, hL⟩, -⟩ := h x y
    have h1 : (ofFunctor F h).operator x.circle y.circle = L := by
      refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
      induction D using Quotient.inductionOn with | _ D
      exact ((operator_single _ D 1).trans (one_smul ℂ _)).trans (hL _)
    exact (congrArg (fun L' => L' f) h1).trans (hL f).symm

/-- A Hilbert representation is determined by its functor. -/
theorem toFunctor_injective : Function.Injective (toFunctor.{u} (A := A) (δ := δ)) :=
    fun V W h => by
  have hV := V.isStarFunctor_toFunctor
  have hW := W.isStarFunctor_toFunctor
  rw [← ofFunctor_toFunctor V hV, ← ofFunctor_toFunctor W hW]
  congr

end HilbertRep

/-- **The representations of the unshaded annular category are its star functors.** -/
theorem unshadedRep_iff_isStarFunctor
    (F : AnnularCategory unshadedSize (fun _ _ _ => True) δ ⥤ Hil.{u}) :
    (∃! V : UnshadedRep.{u} δ, V.toFunctor = F) ↔ AnnularCategory.IsStarFunctor F := by
  rw [← HilbertRep.exists_toFunctor_eq_iff]
  exact ⟨fun ⟨V, hV, _⟩ => ⟨V, hV⟩, fun ⟨V, hV⟩ =>
    ⟨V, hV, fun W hW => HilbertRep.toFunctor_injective (hW.trans hV.symm)⟩⟩

end AnnularTL
