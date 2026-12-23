import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.EqToHom

/-!
# The monoidal category of sliced diagrams

Lists of coloured oriented ends and isotopy classes of sliced diagrams between them form a
category under stacking. Placing side by side makes it a strict monoidal category.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe u v

namespace SlicedTangle

/-- The objects of the category of coloured framed tangles with coupons, in sliced-diagram form:
finite sequences of coloured oriented ends. The category is `DiagramCategory.category`; it is
monoidal by `DiagramCategory.monoidalCategory`.


-/
@[ext]
structure DiagramCategory (κ : Type u)
    (_Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v) : Type u where
  /-- The ends, from left to right. -/
  ends : List (TangleEnd κ)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Isotopy of sliced diagrams, as a setoid. -/
def isotopySetoid (s t : List (TangleEnd κ)) : Setoid (SlicedTangle κ Coupon s t) :=
  ⟨Equivalent, locallyEquivalent_equivalence⟩

namespace DiagramCategory

/-- Isotopy classes of diagrams between two objects. -/
def Hom (X Y : DiagramCategory κ Coupon) : Type (max u v) :=
  Quotient (isotopySetoid (Coupon := Coupon) X.ends Y.ends)

/-- The class of a diagram. -/
def classOf {X Y : DiagramCategory κ Coupon} (d : SlicedTangle κ Coupon X.ends Y.ends) : Hom X Y :=
  Quotient.mk _ d

/-- The category of coloured framed tangles in sliced-diagram form: a morphism is a class of
diagrams up to the Turaev moves, the composite is got by stacking and the identity has vertical
strands only.


-/
instance category : Category.{max u v} (DiagramCategory κ Coupon) where
  Hom := Hom
  id X := classOf (SlicedTangle.id X.ends)
  comp f g := Quotient.map₂ SlicedTangle.comp (fun _ _ h _ _ h' => LocallyEquivalent.comp h h') f g
  id_comp f := Quotient.inductionOn f fun d => congrArg classOf (SlicedTangle.ext (by simp))
  comp_id f := Quotient.inductionOn f fun d => congrArg classOf (SlicedTangle.ext (by simp))
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ =>
    congrArg classOf (SlicedTangle.ext (List.append_assoc _ _ _))

/-- The morphism of a diagram. -/
def homMk {X Y : DiagramCategory κ Coupon} (d : SlicedTangle κ Coupon X.ends Y.ends) : X ⟶ Y :=
  classOf d

variable {X Y Z : DiagramCategory κ Coupon}

theorem hom_ind {P : (X ⟶ Y) → Prop} (f : X ⟶ Y) (h : ∀ d, P (homMk d)) : P f :=
  Quotient.inductionOn f h

theorem homMk_comp (d : SlicedTangle κ Coupon X.ends Y.ends)
    (e : SlicedTangle κ Coupon Y.ends Z.ends) : homMk d ≫ homMk e = homMk (d.comp e) := rfl

theorem id_eq_homMk (X : DiagramCategory κ Coupon) : 𝟙 X = homMk (SlicedTangle.id X.ends) := rfl

theorem eqToHom_eq_homMk (h : X = Y) :
    eqToHom h = homMk ((SlicedTangle.id X.ends).copy rfl (congrArg DiagramCategory.ends h)) := by
  subst h; rfl

theorem homMk_eq_of_slices {d e : SlicedTangle κ Coupon X.ends Y.ends}
    (h : d.slices = e.slices) : homMk d = homMk e :=
  congrArg classOf (SlicedTangle.ext h)

theorem homMk_eq_of_wordIsotopic {d e : SlicedTangle κ Coupon X.ends Y.ends}
    (h : WordIsotopic X.ends Y.ends d.slices e.slices) : homMk d = homMk e :=
  Quotient.sound h.2.2

/-- Tensor product by placing side by side. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (DiagramCategory κ Coupon) where
  tensorObj X Y := ⟨X.ends ++ Y.ends⟩
  whiskerLeft X _ _ f := Quotient.map (SlicedTangle.whiskerLeft X.ends)
    (fun _ _ h => LocallyEquivalent.whiskerLeft X.ends h) f
  whiskerRight f Y := Quotient.map (fun d => d.whiskerRight Y.ends)
    (fun _ _ h => LocallyEquivalent.whiskerRight h Y.ends) f
  tensorUnit := ⟨[]⟩
  associator _ _ _ := eqToIso (DiagramCategory.ext (List.append_assoc _ _ _))
  leftUnitor _ := eqToIso (DiagramCategory.ext (List.nil_append _))
  rightUnitor _ := eqToIso (DiagramCategory.ext (List.append_nil _))

@[simp]
theorem ends_tensorObj (X Y : DiagramCategory κ Coupon) :
    (MonoidalCategoryStruct.tensorObj X Y).ends = X.ends ++ Y.ends := rfl

@[simp]
theorem ends_tensorUnit : (𝟙_ (DiagramCategory κ Coupon)).ends = [] := rfl

theorem whiskerLeft_homMk (W : DiagramCategory κ Coupon)
    (d : SlicedTangle κ Coupon X.ends Y.ends) :
    W ◁ homMk d = homMk (d.whiskerLeft W.ends) := rfl

theorem homMk_whiskerRight (d : SlicedTangle κ Coupon X.ends Y.ends)
    (W : DiagramCategory κ Coupon) :
    homMk d ▷ W = homMk (d.whiskerRight W.ends) := rfl

theorem tensorHom_homMk {X' Y' : DiagramCategory κ Coupon}
    (d : SlicedTangle κ Coupon X.ends Y.ends) (e : SlicedTangle κ Coupon X'.ends Y'.ends) :
    homMk d ⊗ₘ homMk e = homMk (d.tensor e) := rfl

theorem associator_hom_eq :
    (α_ X Y Z).hom = eqToHom (DiagramCategory.ext (List.append_assoc _ _ _)) := rfl

theorem associator_inv_eq :
    (α_ X Y Z).inv = eqToHom (DiagramCategory.ext (List.append_assoc _ _ _).symm) := rfl

theorem leftUnitor_hom_eq : (λ_ X).hom = eqToHom (DiagramCategory.ext (List.nil_append _)) := rfl

theorem rightUnitor_hom_eq : (ρ_ X).hom = eqToHom (DiagramCategory.ext (List.append_nil _)) := rfl

theorem leftUnitor_inv_eq :
    (λ_ X).inv = eqToHom (DiagramCategory.ext (List.nil_append _).symm) := rfl

theorem rightUnitor_inv_eq :
    (ρ_ X).inv = eqToHom (DiagramCategory.ext (List.append_nil _).symm) := rfl

/-- The monoidal category of sliced diagrams: the tensor product places diagrams side by side,
the unit is the empty sequence and the associator and unitors are identities up to the equalities
of sequences.


-/
instance monoidalCategory : MonoidalCategory (DiagramCategory κ Coupon) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => homMk_eq_of_slices (by simp))
    (id_tensorHom := fun X Y₁ Y₂ f => by
      induction f using hom_ind with | h d => ?_
      rw [id_eq_homMk, tensorHom_homMk, whiskerLeft_homMk]
      exact homMk_eq_of_slices (by simp [SlicedTangle.tensor]))
    (tensorHom_id := fun {X₁ X₂} f Y => by
      induction f using hom_ind with | h d => ?_
      rw [id_eq_homMk, tensorHom_homMk, homMk_whiskerRight]
      exact homMk_eq_of_slices (by simp [SlicedTangle.tensor]))
    (tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ => by
        induction f₁ using hom_ind with | h d₁ => ?_
        induction f₂ using hom_ind with | h d₂ => ?_
        induction g₁ using hom_ind with | h e₁ => ?_
        induction g₂ using hom_ind with | h e₂ => ?_
        rw [tensorHom_homMk, tensorHom_homMk, homMk_comp, homMk_comp, homMk_comp, tensorHom_homMk]
        refine homMk_eq_of_wordIsotopic ?_
        have p₁ : IsPath (X₁.ends ++ X₂.ends) (d₁.slices.map (Slice.whisker · [] X₂.ends))
            (Y₁.ends ++ X₂.ends) := by
          simpa using d₁.isPath.whisker [] X₂.ends
        have p₂ : IsPath (Z₁.ends ++ Y₂.ends) (e₂.slices.map (Slice.whisker · Z₁.ends []))
            (Z₁.ends ++ Z₂.ends) := by
          simpa using e₂.isPath.whisker Z₁.ends []
        have h := ((wordIsotopic_comm e₁.isPath d₂.isPath []).symm.appendRight p₂).appendLeft p₁
        simp only [List.nil_append, List.append_nil] at h
        simpa [SlicedTangle.tensor, Function.comp_def, Slice.whisker_whisker] using h)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
        induction f₁ using hom_ind with | h d₁ => ?_
        induction f₂ using hom_ind with | h d₂ => ?_
        induction f₃ using hom_ind with | h d₃ => ?_
        simp only [associator_hom_eq, eqToHom_eq_homMk, tensorHom_homMk, homMk_comp]
        exact homMk_eq_of_slices (by
          simp [SlicedTangle.tensor, Function.comp_def, Slice.whisker_whisker]))
    (leftUnitor_naturality := fun {X Y} f => by
      induction f using hom_ind with | h d => ?_
      simp only [leftUnitor_hom_eq, eqToHom_eq_homMk, id_eq_homMk, tensorHom_homMk, homMk_comp]
      exact homMk_eq_of_slices (by simp [SlicedTangle.tensor]))
    (rightUnitor_naturality := fun {X Y} f => by
      induction f using hom_ind with | h d => ?_
      simp only [rightUnitor_hom_eq, eqToHom_eq_homMk, id_eq_homMk, tensorHom_homMk, homMk_comp]
      exact homMk_eq_of_slices (by simp [SlicedTangle.tensor]))
    (pentagon := fun W X Y Z => by
      simp only [associator_hom_eq, eqToHom_eq_homMk, id_eq_homMk, tensorHom_homMk, homMk_comp]
      exact homMk_eq_of_slices (by simp [SlicedTangle.tensor]))
    (triangle := fun X Y => by
      simp only [associator_hom_eq, leftUnitor_hom_eq, rightUnitor_hom_eq, eqToHom_eq_homMk,
        id_eq_homMk, tensorHom_homMk, homMk_comp]
      exact homMk_eq_of_slices (by simp [SlicedTangle.tensor]))

end DiagramCategory

end SlicedTangle

end Canon
