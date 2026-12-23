/-
Closure properties of right exact linear functors.
-/
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Whiskering

/-!
# Right exact linear functors: closure properties

Identity functors and composites of right exact linear functors are right exact linear;
the property is invariant under natural isomorphism, and holds for the inverse of a right
exact linear equivalence, for the constant functor at a zero object and for every functor
out of a category without objects. Right exact bilinear functors are likewise stable under
natural isomorphism and under composition with a right exact linear functor.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {k : Type w} [Field k]
variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]

/-- The identity functor is right exact linear. -/
theorem isRightExactLinear_id : IsRightExactLinear k (𝟭 A) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- A composite of right exact linear functors is right exact linear. -/
theorem IsRightExactLinear.comp {F : A ⥤ B} {G : B ⥤ E} (hF : IsRightExactLinear k F)
    (hG : IsRightExactLinear k G) : IsRightExactLinear k (F ⋙ G) := by
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  obtain ⟨hG₁, hG₂, hG₃⟩ := hG
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits F G⟩

/-- A functor isomorphic to a right exact linear functor is right exact linear. -/
theorem IsRightExactLinear.of_iso {F G : A ⥤ B} (e : F ≅ G) (hF : IsRightExactLinear k F) :
    IsRightExactLinear k G := by
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  refine ⟨⟨?_⟩, ⟨?_⟩, preservesFiniteColimits_of_natIso e⟩
  · intro X Y f g
    have h : ∀ t : X ⟶ Y, G.map t = e.inv.app X ≫ F.map t ≫ e.hom.app Y := fun t => by simp
    simp only [h, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  · intro X Y f r
    have h : ∀ t : X ⟶ Y, G.map t = e.inv.app X ≫ F.map t ≫ e.hom.app Y := fun t => by simp
    simp only [h, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

/-- The inverse of an equivalence whose functor is right exact linear is right exact
linear. -/
theorem IsRightExactLinear.inverse (e : A ≌ B) (h : IsRightExactLinear k e.functor) :
    IsRightExactLinear k e.inverse := by
  obtain ⟨h₁, h₂, -⟩ := h
  have : e.inverse.Additive := e.inverse_additive
  have : PreservesColimitsOfSize.{0, 0} e.inverse := inferInstance
  exact ⟨inferInstance, e.inverseLinear k,
    PreservesFiniteColimits.mk fun J _ _ => inferInstance⟩

/-- The constant functor at a zero object is right exact linear. -/
theorem isRightExactLinear_const_of_isZero {z : B} (hz : IsZero z) :
    IsRightExactLinear k ((Functor.const A).obj z) := by
  refine ⟨⟨fun {X Y f g} => hz.eq_of_src _ _⟩, ⟨fun {X Y} f r => hz.eq_of_src _ _⟩, ?_⟩
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} _ => ⟨?_⟩⟩⟩⟩
  exact
    { desc := fun s => hz.to_ s.pt
      fac := fun s j => hz.eq_of_src _ _
      uniq := fun s m _ => hz.eq_of_src _ _ }

/-- Every functor out of a category without objects is right exact linear. -/
theorem isRightExactLinear_of_isEmpty [IsEmpty A] (F : A ⥤ B) : IsRightExactLinear k F :=
  ⟨⟨fun {X} => (IsEmpty.false X).elim⟩, ⟨fun {X} => (IsEmpty.false X).elim⟩,
    ⟨fun _ _ _ => ⟨fun {_} => ⟨fun {c} _ => (IsEmpty.false c.pt).elim⟩⟩⟩⟩

/-- Every functor of two variables whose first variable ranges over a category without
objects is right exact bilinear. -/
theorem isRightExactBilinear_of_isEmpty_left [IsEmpty A] (F : A ⥤ B ⥤ E) :
    IsRightExactBilinear k F :=
  ⟨fun X => (IsEmpty.false X).elim, fun Y => isRightExactLinear_of_isEmpty (F.flip.obj Y)⟩

/-- Every functor of two variables whose second variable ranges over a category without
objects is right exact bilinear. -/
theorem isRightExactBilinear_of_isEmpty_right [IsEmpty B] (F : A ⥤ B ⥤ E) :
    IsRightExactBilinear k F :=
  ⟨fun X => isRightExactLinear_of_isEmpty (F.obj X), fun Y => (IsEmpty.false Y).elim⟩

/-- A right exact bilinear functor followed by a right exact linear functor is right exact
bilinear. -/
theorem IsRightExactBilinear.postcomp {T : A ⥤ B ⥤ E} (hT : IsRightExactBilinear k T)
    {E' : Type u} [Category.{v} E'] [Preadditive E'] [Linear k E'] {G : E ⥤ E'}
    (hG : IsRightExactLinear k G) :
    IsRightExactBilinear k (T ⋙ (Functor.whiskeringRight B E E').obj G) :=
  ⟨fun X => (hT.1 X).comp hG, fun Y => (hT.2 Y).comp hG⟩

/-- A functor of two variables isomorphic to a right exact bilinear functor is right exact
bilinear. -/
theorem IsRightExactBilinear.of_iso {T T' : A ⥤ B ⥤ E} (e : T ≅ T')
    (hT : IsRightExactBilinear k T) : IsRightExactBilinear k T' :=
  ⟨fun X => (hT.1 X).of_iso (e.app X),
    fun Y => (hT.2 Y).of_iso (((flipFunctor A B E).mapIso e).app Y)⟩

end TensorCat
