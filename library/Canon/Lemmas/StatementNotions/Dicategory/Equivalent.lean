/-
Equivalent 1-morphisms of a dicategory object.
-/
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Equivalent 1-morphisms

Composition of 1-morphisms of a dicategory object is associative and unital up to equivalence, and
equivalent 1-morphisms have equivalent composites.
-/

universe u v

open CategoryTheory Bicategory FieldTheoryResults

namespace StatementNotions

/-- A pseudofunctor preserves equivalent objects. -/
theorem equivalent_map {B : Type*} [Bicategory B] {B' : Type*} [Bicategory B'] (F : B ⥤ᵖ B')
    {a b : B} (h : Equivalent B a b) : Equivalent B' (F.obj a) (F.obj b) := by
  obtain ⟨f, g, ⟨e⟩, ⟨e'⟩⟩ := h
  exact ⟨F.map f, F.map g, ⟨(F.mapId a).symm ≪≫ F.map₂Iso e ≪≫ F.mapComp f g⟩,
    ⟨(F.mapComp g f).symm ≪≫ F.map₂Iso e' ≪≫ F.mapId b⟩⟩

namespace HomBicategory

open HomotopyOneCategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : C.C₀.carrier}

/-- A 1-morphism is equivalent to itself. -/
theorem equivalent_refl (D : HomBicategory C a b) : Equivalent _ D D :=
  ⟨𝟙 D, 𝟙 D, ⟨(λ_ (𝟙 D)).symm⟩, ⟨λ_ (𝟙 D)⟩⟩

/-- Composites with equivalent 1-morphisms on the right are equivalent. -/
theorem equivalent_hcomp_left (D : HomBicategory C a b) (F F' : HomBicategory C b c)
    (h : Equivalent _ F F') : Equivalent _ (hcomp D F) (hcomp D F') :=
  nonempty_iso_iff_equivalent.1 ((nonempty_iso_iff_equivalent.2 h).map
    (whiskerLeftIso (B := HomotopyTwoCategory C) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩)
      (⟨D⟩ : HomotopyOneCategory (HomBicategory C a b))))

/-- Composites with equivalent 1-morphisms on the left are equivalent. -/
theorem equivalent_hcomp_right (D D' : HomBicategory C a b) (F : HomBicategory C b c)
    (h : Equivalent _ D D') : Equivalent _ (hcomp D F) (hcomp D' F) :=
  nonempty_iso_iff_equivalent.1 ((nonempty_iso_iff_equivalent.2 h).map fun e =>
    whiskerRightIso (B := HomotopyTwoCategory C) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) e
      (⟨F⟩ : HomotopyOneCategory (HomBicategory C b c)))

/-- An identity on the left. -/
theorem equivalent_idOne_hcomp (D : HomBicategory C a b) : Equivalent _ (hcomp (idOne C a) D) D :=
  nonempty_iso_iff_equivalent.1 ⟨leftUnitor (B := HomotopyTwoCategory C) (a := ⟨a⟩) (b := ⟨b⟩)
    (⟨D⟩ : HomotopyOneCategory (HomBicategory C a b))⟩

/-- An identity on the right. -/
theorem equivalent_hcomp_idOne (D : HomBicategory C a b) : Equivalent _ (hcomp D (idOne C b)) D :=
  nonempty_iso_iff_equivalent.1 ⟨rightUnitor (B := HomotopyTwoCategory C) (a := ⟨a⟩) (b := ⟨b⟩)
    (⟨D⟩ : HomotopyOneCategory (HomBicategory C a b))⟩

/-- Composition is associative up to equivalence. -/
theorem equivalent_hcomp_assoc (D : HomBicategory C a b) (E : HomBicategory C b c)
    (F : HomBicategory C c d) : Equivalent _ (hcomp (hcomp D E) F) (hcomp D (hcomp E F)) :=
  nonempty_iso_iff_equivalent.1 ⟨associator (B := HomotopyTwoCategory C) (a := ⟨a⟩) (b := ⟨b⟩)
    (c := ⟨c⟩) (d := ⟨d⟩) (⟨D⟩ : HomotopyOneCategory (HomBicategory C a b))
    (⟨E⟩ : HomotopyOneCategory (HomBicategory C b c))
    (⟨F⟩ : HomotopyOneCategory (HomBicategory C c d))⟩

end HomBicategory

end StatementNotions
