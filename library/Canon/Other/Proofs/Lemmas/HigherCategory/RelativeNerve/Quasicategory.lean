import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.InnerExtension
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The relative nerve of a diagram of quasicategories is a quasicategory

The relative nerve of a diagram of points is the nerve of the base, and the map to it from the
relative nerve of a diagram of quasicategories is an inner fibration.

## Main definitions

* `Canon.RelativeNerve.toBase`

## Main results

* `Canon.RelativeNerve.quasicategory_relativeNerve`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I]

/-- The simplicial set with one simplex in each dimension. -/
def point : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (PUnit.{u + 1} : Type u)

/-- The simplicial set with one simplex in each dimension is terminal. -/
def isTerminalPoint : Limits.IsTerminal point.{u} :=
  Limits.IsTerminal.ofUniqueHom (fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }) fun _ _ ↦ rfl

variable (I) in
/-- The diagram of points. -/
abbrev points : I ⥤ SSet.{u} :=
  (Functor.const I).obj point

/-- The projection of a relative nerve onto that of the diagram of points. -/
def toBase (F : I ⥤ SSet.{u}) : relativeNerve F ⟶ relativeNerve (points.{u} I) :=
  mapNat { app := fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ PUnit.unit } }

/-- Two simplices lie over one simplex of points exactly when their chains agree. -/
theorem toBase_eq_iff {F G : I ⥤ SSet.{u}} {m : SimplexCategoryᵒᵖ}
    (s : (relativeNerve F).obj m) (t : (relativeNerve G).obj m) :
    (toBase F).app m s = (toBase G).app m t ↔ s.base = t.base := by
  refine ⟨congrArg Simplex.base, fun h ↦ ?_⟩
  obtain ⟨b, f, hf⟩ := s
  obtain ⟨b', f', hf'⟩ := t
  obtain rfl : b = b' := h
  exact Simplex.ext rfl (heq_of_eq (funext fun _ ↦ rfl))

/-- The relative nerve of a diagram of quasicategories is an inner fibration over the base. -/
theorem innerFibration_toBase (F : I ⥤ SSet.{u}) (hF : ∀ i, SSet.Quasicategory (F.obj i)) :
    SSet.InnerFibration (toBase F) :=
  ⟨innerFibrations_mapNat _ fun c ↦
    ((SSet.quasicategory_iff_of_isTerminal _ isTerminalPoint).1 (hF c)).mem⟩

/-- The relative nerve of the diagram of points is a quasicategory. -/
theorem quasicategory_points : SSet.Quasicategory (relativeNerve (points.{u} I)) := by
  refine ⟨fun n i σ₀ h₀ h₁ ↦ ?_⟩
  let π : relativeNerve (points.{u} I) ⟶ nerve (AsSmall.{u} I) :=
    { app := fun m ↦ ↾fun s ↦ (s.base ⋙ AsSmall.up : ComposableArrows (AsSmall.{u} I) _)
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  let ι : nerve (AsSmall.{u} I) ⟶ relativeNerve (points.{u} I) :=
    { app := fun m ↦ ↾fun b ↦
        ({ base := (b : ComposableArrows (AsSmall.{u} I) _) ⋙ AsSmall.down
           fibre := fun _ ↦ PUnit.unit
           compat := fun _ _ _ ↦ rfl } : Simplex (points.{u} I) m.unop.len)
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  have hπι : π ≫ ι = 𝟙 _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _
    fun _ ↦ Simplex.ext rfl (heq_of_eq (funext fun _ ↦ rfl)))
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h₀ h₁ (σ₀ ≫ π)
  refine ⟨σ ≫ ι, ?_⟩
  rw [← Category.assoc, ← hσ, Category.assoc, hπι, Category.comp_id]

/-- The relative nerve of a diagram of quasicategories is a quasicategory. -/
theorem quasicategory_relativeNerve (F : I ⥤ SSet.{u}) (hF : ∀ i, SSet.Quasicategory (F.obj i)) :
    SSet.Quasicategory (relativeNerve F) :=
  have := innerFibration_toBase F hF
  have := quasicategory_points.{u} (I := I)
  SSet.quasicategory_of_innerFibration (toBase F)

end Canon.RelativeNerve
