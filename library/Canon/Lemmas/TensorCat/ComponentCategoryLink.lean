import Canon.TensorCat.MultifusionComponent
import Canon.Lemmas.TensorCat.UnitComponentFamily

/-!
# The component categories of a multifusion category and the idempotents of the unit object

The component category `C_ij` of a multifusion category consists of the objects on which the
idempotent `p_i` acts as the identity from the left and `p_j` from the right
(`TensorCat.componentCategory_iff_componentSubcategory`). Hence the tensor product maps
`C_ij × C_jl` to `C_il`, and the component `𝟙_i` lies in `C_ii`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C]

/-- The component category `C_ij` consists of the objects on which the idempotent `p_i` acts as
the identity from the left and `p_j` from the right. -/
theorem componentCategory_iff_componentSubcategory (c d : UnitComponent C) (X : C) :
    componentCategory k c d X ↔ componentSubcategory c.idem d.idem X :=
  (componentSubcategory_iff_forall_simple k c d X).symm

variable {k}

/-- On an object of `C_ij` the idempotents of the direct summands `𝟙_i` and `𝟙_j` of the unit
object act as the identity, from the left and from the right. -/
theorem componentCategory.componentSubcategory_retract {c d : UnitComponent C} {X : C}
    (h : componentCategory k c d X) :
    componentSubcategory (c.retract.r ≫ c.retract.i) (d.retract.r ≫ d.retract.i) X := by
  have h' := (componentCategory_iff_componentSubcategory k c d X).1 h
  rwa [← c.π_comp_ι, ← d.π_comp_ι] at h'

variable (k)

/-- The component `𝟙_i` lies in the diagonal component category `C_ii`. -/
theorem componentCategory_obj (c : UnitComponent C) : componentCategory k c c c.obj := by
  rw [componentCategory_iff_componentSubcategory, ← c.π_comp_ι]
  exact componentSubcategory_retract c.retract

variable {k}

/-- The tensor product maps `C_ij × C_jl` to `C_il`. -/
theorem componentCategory.tensor {c d e : UnitComponent C} {X Y : C}
    (hX : componentCategory k c d X) (hY : componentCategory k d e Y) :
    componentCategory k c e (X ⊗ Y) := by
  rw [componentCategory_iff_componentSubcategory] at hX hY ⊢
  exact componentSubcategory_tensor hX hY

end TensorCat
