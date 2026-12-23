/-
The dual of a shifted smoothing and of a dotted cobordism of degree zero.
-/
import Canon.BarNatan.DottedShifted
import Canon.Models.FurtherTheory.CobordismDual.Dual

/-!
# Duality on shifted smoothings

Turning a dotted cobordism upside down keeps its degree.  So the dual of a morphism of degree `0`
from `O{m}` to `O'{m'}` is a morphism of degree `0` from `O'{-m'}` to `O{-m}`.

## Main definitions

* `FurtherTheory.CobordismDual.dualObj`, `FurtherTheory.CobordismDual.dualMap`: the dual of a
  shifted smoothing and of a morphism.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan CategoryTheory

variable {k : ℕ} {O O' : Smoothing k} {R : Type} [CommRing R]

/-- Turning a cobordism upside down keeps its degree. -/
theorem deg_reflect (C : Cobordism O O') : (reflect C).deg = C.deg := by
  unfold Cobordism.deg Cobordism.eulerChar
  rw [← Finset.map_univ_equiv (swapPort O O'), image_cls_reflect, Finset.sum_map]
  refine congrArg (· - _) (congrArg (· + _) (Finset.sum_congr rfl fun r _ => ?_))
  rw [Function.Embedding.coeFn_mk, circleCount_swapPort, sup_genus_reflect]

/-- Turning a dotted cobordism upside down keeps the number of dots. -/
theorem totalDots_reflectDot (C : DottedCobordism O O') :
    (reflectDot C).totalDots = C.totalDots := by
  unfold DottedCobordism.totalDots
  rw [← Finset.map_univ_equiv (swapPort O O'), show (reflectDot C).toCobordism =
    reflect C.toCobordism from rfl, image_cls_reflect, Finset.sum_map]
  refine congrArg (· + _) (Finset.sum_congr rfl fun r _ => ?_)
  rw [Function.Embedding.coeFn_mk, Finset.sup_map]
  exact Finset.sup_congr rfl fun p _ => congrArg C.dots (swapPort_swapPort p)

/-- Turning upside down keeps the degree. -/
theorem deg_reflectDot (C : DottedCobordism O O') : (reflectDot C).deg = C.deg := by
  unfold DottedCobordism.deg
  rw [totalDots_reflectDot, show (reflectDot C).toCobordism = reflect C.toCobordism from rfl,
    deg_reflect]

/-- The dual of a homogeneous morphism is homogeneous of the same degree. -/
theorem dualHom_mem_homogeneous {d : ℤ} {f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O'}
    (hf : f ∈ Cob3Dotl.homogeneous R O O' d) :
    dualHom O O' f ∈ Cob3Dotl.homogeneous R O' O d := by
  refine Submodule.span_induction (p := fun f _ => dualHom O O' f ∈ Cob3Dotl.homogeneous R O' O d)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨C, rfl, rfl⟩
    rw [dualHom_homMk, ← deg_reflectDot]
    exact Cob3Dotl.homMk_mem_homogeneous _
  · rw [map_zero]
    exact zero_mem _
  · intro f g _ _ hf hg
    rw [map_add]
    exact add_mem hf hg
  · intro r f _ hf
    rw [map_smul]
    exact Submodule.smul_mem _ r hf

/-- The **dual of a shifted smoothing**: the same smoothing with the opposite shift. -/
noncomputable def dualObj (X : ShiftedDotted R k) : ShiftedDotted R k :=
  ShiftedDotted.of R (Cob3Dotl.smoothing R X.obj.obj) (-X.obj.shift)

/-- The **dual of a morphism of degree `0`** between shifted smoothings: the same combination of
dotted cobordisms, turned upside down. -/
noncomputable def dualMap {X Y : ShiftedDotted R k} (f : X ⟶ Y) : dualObj Y ⟶ dualObj X :=
  ShiftedDotted.homMk R (dualHom _ _ f.hom) (by
    have h := dualHom_mem_homogeneous f.property
    rwa [show X.obj.shift - Y.obj.shift = -Y.obj.shift - -X.obj.shift by ring] at h)

/-- Duality reverses composition. -/
theorem dualMap_comp {X Y Z : ShiftedDotted R k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f :=
  WideSubcategory.hom_ext _ (dualHom_comp f.hom g.hom)

/-- The dual of an identity is an identity. -/
theorem dualMap_id (X : ShiftedDotted R k) : dualMap (𝟙 X) = 𝟙 (dualObj X) :=
  WideSubcategory.hom_ext _ (dualHom_id _)

/-- The dual of a sum is the sum of the duals. -/
theorem dualMap_add {X Y : ShiftedDotted R k} (f g : X ⟶ Y) :
    dualMap (f + g) = dualMap f + dualMap g :=
  WideSubcategory.hom_ext _ ((dualHom _ _).map_add f.hom g.hom)

end CobordismDual

end FurtherTheory
