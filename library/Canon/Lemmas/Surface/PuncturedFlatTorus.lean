/-
The flat torus with a puncture fixed by the elliptic involution and by the shears.
-/
import Canon.Lemmas.Surface.FlatTorusPuncture
import Canon.Lemmas.Surface.FlatTorusShearLoop
import Canon.Lemmas.Surface.PuncturedExtensionCovers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The flat torus punctured at a two-torsion point

The point with circle coordinates `(-1, 1)` differs from the base point and is fixed by `q ↦ -q`
and by the shears, so these give diffeomorphisms of the punctured torus fixing the base point.
-/

open scoped Manifold ContDiff Real
open Manifold FlatConnection

noncomputable section

namespace Surface.PuncturedFlatTorus

open FlatTorusNeg (base)

/-- The elliptic involution fixes the puncture. -/
theorem flatSL_neg_one_puncture :
    ((flatSL (-1) : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
      FlatTorus 2 ≃ₜ FlatTorus 2) puncture = puncture := by
  rw [puncture, FlatTorusNeg.flatSL_neg_one_symm]
  refine congrArg _ (Prod.ext ?_ (by simp))
  refine Subtype.ext ?_
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The shears fix the puncture. -/
theorem flatSL_shear_puncture (n : ℤ) :
    ((flatSL (FlatTorusShear.shear n) : diffeoGroup (FlatTorus.orientation 2)
      (∅ : Set (FlatTorus 2))) : FlatTorus 2 ≃ₜ FlatTorus 2) puncture = puncture := by
  rw [coe_flatSL, conjHomeo_apply, puncture]
  change FlatTorus.circleProd.symm ((Torus.slDiffeo torusOrientation (FlatTorusShear.shear n) :
    Circle × Circle ≃ₜ Circle × Circle)
      (FlatTorus.circleProd (FlatTorus.circleProd.symm _))) = _
  rw [FlatTorus.circleProd.apply_symm_apply, Torus.slDiffeo_apply]
  simp [FlatTorusShear.shear]

/-- A diffeomorphism of the torus fixing the puncture, as one of the pointed torus. -/
def pointed (f : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))
    (hf : (f : FlatTorus 2 ≃ₜ FlatTorus 2) puncture = puncture) :
    diffeoGroup flatTorusClosedOriented.orientation ({puncture} : Set (FlatTorus 2)) :=
  ⟨f, f.2.1, by
    change (f : FlatTorus 2 ≃ₜ FlatTorus 2) '' {puncture} = {puncture}
    rw [Set.image_singleton, hf]⟩

/-- The elliptic involution of the pointed torus. -/
def neg : diffeoGroup flatTorusClosedOriented.orientation ({puncture} : Set (FlatTorus 2)) :=
  pointed (flatSL (-1)) flatSL_neg_one_puncture

/-- A shear of the pointed torus. -/
def shear (n : ℤ) : diffeoGroup flatTorusClosedOriented.orientation ({puncture} : Set (FlatTorus 2)) :=
  pointed (flatSL (FlatTorusShear.shear n)) (flatSL_shear_puncture n)

/-- The winding numbers on the group of loops multiplied by concatenation. -/
def coord : FundamentalGroup.Concat (FlatTorus 2) base →* Multiplicative ℤ × Multiplicative ℤ where
  toFun y := FlatTorusShear.coord y.unop
  map_one' := map_one _
  map_mul' a b := by rw [MulOpposite.unop_mul, map_mul, mul_comm]

/-- The winding numbers determine the loop class. -/
theorem coord_injective : Function.Injective coord :=
  FlatTorusShear.coord_injective.comp MulOpposite.unop_injective

/-- The elliptic involution negates winding numbers. -/
theorem coord_map_neg (y : FundamentalGroup.Concat (FlatTorus 2) base) :
    coord (FundamentalGroup.Concat.map ((neg : FlatTorus 2 ≃ₜ FlatTorus 2) :
      C(FlatTorus 2, FlatTorus 2)) FlatTorusNeg.flatSL_neg_one_base y) = (coord y)⁻¹ := by
  change FlatTorusShear.coord (FundamentalGroup.mapOfEq _ _ y.unop) = _
  rw [← map_inv]
  exact congrArg FlatTorusShear.coord (FlatTorusNeg.mapOfEq_eq_inv y.unop)

/-- A shear shears winding numbers. -/
theorem coord_map_shear (n : ℤ) (y : FundamentalGroup.Concat (FlatTorus 2) base) :
    coord (FundamentalGroup.Concat.map ((shear n : FlatTorus 2 ≃ₜ FlatTorus 2) :
      C(FlatTorus 2, FlatTorus 2)) (FlatTorusShear.flatSL_shear_base n) y) =
      ((coord y).1 * (coord y).2 ^ n, (coord y).2) :=
  FlatTorusShear.coord_mapOfEq n (FlatTorusShear.flatSL_shear_base n)
    (flatModHom_apply _).symm y.unop

/-- Every pair of winding numbers occurs. -/
theorem exists_coord_eq (a b : ℤ) :
    ∃ y, coord y = (Multiplicative.ofAdd a, Multiplicative.ofAdd b) :=
  ⟨MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FlatTorusShear.loop a b))),
    FlatTorusShear.coord_loop a b⟩

/-- The winding numbers of an element of the extension in genus one, through an isomorphism `m` of
the fundamental group of the torus with the surface group. -/
def winding (m : FundamentalGroup.Concat (FlatTorus 2) baseOff.1 ≃*
    PresentedGroup {FreeGroup.mk (surfaceWord 1)}) :
    SurfaceGroupExtension 1 →* Multiplicative ℤ × Multiplicative ℤ :=
  coord.comp (m.symm.toMonoidHom.comp (SurfaceGroupExtension.toSurfaceGroup 1))

end Surface.PuncturedFlatTorus
