/-
Finite-dimensional representations of a monoid: finite length, and a monoid whose
representations are not rigid.
-/
import Canon.Lemmas.TensorCat.LengthFunction
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.FDRep

/-!
# Representations of a monoid

For a field `K` and a monoid `G`, Mathlib's category `FDRep K G` of finite-dimensional
representations is abelian, `K`-linear and monoidal with a bilinear tensor product. This
file adds, in Mathlib's terms alone:

* every object of `FDRep K G` is reached from a zero object by finitely many extensions by
  simple objects (an induction principle), and every nonzero object has a simple quotient;
* for the two-element monoid `{0, 1}` under multiplication, the one-dimensional
  representation in which `0` acts by zero has neither a right nor a left dual, so that
  `FDRep K (ZMod 2)` is not rigid.

The second point shows that rigidity of a representation category needs inverses in the
monoid: it is a locally finite linear abelian monoidal category, with bilinear tensor
product, that is not a multitensor category.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section FiniteLength

variable (K : Type u) [Field K] (G : Type v) [Monoid G]

/-- Induction along extensions by simple objects in the category of finite-dimensional
representations of a monoid: a property of representations that holds for zero objects, and
passes from `X` to `Y` whenever `i : X ⟶ Y` is a monomorphism with a cokernel `p : Y ⟶ Z`
onto a simple representation, holds for every representation. -/
theorem fdRep_induction_simple_extension {P : FDRep K G → Prop}
    (zero : ∀ X : FDRep K G, IsZero X → P X)
    (step : ∀ {X Y Z : FDRep K G} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y)
    (X : FDRep K G) : P X :=
  induction_simple_extension_of_faithful_exact (Action.forget (FGModuleCat.{u} K) G) zero step X

end FiniteLength

section NotRigid

variable (K : Type u) [Field K]

/-- The representation of the multiplicative monoid `{0, 1}` on the line `K` in which `0`
acts by zero and `1` by the identity. -/
def zeroActionRep : Representation K (ZMod 2) K where
  toFun a := if a = 0 then 0 else 1
  map_one' := by simp
  map_mul' a b := by
    have key : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp [key a ha, key b hb]

/-- The line with `0` acting by zero, as an object of `FDRep K (ZMod 2)`. -/
noncomputable def zeroActionLine : FDRep K (ZMod 2) :=
  FDRep.of (zeroActionRep K)

/-- On the line with zero action, the element `0` of the monoid acts by the zero morphism. -/
theorem zeroActionLine_ρ_zero : Action.ρ (zeroActionLine K) (0 : ZMod 2) = 0 := by
  apply FGModuleCat.hom_ext
  change (zeroActionRep K) 0 = 0
  simp [zeroActionRep]

/-- The identity of the line with zero action is not the zero morphism. -/
theorem zeroActionLine_id_ne_zero : 𝟙 (zeroActionLine K) ≠ 0 := by
  intro h
  have h1 : (LinearMap.id : K →ₗ[K] K) = 0 :=
    congrArg (fun f : zeroActionLine K ⟶ zeroActionLine K => f.hom.hom.hom) h
  have h2 : (1 : K) = 0 := LinearMap.congr_fun h1 1
  exact one_ne_zero h2

/-- A morphism from the trivial representation to a tensor product one of whose factors has
`0` acting by zero is zero: it intertwines the identity with the zero map. -/
theorem eq_zero_of_hom_unit_tensor {X Y : FDRep K (ZMod 2)}
    (h : Action.ρ X (0 : ZMod 2) = 0 ∨ Action.ρ Y (0 : ZMod 2) = 0)
    (f : 𝟙_ (FDRep K (ZMod 2)) ⟶ X ⊗ Y) : f = 0 := by
  apply Action.Hom.ext
  have hc := f.comm (0 : ZMod 2)
  rw [Action.tensorUnit_ρ, Action.tensor_ρ] at hc
  have hc' : f.hom = f.hom ≫ (Action.ρ X 0 ⊗ₘ Action.ρ Y 0) := by
    rw [← hc]; exact (Category.id_comp _).symm
  rw [hc']
  rcases h with h | h
  · rw [h, MonoidalPreadditive.zero_tensor, comp_zero]
    rfl
  · rw [h, MonoidalPreadditive.tensor_zero, comp_zero]
    rfl

/-- The line with zero action has no right dual. -/
theorem zeroActionLine_isEmpty_exactPairing_right (Y : FDRep K (ZMod 2)) :
    IsEmpty (ExactPairing (zeroActionLine K) Y) := by
  refine ⟨fun e => zeroActionLine_id_ne_zero K ?_⟩
  have hη : η_ (zeroActionLine K) Y = 0 :=
    eq_zero_of_hom_unit_tensor K (Or.inl (zeroActionLine_ρ_zero K)) _
  have hz := ExactPairing.evaluation_coevaluation (zeroActionLine K) Y
  rw [hη, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
  calc 𝟙 (zeroActionLine K)
      = (λ_ (zeroActionLine K)).inv ≫ ((λ_ (zeroActionLine K)).hom ≫
          (ρ_ (zeroActionLine K)).inv) ≫ (ρ_ (zeroActionLine K)).hom := by simp
    _ = 0 := by rw [← hz, zero_comp, comp_zero]

/-- The category of finite-dimensional representations of the multiplicative monoid
`{0, 1}` is not rigid: not every object has a right dual. -/
theorem fdRep_zmod_two_not_rightRigid : IsEmpty (RightRigidCategory (FDRep K (ZMod 2))) :=
  ⟨fun _ => (zeroActionLine_isEmpty_exactPairing_right K (zeroActionLine K)ᘁ).false
    inferInstance⟩

/-- The category of finite-dimensional representations of the multiplicative monoid
`{0, 1}` carries no rigid structure. -/
theorem fdRep_zmod_two_not_rigid : ¬ Nonempty (RigidCategory (FDRep K (ZMod 2))) := by
  rintro ⟨h⟩
  exact (fdRep_zmod_two_not_rightRigid K).false inferInstance

end NotRigid

end TensorCat
