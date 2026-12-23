/-
Duals, the tensor category axioms and the Grothendieck ring of a twist by a 3-cocycle.
-/
import Canon.TensorCat.Categorification
import Canon.TensorCat.CocycleTwist
import Canon.Lemmas.TensorCat.TwistDual
import Canon.Lemmas.TensorCat.VecG.Rigid
import Canon.Lemmas.TensorCat.CategorificationIff

/-!
# The twist of a graded tensor category by a 3-cocycle is a tensor category

Let `C` be a `k`-linear monoidal category graded by a group `G` and `ω` a 3-cocycle on `G` with
values in `kˣ`. The twist `C^ω` has the objects, morphisms, tensor product and unit object of
`C`; only the associativity and unit isomorphisms change.

* `TensorCat.Grading.Twist.exactPairing`: an exact pairing `(η, ε)` of `X` and `Y` in `C` gives
  one in `C^ω`, with the same evaluation and with the coevaluation `η` multiplied on the part of
  `X` of degree `a` by `(ω a a⁻¹ a)⁻¹ * (ω 1 1 a)⁻¹ * (ω a 1 1)⁻¹`.
* `TensorCat.Grading.Twist.rigidCategory`: `C^ω` is rigid when `C` is.
* `TensorCat.Grading.Twist.isMultitensor`, `TensorCat.Grading.Twist.isTensor`,
  `TensorCat.Grading.Twist.isSemisimple`: `C^ω` is a multitensor category, a tensor category,
  semisimple, when `C` is.
* `TensorCat.Grading.Twist.grothendieckRingEquiv`: the Grothendieck rings of `C` and of `C^ω`
  are the same ring, with the same classes of objects and the same classes of simple objects.
* `TensorCat.Grading.Twist.isSemisimpleCategorification`: if `C` with `i` is a semisimple categorification of a ring
  with a distinguished set, then so is `C^ω` with `i` followed by this identification.
-/

namespace TensorCat

namespace Grading

namespace Twist

open CategoryTheory MonoidalCategory groupCohomology

universe w' w v u

section Dual

variable {k : Type w'} [CommRing k] {G : Type w} [Group G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (γ : Grading G C) (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω)

/-- The scalar by which the coevaluation of a duality of `C` is multiplied, on the part of
degree `a`, to give a coevaluation of the twist by `ω`. -/
def coevScalar (a : G) : kˣ :=
  (ω a a⁻¹ a)⁻¹ * ((ω 1 1 a)⁻¹ * (ω a 1 1)⁻¹)

omit [DecidableEq G] in
/-- The scalar of the first triangle identity in the twist: `ω a a⁻¹ a * coevScalar ω a` is the
product of the scalars `(ω 1 1 a)⁻¹` and `(ω a 1 1)⁻¹` of the twisted unit isomorphisms. -/
theorem mul_coevScalar (a : G) :
    (ω a a⁻¹ a : k) * (coevScalar ω a : k) =
      (((ω 1 1 a)⁻¹ : kˣ) : k) * (((ω a 1 1)⁻¹ : kˣ) : k) := by
  rw [← Units.val_mul, ← Units.val_mul, coevScalar, mul_inv_cancel_left]

omit [DecidableEq G] in
variable {ω} in
/-- The scalar of the second triangle identity in the twist: for a 3-cocycle `ω`,
`(ω c c⁻¹ c)⁻¹ * coevScalar ω c⁻¹` is the product of the scalars `ω c 1 1` and `ω 1 1 c` of the
twisted unit isomorphisms. -/
theorem inv_mul_coevScalar_inv (hω : IsMulCocycle₃B ω) (c : G) :
    (((ω c c⁻¹ c)⁻¹ : kˣ) : k) * (coevScalar ω c⁻¹ : k) = (ω c 1 1 : k) * (ω 1 1 c : k) := by
  rw [← Units.val_mul, ← Units.val_mul]
  congr 1
  have h := hω.map_inv_zigzag c
  unfold coevScalar
  rw [inv_inv]
  apply Additive.ofMul.injective
  have h := congrArg Additive.ofMul h
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at h ⊢
  linear_combination (norm := abel) -h

/-- An exact pairing of `X` and `Y` in `C` gives an exact pairing of `X` and `Y` in the twist of
`C` by `ω`: the evaluation is unchanged, and the coevaluation is multiplied on the part of `X`
of degree `a` by `coevScalar ω a`. -/
@[instance_reducible]
noncomputable def exactPairing (X Y : C) [ExactPairing X Y] :
    @ExactPairing C _ (γ.twistMonoidal ω hω) X Y :=
  @ExactPairing.mk C _ (γ.twistMonoidal ω hω) X Y
    (η_ X Y ≫ γ.scale (fun a => (coevScalar ω a : k)) X ▷ Y) (ε_ X Y)
    (Twist.coevaluation_evaluation_twist γ.proj γ.degrees (proj_naturality γ) (proj_comp_proj γ)
      (sum_degrees_proj γ) (tensorHom_proj_comp_proj γ) (proj_one_unit γ)
      (inv_mul_coevScalar_inv hω) (η_ X Y) (ε_ X Y) (ExactPairing.coevaluation_evaluation X Y))
    (Twist.evaluation_coevaluation_twist γ.proj γ.degrees (proj_naturality γ) (proj_comp_proj γ)
      (sum_degrees_proj γ) (tensorHom_proj_comp_proj γ) (proj_one_unit γ)
      (mul_coevScalar ω) (η_ X Y) (ε_ X Y) (ExactPairing.evaluation_coevaluation X Y))

/-- An object with a right dual in `C` has the same right dual in the twist. -/
@[instance_reducible]
noncomputable def hasRightDual (X : C) [HasRightDual X] :
    @HasRightDual C _ (γ.twistMonoidal ω hω) X :=
  @HasRightDual.mk C _ (γ.twistMonoidal ω hω) X Xᘁ (exactPairing γ ω hω X Xᘁ)

/-- An object with a left dual in `C` has the same left dual in the twist. -/
@[instance_reducible]
noncomputable def hasLeftDual (X : C) [HasLeftDual X] :
    @HasLeftDual C _ (γ.twistMonoidal ω hω) X :=
  @HasLeftDual.mk C _ (γ.twistMonoidal ω hω) X (ᘁX) (exactPairing γ ω hω (ᘁX) X)

/-- The twist of a rigid category is rigid: the duals are those of `C`. -/
noncomputable instance rigidCategory [RigidCategory C] : RigidCategory (γ.Twist ω hω).1 :=
  @RigidCategory.mk C _ (γ.twistMonoidal ω hω)
    (@RightRigidCategory.mk C _ (γ.twistMonoidal ω hω) fun X => hasRightDual γ ω hω X)
    (@LeftRigidCategory.mk C _ (γ.twistMonoidal ω hω) fun X => hasLeftDual γ ω hω X)

end Dual

section Tensor

variable {k : Type w'} [Field k] {G : Type w} [Group G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (γ : Grading G C) (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω)

/-- The twist of a multitensor category by a 3-cocycle is a multitensor category. -/
theorem isMultitensor [h : IsMultitensor k C] : IsMultitensor k (γ.Twist ω hω).1 where
  abelian := h.abelian
  finite_hom := h.finite_hom
  hasFiniteLength := h.hasFiniteLength
  rigid := by
    obtain ⟨r⟩ := h.rigid
    exact ⟨rigidCategory γ ω hω⟩
  monoidalPreadditiveB := monoidalPreadditiveB γ ω hω
  monoidalLinear := monoidalLinear γ ω hω

/-- The twist of a tensor category by a 3-cocycle is a tensor category. -/
theorem isTensor [h : IsTensor k C] : IsTensor k (γ.Twist ω hω).1 :=
  { isMultitensor γ ω hω with unit_end := h.unit_end }

/-- The twist of a semisimple category is semisimple. -/
theorem isSemisimple [h : IsSemisimple C] : IsSemisimple (γ.Twist ω hω).1 :=
  h

/-- The Grothendieck ring of the twist is the Grothendieck ring of `C`: the two categories have
the same objects, isomorphisms, short exact sequences and tensor product of objects. -/
noncomputable def grothendieckRingEquiv :
    GrothendieckRing C ≃+* GrothendieckRing (γ.Twist ω hω).1 :=
  RingEquiv.refl _

/-- The classes of the simple objects of the twist are the classes of the simple objects of
`C`. -/
theorem image_simpleClasses :
    grothendieckRingEquiv γ ω hω '' GrothendieckRing.simpleClasses C =
      GrothendieckRing.simpleClasses (γ.Twist ω hω).1 :=
  Set.image_id _

/-- If `C` with the isomorphism `i` is a semisimple categorification of the ring `R` with
distinguished set `S`, then so is its twist by a 3-cocycle, with `i` followed by the
identification of the Grothendieck rings. -/
theorem isSemisimpleCategorification {R : Type*} [Ring R] {S : Set R}
    {i : R ≃+* GrothendieckRing C} (h : IsSemisimpleCategorification k C S i) :
    IsSemisimpleCategorification k (γ.Twist ω hω).1 S
      (i.trans (grothendieckRingEquiv γ ω hω)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨isTensor γ ω hω, isSemisimple γ ω hω, ?_⟩
  rw [← image_simpleClasses γ ω hω, ← h3, Set.image_image]
  rfl

/-- A ring with a distinguished set that `C` categorifies is categorified by the twists of `C`
as well. -/
theorem exists_isSemisimpleCategorification {R : Type*} [Ring R] {S : Set R}
    (h : ∃ i : R ≃+* GrothendieckRing C, IsSemisimpleCategorification k C S i) :
    ∃ i : R ≃+* GrothendieckRing (γ.Twist ω hω).1,
      IsSemisimpleCategorification k (γ.Twist ω hω).1 S i := by
  obtain ⟨i, hi⟩ := h
  exact ⟨_, isSemisimpleCategorification γ ω hω hi⟩

end Tensor

end Twist

end Grading

end TensorCat
