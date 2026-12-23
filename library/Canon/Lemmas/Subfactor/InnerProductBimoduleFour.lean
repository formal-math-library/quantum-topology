import Canon.Lemmas.Subfactor.BimoduleClasses
import Canon.Lemmas.Subfactor.InnerProductBimoduleCat

/-!
# Four times an inner product

Let `A` be a complex algebra with a conjugate linear involution. Four times an inner product with
values in `A` on a bimodule is again an inner product: the halves of the elements of a frame form
a frame. So the bimodule `A` carries the inner products `a⋆ b` and `4 a⋆ b`, and in the category
`Subfactor.FormBimod K` of the bimodules of a class `K` with an inner product these are two
objects, different as soon as `A` is not zero, with the identity of `A` as a morphism between
them.

## Main definitions and results

* `Subfactor.BimodPairing.four φ`: four times the inner product `φ`.
* `Subfactor.FormBimod.unitFour K`: the bimodule `A` with the inner product `4 a⋆ b`.
* `Subfactor.FormBimod.toFour K`: the identity of `A`, from the unit object to `unitFour K`.
* `Subfactor.FormBimod.fromFour K`: the identity of `A`, from `unitFour K` to the unit object.
* `Subfactor.FormBimod.tensorUnit_ne_unitFour`: the unit object is not `unitFour K`.
* `Subfactor.FormBimod.forget_map_toFour_ne_zero`: the morphism `toFour K` is not zero.
* `Subfactor.FormBimod.dagger_toFour`: the adjoint of `toFour K` is four times `fromFour K`.
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

namespace BimodPairing

variable {X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (φ : BimodPairing X)

/-- Four times an inner product is an inner product: the halves of the elements of a frame form
a frame. -/
def four : BimodPairing X :=
  .mk
    (toFun := fun x y => (4 : ℂ) • φ x y)
    (map_add_right' := fun x y z => by rw [φ.map_add_right, smul_add])
    (map_rsmul_right' := fun x y a => by rw [φ.map_rsmul_right, smul_mul_assoc])
    (star_apply' := fun x y => by
      rw [star_smul, φ.star_apply]
      congr 1
      exact Complex.conj_ofReal 4)
    (map_lsmul_left' := fun a x y => by rw [φ.map_lsmul_left])
    (exists_frame' := by
      obtain ⟨ι, _, u, hu⟩ := φ.exists_frame
      refine ⟨ι, inferInstance, fun i => (2⁻¹ : ℂ) • u i, fun x => ?_⟩
      conv_rhs => rw [← hu x]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by
        rw [star_inv₀]
        congr 1
        exact Complex.conj_ofReal 2
      show ((1 : A) ⊗ₜ[ℂ] op ((4 : ℂ) • φ ((2⁻¹ : ℂ) • u i) x)) • ((2⁻¹ : ℂ) • u i) =
        ((1 : A) ⊗ₜ[ℂ] op (φ (u i) x)) • u i
      rw [φ.map_smul_left, h2, smul_smul, bimodTensor.base_smul_eq_rsmul (2⁻¹ : ℂ) (u i),
        bimodTensor.rsmul_rsmul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_smul]
      norm_num)

/-- The values of four times an inner product. -/
theorem four_apply (x y : X) : φ.four x y = (4 : ℂ) • φ x y :=
  rfl

end BimodPairing

namespace FormBimod

variable (K : ObjectProperty (BimodCatB ℂ A)) [K.IsMonoidal]

/-- The bimodule `A` with the inner product `4 a⋆ b`, as an object of the category of the
bimodules of a class `K` with inner products. -/
noncomputable def unitFour : FormBimod K :=
  ⟨(𝟙_ (FormBimod K)).obj, (BimodPairing.unit A).four⟩

/-- The identity of the bimodule `A`, as a morphism from the unit object, with the inner product
`a⋆ b`, to the object with the inner product `4 a⋆ b`. -/
noncomputable def toFour : 𝟙_ (FormBimod K) ⟶ unitFour K :=
  InducedCategory.homMk (𝟙 (𝟙_ (FormBimod K)).obj)

/-- The unit object, the bimodule `A` with the inner product `a⋆ b`, is not the bimodule `A`
with the inner product `4 a⋆ b`, when `A` is not the zero algebra. -/
theorem tensorUnit_ne_unitFour [Nontrivial A] : 𝟙_ (FormBimod K) ≠ unitFour K := by
  intro h
  have h1 : (𝟙_ (FormBimod K)).form = (unitFour K).form := by
    have := (FormBimod.mk.injEq _ _ _ _).mp h
    exact eq_of_heq this.2
  have h2 := congrArg (fun φ : BimodPairing (regularBimod ℂ A) =>
    φ (regularBimod.equiv ℂ A 1) (regularBimod.equiv ℂ A 1)) h1
  have h3 : (1 : A) = (4 : ℂ) • (1 : A) := by
    have h4 : BimodPairing.unit A (regularBimod.equiv ℂ A 1) (regularBimod.equiv ℂ A 1) =
        (4 : ℂ) • BimodPairing.unit A (regularBimod.equiv ℂ A 1) (regularBimod.equiv ℂ A 1) := h2
    rwa [BimodPairing.unit_apply, star_one, one_mul] at h4
  have h5 : ((3 : ℂ) • (1 : A)) = 0 := by
    have : (3 : ℂ) • (1 : A) = (4 : ℂ) • (1 : A) - (1 : A) := by
      rw [show (3 : ℂ) = 4 - 1 by norm_num, sub_smul, one_smul]
    rw [this, ← h3, sub_self]
  rcases smul_eq_zero.mp h5 with h | h
  · norm_num at h
  · exact one_ne_zero h

/-- The identity of the bimodule `A`, from the inner product `a⋆ b` to `4 a⋆ b`, is not the zero
map of bimodules, when `A` is not the zero algebra. -/
theorem forget_map_toFour_ne_zero [Nontrivial A] : (forget K).map (toFour K) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : (forget K).obj (𝟙_ (FormBimod K)) ⟶ (forget K).obj (unitFour K) =>
    f.hom.hom (regularBimod.equiv ℂ A 1)) h
  have h2 : regularBimod.equiv ℂ A 1 = 0 := h1
  exact one_ne_zero ((regularBimod.equiv ℂ A).map_eq_zero_iff.mp h2)

/-- The morphism `toFour K` is not zero, when `A` is not the zero algebra. -/
theorem toFour_ne_zero [Nontrivial A] : toFour K ≠ 0 := fun h =>
  forget_map_toFour_ne_zero K (by rw [h, Functor.map_zero])

/-- The identity of the bimodule `A`, as a morphism from the object with the inner product
`4 a⋆ b` to the unit object, with the inner product `a⋆ b`. -/
noncomputable def fromFour : unitFour K ⟶ 𝟙_ (FormBimod K) :=
  InducedCategory.homMk (𝟙 (𝟙_ (FormBimod K)).obj)

/-- The identity of `A` from `a⋆ b` to `4 a⋆ b` followed by the identity back is the identity of
the unit object. -/
theorem toFour_comp_fromFour : toFour K ≫ fromFour K = 𝟙 _ := by
  ext : 1
  rfl

/-- The adjoint of the identity of `A` from the inner product `a⋆ b` to `4 a⋆ b` is four times
the identity back: `⟨4 y, x⟩ = 4 y⋆ x`. -/
theorem dagger_toFour :
    TensorCat.DaggerCategory.dagger (toFour K) = (4 : ℂ) • fromFour K := by
  ext : 1
  refine (BimodPairing.eq_adjoint fun y x => ?_).symm
  obtain ⟨y, rfl⟩ := (regularBimod.equiv ℂ A).surjective y
  obtain ⟨x, rfl⟩ := (regularBimod.equiv ℂ A).surjective x
  have e1 : (ModuleCat.Hom.hom ((4 : ℂ) • fromFour K).hom.hom) (regularBimod.equiv ℂ A y) =
      regularBimod.equiv ℂ A ((4 : ℂ) • y) :=
    ((regularBimod.linearEquiv (k := ℂ) (A := A)).map_smul 4 y).symm
  rw [e1]
  change star ((4 : ℂ) • y) * x = (4 : ℂ) • (star y * x)
  rw [star_smul, smul_mul_assoc]
  norm_num

end FormBimod

end Subfactor
