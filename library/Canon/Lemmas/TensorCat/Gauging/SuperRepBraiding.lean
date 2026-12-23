import Canon.Lemmas.TensorCat.Gauging.RepRestriction
import Canon.Lemmas.TensorCat.InvolutionBraidedRep
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum

/-!
# The super braiding of the rational representations of the group with two elements

The rational representations of `ℤˣ` have, besides the exchange of factors, the braiding of super
vector spaces, in which two copies of the sign representation anticommute.

* `Gauging.braiding_eq_id_of_braided`: a braided functor keeps trivial self-braidings trivial.
* `Gauging.superBraided`: this braiding.
* `Gauging.restrictionSuperBraided`: the trivial representations are embedded by a braided
  functor for it.
* `Gauging.braiding_signRep`, `Gauging.superBraiding_signRep`: the two braidings on the sign
  representation.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace TensorCat.Gauging

open Functor.LaxMonoidal in
/-- A braided functor sends an object with trivial self-braiding to one with trivial
self-braiding, and so to every object isomorphic to the image. -/
theorem braiding_eq_id_of_braided {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided] {X : C}
    {Y : D} (e : F.obj X ≅ Y) (h : (β_ X X).hom = 𝟙 _) : (β_ Y Y).hom = 𝟙 _ := by
  have h' : (β_ (F.obj X) (F.obj X)).hom = 𝟙 _ := by
    rw [← cancel_mono (μ F X X), ← Functor.LaxBraided.braided, h, F.map_id, Category.comp_id,
      Category.id_comp]
  refine (cancel_epi (e.hom ⊗ₘ e.hom)).1 ?_
  rw [BraidedCategory.braiding_naturality, h', Category.id_comp, Category.comp_id]

/-- The datum of super vector spaces: both involutions are `-1`. -/
def superDatum : InvolutionDatum ℚ ℤˣ where
  χ := MonoidHom.mk' (fun g => if g = 1 then 1 else Units.map (Int.castRingHom ℚ).toMonoidHom)
    fun g h => MonoidHom.ext fun a => Units.ext <| by
      rcases Int.units_eq_one_or g with rfl | rfl <;>
        rcases Int.units_eq_one_or h with rfl | rfl <;>
          rcases Int.units_eq_one_or a with rfl | rfl <;> simp
  z := -1
  x := -1
  z_mul_self := by decide
  x_mul_self := by decide
  sum_eq_zero g hg := by
    obtain rfl : g = -1 := (Int.units_eq_one_or g).resolve_left hg
    simp [UnitsInt.univ]
  sum_eq_zero' a ha := by
    obtain rfl : a = -1 := (Int.units_eq_one_or a).resolve_left ha
    simp [UnitsInt.univ]
  two_ne_zero := by norm_num
  card_ne_zero := by simp

/-- The rational representations of the group with two elements with the braiding of super vector
spaces. -/
@[reducible]
def superBraided : BraidedCategory (Rep.FinDim ℚ ℤˣ) :=
  let _ := superDatum.braidedCategory
  inferInstanceAs (BraidedCategory (Rep.finiteDimensional ℚ ℤˣ).FullSubcategory)

/-- The embedding of the representations of the trivial group is braided for the super braiding,
as the trivial representations are even. -/
@[reducible]
def restrictionSuperBraided :
    @Functor.Braided (Rep.FinDim ℚ PUnit.{1}) _ _ _ (Rep.FinDim ℚ ℤˣ) _ _ superBraided
      (restriction (1 : ℤˣ →* PUnit.{1})) :=
  @Functor.Braided.mk _ _ _ _ _ _ _ superBraided _ inferInstance fun V W => by
    refine ObjectProperty.hom_ext _ (Rep.hom_ext
      (Representation.IntertwiningMap.ext (TensorProduct.ext' fun (x : V.obj.V) (y : W.obj.V) => ?_)))
    refine Eq.trans ?_ (superDatum.braiding_hom_tmul
      ((restriction (1 : ℤˣ →* PUnit.{1})).obj V).obj
      ((restriction (1 : ℤˣ →* PUnit.{1})).obj W).obj x y).symm
    change y ⊗ₜ[ℚ] x = (2 : ℚ)⁻¹ • (y ⊗ₜ[ℚ] (x + V.obj.ρ 1 x)) +
      (2 : ℚ)⁻¹ • (W.obj.ρ 1 y ⊗ₜ[ℚ] (x - V.obj.ρ 1 x))
    simp only [map_one, Module.End.one_apply, sub_self, TensorProduct.tmul_zero, smul_zero,
      add_zero]
    rw [← TensorProduct.tmul_smul, ← two_smul ℚ x, smul_smul]
    norm_num

/-- For the exchange of factors two copies of the sign representation commute. -/
theorem braiding_signRep : (β_ signRep signRep).hom = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Rep.hom_ext
    (Representation.IntertwiningMap.ext (TensorProduct.ext' fun (x y : ℚ) => by
      change y ⊗ₜ[ℚ] x = x ⊗ₜ[ℚ] y
      rw [← mul_one y, ← smul_eq_mul, TensorProduct.smul_tmul, ← mul_one x, ← smul_eq_mul,
        TensorProduct.smul_tmul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring_nf)))

/-- Two copies of the sign representation anticommute. -/
theorem superBraiding_signRep :
    (@BraidedCategory.braiding _ _ _ superBraided signRep signRep).hom.hom.hom
        ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = -((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  refine (superDatum.braiding_hom_tmul signRep.obj signRep.obj (1 : ℚ) (1 : ℚ)).trans ?_
  change (2 : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℚ] ((1 : ℚ) + (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ))) +
    (2 : ℚ)⁻¹ • (((((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ)) ⊗ₜ[ℚ]
      ((1 : ℚ) - (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ))) = _
  simp [← TensorProduct.tmul_smul, TensorProduct.neg_tmul]
  norm_num [← TensorProduct.tmul_smul]

end TensorCat.Gauging

end
