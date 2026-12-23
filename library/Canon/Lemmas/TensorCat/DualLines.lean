/-
Lines over rational dual numbers with a functor to the centre that is linear but not additive.
-/
import Canon.Lemmas.TensorCat.DrinfeldCenterColimit
import Canon.Lemmas.TensorCat.UnitTwistFunctor
import Canon.TensorCat.DrinfeldCenter.Embedding
import Mathlib.Algebra.DualNumber

/-!
# A functor to the centre that is not additive

On the dual numbers `ℚ[ε]` the map `a + b ε ↦ a - b ε` for `a ≠ 0`, `b ε ↦ b ε`, preserves products
and rational multiples but not sums. On the one-object category of lines over `ℚ[ε]` it gives a
braided functor to the Drinfeld centre that is linear on morphisms and right exact but not additive.

* `TensorCat.DualLines.functor`: the functor.
* `TensorCat.DualLines.not_additive_functor`: it is not additive.
-/

noncomputable section

namespace TensorCat.DualLines

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

/-- The lines over the rational dual numbers. -/
abbrev DualLine := Pointed (Pointed.trivialBichar PUnit.{1} (DualNumber ℚ))

/-- The lines over the dual numbers are linear over the rational numbers. -/
@[instance_reducible]
def linear : Linear ℚ DualLine where
  homModule x y := (Pointed.scalar_injective x y).module ℚ
    { toFun := Pointed.scalar, map_zero' := rfl, map_add' := fun _ _ => rfl } (fun _ _ => rfl)
  smul_comp _ _ _ r _ _ := Pointed.hom_ext (smul_mul_assoc r _ _)
  comp_smul _ _ _ _ r _ := Pointed.hom_ext (mul_smul_comm r _ _)

attribute [local instance] linear

/-- The tensor product is linear over the rational numbers. -/
theorem monoidalLinear : MonoidalLinear ℚ DualLine where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

attribute [local instance] monoidalLinear

open TrivSqZeroExt

/-- The map `a + b ε ↦ a - b ε` for `a ≠ 0`, `b ε ↦ b ε`. -/
def flipFun (z : DualNumber ℚ) : DualNumber ℚ := (z.fst, if z.fst = 0 then z.snd else -z.snd)

/-- The first coefficient is kept. -/
theorem fst_flipFun (z : DualNumber ℚ) : (flipFun z).fst = z.fst := rfl

/-- The second coefficient changes sign where the first one is not zero. -/
theorem snd_flipFun (z : DualNumber ℚ) :
    (flipFun z).snd = if z.fst = 0 then z.snd else -z.snd := rfl

/-- The map preserves products, one and zero. -/
def flip : DualNumber ℚ →*₀ DualNumber ℚ where
  toFun := flipFun
  map_zero' := by ext <;> simp [fst_flipFun, snd_flipFun]
  map_one' := by ext <;> simp [fst_flipFun, snd_flipFun]
  map_mul' z w := by
    ext
    · simp [fst_flipFun]
    · by_cases hz : z.fst = 0 <;> by_cases hw : w.fst = 0 <;>
        simp [fst_flipFun, snd_flipFun, hz, hw, add_comm]

/-- The map is its own inverse. -/
theorem flip_flip (z : DualNumber ℚ) : flip (flip z) = z := by
  change flipFun (flipFun z) = z
  ext
  · rfl
  · by_cases hz : z.fst = 0 <;> simp [fst_flipFun, snd_flipFun, hz]

/-- The map preserves rational multiples. -/
theorem flip_smul (r : ℚ) (z : DualNumber ℚ) : flip (r • z) = r • flip z := by
  change flipFun (r • z) = r • flipFun z
  ext
  · simp [fst_flipFun]
  · by_cases hr : r = 0 <;> by_cases hz : z.fst = 0 <;> simp [snd_flipFun, hz, hr]

/-- The functor on the lines that is given by the map on scalars. -/
def flipLines : DualLine ⥤ DualLine := Pointed.changeScalars flip

/-- The functor on the lines is its own inverse. -/
def flipEquivalence : DualLine ≌ DualLine :=
  CategoryTheory.Equivalence.mk flipLines flipLines
    (NatIso.ofComponents (fun x => Iso.refl x) fun f => Pointed.hom_ext (by
      change Pointed.scalar f * 1 = 1 * flip (flip (Pointed.scalar f))
      rw [flip_flip, mul_one, one_mul]))
    (NatIso.ofComponents (fun x => Iso.refl x) fun f => Pointed.hom_ext (by
      change flip (flip (Pointed.scalar f)) * 1 = 1 * Pointed.scalar f
      rw [flip_flip, mul_one, one_mul]))

instance : flipLines.IsEquivalence :=
  inferInstanceAs flipEquivalence.functor.IsEquivalence

/-- The tensor product of the lines is right exact. -/
theorem preservesFiniteColimits_tensorRight (y : DualLine) :
    Limits.PreservesFiniteColimits (tensorRight y) :=
  Limits.preservesFiniteColimits_of_natIso (rightUnitorNatIso DualLine).symm

instance : flipLines.Braided where
  toMonoidal := Pointed.changeScalarsMonoidal flip
  braided X Y := Pointed.hom_ext (by
    change (1 : DualNumber ℚ) * flip 1 = 1 * 1
    rw [map_one])

/-- The functor to the centre: the map on scalars, with the braiding as half-braiding. -/
def functor : DualLine ⥤ DrinfeldCenter DualLine :=
  flipLines ⋙ DrinfeldCenter.ofBraided DualLine

instance : functor.Braided :=
  inferInstanceAs (flipLines ⋙ DrinfeldCenter.ofBraided DualLine).Braided

/-- The functor to the centre is right exact. -/
theorem preservesFiniteColimits_functor : Limits.PreservesFiniteColimits functor :=
  haveI := preservesFiniteColimits_tensorRight
  haveI : Limits.PreservesFiniteColimits (functor ⋙ DrinfeldCenter.forget DualLine) :=
    (inferInstance : Limits.PreservesFiniteColimits flipLines)
  DrinfeldCenter.preservesFiniteColimits_of_comp_forget functor

/-- The functor to the centre is linear on morphisms. -/
theorem linear_functor : functor.Linear ℚ :=
  { map_smul := fun _ r => DrinfeldCenter.hom_ext (Pointed.hom_ext (flip_smul r _)) }

/-- The functor to the centre is not additive: `1 + ε` goes to `1 - ε`. -/
theorem not_additive_functor : ¬ functor.Additive := fun h => by
  have h₀ := congrArg (fun m => (Pointed.scalar ((DrinfeldCenter.forget DualLine).map m)).snd)
    (h.map_add (f := (Pointed.ofScalar 1 rfl : 𝟙_ DualLine ⟶ 𝟙_ DualLine))
      (g := Pointed.ofScalar DualNumber.eps rfl))
  change (flipFun (1 + DualNumber.eps)).snd = (flipFun 1).snd + (flipFun DualNumber.eps).snd at h₀
  norm_num [snd_flipFun] at h₀

end TensorCat.DualLines
