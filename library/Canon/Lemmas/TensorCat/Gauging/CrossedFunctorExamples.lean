/-
Lines with constants and with cubed or conjugated scalars, for tests of functors of crossed
categories.
-/
import Canon.TensorCat.GCrossed
import Canon.Lemmas.TensorCat.PointedSkelGCrossed
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Examples for functors of braided G-crossed categories

* `TensorCat.BraidedGCrossed.signConst`: constants compatible with composition and braiding
  that form no monoidal isomorphism.
* `TensorCat.BraidedGCrossed.cube`: a monoidal functor of lines that is not additive.
* `TensorCat.BraidedGCrossed.conjScalars`: a monoidal equivalence of lines that is additive and not
  linear.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedGCrossed

/-- The lines with the trivial action of the group with two elements. -/
abbrev signLines : BraidedGCrossed ℚ ℤˣ (PointedSkel ℚ (Multiplicative ℤ)) :=
  PointedSkel.crossedBichar ℚ ℤˣ 1

/-- The constant `g` on every line: compatible with composition and braiding, not monoidal. -/
def signConst (g : ℤˣ) :
    signLines.action.F g ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ signLines.action.F g :=
  PointedSkel.natIsoOfScalars (fun _ => rfl) (fun _ => Units.map (Int.castRingHom ℚ).toMonoidHom g)
    fun f => mul_comm _ _

/-- The sign constants are compatible with the composition of the action. -/
theorem signConst_γ (g h : ℤˣ) (X : PointedSkel ℚ (Multiplicative ℤ)) :
    (signConst g).hom.app ((signLines.action.F h).obj X) ≫
        (signLines.action.F g).map ((signConst h).hom.app X) ≫
        (signLines.action.γ g h).hom.app ((𝟭 _).obj X) =
      (𝟭 _ : PointedSkel ℚ (Multiplicative ℤ) ⥤ _).map ((signLines.action.γ g h).hom.app X) ≫
        (signConst (g * h)).hom.app X := PointedSkel.hom_ext (by
  change ((Units.map (Int.castRingHom ℚ).toMonoidHom g : ℚˣ) : ℚ) *
      (((Units.map (Int.castRingHom ℚ).toMonoidHom h : ℚˣ) : ℚ) * 1) =
    1 * ((Units.map (Int.castRingHom ℚ).toMonoidHom (g * h) : ℚˣ) : ℚ)
  simp)

/-- The sign constants are compatible with the braiding. -/
theorem signConst_braiding (g : ℤˣ) (X : PointedSkel ℚ (Multiplicative ℤ))
    (hX : signLines.grading.component g X) (Y : PointedSkel ℚ (Multiplicative ℤ)) :
    (𝟭 _ : PointedSkel ℚ (Multiplicative ℤ) ⥤ _).map (signLines.braiding g X hX Y).hom ≫
        δ (𝟭 (PointedSkel ℚ (Multiplicative ℤ))) ((signLines.action.F g).obj Y) X ≫
          (signConst g).hom.app Y ▷ X =
      δ (𝟭 (PointedSkel ℚ (Multiplicative ℤ))) X Y ≫ (signLines.braiding g X hX Y).hom := by
  obtain rfl : (1 : ℤˣ) = g := hX
  have : (signConst 1).hom.app Y = 𝟙 _ := PointedSkel.hom_ext (by
    change ((Units.map (Int.castRingHom ℚ).toMonoidHom 1 : ℚˣ) : ℚ) = 1
    simp)
  rw [this]
  simp

/-- The identity functor with these constants is no functor of braided crossed
categories, though the constants are compatible with composition and with the braiding. -/
theorem signConst_not_monoidal : ¬ NatTrans.IsMonoidal (signConst (-1)).hom := by
  intro h
  have h' := congrArg Subtype.val (NatTrans.IsMonoidal.unit (τ := (signConst (-1)).hom))
  change (1 : ℚ) * 1 * ((Units.map (Int.castRingHom ℚ).toMonoidHom (-1) : ℚˣ) : ℚ) = 1 * 1 at h'
  norm_num at h'

/-- Cubing the scalars: a monoidal endofunctor of lines that is not additive. -/
def cube : PointedSkel ℚ (Multiplicative ℤ) ⥤ PointedSkel ℚ (Multiplicative ℤ) where
  obj X := X
  map f := ⟨f.1 ^ 3, fun h => by rw [f.2 h]; norm_num⟩
  map_id X := PointedSkel.hom_ext (by simp)
  map_comp f g := PointedSkel.hom_ext (by simp [mul_pow])

instance : cube.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X => PointedSkel.hom_ext (by simp [cube])
      μIso_hom_natural_right := fun X f => PointedSkel.hom_ext (by simp [cube])
      associativity := fun X Y Z => PointedSkel.hom_ext (by simp [cube])
      left_unitality := fun X => PointedSkel.hom_ext (by simp [cube])
      right_unitality := fun X => PointedSkel.hom_ext (by simp [cube]) }

/-- The cube functor is not additive. -/
theorem cube_not_additive : ¬ ∀ (f f' : (⟨1⟩ : PointedSkel ℚ (Multiplicative ℤ)) ⟶ ⟨1⟩),
    cube.map (f + f') = cube.map f + cube.map f' := fun h => by
  have := congrArg Subtype.val (h (𝟙 _) (𝟙 _))
  change ((1 : ℚ) + 1) ^ 3 = 1 ^ 3 + 1 ^ 3 at this
  norm_num at this

/-- Conjugating the scalars: a monoidal endofunctor of complex lines that is not linear. -/
def conjScalars : PointedSkel ℂ (Multiplicative ℤ) ⥤ PointedSkel ℂ (Multiplicative ℤ) where
  obj X := X
  map f := ⟨starRingEnd ℂ f.1, fun h => by rw [f.2 h, map_zero]⟩
  map_id X := PointedSkel.hom_ext (by simp)
  map_comp f g := PointedSkel.hom_ext (by simp)

instance : conjScalars.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X => PointedSkel.hom_ext (by simp [conjScalars])
      μIso_hom_natural_right := fun X f => PointedSkel.hom_ext (by simp [conjScalars])
      associativity := fun X Y Z => PointedSkel.hom_ext (by simp [conjScalars])
      left_unitality := fun X => PointedSkel.hom_ext (by simp [conjScalars])
      right_unitality := fun X => PointedSkel.hom_ext (by simp [conjScalars]) }

instance : conjScalars.Additive where
  map_add := PointedSkel.hom_ext ((starRingEnd ℂ).map_add _ _)

/-- Conjugating twice changes nothing. -/
instance : conjScalars.IsEquivalence :=
  (CategoryTheory.Equivalence.mk conjScalars conjScalars
    (NatIso.ofComponents (fun _ => Iso.refl _) fun f => PointedSkel.hom_ext (by simp [conjScalars]))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      PointedSkel.hom_ext (by simp [conjScalars]))).isEquivalence_functor

/-- Conjugation of the scalars is not linear. -/
theorem conjScalars_map_smul_ne : conjScalars.map (Complex.I • 𝟙 (⟨1⟩ : PointedSkel ℂ (Multiplicative ℤ))) ≠
    Complex.I • conjScalars.map (𝟙 _) := fun h => by
  have := congrArg (fun f => f.1.im) h
  change ((starRingEnd ℂ) (Complex.I * 1)).im = (Complex.I * (starRingEnd ℂ) 1).im at this
  norm_num at this

end BraidedGCrossed

end TensorCat
