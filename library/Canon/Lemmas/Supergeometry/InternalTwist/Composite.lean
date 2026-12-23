import Canon.Lemmas.Supergeometry.InternalTwist.Algebras
import Canon.Lemmas.Supergeometry.TensorSheaf.Parameters

/-!
# Composites of bimodules

Two bimodules of families of topological algebras have a composite: the completed projective tensor
product over the algebra in the middle, on which the two outer algebras act.

## Main results

* `Supermanifold.BimoduleSheaf.exists_isComposite`: the composite exists.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.BimoduleSheaf

open ModuleSheaf

variable {S : Supermanifold.{u}} {A₂ A₁ A₀ : AlgebraSheaf S} (B₂ : BimoduleSheaf A₂ A₁)
  (B₁ : BimoduleSheaf A₁ A₀)

/-- The composite of two bimodules. -/
def comp : BimoduleSheaf A₂ A₀ :=
  let m := tensorOverMap B₂.right B₁.left
  have hm {U} (x a y) : m.app U (B₂.right.app U x a) y = m.app U x (B₁.left.app U a y) :=
    (isTensorOver_tensorOverMap B₂.right B₁.left).1 U x a y
  let left := Bilinear.tensorRight B₂.left m fun U z a x y => by rw [← B₂.left_right, hm]
  let right := Bilinear.tensorLeft m B₁.right fun U z a x y => by rw [hm, B₁.left_right]
  have hl {U} (z x y) : left.app U z (m.app U x y) = m.app U (B₂.left.app U z x) y :=
    Bilinear.tensorRight_tmul _ _ _ z x y
  have hr {U} (x y z) : right.app U (m.app U x y) z = m.app U x (B₁.right.app U y z) :=
    Bilinear.tensorLeft_tmul _ _ _ x y z
  { obj := tensorOver B₂.right B₁.left
    left := left
    right := right
    one_left := fun U => LinearMap.congr_fun (tensorOver_hom_ext (left.continuous_right _)
      (L' := .id) continuous_id fun x y => by rw [hl, B₂.one_left]; rfl)
    right_one := fun U => LinearMap.congr_fun (tensorOver_hom_ext (right.continuous_left _)
      (L' := .id) continuous_id fun x y => by rw [LinearMap.flip_apply, hr, B₁.right_one]; rfl)
    mul_left := fun U a b => LinearMap.congr_fun (tensorOver_hom_ext (left.continuous_right _)
      (L' := (left.app U a).comp (left.app U b))
      ((left.continuous_right a).comp (left.continuous_right b)) fun x y => by
        rw [LinearMap.comp_apply, hl, hl, hl, B₂.mul_left])
    right_mul := fun U t a b => LinearMap.congr_fun (tensorOver_hom_ext (right.continuous_left _)
      (L' := ((right.app U).flip b).comp ((right.app U).flip a))
      ((right.continuous_left b).comp (right.continuous_left a)) fun x y => by
        change right.app U (m.app U x y) _ = right.app U (right.app U (m.app U x y) a) b
        rw [hr, hr, hr, B₁.right_mul]) t
    left_right := fun U a t b => LinearMap.congr_fun (tensorOver_hom_ext
      (L := ((right.app U).flip b).comp (left.app U a))
      (L' := (left.app U a).comp ((right.app U).flip b))
      ((right.continuous_left b).comp (left.continuous_right a))
      ((left.continuous_right a).comp (right.continuous_left b)) fun x y => by
        change right.app U (left.app U a (m.app U x y)) b =
          left.app U a (right.app U (m.app U x y) b)
        rw [hl, hr, hr, hl]) t }

/-- Any two bimodules have a composite. -/
theorem exists_isComposite :
    ∃ (B : BimoduleSheaf A₂ A₀) (m : Bilinear B₂.obj B₁.obj B.obj), IsComposite m :=
  ⟨B₂.comp B₁, tensorOverMap B₂.right B₁.left, isTensorOver_tensorOverMap _ _, fun _ a x y =>
    (Bilinear.tensorRight_tmul _ _ _ a x y).symm, fun _ x y a =>
      (Bilinear.tensorLeft_tmul _ _ _ x y a).symm⟩

end Supermanifold.BimoduleSheaf

end
