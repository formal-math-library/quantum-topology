/-
Graded vector spaces in the matrix model: the group of invertible objects.
-/
import Canon.Lemmas.FurtherTheory.SpinRefinable.Subgroup
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided

/-!
# The invertible objects of `Vec_G^ω`

Over a field every line of `TensorCat.VecG k ω` is invertible, and every invertible object is a
line.  So the group of invertible objects is `G`.

* `TensorCat.VecG.invertibleClassesEquiv`: this isomorphism of groups.
* `TensorCat.VecG.toSkeleton_out_simpleClassEquiv`: the simple object of a degree lies in the
  invertible class of this degree.
* `TensorCat.VecG.braidingCoefficient_simpleClassEquiv`: the braiding coefficients.
* `TensorCat.VecG.twistScalar_invertibleClassesEquiv`: the twist scalars.
-/

universe u v

open CategoryTheory MonoidalCategory FurtherTheory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

section Group

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The class of the line of degree `g`, as a homomorphism from `G` to the monoid of classes of
objects. -/
def lineClass : G →* Skeleton (VecG k ω) where
  toFun g := toSkeleton (single k ω g)
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g h
    rw [← congr_toSkeleton_of_iso e, Skeleton.toSkeleton_tensorObj]

/-- The group of invertible objects of `Vec_G^ω` is `G`: an element `g` corresponds to the class of
the line of degree `g`. -/
noncomputable def invertibleClassesEquiv : G ≃* InvertibleClasses (VecG k ω) :=
  MulEquiv.ofBijective (lineClass k ω).toHomUnits (by
    constructor
    · intro g h hgh
      exact single_iso_iff.1 (nonempty_iso_of_toSkeleton_eq (congrArg Units.val hgh))
    · intro x
      have hx := toSkeleton_fromSkeleton_obj (x : Skeleton (VecG k ω))
      have : Simple (𝟙_ (VecG k ω)) := inferInstanceAs (Simple (single k ω 1))
      have := simple_tensor (isInvertible_of_toSkeleton_eq hx) (𝟙_ (VecG k ω))
      have := Simple.of_iso (ρ_ ((fromSkeleton (VecG k ω)).obj (x : Skeleton (VecG k ω)))).symm
      obtain ⟨i, hi⟩ := exists_iso_single_of_simple
        ((fromSkeleton (VecG k ω)).obj (x : Skeleton (VecG k ω)))
      exact ⟨_, Units.ext ((congr_toSkeleton_of_iso (asIso (incl _ i))).trans hx)⟩)

/-- The invertible class of degree `g` is the class of the line of degree `g`. -/
theorem val_invertibleClassesEquiv (g : G) :
    (invertibleClassesEquiv k ω g : Skeleton (VecG k ω)) = toSkeleton (single k ω g) :=
  rfl

/-- The chosen simple object of degree `g` lies in the invertible class of degree `g`. -/
theorem toSkeleton_out_simpleClassEquiv (g : G) :
    toSkeleton (simpleClassEquiv k ω g).out =
      (invertibleClassesEquiv k ω g : Skeleton (VecG k ω)) :=
  congr_toSkeleton_of_iso (nonempty_out_simpleClassEquiv_iso k ω g).some

end Group

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The braiding coefficient of the simple object of degree `h` with the invertible class of degree
`g` is `c g h * c h g`. -/
theorem braidingCoefficient_simpleClassEquiv (g h : G) :
    braidingCoefficient k (simpleClassEquiv k (toCocycle ζ) h)
        (invertibleClassesEquiv k (toCocycle ζ) g) =
      ((ζ.1.2 g h * ζ.1.2 h g : kˣ) : k) :=
  (braidingCoefficient_eq_iff _ (val_invertibleClassesEquiv k (toCocycle ζ) g).symm _).2
    (doubleBraiding_of_iso (Iso.refl _) (nonempty_out_simpleClassEquiv_iso k _ h).some.symm
      (double_braiding_single g h))

/-- The twist scalar of the invertible class of degree `g` is `c g g`. -/
theorem twistScalar_invertibleClassesEquiv (g : G) :
    twistScalar k (twist ζ) ((fromSkeleton (VecG k (toCocycle ζ))).obj
      (invertibleClassesEquiv k (toCocycle ζ) g : Skeleton (VecG k (toCocycle ζ)))) =
      ζ.1.2 g g := by
  obtain ⟨e⟩ := nonempty_iso_of_toSkeleton_eq ((toSkeleton_fromSkeleton_obj _).trans
    (val_invertibleClassesEquiv k (toCocycle ζ) g))
  rw [twistScalar_eq_of_iso k (twist ζ) e]
  exact twistScalar_twist_single ζ g

end VecG

end TensorCat
