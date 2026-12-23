/-
The functor between pointed categories induced by a homomorphism of the groups of degrees.
-/
import Canon.Lemmas.TensorCat.PointedLinear

/-!
# The functor between pointed categories of a group homomorphism

For bicharacters `b` on `G` and `b'` on `H` with values in the units of one ring, and an
additive map `f : G →+ H`, the functor `TensorCat.Pointed.mapDeg b b' f` sends the object of
degree `x` to the object of degree `f x` and keeps the scalar of every morphism.  It is
faithful, and over a non-trivial ring an object of degree `h` has a non-zero morphism to a
value of the functor exactly when `h` is a value of `f`.
-/

universe v u u'

namespace TensorCat

namespace Pointed

open CategoryTheory

variable {G : Type u} {H : Type u'} {R : Type v} [AddCommGroup G] [AddCommGroup H] [CommRing R]
  (b : Bicharacter G R) (b' : Bicharacter H R) (f : G →+ H)

/-- The functor between the pointed categories of two bicharacters induced by an additive map
`f` of their groups: the object of degree `x` goes to the object of degree `f x`, and the
scalar of a morphism is kept. -/
def mapDeg : Pointed b ⥤ Pointed b' where
  obj x := ⟨f x.deg⟩
  map {x y} φ := ⟨scalar φ, fun h => scalar_eq_zero φ fun h' => h (congrArg f h')⟩

/-- The functor takes an object of degree `x` to the object of degree `f x`. -/
@[simp] theorem deg_mapDeg_obj (x : Pointed b) : ((mapDeg b b' f).obj x).deg = f x.deg := rfl

/-- The functor keeps the scalar of every morphism. -/
@[simp] theorem scalar_mapDeg_map {x y : Pointed b} (φ : x ⟶ y) :
    scalar ((mapDeg b b' f).map φ) = scalar φ := rfl

/-- The functor between pointed categories induced by an additive map is faithful. -/
instance mapDeg_faithful : (mapDeg b b' f).Faithful where
  map_injective {_ _ φ ψ} h :=
    hom_ext (show scalar ((mapDeg b b' f).map φ) = scalar ((mapDeg b b' f).map ψ) by rw [h])

/-- Over a non-trivial ring, a monomorphism from an object of the target to a value of the
functor exists only when the degree of the object is a value of `f`. -/
theorem deg_eq_of_mono_mapDeg [Nontrivial R] {y : Pointed b'} {x : Pointed b}
    (i : y ⟶ (mapDeg b b' f).obj x) [Mono i] : y.deg = f x.deg := by
  by_contra h
  have h0 : i = 0 := eq_zero_of_deg_ne i h
  have h1 : 𝟙 y ≫ i = (0 : y ⟶ y) ≫ i := by rw [h0, Limits.comp_zero, Limits.comp_zero]
  exact id_ne_zero y ((cancel_mono i).mp h1)

end Pointed

end TensorCat
