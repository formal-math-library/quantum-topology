/-
The dimension of virtual polynomial representations.
-/
import Canon.Lemmas.PolynomialRep.AbelianCategory
import Canon.Published3.Representation.GrothendieckCharacter

/-!
# The dimension of virtual polynomial representations

`FDRep.IsPolynomial.finrankHom` is the dimension on the Grothendieck ring of the polynomial
representations of a monoid of matrices.  The inclusion into all finite-dimensional representations
is exact and monoidal, so it induces a map of Grothendieck rings, and the dimension is the virtual
dimension of the image.

## Main results

* `Published3.Links.PolynomialDimension.finrankHom_eq_virtualDimension`: the comparison.
-/

universe u v

open CategoryTheory Limits TensorCat FDRep

noncomputable section

namespace Published3.Links.PolynomialDimension

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- The virtual dimension of the class of a representation is its dimension. -/
theorem virtualDimension_mk (V : FDRep k G) :
    virtualDimension (GrothendieckRing.mk V) = Module.finrank k V :=
  (GrothendieckRing.liftRingHom_mk _ _ V).trans (congrArg Nat.cast
    (FDRep.isoToLinearEquiv (fromSkeletonToSkeletonIso V)).finrank_eq)

variable [Infinite k] {n : Type} [Fintype n] [DecidableEq n] (ι : G →* Matrix n n k)

/-- The inclusion of the polynomial representations is exact. -/
theorem preservesHomology_ι : (IsPolynomial ι).ι.PreservesHomology where
  preservesKernels _ _ f := (IsPolynomial ι).preservesKernels_ι f
  preservesCokernels _ _ f := (IsPolynomial ι).preservesCokernels_ι f

instance : PreservesFiniteLimits (IsPolynomial ι).ι :=
  have := preservesHomology_ι ι
  Functor.preservesFiniteLimits_of_preservesHomology _

instance : PreservesFiniteColimits (IsPolynomial ι).ι :=
  have := preservesHomology_ι ι
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- **Dimensions.** The dimension of a virtual polynomial representation is its virtual dimension as
a representation. -/
theorem finrankHom_eq_virtualDimension
    (x : GrothendieckRing (IsPolynomial ι).FullSubcategory) :
    IsPolynomial.finrankHom ι x = virtualDimension (GrothendieckRing.map (IsPolynomial ι).ι x) := by
  induction x using GrothendieckRing.induction_on with
  | h_mk V => rw [IsPolynomial.finrankHom_mk, GrothendieckRing.map_mk, virtualDimension_mk]; rfl
  | h_add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    exact (map_add _ _ _).symm
  | h_neg x hx =>
    rw [map_neg, map_neg, hx]
    exact (map_neg _ _).symm

end Published3.Links.PolynomialDimension

end
