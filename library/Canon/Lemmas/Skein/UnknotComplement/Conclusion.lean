/-
The skein module of the complement of the great circle of the 3-sphere is spanned by the classes
of the empty link with meridians added.
-/
import Canon.Lemmas.Skein.UnknotComplement.CollarSurjective
import Canon.Lemmas.Skein.UnknotComplement.Meridian
import Canon.Lemmas.Skein.UnknotComplement.SpanPow
import Canon.Lemmas.Skein.UnknotComplement.Twist

/-!
# The skein module of the complement of the unknot is spanned by the meridians

The complement of the great circle `w = 0` of the 3-sphere is an open solid torus, and the
collar of the standard tube of the circle (`Skein.tubeCollar`) makes its Kauffman bracket skein
module a module over the skein algebra of the torus.  Three facts about this module are proved
in the files beside this one:

* the class of the empty link generates it (`Skein.greatCircle_exists_collarAction_empty`);
* the threaded element `(0, 1)_T`, a parallel of the circle, bounds a disc of the complement and
  multiplies the class of the empty link by `-(A² + A⁻²)`
  (`Skein.UnknotComplement.map_torusThreaded_zero_one`);
* the curves of slopes `(1, 1)` and `(1, 0)` are isotopic in the complement up to the framing,
  so `(1, 1)_T` acts on the class of the empty link as a power of `-A³` times `(1, 0)_T`
  (`Skein.UnknotComplement.exists_map_torusThreaded_one_one`).

By the product-to-sum formula of the torus (`Skein.span_pow_eq_top_of_torusAction`) the module
is then spanned by the classes obtained from the empty link by applying the action of
`(1, 0)_T` any number of times; this action adds a meridian of the circle.

## Main results

* `Skein.greatCircle_span_pow_empty`: the span of the powers of the action of `(1, 0)_T` applied
  to the class of the empty link is the whole skein module.
-/

open scoped Manifold

noncomputable section

namespace Skein

open Knot.SphereTube

/-- **The skein module of the complement of the great circle is spanned by the meridians.**
Along the collar of the standard tube of the great circle of the 3-sphere, the classes obtained
from the empty link by applying `j` times the action of the threaded element `(1, 0)_T`, which
adds a meridian of the circle, span the Kauffman bracket skein module of the complement, over
every commutative ring and for every unit `A`. -/
theorem greatCircle_span_pow_empty
    {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
    (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0)))
    (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule.span R (Set.range fun j : ℕ =>
      (collarAction h R A (torusThreaded R A (1, 0)) ^ j) (SkeinModule.mk o R A ∅)) = ⊤ := by
  obtain ⟨k, hk⟩ := UnknotComplement.exists_map_torusThreaded_one_one R A h.1.contMDiff h.2.1
    h.2.2.1 fun p => rfl
  refine span_pow_eq_top_of_torusAction A (collarAction h R A) (SkeinModule.mk o R A ∅)
    (greatCircle_exists_collarAction_empty h R A)
    (c := -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)))
    (u := (((-(A ^ 3)) ^ k : Rˣ) : R)) ?_ ?_
  · rw [h.collarAction_mk_empty R A, UnknotComplement.map_torusThreaded_zero_one R A
      h.1.contMDiff h.2.1 h.2.2.1 fun p => rfl, neg_smul]
  · rw [h.collarAction_mk_empty R A, h.collarAction_mk_empty R A]
    exact hk

end Skein
