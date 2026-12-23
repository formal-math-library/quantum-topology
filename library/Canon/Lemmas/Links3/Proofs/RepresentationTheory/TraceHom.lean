/-
The trace on the Grothendieck ring of polynomial representations and the character homomorphism.
-/
import Canon.Lemmas.PolynomialRep.Constituents
import Canon.Published3.Representation.GrothendieckCharacter

/-!
# The trace on the Grothendieck ring of polynomial representations

For an element `g` the proofs have the trace of `g` as a homomorphism on the Grothendieck ring of
the polynomial representations.  It is the value at `g` of the official character homomorphism on
the Grothendieck ring of all finite-dimensional representations.

## Main results

* `Published3.Links.PolynomialTrace.traceHom_eq`
-/

universe u v

open CategoryTheory TensorCat

namespace Published3.Links.PolynomialTrace

variable {k : Type u} [Field k] [Infinite k] {G : Type v} [Monoid G] {n : Type} [Fintype n]
  [DecidableEq n] (ι : G →* Matrix n n k)

/-- The inclusion of the polynomial representations preserves homology. -/
instance preservesHomology_ι : (FDRep.IsPolynomial ι).ι.PreservesHomology where
  preservesKernels _ _ f := (FDRep.IsPolynomial ι).preservesKernels_ι f
  preservesCokernels _ _ f := (FDRep.IsPolynomial ι).preservesCokernels_ι f

instance : Limits.PreservesFiniteLimits (FDRep.IsPolynomial ι).ι :=
  (FDRep.IsPolynomial ι).ι.preservesFiniteLimits_of_preservesHomology

instance : Limits.PreservesFiniteColimits (FDRep.IsPolynomial ι).ι :=
  (FDRep.IsPolynomial ι).ι.preservesFiniteColimits_of_preservesHomology

/-- **The trace at an element** on the Grothendieck ring of the polynomial representations is the
value of the official character at this element. -/
theorem traceHom_eq (g : G) (x : GrothendieckRing (FDRep.IsPolynomial ι).FullSubcategory) :
    FDRep.IsPolynomial.traceHom ι g x =
      characterHom k G (GrothendieckRing.map (FDRep.IsPolynomial ι).ι x) g := by
  suffices h : FDRep.IsPolynomial.traceHom ι g = ((Pi.evalRingHom (fun _ : G => k) g).comp
      (characterHom k G)).comp (GrothendieckRing.map (FDRep.IsPolynomial ι).ι) from
    congrArg (fun f : _ →+* k => f x) h
  refine GrothendieckRing.ringHom_ext fun V => ?_
  rw [FDRep.IsPolynomial.traceHom_mk, RingHom.comp_apply, GrothendieckRing.map_mk,
    RingHom.comp_apply, characterHom, GrothendieckRing.liftRingHom_mk]
  exact (congrFun (FDRep.char_iso (fromSkeletonToSkeletonIso V.obj)) g).symm

end Published3.Links.PolynomialTrace
