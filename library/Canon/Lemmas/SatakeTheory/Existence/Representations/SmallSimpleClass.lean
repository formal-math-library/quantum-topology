import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# The irreducible representations form a set

A finite-dimensional comodule is given by a matrix of coefficients, so the isomorphism classes of
simple comodules form a small type.

## Main results

* `FDComod.small_simpleClass`
-/

universe u

open CategoryTheory TensorCat

namespace FDComod

/-- **The irreducible representations form a set.** -/
instance small_simpleClass (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] :
    Small.{u} (SimpleClass (FDComod.{u, u} k A)) := by
  let J := Σ d : ℕ, {c : Fin d → Fin d → A // ∃ hc : IsComatrix (k := k) c, Simple (ofMatrix c hc)}
  let f : J → SimpleClass (FDComod.{u, u} k A) := fun j =>
    have := j.2.2.choose_spec
    SimpleClass.mk (ofMatrix j.2.1 j.2.2.choose)
  refine small_of_surjective (f := f) fun a => ?_
  let e := isoOfMatrix a.out (Module.finBasis k a.out)
  have hs : Simple (ofMatrix _ (isComatrix_coeff a.out (Module.finBasis k a.out))) :=
    Simple.of_iso e.symm
  exact ⟨⟨_, _, isComatrix_coeff _ _, hs⟩, ((SimpleClass.mk_eq_mk_iff _ _).2 ⟨e.symm⟩).trans
    (SimpleClass.mk_out a)⟩

end FDComod
