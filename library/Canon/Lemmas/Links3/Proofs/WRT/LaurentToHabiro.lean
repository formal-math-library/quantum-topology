import Canon.Bridge.Proofs.WRT.CompletedJones
import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRingLaurent

/-!
# Laurent polynomials in the Habiro ring of the unified invariant

The two models `HabiroRingB` and `HabiroRing` of the Habiro ring consist of the same compatible
families of residues modulo the polynomials `(q)_n`. Under this identification the map
`WRT.laurentToHabiro` from `ℤ[q, q⁻¹]` to the first model is the canonical map
`Published3.CyclotomicCompletion.ofLaurent ℤ` to the second one.

## Main result

* `Published3.Links.LaurentToHabiro.laurentToHabiro_agreement`: the two maps agree.
-/

open Polynomial LaurentPolynomial

namespace Published3.Links.LaurentToHabiro

/-- **The canonical maps from Laurent polynomials to the Habiro ring agree.** There is an
isomorphism of the two Habiro rings that keeps all residues modulo `(q)_n`, and it carries the image
of every Laurent polynomial to its official image. -/
theorem laurentToHabiro_agreement :
    ∃ e : HabiroRingB ≃+* CyclotomicCompletion ℤ,
      (∀ (f : HabiroRingB) (n : ℕ) (p : ℤ[X]), CyclotomicCompletion.proj ℤ n (e f)
        = Ideal.Quotient.mk _ p ↔ HabiroRingB.proj n f = Ideal.Quotient.mk _ p) ∧
      ∀ g : ℤ[T;T⁻¹], e (WRT.laurentToHabiro g) = CyclotomicCompletion.ofLaurent ℤ g :=
  ⟨HabiroRingB.toOther.trans (cyclotomicCompletionEquiv ℤ), fun _ _ _ => Iff.rfl, fun g =>
    (congrArg (cyclotomicCompletionEquiv ℤ) (HabiroRingB.toOther.apply_symm_apply _)).trans
      (HabiroLaurent.cyclotomicCompletionEquiv_mapLaurent g)⟩

end Published3.Links.LaurentToHabiro
