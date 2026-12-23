/-
The presentation of the Alexander module used in the proofs on rational surgery is the official one.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.FoxCrowell
import Canon.Published5.AlexanderPresentation

/-!
# The two presentations of the Alexander module by Fox derivatives

A group `G` is presented by finitely many generators and relators in two ways: by an isomorphism
`e` of the presented group with `G`, as in `Published5.foxPresentation`, or by a surjection `π` of
the free group whose kernel is the normal closure of the relators, as in
`FurtherProofs.RationalSurgery.Alexander.Module.presentationEquiv`.  Each of them gives a
presentation of the Alexander module of `G` by the same generators and the same relations, and the
two presentations agree.

## Main results

* `Links5.exists_presentedGroup_equiv`: every such surjection comes from an isomorphism.
* `Links5.relSubmodule_eq_span`: the relations are the same.
* `Links5.presentationEquiv_foxPresentation`: the element of the Alexander module that has given
  coordinates in one presentation has the same coordinates in the other.
-/

open LaurentPolynomial
open FurtherProofs.RationalSurgery.Alexander (relSubmodule)

namespace Links5

variable {α ι : Type*} {G : Type*} [Group G] (r : ι → FreeGroup α) (π : FreeGroup α →* G)

/-- A surjection of the free group onto `G`, whose kernel is the normal closure of the relators,
comes from an isomorphism of the presented group with `G`. -/
theorem exists_presentedGroup_equiv (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure (Set.range r)) :
    ∃ e : PresentedGroup (Set.range r) ≃* G, ∀ f, e (PresentedGroup.mk _ f) = π f :=
  ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hπ), fun _ => rfl⟩

variable [Fintype α] [DecidableEq α] (φ : G →* Multiplicative ℤ) (w : FreeGroup α)

/-- The submodule of relations in the proofs is spanned by the official relations. -/
theorem relSubmodule_eq_span :
    relSubmodule r π φ w =
      Submodule.span ℤ[T;T⁻¹] (Set.range fun i =>
        ⇑((Published5.foxRelations r w (φ.comp π)).relation i)) :=
  congrArg (fun s => Submodule.span ℤ[T;T⁻¹] (Set.range s)) (funext fun i => by cases i <;> rfl)

/-- **The two presentations of the Alexander module agree.**  The element with the coordinates `v`
in the official presentation is sent by the isomorphism of the proofs to the class of `v`. -/
theorem presentationEquiv_foxPresentation (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure (Set.range r)) (hφ : Function.Surjective φ)
    (hw : φ (π w) = Multiplicative.ofAdd 1) (e : PresentedGroup (Set.range r) ≃* G)
    (he : ∀ f, e (PresentedGroup.mk _ f) = π f) (v : α →₀ ℤ[T;T⁻¹]) :
    FurtherProofs.RationalSurgery.Alexander.Module.presentationEquiv r π φ w hπ hker hφ hw
        ((Published5.foxPresentation r e φ hφ w ((congrArg φ (he w)).trans hw)).π v) =
      Submodule.Quotient.mk ⇑v := by
  obtain rfl : π = e.toMonoidHom.comp (PresentedGroup.mk _) := MonoidHom.ext fun f => (he f).symm
  rw [← LinearEquiv.eq_symm_apply]
  exact ((Finsupp.linearCombination_apply ℤ[T;T⁻¹] v).trans
    (Finsupp.sum_fintype v _ fun _ => zero_smul _ _)).trans
      (Fintype.linearCombination_apply _ _ _).symm

end Links5
