/-
The mapping classes of a marked surface with one circle.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.TwistKernel
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.ModEquiv
import Canon.Lemmas.StableMappingClass.Closing.Bridge.DiscModel
import Canon.Lemmas.StableMappingClass.Holed.Marking

/-!
# One hole

With one circle the action of a marking is the action on the fundamental group at the base point,
so it is an isomorphism onto the disc group in genus at least two.

## Main results

* `StableMappingClass.twistKernel`: the kernel of capping in the model, in genus at least two.
* `StableMappingClass.HoledMarking.bijective_action_zero`: the base of the induction.
-/

open Set Function
open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace StableMappingClass

open Closing Surface Surface.Johnson

/-- Automorphisms fixing the relator that are trivial modulo it are conjugations by its powers. -/
theorem twistKernel {g : ℕ} (hg : 2 ≤ g) : TwistKernel g :=
  Assembly.twistKernel_of_range hg fun _ _ _ _ _ hS c hc μ _ hci hμ =>
    range_markedAction hS (by omega) _ μ c rfl hci hc hμ

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {h : ℕ}

/-- **The action of a marking with one circle is bijective.** -/
theorem HoledMarking.bijective_action_zero (hS : IsOfType S h 1 0) (hh : 2 ≤ h)
    (M : HoledMarking (𝓡∂ 2) S h 0) : Bijective (M.action (o := o)) := by
  have hr : range (M.circle 0) = (𝓡∂ 2).boundary S := by
    rw [← M.iUnion_range]
    exact Subset.antisymm (subset_iUnion (fun j => range (M.circle j)) 0)
      (iUnion_subset fun j => Subsingleton.elim (α := Fin 1) j 0 ▸ subset_rfl)
  let μ := M.marking.trans (handleEquiv h).symm
  have hμ : μ (circleClass (M.circle 0)) = surfaceRelator h ^ ((-1 : ℤˣ) : ℤ) := by
    have h0 := M.marking_circle 0
    rw [M.arc_zero, Path.Homotopic.Quotient.refl_trans] at h0
    have e : (toPath (circleClass (M.circle 0))).trans
        (Path.Homotopic.Quotient.refl (M.circle 0 1)).symm =
          toPath (circleClass (M.circle 0)) := by
      rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
    rw [e, circle_zero, ← map_inv] at h0
    show (handleEquiv h).symm (M.marking (circleClass (M.circle 0))) = _
    rw [show M.marking (circleClass (M.circle 0)) = _ from h0, ← handleEquiv_apply,
      MulEquiv.symm_apply_apply]
    simp
  obtain ⟨E, hE⟩ := exists_modEquiv (o := o) hS hh (M.circle_mem 0 1) μ (M.circle 0) rfl
    (M.injective_circle 0) hr hμ
  have hfun : (M.normalisedAction (o := o) : Mod o (∅ : Set S) → normalisedAut h 0 0) =
      stabilizerToNormalised h ∘ E := funext fun φ => by
    refine Subtype.ext (Subtype.ext (SemidirectProduct.ext (funext fun j => ?_)
      (MulEquiv.ext fun z => ?_)))
    · obtain rfl := Fin.fin_one_eq_zero j
      exact (mem_normalisedAut.1 (M.normalisedAction φ).2).trans
        (mem_normalisedAut.1 (stabilizerToNormalised h (E φ)).2).symm
    · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
      have h1 : ∀ w, (E (QuotientGroup.mk f)).1 w =
          markedAction (M.circle_mem 0 1) μ (QuotientGroup.mk f) w := fun w => by rw [hE]
      show _ = handleEquiv h ((E (QuotientGroup.mk f)).1 ((handleEquiv h).symm z))
      rw [h1]
      obtain ⟨a, rfl⟩ := M.marking.surjective z
      rw [show (handleEquiv h).symm (M.marking a) = μ a from rfl, markedAction_mk_apply]
      exact (M.diffeoAction_right f a).trans ((handleEquiv h).apply_symm_apply _).symm
  show Bijective (normalisedEquiv h 0 0 ∘ M.normalisedAction)
  rw [hfun]
  exact (normalisedEquiv h 0 0).bijective.comp
    ((bijective_stabilizerToNormalised h).comp E.bijective)

end StableMappingClass
