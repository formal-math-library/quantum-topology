import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection
import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations

/-!
# Generators under colimits detect isomorphisms

Objects of a stable infinity-category that generate it under small colimits and are closed under
shifts detect isomorphisms of the homotopy category.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_of_generatesUnderColimits`
-/

universe w u

open CategoryTheory Limits Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **Generators detect isomorphisms** of a stable infinity-category if they are closed under
shifts. -/
theorem isIso_of_generatesUnderColimits {C : SSet.{u}} {hC : IsStableCategory C} {ι : Type*}
    (G : ι → StableHomotopy hC)
    (hG : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      {s | ∃ i, Nonempty (G i ≅ hoObj s)})
    (hshift : ∀ i (n : ℤ), ∃ j, Nonempty (G j ≅ (G i)⟦n⟧)) {M N : StableHomotopy hC} (f : M ⟶ N)
    (hf : ∀ i, Function.Bijective fun g : G i ⟶ M => g ≫ f) : IsIso f := by
  refine Triangulated.isIso_of_bijective_of_detects G hshift (fun Z hZ => ?_) f hf
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  let P : Set (C _⦋0⦌) := {v | ∀ m : ℤ, Subsingleton (hoObj v ⟶ Z⟦m⟧)}
  have hP : IsClosedUnderSmallColimits.{w} C P :=
    isClosedUnderSmallColimits_orthogonal_shifts hC (suspensionShiftIso hC) Z
  have := hC.quasicategory
  have h := hG (· ∈ P) (fun s ⟨i, ⟨e⟩⟩ m => ?_)
    (fun K h y hK hh hv => hP.mem_of_isColimitCocone hK hh hv)
    (fun e he hy => hP.mem_of_isInvertibleEdge hy e he) Z.as.as
  · exact (IsZero.iff_id_eq_zero _).2 ((((Iso.refl Z).homCongr
      ((shiftFunctorZero _ ℤ).app Z)).subsingleton_congr.1 (h 0)).elim _ _)
  · obtain ⟨j, ⟨a⟩⟩ := hshift i (-m)
    let b : hoObj s ≅ (G j)⟦m⟧ := e.symm ≪≫
      ((shiftFunctorCompIsoId _ (-m) m (neg_add_cancel m)).app (G i)).symm ≪≫
        (shiftFunctor _ m).mapIso a.symm
    exact ((b.homCongr (Iso.refl _)).trans (Functor.FullyFaithful.ofFullyFaithful
      (shiftFunctor _ m)).homEquiv.symm).subsingleton_congr.2
        ⟨fun g g' => (hZ j g).trans (hZ j g').symm⟩

end SatakeTheory.CoarseFunctor
