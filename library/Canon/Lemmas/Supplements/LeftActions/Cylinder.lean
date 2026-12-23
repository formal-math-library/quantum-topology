import Canon.Lemmas.InfinityCat.ModuleCategory.LeftTensored
import Canon.Lemmas.InfinityCat.ModuleCategory.Uniqueness
import Canon.Lemmas.Supplements.LeftActions.Equivalence
import Canon.Lemmas.FurtherNotions.AssociatedMap.Cylinder

/-!
# Left-tensored infinity-categories as coCartesian fibrations over a cylinder

Let `P : E ⟶ N(Δᵒᵖ) × Δ¹` be a coCartesian fibration.  It satisfies Segal's conditions if its part
over the end `1` is a monoidal infinity-category, and transport from `([n], 0)` to `([n], 1)` and
along the last vertex to `([0], 0)` are jointly an equivalence.  These are the conditions of a left
action object (Lurie, *Higher algebra*, Definition 4.2.2.2).  They hold exactly if the map that `P`
amounts to is an infinity-category left tensored over a monoidal one, and every such
infinity-category comes from a fibration of this kind.

## Main results

* `Supplements.LeftActions.isLeftTensored_iff`
* `Supplements.LeftActions.exists_isAssociatedMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
open coCartesianArrowsOver

namespace Supplements.LeftActions

variable {E T M : SSet.{u}} {P : E ⟶ NDelta.{u} 1 ⊗ Δ[1]} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T}

/-- The Segal conditions of a coCartesian fibration over the cylinder give back those of a left
action. -/
theorem exists_segal_of_isLeftTensored_target (hP : IsCoCartesianFibration P)
    (h : IsLeftTensored (lastPart.proj P) (transportArrows.target P)) (n : ℕ) :
    ∃ G H, IsAssociatedFunctor P (edgeAt (cylinderArrows _) (NDelta.pt fun _ => ⦋n⦌)) G ∧
      IsAssociatedFunctor P ((NDelta.lastVertexEdge n).map (cylinderArrows _ ≫ arrowEnd _ 0)) H ∧
      IsEquivalence (lift G H) := by
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_cylinder (NDelta.{u} 1)
  have := hP.1
  have := (isCoCartesianFibration_lastPart hP).1
  suffices key : ∀ (π : transportArrows P ⟶ NDelta.{u} 1)
      (hπ : transportArrows.target P ≫ lastPart.proj P = π)
      (F : (fibre π (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ fibre π (NDelta.pt fun _ => ⦋0⦌)),
      IsAssociatedFunctor π (NDelta.lastVertexEdge n) F → IsEquivalence
        (lift (fibreMap (transportArrows.target P) hπ (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F) →
      ∃ G H, IsAssociatedFunctor P (edgeAt (cylinderArrows _) (NDelta.pt fun _ => ⦋n⦌)) G ∧
        IsAssociatedFunctor P ((NDelta.lastVertexEdge n).map (cylinderArrows _ ≫ arrowEnd _ 0)) H ∧
        IsEquivalence (lift G H) by
    obtain ⟨F, hF, hE⟩ := h.segal n
    exact key _ rfl F hF hE
  intro π hπ F hF hE
  obtain rfl : π = transportArrows.proj P := hπ.symm.trans (transportArrows.target_proj P)
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
    (edgeAt (cylinderArrows _) (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
    ((NDelta.lastVertexEdge n).map (cylinderArrows _ ≫ arrowEnd _ 0))
  let Φ := fibreIsoOfIsPullback (isPullback_lastPart P) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
  have hΦ : fibreMap (transportArrows.target P) hπ (NDelta.pt fun _ : Fin 1 => ⦋n⦌) ≫ Φ.hom =
      finishAt P (cylinderArrows _) (NDelta.pt fun _ => ⦋n⦌) := by
    rw [← cancel_mono (fibre P _).ι, Category.assoc, fibreIsoOfIsPullback_hom_ι, fibreMap,
      Subcomplex.lift_ι_assoc, Category.assoc, transportArrows.target_ι]
    exact (Subcomplex.lift_ι _ _).symm
  have hs := isEquivalence_startFibre (f := cylinderArrows _) hP (NDelta.pt fun _ => ⦋n⦌)
  have := quasicategory_tensorObj
    (fibre P ((cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 1).app _ (NDelta.pt fun _ => ⦋n⦌)))
    (fibre P ((cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 0).app _ (NDelta.pt fun _ => ⦋0⦌)))
  refine ⟨G, H, hG, hH, hs.of_comp_left ?_⟩
  refine (hE.comp (LanglandsTheory.isEquivalence_tensorHom (isEquivalence_of_isIso Φ.hom)
    (isEquivalence_startFibre (f := cylinderArrows _) hP _))).of_areNaturallyEquivalent ?_
  rw [lift_map, hΦ, comp_lift]
  exact ((areNaturallyEquivalent_start_comp hP _ hG).prod_lift
    (areNaturallyEquivalent_comp_start hP hF hH)).symm

/-- **Left-tensored infinity-categories are the left actions**: the map that a coCartesian fibration
over the cylinder amounts to is a left-tensored infinity-category exactly if the fibration satisfies
Segal's conditions. -/
theorem isLeftTensored_iff (hP : IsCoCartesianFibration P) (h : IsAssociatedMap P p r)
    (hr : InfinityCat.IsIsofibration r) : IsLeftTensored p r ↔
      IsDeltaMonoidal 1 (lastPart.proj P) ∧ ∀ n : ℕ, ∃ G H,
        IsAssociatedFunctor P (edgeAt (cylinderArrows _) (NDelta.pt fun _ => ⦋n⦌)) G ∧
        IsAssociatedFunctor P ((NDelta.lastVertexEdge n).map (cylinderArrows _ ≫ arrowEnd _ 0)) H ∧
        IsEquivalence (lift G H) := by
  have := quasicategory_nDelta_one.{u}
  have h₀ := transportArrows.isAssociatedMap_target hP
  constructor
  · intro hT
    obtain ⟨m, t, hm, ht, hmt⟩ := (h.iff_exists_isEquivalenceOver hP).1 h₀
    have := isLeftTensored_of_isEquivalenceOver hT ht hm hmt
      (transportArrows.isIsofibration_target hP)
    exact ⟨this.isDeltaMonoidal, exists_segal_of_isLeftTensored_target hP this⟩
  · rintro ⟨hT, hseg⟩
    obtain ⟨m, t, hm, ht, hmt⟩ := (h₀.iff_exists_isEquivalenceOver hP).1 h
    exact isLeftTensored_of_isEquivalenceOver (isLeftTensored_target hP hT hseg) ht hm hmt hr

/-- **Every left-tensored infinity-category comes from a coCartesian fibration over the
cylinder.** -/
theorem exists_isAssociatedMap (hr : IsLeftTensored p r) :
    ∃ (E : SSet.{u}) (P : E ⟶ NDelta.{u} 1 ⊗ Δ[1]), IsCoCartesianFibration P ∧
      IsAssociatedMap P p r := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hp := hr.isDeltaMonoidal.isCoCartesianFibration
  have hP := FurtherNotions.AssociatedMap.isCoCartesianFibration_mapCylinder hp
    hr.isCoCartesianFibration hr.isCoCartesianEdge_map
  have := hP.1
  exact ⟨_, _, hP, FurtherNotions.AssociatedMap.isAssociatedMap_of_isEquivalenceOver hp
    hr.isCoCartesianFibration hr.isCoCartesianEdge_map hP (CatTransfer.isEquivalenceOver_refl _)⟩

end Supplements.LeftActions
