import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.FirstObject
import Canon.Lemmas.HigherCat.Proofs.MetComponents
import Canon.Lemmas.Supplements.CobordismAction.ComponentEquivalence
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EquivalentComponents
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedEndomorphisms

/-!
# Nerves of small categories in large ones

A functor from a small category `R` to a large one is a map from the lifted nerve of `R`.  When `R`
is connected, this map meets one path component.

## Main results

* `Supplements.isComponentEquivalence_iff_toMetComponents`
* `Supplements.mk_liftedNerveMap_eq`
* `Supplements.liftedFirstObject`
-/

universe u

open CategoryTheory Simplicial Opposite
open CobordismGeneral.FirstVertex (firstObject)
open HigherCat HigherFusion CobordismLurie

noncomputable section

namespace Supplements

/-- A map is an equivalence onto a union of path components when it is one to the path components
that it meets. -/
theorem isComponentEquivalence_iff_toMetComponents {X Y : SSet.{u}} {f : X ⟶ Y} :
    IsComponentEquivalence f ↔ IsWeakEquivalence (toMetComponents f) := by
  refine ⟨?_, fun h => ⟨_, _, _, toMetComponents_ι f, h, isPathComponentInclusion_iff.2
    (isComponentwiseMono_componentsSubcomplex _)⟩⟩
  rintro ⟨V, w, j, rfl, hw, hj⟩
  exact isWeakEquivalence_toMetComponents hw (isPathComponentInclusion_iff.1 hj)

/-- An equivalence onto path components of the target may be left out. -/
theorem IsComponentEquivalence.comp_iff {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsComponentEquivalence g) :
    IsComponentEquivalence (f ≫ g) ↔ IsComponentEquivalence f := by
  rw [isComponentEquivalence_iff_toMetComponents, isComponentEquivalence_iff_toMetComponents]
  exact isWeakEquivalence_toMetComponents_comp_iff (isComponentEquivalence_iff_toMetComponents.1 hg)

variable {R : Type} [SmallCategory R] {C : Type 1} [Category.{0} C] (r : R ⥤ C)

/-- The nerve of a connected category meets one path component. -/
theorem mk_liftedNerveMap_eq [IsConnected R] (c : R) (x : (liftSSet.{1} (nerve R)) _⦋0⦌) :
    SSet.π₀.mk ((liftedNerveMap r).app _ x) =
      SSet.π₀.mk (nerveEquiv.symm (r.obj c) : (nerve C) _⦋0⦌) := by
  have h : ∀ a b : R, (SSet.π₀.mk (nerveEquiv.symm (r.obj a)) : SSet.π₀ (nerve C)) =
      SSet.π₀.mk (nerveEquiv.symm (r.obj b)) :=
    constant_of_preserves_morphisms _ fun a b f => SSet.π₀.sound (nerve.edgeMk (r.map f))
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (h (nerveEquiv x.down) c)
  exact nerveEquiv.injective rfl

/-- The functor takes the first objects of chains to those of their images. -/
def liftedFirstObject : firstObject R ⋙ r ≅
    liftElements (nerve R) ⋙ CategoryOfElements.map (liftedNerveMap r) ⋙ firstObject C :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => by
    obtain ⟨Δ, σ⟩ := x
    obtain ⟨Δ', τ⟩ := y
    obtain ⟨(θ : Δ ⟶ Δ'), h⟩ := f
    change (nerve R).map θ σ = τ at h
    subst h
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (r.map_comp _ _).trans (congrArg (_ ≫ ·) (r.map_id _))

end Supplements

end
