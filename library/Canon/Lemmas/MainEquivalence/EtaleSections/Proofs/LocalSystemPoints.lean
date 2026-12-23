import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.PathPoints
import Canon.Lemmas.MainEquivalence.HorizontalSections.LeftPostcomposition

/-!
# Points of stacks of local systems

Paths between two local systems with values in `Z` are local systems with values in the paths of
`Z`.  So a local system over the ground ring is an affine map to the stack of local systems when
composition with the ends of paths is an affine map of stacks of local systems, with the same kind
of maps of algebras.

## Main results

* `InfinityCat.mappingFibration.trivialFibrations_postcomp`: composition with a trivial fibration.
* `MainEquivalence.isPathObject_localSystems`: paths between local systems.
-/

universe u

open CategoryTheory SSet InfinityCat AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral LanglandsTheory
open Limits (pullback.lift_fst pullback.lift_snd)

noncomputable section

namespace InfinityCat.mappingFibration

open SSet.ArrowRetraction

variable {S : SSet.{u}} {N W V : Over S}

/-- **Composition with a trivial fibration is a trivial fibration** on mapping objects. -/
theorem trivialFibrations_postcomp {f : W ⟶ V} (hf : SSet.trivialFibrations f.left) :
    SSet.trivialFibrations (postcomp N f).left := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {x b} sq ↦ ?_⟩
  let σ : B ⟶ S := b ≫ (mappingFibration N V).hom
  have : Mono (arrowTriplesMap i (q := σ) rfl N.hom) := mono_arrowTriplesMap _ _ _
  obtain ⟨l, h₁, h₂⟩ := exists_lift_postcomp (f := f) (Over.homMk i rfl :
    Over.mk (i ≫ σ) ⟶ Over.mk σ) x (Over.homMk b rfl) sq.w fun a ha ↦ by
      obtain ⟨⟨l, h₁, h₂⟩⟩ := (hf (arrowTriplesMap i (q := σ) rfl N.hom) this).sq_hasLift ⟨ha⟩
      exact ⟨l, h₂, h₁⟩
  exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩

end InfinityCat.mappingFibration

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k)

/-- **Paths between local systems** are local systems of paths. -/
theorem isPathObject_localSystems :
    IsPathObject (localSystemsMap X (prod.fst Z Z)) (localSystemsMap X (prod.snd Z Z))
      (localSystemsMap X (paths.ends Z)) (localSystemsMap X (paths.refl Z)) where
  isPullback := by
    have h : IsPullback (localSystemsMap X (prod.fst Z Z)).hom.left
        (localSystemsMap X (prod.snd Z Z)).hom.left (localSystems X Z).obj.hom
        (localSystems X Z).obj.hom :=
      .of_iso_pullback ⟨(Over.w _).trans (Over.w _).symm⟩
        ((ObjectProperty.ι _ ⋙ Over.forget _).mapIso (localSystemsProdIso X Z Z))
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    exact h
  leftFibrations := InfinityCat.mappingFibration.leftFibrations_postcomp
    (paths.isPathObject Z).leftFibrations
  trivialFibrations := by
    have e : localSystemsMap X (paths.ends Z ≫ prod.fst Z Z) =
        localSystemsMap X (paths.ends Z) ≫ localSystemsMap X (prod.fst Z Z) :=
      localSystemsMap_comp X _ _
    rw [← e]
    exact InfinityCat.mappingFibration.trivialFibrations_postcomp
      (paths.isPathObject Z).trivialFibrations
  refl_source := by
    rw [← localSystemsMap_comp, ← localSystemsMap_comp, (paths.isPathObject Z).refl_source,
      localSystemsMap_id]
  refl_target := by
    rw [← localSystemsMap_comp, ← localSystemsMap_comp, (paths.isPathObject Z).refl_target,
      localSystemsMap_id]

end MainEquivalence

end
