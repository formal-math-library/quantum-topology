/-
Pullbacks tensored with a flat module.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorExact

/-!
# Pullbacks tensored with a flat module

The functor `M ↦ φ⁺ M ⊗ P` is exact if the sections of `P` on every open are flat over the functions
of the target.

## Main results

* `StatementNotions.EquivariantSheaf.preservesFiniteLimits_pullTensor`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram MonoidalCategory

noncomputable section

namespace StatementNotions.EquivariantSheaf

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z : GradedRingDiagram P'}
  {X : GradedRingDiagram Q'} (φ : Map Z X) (P : Z.Modules)
  (hP : ∀ U, Module.Flat (X.ring (φ.base U)) (φ.openFactor P U))

include hP in
/-- **It is exact if `P` is flat over the functions of the target.** -/
theorem preservesFiniteLimits_pullTensor : PreservesFiniteLimits (φ.pullTensor P) := by
  refine (((Functor.exact_tfae (φ.pullTensor P)).out 0 3 :).1 fun S hS => ?_).1
  have hr : (S.map (φ.pullTensor P)).Exact ∧ Epi (S.map (φ.pullTensor P)).g :=
    ((Functor.preservesFiniteColimits_tfae (φ.pullTensor P)).out 3 0 :).1 inferInstance _ hS
  have : Mono (S.map (φ.pullTensor P)).f := Map.mono_of_totFunctor _ fun U => by
    let r := ModuleCat.restrictScalars (φ.app U).toRingHom
    have h₀ : (S.map (totFunctor (φ.base U))).ShortExact := hS.map_of_exact _
    have := hP U
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := φ.openFactor P U)
      (totMap (φ.base U) S.f) h₀.moduleCat_injective_f
    have hm : Mono ((totFunctor (φ.base U) ⋙ tensorRight (φ.openFactor P U)).map S.f) :=
      (ModuleCat.mono_iff_injective _).2 hinj
    exact r.mono_of_mono_map ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
      (Arrow.isoMk ((φ.pullTensorTotIso P U).app _) ((φ.pullTensorTotIso P U).app _)
        ((φ.pullTensorTotIso P U).hom.naturality S.f).symm) |>.1 hm)
  exact { exact := hr.1, mono_f := this, epi_g := hr.2 }

end StatementNotions.EquivariantSheaf

end
