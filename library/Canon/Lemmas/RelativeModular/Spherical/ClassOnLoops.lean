/-
The functions on loops given by first cohomology classes.
-/
import Canon.Lemmas.SingularCohomology.LoopClass
import Canon.Lemmas.SingularCohomology.LoopClassKronecker
import Canon.RelativeModular.Spherical.ClassOnLoops

/-!
# First cohomology classes and their functions on loops

## Main results

* `RelativeModular.bijective_onLoops`: on a path-connected space every function on loops comes from
  exactly one class.
* `RelativeModular.toFun_onLoops`: its values are the pairings with the homology classes of the
  loops.
* `RelativeModular.eq_comap_iff`: the pullback of functions on loops is the pullback of singular
  cohomology.
-/

universe u v

open AlgebraicTopology

namespace RelativeModular

variable {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]

/-- **On a path-connected space the functions on loops are the classes in `H¹(X; A)`**: each of
them comes from exactly one class. -/
theorem bijective_onLoops [PathConnectedSpace X] :
    Function.Bijective (onLoops : singularCohomologyB ℤ X A 1 → FirstCohomologyClass X A) :=
  FirstCohomologyClass.bijective_ofSingular

/-- **The value of a class on a loop** is its pairing with the homology class of the loop. -/
theorem toFun_onLoops (φ : singularCohomologyB ℤ X A 1) {x : X} (γ : Path x x) :
    (onLoops φ).toFun γ = singularCohomologyB.kronecker ℤ X A 1 φ
      (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x
        (Additive.ofMul (FundamentalGroup.fromPath (.mk γ)))) := by
  obtain ⟨c, rfl⟩ := singularCohomologyB.exists_mk_eq φ
  exact (singularCohomologyB.kronecker_mk_loopClass c γ).symm

/-- **The pullback of functions on loops is the pullback of singular cohomology**: the map
`FirstCohomologyClass.comap f` of a continuous map `f : Z → X` to a path-connected space is the
only one that carries the function of every class `φ` in `H¹(X; A)` to that of `f* φ`. -/
theorem eq_comap_iff {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace X] (f : C(Z, X))
    (F : FirstCohomologyClass X A → FirstCohomologyClass Z A) :
    F = FirstCohomologyClass.comap f ↔ ∀ φ : singularCohomologyB ℤ X A 1,
      F (onLoops φ) = onLoops (singularCohomologyB.map ℤ A 1 f φ) := by
  simp only [onLoops_map, funext_iff, bijective_onLoops.surjective.forall]

end RelativeModular
