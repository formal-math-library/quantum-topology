import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.ModuleTransposition
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.Pullback
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.TransposedImages

/-!
# Inverse images keep transposes

Duality commutes with the inverse image along a smooth map, shifts included.  So inverse images of
self-dual holonomic modules are self-dual, and the transpose of the inverse image of a class is the
inverse image of its transpose.

## Main results

* `SatakeTheory.nonempty_lift_modulePullback`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits Opposite DerivedCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsSatake Abelian

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]
  [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]

include d in
/-- **The inverse image along a smooth map keeps self-dualities and transposes.** -/
theorem nonempty_lift_modulePullback :
    Nonempty ((dualTransposition Y).Lift (dualTransposition X) (modulePullback f)) := by
  have : Smooth f.left := SmoothOfRelativeDimension.smooth d f.left
  obtain ⟨τ, _, hτ⟩ := exists_dualityPullback f d
  have h {A : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hA : IsHolonomicDModule A) :
      IsIso (τ.app (op ((singleFunctor _ 0).obj A))) :=
    have h := holonomicComplexes_of_module hA
    hτ _ ⟨h.1, fun i => (h.2 i).1⟩
  exact ⟨⟨fun {A} δ => ⟨Ext.mapDual τ δ.1 (h δ.2), isHolonomicDModule_transferPullback f δ.2⟩,
    fun δ ε _ x => Ext.transpose_mapExactFunctor τ _ _ _ _ x⟩⟩

end SatakeTheory

end
