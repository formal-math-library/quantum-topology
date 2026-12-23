import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.Correspond

/-!
# Restriction along a closed immersion and to closed subsets

Let `g : X ⟶ Y` carry the closed `W ⊆ Z` into the closed `W' ⊆ Z'` and let the class `x` of `Z`
be the restriction of the class `x'` of `Z'`. If the restriction of `x'` to `W'` is zero, then so
is that of `x` to `W`.

## Main results

* `SatakeTheory.CupTransfer.Restricts.vanishes`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.SatakeTheory.CupTransfer

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left] {Z W : Set X.left} {Z' W' : Set Y.left}
  (hZ : IsClosed Z) (hW : IsClosed W) (hZ' : IsClosed Z') (hW' : IsClosed W')
  (hsub : ∀ x ∈ Z, g.left x ∈ Z') (hsubW : ∀ x ∈ W, g.left x ∈ W') (hWZ : W ⊆ Z) (hWZ' : W' ⊆ Z')

variable [IsAlgClosed k] [IsProper X.hom] [IsProper Y.hom]
  [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] {d : ℕ}
  {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}
  (hγ : IsFundamentalClass γ) {a : ℕ} {x : Paired.closedCohomology X hZ a}
  {x' : Paired.closedCohomology Y hZ' a}

include hWZ hWZ' hsubW hγ in
/-- **A class whose extension vanishes on `W'` vanishes on `W`.** -/
theorem Restricts.vanishes (hx : Restricts g hZ hZ' hsub γ x x')
    (h0 : Vanishes (k := k) (O := structureModuleOfDim Y) (a := a) x' hW'.isLocallyClosed) :
    Vanishes (k := k) (O := structureModuleOfDim X) (a := a) x hW.isLocallyClosed :=
  RestrictsAlong.vanishes (isGysin_pushforward g hγ) (hW := hW) (hW' := hW') hWZ hWZ'
    (fun M => isIso_restrict_pushforward_extendByZero g hW hW' M hsubW) hx h0

end SatakePackage.SatakeTheory.CupTransfer

end
