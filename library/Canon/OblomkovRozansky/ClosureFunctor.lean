import Canon.FurtherTheory.OblomkovRozansky.KnorrerFunctor
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ClosureBridge
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.DiagonalRestriction
import Canon.OblomkovRozansky.Descent.Derived

/-!
# From factorizations to complexes on the free flag Hilbert scheme

The functor of Oblomkov and Rozansky from the homotopy category of factorizations of the potential
of `𝒳_2` to the periodic derived category of the free flag Hilbert scheme: the inverse of the
Knörrer functor, the restriction of the group from `B²` to its diagonal `B`, the pullback `j_e^*`
along the closure map and the descent to the quotient by `B`.

## Main definitions

* `OblomkovRozansky.closureFunctor n`: the functor that sends the factorization of a braid to its
  complex.
* `OblomkovRozansky.closureComplex X`: a complex that represents its value on a factorization.
-/

noncomputable section

open CategoryTheory FurtherTheory MatrixFactorization

namespace OblomkovRozansky

/-- The closure map `j_e`, which carries a triple `(X, Y, v)` to `(X, 1, Y)`. -/
def closureMorphism (n : ℕ) :
    BorelSpace.Morphism (freeTripleSpace n) ((reducedSpace n).restrictGroup (closingCopies 0)) where
  toFun p := ReducedPoint.mk p.X 1 p.Y p.upper fun _ _ h => p.strictlyUpper h
  copies := RelEmbedding.refl _
  regular _ := comp_unitPoint_mem
  map_smul h z := (unitPoint_smul h z).trans (congrArg (· • unitPoint z)
    (Prod.ext rfl (Prod.ext (funext fun _ => congrArg h.2.1 (Subsingleton.elim _ _)) rfl)))

variable {n : ℕ}

theorem potential_closureMorphism (p : (freeTripleSpace n).Point) :
    -reducedPotential n ((closureMorphism n).toFun p) = 0 :=
  neg_eq_zero.2 (reducedPotential_unitPoint p)

variable (n)

/-- The functor from the homotopy category of factorizations of the potential of `𝒳_2` to the
periodic derived category of the free flag Hilbert scheme that carries the factorization of a braid
to its complex: the inverse of the Knörrer functor, the restriction of the group from `B²` to its
diagonal `B`, the pullback `j_e^*` along the closure map `(X, Y, v) ↦ (X, 1, Y)` and the descent to
the quotient by `B`.  Its value on `X` is isomorphic to the complex `closureComplex X`.

See more: oblomkov-rozansky-knot-homology-sheaves p.18; the complex of a braid
See more: oblomkov-rozansky-knot-homology-sheaves p.17; the closure map `j_e`
See more: oblomkov-rozansky-knot-homology-sheaves p.50; the inverse of the Knörrer functor
Convention: the plain pullback `j_e^*` of `C̄`, the factorization that the right adjoint of `Φ` makes of `C`, the inverse of `Φ` on its image, as the `Ψ` of p.50; the explicit values are proved isomorphic to it; the quotient by `B` is derived; the stability condition is imposed by localisation, on all triples `(X, Y, v)`. -/
def closureFunctor :
    LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) ⥤
      DerivedCategory n :=
  (knorrerFunctor n).rightAdjoint ⋙
    EquivariantHomotopyCategory.restrictGroup (closingCopies 0) ⋙
      (closureMorphism n).pullbackHomotopy ⋙
        EquivariantHomotopyCategory.ofPotentialEq potential_closureMorphism ⋙ derivedDescent n

variable {n}

/-- The complex on the free flag Hilbert scheme that belongs to a factorization `C` of the potential
of `𝒳_2`, to that of a braid the complex of the braid: the derived invariants of `B` in the
restriction of `C` to the closure.  In the derived category it is the value of `closureFunctor`, the
pullback of `C̄` along `j_e`.

See more: oblomkov-rozansky-knot-homology-sheaves p.18; the complex of a braid
Convention: formed for any factorization, the source's being that of a braid; given on all triples `(X, Y, v)`, the stability condition being imposed by localisation in `DerivedCategory`, where it is the pullback along `j_e` by `closureFunctor_obj`. -/
abbrev closureComplex (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    PeriodicComplex n :=
  invariantComplex (restrictToClosureObj X)

theorem closureFunctor_obj
    (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    Nonempty ((closureFunctor n).obj ((CategoryTheory.Quotient.functor _).obj X) ≅
      (stableQuasiIsos n).Q.obj (closureComplex X)) := by
  let φ : DiagonalMorphism (freeTripleSpace n) (reducedSpace n) :=
    { toFun := unitPoint
      hom := 1
      regular := fun _ => comp_unitPoint_mem
      regular_hom := fun a _ => Subalgebra.algebraMap_mem _ (a 1)
      map_smul := unitPoint_smul }
  obtain ⟨adj⟩ := nonempty_knorrerAdjunction n
  obtain ⟨i⟩ := nonempty_closure_iso X
  obtain ⟨j⟩ : Nonempty ((derivedDescent n).obj ⟨(closurePullback fun p =>
      neg_eq_zero.2 (reducedPotential_unitPoint p)).obj ((knorrerReduction n).obj X)⟩ ≅ _) :=
    ⟨(stableQuasiIsos n).Q.mapIso (quotientIso (identityMap n))⟩
  rw [show (closurePullback fun p => neg_eq_zero.2 (reducedPotential_unitPoint p)).obj
      ((knorrerReduction n).obj X) = _ from
    (φ.pullbackObj_restrictGroupObj (fun _ => rfl) potential_closureMorphism _).symm] at i j
  exact ⟨(EquivariantHomotopyCategory.restrictGroup (closingCopies 0) ⋙
      (closureMorphism n).pullbackHomotopy ⋙ EquivariantHomotopyCategory.ofPotentialEq
        potential_closureMorphism ⋙ derivedDescent n).mapIso
      (((Adjunction.ofIsLeftAdjoint (knorrerFunctor n)).rightAdjointUniq adj).app _) ≪≫
        j ≪≫ (stableQuasiIsos n).Q.mapIso i⟩

/-- Isomorphic objects of the homotopy category have isomorphic complexes. -/
theorem nonempty_closureComplex_iso
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (e : (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X ≅
      (CategoryTheory.Quotient.functor _).obj Y) :
    Nonempty ((stableQuasiIsos n).Q.obj (closureComplex X) ≅
      (stableQuasiIsos n).Q.obj (closureComplex Y)) :=
  (closureFunctor_obj X).elim fun i => (closureFunctor_obj Y).map fun j =>
    i.symm ≪≫ (closureFunctor n).mapIso e ≪≫ j

end OblomkovRozansky
