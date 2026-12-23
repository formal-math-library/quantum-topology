import Canon.Lemmas.MainEquivalence.AffineMaps.Proofs.EtaleCancellation
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.EtalePaths
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.LocalSystemPoints
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.EtaleLocalSystems

/-!
# Torsors and local systems of an étale group

A torsor of an étale group over the ground ring is an affine étale map to the classifying stack, and
a local system of the group on a curve is an affine étale map to the stack of local systems, at
points over noetherian algebras.

## Main results

* `MainEquivalence.isAffineMorphismWith_isEtale_torsor`: torsors.
* `MainEquivalence.isAffineMorphismWith_isEtale_localSystem`: local systems.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Etale k H] {E Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **Torsors of an étale group** over the ground ring are affine and étale over the stack of them,
at points over noetherian algebras. -/
theorem isAffineMorphismWith_isEtale_torsor (hη : IsClassifyingStack k H η) {e : E ⟶ Z}
    (he : leftFibrations (Hom.points e)) {ε : E.points _⦋0⦌} (hε : IsStronglyInitial ε)
    (hb : IsStronglyInitial (E.proj.app _ ε)) :
    IsAffineMorphismWith Z.proj {e | IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj
      (0 : Fin 2)) → animatedAlgebras.IsEtale e} (Hom.points e) := by
  have h := isAffineMorphismWith_isEtale_ends hη
  rw [pullback.condition] at h
  exact (paths.isPathObject Z).isAffineMorphismWith (S := {e | IsNoetherianRing
    ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) → animatedAlgebras.IsEtale e})
    isEtale_δ_one_of_isNoetherianRing
    (fun e he _ => animatedAlgebras.isEtale_of_isInvertibleEdge e he)
    { h with exists_initial := fun y => (h.exists_initial y).imp fun _ h => ⟨h.1, fun _ => h.2⟩ }
    he hε hb

/-- **Local systems of an étale group** over the ground ring are affine and étale over the stack of
them, at points over noetherian algebras. -/
theorem isAffineMorphismWith_isEtale_localSystem [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GeometricallyConnected X.hom] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left] (hη : IsClassifyingStack k H η)
    {e : E ⟶ localSystems X Z} (he : leftFibrations (Hom.points e)) {ε : E.points _⦋0⦌}
    (hε : IsStronglyInitial ε) (hb : IsStronglyInitial (E.proj.app _ ε)) :
    IsAffineMorphismWith (localSystems X Z).proj {e | IsNoetherianRing
      ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) → animatedAlgebras.IsEtale e}
      (Hom.points e) := by
  have h := isAffineMorphismWith_isEtale_ends hη
  rw [pullback.condition] at h
  exact (isPathObject_localSystems X Z).isAffineMorphismWith (S := {e | IsNoetherianRing
    ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) → animatedAlgebras.IsEtale e})
    isEtale_δ_one_of_isNoetherianRing
    (fun e he _ => animatedAlgebras.isEtale_of_isInvertibleEdge e he)
    (isAffineMorphismWith_localSystemsMap_of_isEtale (paths.isPathObject Z).leftFibrations h)
    he hε hb

end MainEquivalence
