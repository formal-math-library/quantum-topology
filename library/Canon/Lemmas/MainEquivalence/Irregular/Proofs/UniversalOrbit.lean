import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegral
import Canon.MainEquivalence.FramedLoops

/-!
# The universal point of an orbit with parameters

The orbit of `t ^ ν` times an affine scheme `Spec S` is the affine space over `S` on the coordinates
of the orbit.

## Main definitions

* `SatakeTheory.MainEquivalence.universalOrbitPoint`: its universal point.
* `SatakeTheory.MainEquivalence.offOrbit`: the points off the orbit.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra LanglandsTheory LanglandsStatement
  SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (ofFunctor)
open LanglandsTheory.Kashiwara (avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  (m : ι → ℤ) (ν : Y) (S : CommAlgCat.{u} k)

/-- The polynomials in the coordinates of an orbit. -/
abbrev orbitAlgebra : CommAlgCat.{u} k := .of k (MvPolynomial (D.OrbitIndex b m ν) S)

/-- The constants among the polynomials. -/
abbrev orbitConstants : S ⟶ orbitAlgebra D b m ν S :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _)

/-- **The universal point of an orbit** over an affine scheme. -/
def universalOrbitPoint : ((orbitSpace D b m ν).prod
    (ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme S)))).obj where
  fst := ⟨orbitAlgebra D b m ν S, CommAlgCat.ofHom (MvPolynomial.mapAlgHom (Algebra.ofId k S))⟩
  snd := ⟨orbitAlgebra D b m ν S, testHom (orbitConstants D b m ν S)⟩
  iso := Iso.refl _
  isHomLift := IsHomLift.map (𝟭 (CommAlgCat.{u} k)) (𝟙 (orbitAlgebra D b m ν S))

instance [Algebra.Smooth k S] : Algebra.Smooth k ((ofFunctor ((Scheme.schemePoints (.of k)).obj
    (testScheme S))).p.obj (universalPoint S)) :=
  ‹_›

instance [Finite ι] [Algebra.Smooth k S] : Algebra.Smooth k (((orbitSpace D b m
    ν).prod (ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme S)))).p.obj
      (universalOrbitPoint D b m ν S)) :=
  smooth_mvPolynomial _ S

/-- The points off an orbit, with parameters. -/
abbrev offOrbit (Z : ClassicalPrestack k) : Set ((framedChains k H 1).prod Z).obj :=
  avoiding _ {Q | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q.fst)}

end SatakeTheory.MainEquivalence

end
