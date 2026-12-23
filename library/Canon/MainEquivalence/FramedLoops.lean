import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.MainEquivalence.Irregular.JetBase
import Canon.Lemmas.MainEquivalence.Nilpotency.NilpotentCoadjoint
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedChains
import Canon.Lemmas.SatakeTheory.Unique.Values.JetArcs

/-!
# Loops with parameters

Loops and maps to an affine scheme are the points of a product with the affine Grassmannian.  Jets
of arcs give such loops, and the vectors `v t ^ s` are tangent to them.

## Main definitions

* `SatakeTheory.MainEquivalence.framedLoops`: the affine Grassmannian with parameters.
* `SatakeTheory.MainEquivalence.framedLoop`: its points.
* `SatakeTheory.MainEquivalence.jetLoop`, `SatakeTheory.MainEquivalence.loopVector`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack HopfAlgebra
  LanglandsStatement SatakeTheory.OneLabel
open scoped LaurentSeries PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- The universal point of an affine scheme. -/
abbrev universalPoint (S : CommAlgCat.{u} k) :
    (ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme S))).obj :=
  ⟨S, 𝟙 (testScheme S)⟩

variable (H : Type u) [CommRing H] [HopfAlgebra k H] (R : CommAlgCat.{u} k)

/-- The points of the affine Grassmannian with parameters in an affine scheme. -/
abbrev framedLoops : ClassicalPrestack k :=
  (framedChains k H 1).prod (ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme R)))

variable {H R}

/-- The point of a loop and a homomorphism. -/
def framedLoop {S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : LoopGroup k H S) :
    (framedLoops H R).obj where
  fst := (⟨S, fun _ => g⟩ : FramedChain k H 1)
  snd := ⟨S, testHom φ⟩
  iso := Iso.refl _
  isHomLift := IsHomLift.map (𝟭 (CommAlgCat.{u} k)) (𝟙 S)

/-- The loop of an arc with a given jet. -/
def jetLoop [Algebra.FormallySmooth k H] {S : CommAlgCat.{u} k} {m : ℕ} (s : jetBase H R m ⟶ S) :
    LoopGroup k H S :=
  ArcGroup.toLoopGroup k H S (jetArc (s.hom.comp (ofJets H R m)))

/-- The vector `v t ^ s`. -/
def loopVector (K : Type u) [Field K] [Algebra k K] (v : PointDerivation k H) (s : ℕ) :
    tangentSpace k H K⸨X⸩ :=
  (HahnSeries.single (s : ℤ) (1 : K) : K⸨X⸩) •
    tangentBaseChange (Algebra.ofId k K⸨X⸩) (toTangent v)

end SatakeTheory.MainEquivalence
