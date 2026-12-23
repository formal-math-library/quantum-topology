/-
The image of the homogeneous generators under a two-handle turned around.
-/
import Canon.FloerApplications.ContactIndependence
import Canon.HeegaardFloer.ContactClass
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio

/-!
# The image of the homogeneous generators

Surgery on the binding of an open book is a two-handle.  Turned around it carries the homogeneous
class over the generator of the plus group of the fibred structure to the class of the open book.
On a suitable triple this is the class of one generator.

## Main definition

* `RefinedNotions.OpenBookClass.HasTripleImage σ k v₀`: the triple `σ` carries the homogeneous classes
  of the structure `k` to the class of the generator `v₀`.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation StatementNotions
open FarFloer.ContactIndependence

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

open Classical in
/-- **The triple `σ` carries the homogeneous classes** of the structure `k` over a generator of its
plus group to the class of the generator `v₀`, over the integers up to sign, and modulo two. -/
structure HasTripleImage (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (k : X₀.SpinClass)
    (v₀ : (univ : Set D.Generator)) : Prop where
  /-- Over the integers, for systems with the signs of any given one on the structure. -/
  integral (o₁ : D₀.Orientations) : ∃ (o₀ : D₀.Orientations) (o : D.Orientations)
    (m : D₀.integralHomology o₀ J₀ .hat univ →ₗ[ℤ[X]] D.integralHomology o J .hat univ),
    (∀ ⦃x y : D₀.Generator⦄ (ψ : WhitneyClass (torus (range ∘ D₀.lower))
      (torus (range ∘ D₀.upper)) (x : D₀.SymProduct) y),
      y ∈ D₀.spinGenerators k → HasSignRatio o₁ o₀ ψ 1) ∧
    IsIntegralTwoHandleMap σ o₀ o m ∧
    ∀ a, D₀.IsHomogeneousGenerator o₀ J₀ (D₀.spinGenerators k) a →
      ∀ ι, HasCoefficients (X := TurnedTwoHandleTriple.reversed X₀)
        (X' := TurnedTwoHandleTriple.reversed X₀)
        (fun x y k => if x.1 = y.1 ∧ k = 0 then 1 else 0) ι →
        ∃ b, IsGeneratorClass v₀ b ∧ (m (ι a) = b ∨ m (ι a) = -b)
  /-- Modulo two. -/
  modTwo (o₁ : D₀.Orientations) (a : D₀.integralHomology o₁ J₀ .hat (D₀.spinGenerators k))
    (g : D₀.homology J₀ .hat (D₀.spinGenerators k))
    (m : D₀.homology J₀ .hat (D₀.spinGenerators k) →ₗ[(ZMod 2)[X]] D.homology J .hat univ) :
    D₀.IsHomogeneousGenerator o₁ J₀ (D₀.spinGenerators k) a → IsModTwoReduction a g →
      σ.IsMap (D₀.spinGenerators k) univ m → IsGeneratorClass v₀ (m g)

end RefinedNotions.OpenBookClass

end
