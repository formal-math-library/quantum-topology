/-
Points of a Kostant slice, and pull-backs of functions on the cotangent bundle.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Functions
import Canon.Lemmas.StatementNotions.Transporter.SliceSpace

/-!
# Transport to the bundle over a Kostant slice

A family `g v` of points of a group `G`, with parameters in the vector space of a Kostant slice
`S₀`, and a map `κ` of this space to the Lie algebra give the map `(y, e + v) ↦ (y (g v)⁻¹, κ v)` of
`G × S₀` to the cotangent bundle of `G`.

## Main definitions

* `StatementNotions.slicePoint hehf v`: the point `e + v` of the slice.
* `StatementNotions.IsTransport hehf g κ π`: `π` is the pull-back of functions along this map.

## Main results

* `StatementNotions.ext_slicePoint`: functions on the bundle with the same values are equal.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra WithConv

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f)

/-- The point `e + v` of a Kostant slice. -/
def slicePoint (v : SliceSpace f) : kostantSlice hehf :=
  ⟨killingForm ℂ G.LieAlg (e + v),
    (GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff hehf).2 ⟨v, v.2, rfl⟩⟩

/-- Every point of the slice is of this form. -/
theorem slicePoint_surjective : Function.Surjective (slicePoint hehf) := fun s ↦
  have ⟨v, hv, h⟩ := (GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff hehf).1 s.2
  ⟨⟨v, hv⟩, Subtype.ext h.symm⟩

variable {hehf} in
/-- A function on the bundle is given by its values at these points. -/
theorem ext_slicePoint {F F' : bundleFunctions (kostantSlice hehf)}
    (h : ∀ y v, F.1 (y, slicePoint hehf v) = F'.1 (y, slicePoint hehf v)) : F = F' :=
  Subtype.ext (funext fun ⟨y, s⟩ ↦ by
    obtain ⟨v, rfl⟩ := slicePoint_surjective hehf s
    exact h y v)

/-- The values of a pull-back along `(y, e + v) ↦ (y (g v)⁻¹, κ v)`. -/
def IsTransport (g : SliceSpace f → PointGroup G) (κ : SliceSpace f → G.LieAlg)
    (π : G.CotangentFunctions →ₐ[ℂ] bundleFunctions (kostantSlice hehf)) : Prop :=
  ∀ x y v, (π x).1 (y, slicePoint hehf v) =
    cotangentEval (y * (g v)⁻¹).ofConv (killingForm ℂ G.LieAlg (κ v)) x

end StatementNotions
