import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopFamily
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafKernels
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalProducts

/-!
# Convolution of crystals on the affine Grassmannian with objects of the Satake category

An object of the Satake category is a crystal on pairs of loops, so it is the kernel of a functor
from crystals on the affine Grassmannian to themselves.

## Main definitions

* `SatakeTheory.MainEquivalence.satakeKernel`: the kernel.
* `SatakeTheory.MainEquivalence.IsConvolution`: the functors with this kernel or its transpose.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral LanglandsStatement
  HopfAlgebra SatakeTheory.OneLabel
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP) (V : ρ.SatakeCategory P)

/-- The crystal of an object of the Satake category on pairs of points of the affine
Grassmannian. -/
def satakeKernel : sheafColours (framedChains k H 2).deRham :=
  (colourPullback (deRhamMap (lastPair k H))).obj
    ((toSheafColours _).obj ((satakeCrystal L).obj V))

/-- The functor `Φ` is convolution with `V` on the right, for `i = 0`, or its transpose, for
`i = 1`: it takes crystals at the bundle `i` of a pair to crystals at the other one. -/
def IsConvolution (i : Fin 2) (Φ : sheafColours (framedChains k H 1).deRham ⥤
    sheafColours (framedChains k H 1).deRham) : Prop :=
  HasKernel (deRhamMap (framedRestrict k H ![i])) (deRhamMap (framedRestrict k H ![i.rev]))
    (satakeKernel L V) Φ

end SatakeTheory.MainEquivalence

end
