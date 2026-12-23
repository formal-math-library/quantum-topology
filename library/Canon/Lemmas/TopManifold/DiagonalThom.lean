/-
The Thom isomorphism of the diagonal of a topological four-manifold, on cocycles.
-/
import Canon.Lemmas.OpenCochains.QuadIsomorphism
import Canon.Lemmas.TopManifold.DiagonalThom.Isomorphism
import Canon.Lemmas.TopManifold.SecondStiefelWhitney

/-!
# The Thom isomorphism of the tangent microbundle of a four-manifold

Let `M` be a topological four-manifold without boundary and `ψ` a cocycle that represents a Thom
class of its tangent microbundle, modulo two.  The products with `ψ` map the cohomology of `M`
isomorphically onto that of `M × M` relative to the points off the diagonal.

## Main results

* `TopManifold.exists_sub_cup_mem_of_isDiagonalClass`: every relative class is a product with `ψ`.
* `TopManifold.mem_singularCoboundariesB_of_cup_mem_of_isDiagonalClass`: a class of `M` of positive
  degree is zero if its product with `ψ` is.
-/

open AlgebraicTopology OpenCochains Set

namespace TopManifold

variable {M : Type} [TopologicalSpace M]
  {ψ : relativeCocycles (ZMod 2) (M × M) (ZMod 2) (diagonal M)ᶜ 4}

/-- A representative of a Thom class is no coboundary on a fibre. -/
theorem singularCochainMap_fibreAt_notMem (hψ : IsDiagonalClass 4 M (Submodule.Quotient.mk ψ))
    (x : M) : singularCochainMap (ZMod 2) (ZMod 2) 4 (fibreAt x) ψ.1 ∉
      relativeCoboundaries (ZMod 2) M (ZMod 2) {x}ᶜ 4 :=
  fun h => hψ x ((relativeCohomology.mk_eq_zero_iff
    (relativeCocycleMap (ZMod 2) (ZMod 2) 4 (fibreAt x) (mapsTo_fibreAt x) ψ)).2 h)

variable [T2Space M] [SecondCountableTopology M]
  (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)), x ∈ e.source)
  (hψ : IsDiagonalClass 4 M (Submodule.Quotient.mk ψ)) {m : ℕ}
include hM hψ

/-- **Every relative class is a product with the Thom class.** -/
theorem exists_sub_cup_mem_of_isDiagonalClass {v : singularCochain (M × M) (ZMod 2) (m + 4)}
    (hv : v ∈ relativeCocycles (ZMod 2) (M × M) (ZMod 2) (diagonal M)ᶜ (m + 4)) :
    ∃ φ ∈ singularCocyclesB (ZMod 2) M (ZMod 2) m,
      v - cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) m 4
        (singularCochainMap (ZMod 2) (ZMod 2) m ⟨Prod.fst, continuous_fst⟩ φ) ψ.1 ∈
        relativeCoboundaries (ZMod 2) (M × M) (ZMod 2) (diagonal M)ᶜ (m + 4) :=
  exists_sub_cochainCup_mem_relativeCoboundaries
    (isExactAt_cone_diagonal ψ (singularCochainMap_fibreAt_notMem hψ) hM _) hv

/-- **A class of `M` is zero if its product with the Thom class is.** -/
theorem mem_singularCoboundariesB_of_cup_mem_of_isDiagonalClass
    {φ : singularCochain M (ZMod 2) (m + 1)}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) M (ZMod 2) (m + 1))
    (h : cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) (m + 1) 4
      (singularCochainMap (ZMod 2) (ZMod 2) (m + 1) ⟨Prod.fst, continuous_fst⟩ φ) ψ.1 ∈
        relativeCoboundaries (ZMod 2) (M × M) (ZMod 2) (diagonal M)ᶜ (m + 1 + 4)) :
    φ ∈ singularCoboundariesB (ZMod 2) M (ZMod 2) (m + 1) :=
  mem_singularCoboundariesB_of_cochainCup_mem
    (isExactAt_cone_diagonal ψ (singularCochainMap_fibreAt_notMem hψ) hM _) hφ h

end TopManifold
