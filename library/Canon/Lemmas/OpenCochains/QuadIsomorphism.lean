/-
The isomorphism given by the products with a relative cocycle of degree four, on cochains.
-/
import Canon.Lemmas.OpenCochains.Criterion
import Canon.Lemmas.OpenCochains.Shift
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Products with a Thom class of degree four

Let `η` be a relative cocycle of degree four of `(W, D)`, over a base `B`.  When the cone of the
products with `η` is exact, these products map the cohomology of `B` isomorphically onto the
relative cohomology of `(W, D)`, four degrees higher; here this is stated on cocycles.

## Main results

* `OpenCochains.exists_sub_cochainCup_mem_relativeCoboundaries`: every relative class is a product.
* `OpenCochains.mem_singularCoboundariesB_of_cochainCup_mem`: a class is zero if its product is.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable {R : Type} [CommRing R] {B W : Type} [TopologicalSpace B] [TopologicalSpace W]
  {f : C(W, B)} {D : Set W} {η : relativeCocycles R W R D 4} {m : ℕ}

/-- **Every relative class is a product with a Thom class.**  If the cone of the products with the
relative cocycle `η` of degree four is exact, every relative cocycle of degree `m + 4` is, up to a
relative coboundary, the product of `η` with a cocycle of the base. -/
theorem exists_sub_cochainCup_mem_relativeCoboundaries
    (h : (CochainSystem.cone (quadHom f η)).IsExactAt univ (m + 4))
    {v : singularCochain W R (m + 4)} (hv : v ∈ relativeCocycles R W R D (m + 4)) :
    ∃ φ ∈ singularCocyclesB R B R m,
      v - cochainCup (LinearMap.mul R R) m 4 (singularCochainMap R R m f φ) η.1 ∈
        relativeCoboundaries R W R D (m + 4) := by
  obtain ⟨a, e, ha, he⟩ := CochainSystem.surjective_of_isExactAt_cone (quadHom f η) (n := m + 3) h
    (c := ⟨v, hv.1⟩) (mem_pairVanish_univ_iff.2 hv.2)
  refine ⟨a.1, mem_pairVanish_univ_iff.1 ha, mem_relativeCoboundaries_succ_iff.2 ⟨e.1, e.2, ?_⟩⟩
  exact (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 he)).symm

/-- **A class is zero if its product with a Thom class is.** -/
theorem mem_singularCoboundariesB_of_cochainCup_mem
    (h : (CochainSystem.cone (quadHom f η)).IsExactAt univ (m + 4))
    {φ : singularCochain B R (m + 1)} (hφ : φ ∈ singularCocyclesB R B R (m + 1))
    (hφη : cochainCup (LinearMap.mul R R) (m + 1) 4 (singularCochainMap R R (m + 1) f φ) η.1 ∈
      relativeCoboundaries R W R D (m + 1 + 4)) :
    φ ∈ singularCoboundariesB R B R (m + 1) := by
  obtain ⟨b, hb, hbd⟩ := mem_relativeCoboundaries_succ_iff.1 hφη
  obtain ⟨y, hy⟩ := CochainSystem.injective_of_isExactAt_cone (quadHom f η) (n := m + 3) h
    (a := ⟨φ, mem_relativeCochains_empty φ⟩) (b := ⟨b, hb⟩) (mem_pairVanish_univ_iff.2 hφ)
    (mem_pairVanish_univ_iff.2 (sub_eq_zero.2 hbd.symm))
  exact mem_singularCoboundaries_succ.2 ⟨y.1, (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hy)).symm⟩

end OpenCochains
