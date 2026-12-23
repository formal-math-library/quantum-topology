/-
Singular chains of a covering and the cap product with a relative fundamental cycle.
-/
import Canon.TopManifold.RhoInvariant

/-!
# Singular chains of a covering

A cocycle `a` on a space `V` with values in a group `Γ` defines a covering of `V` with group `Γ`.
Its singular chains with coefficients in `R` are the free left `R[Γ]`-module on the singular
simplices of `V`, each standing for its lift that starts on the sheet of the identity.  Their
homology is `H_n(V; R[Γ])`.

The cap product of a twisted `2`-cochain with a `4`-chain is a `2`-chain of the covering whose value
on a second cochain is the equivariant intersection number of the two cochains.

## Main definitions

* `TopManifold.EquivariantHomology.CoverChain R V Γ n`: the chains of the covering.
* `TopManifold.EquivariantHomology.coverBoundary R a n`: their boundary.
* `TopManifold.EquivariantHomology.capProduct a z φ`: the cap product of `φ` with `z`.

## Main results

* `TopManifold.EquivariantHomology.linearCombination_capProduct`: the values of a cap product.
* `TopManifold.EquivariantHomology.linearCombination_coverBoundary`: the values of a boundary.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing
open TopManifold.IsEquivariantL2Signature

noncomputable section

namespace TopManifold.EquivariantHomology

variable (R : Type) [CommRing R] {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ]

variable (V Γ) in
/-- The singular `n`-chains, with coefficients in `R`, of a covering of `V` with group `Γ`: the free
left `R[Γ]`-module on the singular simplices of `V`.  A simplex stands for its lift that starts on
the sheet of the identity. -/
abbrev CoverChain (n : ℕ) : Type :=
  (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌ →₀ MonoidAlgebra R Γ

/-- The boundary in the covering of the lift of a simplex: the face opposite the vertex `0` starts
on the sheet of the vertex `1`. -/
def simplexBoundary (a : singularCochain V Γ 1) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n + 1⦌) : CoverChain R V Γ n :=
  Finsupp.single ((TopCat.toSSet.obj (TopCat.of V)).δ 0 σ)
      (MonoidAlgebra.single (edgeValue a 0 1 (Fin.zero_le _) σ) 1) +
    ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i.succ : ℕ)) •
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of V)).δ i.succ σ) 1

/-- The boundary of the chains of the covering that the cocycle `a` defines.  The homology of this
complex is `H_n(V; R[Γ])`. -/
def coverBoundary (a : singularCochain V Γ 1) (n : ℕ) :
    CoverChain R V Γ (n + 1) →ₗ[MonoidAlgebra R Γ] CoverChain R V Γ n :=
  Finsupp.linearCombination (MonoidAlgebra R Γ) (simplexBoundary R a)

/-- The cap product of a twisted `2`-cochain with a `4`-chain, a `2`-chain of the covering: on a
simplex it is the conjugate of the value on the front face times the back face, which starts on the
sheet of the vertex `2`. -/
def capProduct (a : singularCochain V Γ 1) (z : singularChain V 4)
    (φ : singularCochain V (MonoidAlgebra ℂ Γ) 2) : CoverChain ℂ V Γ 2 :=
  Finsupp.linearCombination ℤ (fun σ =>
    Finsupp.single ((TopCat.toSSet.obj (TopCat.of V)).map (backFace 2 4).op σ)
      (adjointElement (φ ((TopCat.toSSet.obj (TopCat.of V)).map (frontFace 2 4).op σ)) *
        MonoidAlgebra.single (edgeValue a 0 2 (by decide) σ) (1 : ℂ))) z

/-- The value of a cochain on a cap product is the equivariant intersection number. -/
theorem linearCombination_capProduct (a : singularCochain V Γ 1) (z : singularChain V 4)
    (φ ψ : singularCochain V (MonoidAlgebra ℂ Γ) 2) :
    Finsupp.linearCombination (MonoidAlgebra ℂ Γ) ψ (capProduct a z φ) =
      equivariantPairing a z φ ψ := by
  rw [capProduct, equivariantPairing, Finsupp.linearCombination_apply ℤ, map_finsuppSum,
    Finsupp.linearCombination_apply ℤ]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [map_zsmul, Finsupp.linearCombination_single, smul_eq_mul, mul_assoc]

/-- The value of a cochain on a boundary is that of its coboundary on the chain. -/
theorem linearCombination_coverBoundary (a : singularCochain V Γ 1) {n : ℕ}
    (φ : singularCochain V (MonoidAlgebra ℂ Γ) n) (w : CoverChain ℂ V Γ (n + 1)) :
    Finsupp.linearCombination (MonoidAlgebra ℂ Γ) φ (coverBoundary ℂ a n w) =
      Finsupp.linearCombination (MonoidAlgebra ℂ Γ) (equivariantCoboundary a φ) w := by
  rw [coverBoundary, Finsupp.linearCombination_linearCombination]
  refine congrArg (fun f => Finsupp.linearCombination (MonoidAlgebra ℂ Γ) f w) (funext fun σ => ?_)
  simp [simplexBoundary, equivariantCoboundary, map_add, map_sum]

end TopManifold.EquivariantHomology

end
