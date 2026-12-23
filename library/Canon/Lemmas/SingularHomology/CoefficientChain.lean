/-
Singular chains with coefficients in a module.
-/
import Canon.Lemmas.SingularHomology.ChainModule

/-!
# Singular chains with coefficients in a module

Mathlib's singular chain complex of a space `X` with coefficients in a module `ρ` over a
commutative ring `k` has as chains in degree `p` a coproduct of copies of `ρ` indexed by the
singular `p`-simplices: the finite formal sums `∑ rᵢ σᵢ` with `rᵢ` in `ρ`.  This file gives the
elementwise tools to compute with them, for every coefficient module; the file `ChainModule`
does the case of the coefficients `ULift k`.

## Main definitions

* `AlgebraicTopology.singularCoeffChainEquivFinsupp k X ρ p`: the singular `p`-chains with
  coefficients in `ρ` are the finitely supported `ρ`-valued functions on the singular
  `p`-simplices.
* `AlgebraicTopology.singularCoeffChain k ρ σ`: the linear map `r ↦ r σ` from `ρ` to the chains.

## Main results

* `AlgebraicTopology.singularCoeffChain_linearMap_ext`: a linear map on chains is determined by
  its values on the chains `r σ`.
* `AlgebraicTopology.eq_sum_singularCoeffChain`: every chain is a finite sum of chains `r σ`.
* `AlgebraicTopology.d_singularCoeffChain`: the boundary of `r σ`.
* `AlgebraicTopology.map_singularCoeffChain`: the image of `r σ` under a continuous map.
* `HomologicalComplex.exists_iCycles_eq_of_d_eq_zero`: in a complex of modules, a chain killed by
  the differential comes from the module of cycles.
-/

universe s u w t

open CategoryTheory Limits Simplicial Opposite

namespace HomologicalComplex

variable {R : Type s} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{w} R) c)

/-- In a complex of modules, a chain killed by the differential is the image of an element of
the module of cycles. -/
theorem exists_iCycles_eq_of_d_eq_zero (i : ι) (x : K.X i)
    (hx : (K.d i (c.next i)).hom x = 0) : ∃ z : K.cycles i, (K.iCycles i).hom z = x :=
  ⟨(K.sc i).moduleCatCyclesIso.inv.hom ⟨x, hx⟩,
    congrArg (fun f => f.hom ⟨x, hx⟩) (K.sc i).moduleCatCyclesIso_inv_iCycles⟩

end HomologicalComplex

namespace AlgebraicTopology

variable (k : Type w) [CommRing k] (X : Type u) [TopologicalSpace X]
  (ρ : Type (max u t)) [AddCommGroup ρ] [Module k ρ] (p : ℕ)

/-- The singular `p`-chains of `X` with coefficients in a `k`-module `ρ`, in Mathlib's singular
chain complex, are the finite formal sums `∑ rᵢ σᵢ` of singular `p`-simplices `σᵢ` of `X` with
coefficients `rᵢ` in `ρ`: they are identified with the finitely supported `ρ`-valued functions
on the singular `p`-simplices. -/
noncomputable def singularCoeffChainEquivFinsupp :
    ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj (ModuleCat.of k ρ)).obj
      (TopCat.of X)).X p) ≃ₗ[k] ((TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ →₀ ρ) :=
  sigmaConstLinearEquivFinsupp.{u, w, t} ((TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (ModuleCat.of k ρ)

variable {X p}

/-- The singular chain `r σ` of `X` with coefficients in `ρ` carried by a singular simplex `σ`
with the coefficient `r`, as a linear map in `r`: the inclusion, indexed by `σ`, of `ρ` in the
module of singular chains of Mathlib's singular chain complex. -/
noncomputable def singularCoeffChain (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) :
    ρ →ₗ[k] (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj (ModuleCat.of k ρ)).obj
      (TopCat.of X)).X p :=
  (SSet.ιChainComplex (R := ModuleCat.of k ρ) (TopCat.toSSet.obj (TopCat.of X)) σ).hom

/-- The chain `r σ` corresponds to the function with the single value `r` at `σ`. -/
theorem singularCoeffChainEquivFinsupp_singularCoeffChain
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) (r : ρ) :
    singularCoeffChainEquivFinsupp k X ρ p (singularCoeffChain k ρ σ r) = Finsupp.single σ r :=
  sigmaConstLinearEquivFinsupp_ι.{t, w, u} ((TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (ModuleCat.of k ρ) σ r

/-- Every singular chain with coefficients in `ρ` is the finite sum of the chains `r σ` over the
simplices `σ` of its support, with `r` its coefficient at `σ`. -/
theorem eq_sum_singularCoeffChain
    (c : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj (ModuleCat.of k ρ)).obj
      (TopCat.of X)).X p) :
    c = ∑ σ ∈ (singularCoeffChainEquivFinsupp k X ρ p c).support,
      singularCoeffChain k ρ σ (singularCoeffChainEquivFinsupp k X ρ p c σ) := by
  apply (singularCoeffChainEquivFinsupp k X ρ p).injective
  rw [map_sum]
  simp only [singularCoeffChainEquivFinsupp_singularCoeffChain]
  exact ((singularCoeffChainEquivFinsupp k X ρ p c).sum_single).symm

/-- Two linear maps on the singular chains with coefficients in `ρ` which agree on the chains
`r σ` are equal. -/
theorem singularCoeffChain_linearMap_ext {M : Type*} [AddCommGroup M] [Module k M]
    {g g' : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj (ModuleCat.of k ρ)).obj
      (TopCat.of X)).X p →ₗ[k] M}
    (h : ∀ (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) (r : ρ),
      g (singularCoeffChain k ρ σ r) = g' (singularCoeffChain k ρ σ r)) : g = g' := by
  refine LinearMap.ext fun c => ?_
  rw [eq_sum_singularCoeffChain k ρ c, map_sum, map_sum]
  exact Finset.sum_congr rfl fun σ _ => h σ _

/-- The boundary of the chain `r σ` is the alternating sum of the chains `r (dᵢ σ)` of the
faces of `σ`. -/
theorem d_singularCoeffChain (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + 1⦌) (r : ρ) :
    ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj (ModuleCat.of k ρ)).obj
      (TopCat.of X)).d (p + 1) p).hom (singularCoeffChain k ρ σ r) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        singularCoeffChain k ρ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) r := by
  have h := congrArg (fun g => g.hom r)
    (SSet.ιChainComplex_d (R := ModuleCat.of k ρ) (TopCat.toSSet.obj (TopCat.of X)) σ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, ModuleCat.hom_smul,
    LinearMap.sum_apply, LinearMap.smul_apply] at h
  exact h

/-- The chain map induced by a continuous map `f` sends the chain `r σ` to the chain
`r (f ∘ σ)`. -/
theorem map_singularCoeffChain {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) (r : ρ) :
    ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj (ModuleCat.of k ρ)).map
      (TopCat.ofHom f)).f p).hom (singularCoeffChain k ρ σ r) =
      singularCoeffChain k ρ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋p⦌) σ) r := by
  have h := congrArg (fun g => g.hom r)
    (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of k ρ) σ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

end AlgebraicTopology
