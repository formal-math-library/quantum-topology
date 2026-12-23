/-
The degree of the power maps of the circle on first singular homology, and the monomial maps of
the torus.
-/
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Topology.TorusLoop

/-!
# Power maps of the circle and monomial maps of the torus on first homology

The power map `z ↦ z ^ n` of the unit circle multiplies the first singular homology group of the
circle, which is infinite cyclic, by `n`.  Consequently a monomial map
`(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus is determined by the endomorphism that it
induces on the first homology group of the torus.

## Main results

* `Hurewicz.circleHomologyOneEquiv_map_zpowMap`: the power map `z ↦ z ^ n` acts on the first
  homology of the circle as the multiplication by `n`.
* `Hurewicz.zpowMap_eq_of_map_eq`: power maps with the same action on homology have the same
  exponent.
* `Torus.eq_of_map_monomialMap_eq`: monomial maps of the torus with the same action on the first
  homology are given by the same matrix.
-/

open CategoryTheory AlgebraicTopology

namespace Hurewicz

variable {B₀ : ModuleCat.{0} ℤ}

/-- The power map `z ↦ z ^ n` of the unit circle acts on the first integral singular homology of
the circle, identified with `ℤ`, as the multiplication by `n`. -/
theorem circleHomologyOneEquiv_map_zpowMap (ψ : B₀ ≃ₗ[ℤ] ℤ) (n : ℤ)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).obj (TopCat.of Circle)) :
    circleHomologyOneEquiv ψ
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).map
          (TopCat.ofHom (Circle.zpowMap n))).hom x) =
      n * circleHomologyOneEquiv ψ x := by
  obtain ⟨p, rfl⟩ := loopClass_surjective ψ (1 : Circle) x
  induction p using Additive.rec with | ofMul p =>
  rw [loopClass_map, circleHomologyOneEquiv_loopClass, circleHomologyOneEquiv_loopClass]
  have h := Circle.fundamentalGroupEquiv_map_zpow n 1 p
  have h2 : (Circle.fundamentalGroupEquiv ((Circle.zpowMap n) 1)
      (FundamentalGroup.map (Circle.zpowMap n) 1 p)).toAdd =
      n * (Circle.fundamentalGroupEquiv 1 p).toAdd := by
    have h3 := congrArg Multiplicative.toAdd h
    rw [toAdd_zpow, smul_eq_mul] at h3
    exact h3
  simpa using h2

/-- Two power maps of the unit circle that induce the same map on the first integral homology
have the same exponent. -/
theorem zpowMap_eq_of_map_eq (ψ : B₀ ≃ₗ[ℤ] ℤ) {m n : ℤ}
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).map
        (TopCat.ofHom (Circle.zpowMap m)) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).map
        (TopCat.ofHom (Circle.zpowMap n))) : m = n := by
  have h1 := circleHomologyOneEquiv_map_zpowMap ψ m ((circleHomologyOneEquiv ψ).symm 1)
  have h2 := circleHomologyOneEquiv_map_zpowMap ψ n ((circleHomologyOneEquiv ψ).symm 1)
  rw [LinearEquiv.apply_symm_apply, mul_one] at h1 h2
  rw [← h1, ← h2, h]

end Hurewicz

namespace Torus

variable {B₀ : ModuleCat.{0} ℤ}

/-- The inclusion of the circle as the `k`-th coordinate circle of the torus through `(1, 1)`. -/
noncomputable def coordCircle (k : Fin 2) : C(Circle, Circle × Circle) :=
  ![⟨fun z => (z, 1), by fun_prop⟩, ⟨fun z => (1, z), by fun_prop⟩] k

/-- The projection of the torus onto its `j`-th coordinate circle. -/
noncomputable def coordProj (j : Fin 2) : C(Circle × Circle, Circle) :=
  ![ContinuousMap.fst, ContinuousMap.snd] j

/-- Between the `k`-th coordinate circle and the `j`-th projection, the monomial map of the
matrix `A` is the power map with exponent `A j k`. -/
theorem coordProj_comp_monomialMap_comp_coordCircle (A : Matrix (Fin 2) (Fin 2) ℤ) (j k : Fin 2) :
    (coordProj j).comp ((monomialMap A).comp (coordCircle k)) = Circle.zpowMap (A j k) := by
  ext z : 1
  fin_cases j <;> fin_cases k <;>
    simp [coordProj, coordCircle, monomialMap_apply, Circle.zpowMap]

/-- Two monomial maps of the torus that induce the same map on the first integral homology are
given by the same matrix. -/
theorem eq_of_map_monomialMap_eq (ψ : B₀ ≃ₗ[ℤ] ℤ) {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).map
        (TopCat.ofHom (monomialMap A)) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).map
        (TopCat.ofHom (monomialMap B))) : A = B := by
  ext j k
  refine Hurewicz.zpowMap_eq_of_map_eq ψ ?_
  rw [← coordProj_comp_monomialMap_comp_coordCircle A j k,
    ← coordProj_comp_monomialMap_comp_coordCircle B j k]
  have e : ∀ C : Matrix (Fin 2) (Fin 2) ℤ,
      TopCat.ofHom ((coordProj j).comp ((monomialMap C).comp (coordCircle k))) =
        TopCat.ofHom (coordCircle k) ≫ TopCat.ofHom (monomialMap C) ≫
          TopCat.ofHom (coordProj j) := fun C => rfl
  rw [e A, e B, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, h]

end Torus
