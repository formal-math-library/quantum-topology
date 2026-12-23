import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Invariants
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace NT.Witnesses.NumberTheory.PAdicHodge.DeRhamPeriodRing.Invariants

open CategoryTheory

noncomputable section

/-- `Gal(ℂ/ℝ)` acts continuously on `ℂ`: it is discrete and each element is `ℝ`-linear. -/
instance continuousSMul_galComplexReal : ContinuousSMul Gal(ℂ/ℝ) ℂ where
  continuous_smul := continuous_prod_of_discrete_left.2 fun σ =>
    LinearMap.continuous_of_finiteDimensional σ.toLinearMap

/-- The unit object `ℂ` of `Rep_ℂ(Gal(ℂ/ℝ))`: `ℂ` as a module over itself, `σ` acting by `σ`
(complex conjugation for the non-trivial `σ`). A continuous semilinear representation on a finite
(free, rank one) `ℂ`-module. -/
def complexConj : SemilinearRepCat Gal(ℂ/ℝ) ℂ where
  carrier := ℂ
  rep :=
    { act :=
        { toFun := fun σ => (σ.toRingEquiv.toAddEquiv.toAddMonoidHom : AddMonoid.End ℂ)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      finite := Module.Finite.self ℂ
      act_smul := fun σ b x => map_mul σ b x
      continuous_act := continuous_smul (M := Gal(ℂ/ℝ)) (X := ℂ) }

/-- The endomorphism `x ↦ 2x` of `complexConj` in `Rep_ℂ(Gal(ℂ/ℝ))`: `ℂ`-linear and
`Gal(ℂ/ℝ)`-equivariant, as `σ(2) = 2`. -/
def complexConjTwo : SemilinearRepCat.Hom complexConj complexConj where
  hom := (2 : ℂ) • LinearMap.id
  comm σ x := by
    change (2 : ℂ) * σ (show ℂ from x) = σ (2 * show ℂ from x)
    rw [map_mul, map_ofNat]

/-- `complexConjTwo` is not the identity morphism. -/
theorem complexConjTwo_ne_id : complexConjTwo ≠ 𝟙 complexConj := fun h => by
  have := congrArg (fun f : complexConj ⟶ complexConj => f.hom (1 : ℂ)) h
  change (2 : ℂ) * 1 = 1 at this
  norm_num at this

end

end NT.Witnesses.NumberTheory.PAdicHodge.DeRhamPeriodRing.Invariants
