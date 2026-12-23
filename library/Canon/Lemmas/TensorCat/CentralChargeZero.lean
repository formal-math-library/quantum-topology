import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.ModularityCriterion

/-!
# The vanishing of the central charge of a modular category with positive dimensions

Let `C` be a braided fusion category over `ℂ` with a ribbon structure `θ` that gives every
simple object a positive dimension.

* `TensorCat.IsPositiveTwist.isModular`: if the Müger centre of `C` is trivial, then `C` with
  `θ` is modular (Müger's criterion; the dimension `∑ d_i²` is positive).
* `TensorCat.IsModular.additiveCentralCharge_eq_zero_iff`: if `C` is modular, its additive
  central charge is `0` exactly when the multiplicative central charge is `1`;
* `TensorCat.IsPositiveTwist.centralCharge_eq_one_iff`: and the multiplicative central charge
  is `1` exactly when the Gauss sum `∑ d_i² θ_i` is the positive square root of `∑ d_i²`.
* `TensorCat.IsModular.exists_rat_additiveCentralCharge`: the additive central charge of a
  modular category with positive dimensions is the class of a rational number `q` with
  `ξ(C) = exp(2πi q/8)`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A braided fusion category over `ℂ` with trivial Müger centre is modular for every ribbon
structure that gives every simple object a positive dimension. -/
theorem IsPositiveTwist.isModular (hp : IsPositiveTwist (RingHom.id ℂ) θ)
    (h : HasTrivialMugerCenter C) : IsModular ℂ θ := by
  have := hp.1.1
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit ℂ C⟩
  obtain ⟨r, hr, hD⟩ := hp.exists_premodularDim_eq
  refine (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θ hp.1
    fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X).2 ⟨?_, h⟩
  rw [hD, Ne, Complex.ofReal_eq_zero]
  exact hr.ne'

/-- The additive central charge of a modular category over `ℂ` with positive dimensions is
`0` exactly when its multiplicative central charge is `1`. -/
theorem IsModular.additiveCentralCharge_eq_zero_iff (h : IsModular ℂ θ)
    (hp : IsPositiveTwist (RingHom.id ℂ) θ) :
    additiveCentralCharge θ = 0 ↔ centralCharge (RingHom.id ℂ) θ = 1 := by
  rw [← chargePhase_eq_one_iff, h.chargePhase_additiveCentralCharge hp]

/-- For a ribbon structure with positive dimensions on a category with finitely many classes
of simple objects, the multiplicative central charge is `1` exactly when the Gauss sum
`∑ d_i² θ_i` is the positive square root of the dimension `∑ d_i²`. -/
theorem IsPositiveTwist.centralCharge_eq_one_iff (hp : IsPositiveTwist (RingHom.id ℂ) θ)
    [Finite (SimpleClass C)] [Nonempty (SimpleClass C)] :
    centralCharge (RingHom.id ℂ) θ = 1 ↔
      gaussSum ℂ θ 1 = (Real.sqrt (premodularDim ℂ θ).re : ℝ) := by
  obtain ⟨r, hr, hD⟩ := hp.exists_premodularDim_eq
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 hr).ne'
  rw [centralCharge_id, hD, Complex.ofReal_re, div_eq_one_iff_eq hs]

/-- The additive central charge of a modular category over `ℂ` with positive dimensions is
the class of a rational number `q` with `ξ(C) = exp(2πi q/8)`. -/
theorem IsModular.exists_rat_additiveCentralCharge (h : IsModular ℂ θ)
    (hp : IsPositiveTwist (RingHom.id ℂ) θ) :
    ∃ q : ℚ, additiveCentralCharge θ = (q : AddCircle (8 : ℚ)) ∧
      centralCharge (RingHom.id ℂ) θ = Complex.exp (2 * Real.pi * Complex.I * q / 8) := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (additiveCentralCharge θ)
  refine ⟨q, hq.symm, ?_⟩
  rw [← chargePhase_coe, ← h.chargePhase_additiveCentralCharge hp]
  exact congrArg chargePhase hq.symm

end TensorCat
