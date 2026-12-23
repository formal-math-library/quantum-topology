/-
Modules over the Borel algebra of quantum affine sl(2) for the examples.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelCharacter
import Canon.Lemmas.QuantumGroup.SmallModules
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Representations as objects of the category of modules, and modules of the examples

* `RepModule.cat ρ`: the module of a representation as an object of `ModuleCat`, identified with
  the vector space by `RepModule.toCat`;
* `QuantumAffine.vermaBorel`: the evaluation Verma module restricted to the Borel algebra;
* the values of the characters of the Borel algebra at `e_0` and `k_0`.
-/

namespace QuantumGroup

open scoped ModuleCat

namespace RepModule

variable {A W : Type} [Ring A] [Algebra ℂ A] [AddCommGroup W] [Module ℂ W]
  (ρ : A →ₐ[ℂ] Module.End ℂ W)

/-- A representation as an object of the category of modules. -/
def cat : ModuleCat.{0} A :=
  ModuleCat.of A (RepModule ρ)

/-- A vector, in that object. -/
def toCat : W ≃ₗ[ℂ] cat ρ where
  toFun w := RepModule.of ρ w
  invFun w := (RepModule.of ρ).symm w
  map_add' _ _ := rfl
  map_smul' c w := by
    show RepModule.of ρ (c • w) = algebraMap ℂ A c • RepModule.of ρ w
    rw [RepModule.smul_of, AlgHom.commutes, Module.algebraMap_end_apply]
  left_inv _ := rfl
  right_inv _ := rfl

/-- The action. -/
theorem smul_toCat (b : A) (w : W) : b • toCat ρ w = toCat ρ (ρ b w) :=
  rfl

/-- A representation and its object are isomorphic. -/
def catEquiv : RepModule ρ ≃ₗ[A] cat ρ where
  toFun w := w
  invFun w := w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end RepModule

namespace QuantumAffine

variable {q : ℂˣ}
  (hv : (qPow CartanDatum.slTwo q 0 : ℂ) - ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ) ≠ 0)

/-- At `q = 2` the number `q_1 - q_1⁻¹` is not `0`. -/
theorem qPow_two_sub_inv_ne : (qPow CartanDatum.slTwo (Units.mk0 2 two_ne_zero) 0 : ℂ) -
    ((qPow CartanDatum.slTwo (Units.mk0 (2 : ℂ) two_ne_zero) 0)⁻¹ : ℂˣ) ≠ 0 := by
  simp [qPow, CartanDatum.slTwo, CartanDatum.typeA, CartanDatum.ofSymm]
  norm_num

/-- The evaluation Verma module, restricted to the Borel algebra. -/
noncomputable def vermaBorel (μ a : ℂˣ) :
    borel CartanDatum.slTwo q →ₐ[ℂ] Module.End ℂ (ℕ → ℂ) :=
  (loopVerma hv μ a).comp (borel CartanDatum.slTwo q).val

/-- Its values. -/
theorem vermaBorel_smul (μ a : ℂˣ) (u : QuantumAffine CartanDatum.slTwo q)
    (h : toLoop CartanDatum.slTwo q u ∈ borel CartanDatum.slTwo q) (f : ℕ → ℂ) :
    (⟨_, h⟩ : borel CartanDatum.slTwo q) • RepModule.toCat (vermaBorel hv μ a) f =
      RepModule.toCat (vermaBorel hv μ a) (vermaRep CartanDatum.slTwo q μ a hv u f) := by
  rw [RepModule.smul_toCat]
  congr 1
  exact LinearMap.congr_fun (loopVerma_toLoop hv μ a u) f

/-- The characters kill `e_0`. -/
theorem borelCharacter_eZero (μ : ℂˣ)
    (h : toLoop CartanDatum.slTwo q (eZero CartanDatum.slTwo q [] 0) ∈ borel CartanDatum.slTwo q) :
    borelCharacter hv μ ⟨_, h⟩ = 0 := by
  refine borelCharacter_eq hv μ ⟨fun _ => ((μ⁻¹ : ℂˣ) : ℂ) • Pi.single 1 1,
    fun j => ⟨Polynomial.C (((μ⁻¹ : ℂˣ) : ℂ) * if j = 1 then 1 else 0), fun a => by
      rcases eq_or_ne j 1 with rfl | hj <;> simp [*]⟩, fun a => funext fun j => ?_⟩
  show loopVerma hv μ a (toLoop _ _ (eZero _ _ [] 0)) (topVector a) j = _
  rw [eZero_slTwo, loopVerma_toLoop]
  rcases j with _ | _ | j <;>
    simp [vermaRep, x, k, freeX, freeK, vermaGen, vermaLower, vermaPoint, vermaWeight, topVector]

/-- The element `k_0` of `sl(2)` is `k⁻¹`. -/
theorem kZero_slTwo : Borel.kZero CartanDatum.slTwo q 1 = Borel.k CartanDatum.slTwo q (-1) 0 := by
  have h : (Finsupp.equivFunOnFinite.symm fun i : Fin 1 =>
      -((1 : ℤˣ) : ℤ) * CartanDatum.slTwo.highestRoot i) = Finsupp.single 0 (-1) := by
    refine Finsupp.ext fun i => ?_
    rw [CartanDatum.slTwo, CartanDatum.typeA1_highestRoot]
    simp [Fin.eq_zero i]
  refine Subtype.ext ?_
  show toLoop CartanDatum.slTwo q (kMonomial CartanDatum.slTwo q _ : (QuantumAffine _ q)ˣ) = _
  rw [h, kMonomial_single, zpow_neg_one]
  rfl

/-- The characters send `k_0` to `μ⁻¹`. -/
theorem borelCharacter_kZero (μ : ℂˣ) :
    borelCharacter hv μ (Borel.kZero CartanDatum.slTwo q 1) = ((μ⁻¹ : ℂˣ) : ℂ) := by
  rw [kZero_slTwo, borelCharacter_k]
  simp

end QuantumAffine

end QuantumGroup
