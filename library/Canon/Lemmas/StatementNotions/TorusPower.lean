/-
The power maps of the multiplicative group.
-/
import Canon.Lemmas.Hamiltonian.Plane
import Canon.Lemmas.StatementNotions.CartanTorus
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Power maps of the torus

## Main definitions

* `HamiltonianWitness.powerMap m`: the map `t ↦ tᵐ` of `𝔾_m`, on functions.

## Main results

* `HamiltonianWitness.map_powerMap`: its differential is multiplication by `m`.
* `HamiltonianWitness.isCartanSubalgebra_iff`: the Cartan subalgebra.
-/

noncomputable section

open HopfAlgebra

namespace HamiltonianWitness

/-- The `m`-th power map of the torus. -/
def powerMap (m : ℤ) : multiplicativeGroup.functions →ₐc[ℂ] multiplicativeGroup.functions :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ (m • AddMonoidHom.id ℤ)

/-- The power map on characters. -/
theorem powerMap_character (m n : ℤ) : powerMap m (character n) = character (m * n) :=
  (AddMonoidAlgebra.mapDomain_single ..).trans (by simp [character])

/-- The differential of a power map. -/
theorem map_powerMap (m : ℤ) (ξ : multiplicativeGroup.LieAlg) :
    PointDerivation.map (powerMap m) ξ = (m : ℂ) • ξ := tangent_ext (by
  refine (congrArg (PointDerivation.toForm ℂ _ ξ) (powerMap_character m 1)).trans ?_
  rw [mul_one, toForm_character, map_smul]
  rfl)

/-- The inversion of the torus is an involution. -/
theorem involutive_powerMap_neg_one : Function.Involutive (powerMap (-1)) := fun f ↦
  DFunLike.congr_fun (algHom_ext (f := ((powerMap (-1)).comp (powerMap (-1)) :
      multiplicativeGroup.functions →ₐc[ℂ] multiplicativeGroup.functions))
    (g := AlgHom.id ℂ multiplicativeGroup.functions) fun n ↦ by
      show powerMap (-1) (powerMap (-1) (character n)) = character n
      rw [powerMap_character, powerMap_character]
      simp) f

/-- The only Cartan subalgebra of the torus is its Lie algebra. -/
theorem isCartanSubalgebra_iff (H : LieSubalgebra ℂ multiplicativeGroup.LieAlg) :
    H.IsCartanSubalgebra ↔ H = ⊤ := by
  have hab : IsLieAbelian multiplicativeGroup.LieAlg := ⟨fun ξ η ↦ by
    have h : η = PointDerivation.toForm ℂ _ η (character 1) • tangent 1 := tangent_ext (by
      rw [map_smul, LinearMap.smul_apply, toForm_tangent, smul_eq_mul, mul_one])
    have h' : ξ = PointDerivation.toForm ℂ _ ξ (character 1) • tangent 1 := tangent_ext (by
      rw [map_smul, LinearMap.smul_apply, toForm_tangent, smul_eq_mul, mul_one])
    rw [h, h', lie_smul, smul_lie, lie_self, smul_zero, smul_zero]⟩
  refine ⟨fun hH ↦ eq_top_iff.2 fun ξ _ ↦ ?_, fun h ↦ h ▸ inferInstance⟩
  rw [← hH.self_normalizing, LieSubalgebra.mem_normalizer_iff]
  exact fun η _ ↦ (trivial_lie_zero _ _ ξ η).symm ▸ H.zero_mem

/-- An endomorphism of the torus whose differential is `-1` is the inversion. -/
theorem eq_powerMap_neg_one {θ : multiplicativeGroup.functions →ₐc[ℂ] multiplicativeGroup.functions}
    (h : ∀ ξ, PointDerivation.map θ ξ = -ξ) : θ = powerMap (-1) := by
  have : ConnectedSpace (PrimeSpectrum multiplicativeGroup.functions) :=
    (StatementNotions.finiteType_connectedSpace_addMonoidAlgebra ℂ ℤ).2
  exact StatementNotions.eq_of_map_eq fun ξ ↦ (h ξ).trans (by
    rw [map_powerMap]
    simp)

end HamiltonianWitness
