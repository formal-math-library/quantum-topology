import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Characters
import Canon.Lemmas.MatrixFactorization.WeightDecomposition
import Canon.Lemmas.QuantumGroup.RepFd.InternalSum
import Canon.MatrixFactorization.Equivariant.Forms

/-!
# Weights of algebraic representations of the multiplicative group

An action of the non-zero complex numbers on a vector space whose orbit maps are regular is the
direct sum of the parts where `t` acts by `t ^ d` for an integer `d`.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.isInternal_weightVectors`: the decomposition.
* `FurtherTheory.EquivariantSheaf.gradedRep`, `weightVectors_gradedRep`: the action of a grading.
-/

open MatrixFactorization ComplementaryLemmas

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- The character `t ↦ t ^ d`. -/
def powerCharacter (d : ℤ) : ℂˣ →* ℂ :=
  (Units.coeHom ℂ).comp (zpowGroupHom d)

/-- Its value. -/
theorem powerCharacter_apply (d : ℤ) (t : ℂˣ) : powerCharacter d t = (t ^ d : ℂˣ) :=
  rfl

/-- Different powers are different characters. -/
theorem powerCharacter_injective : Function.Injective powerCharacter := fun d e h => by
  have h2 := DFunLike.congr_fun h (Units.mk0 2 two_ne_zero)
  rw [powerCharacter_apply, powerCharacter_apply, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, Units.val_mk0] at h2
  have h3 : (2 : ℝ) ^ d = 2 ^ e := by simpa using congrArg norm h2
  exact zpow_right_injective₀ two_pos (by norm_num) h3

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : ℂˣ →* Module.End ℂ V}

/-- **The decomposition into weights.** -/
theorem isInternal_weightVectors
    (hρ : ∀ v, (fun t => ρ t v) ∈ regularMaps (RegularFunctions.units ℂ).toSubalgebra V) :
    DirectSum.IsInternal fun d : ℤ => weightVectors ρ (powerCharacter d) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_weightVectors ρ).comp powerCharacter_injective) (eq_top_iff.2 fun v _ => ?_)
  have hR : (RegularFunctions.units ℂ).toSubalgebra ≤ characterRing ℂ ℂˣ := by
    refine Algebra.adjoin_le ?_
    rintro f (rfl | rfl)
    · exact character_mem_characterRing (Units.coeHom ℂ)
    · exact character_mem_characterRing ((Units.coeHom ℂ).comp invMonoidHom)
  have hv : v ∈ ⨆ χ, weightVectors ρ χ := mem_iSup_weightVectors <|
    regularMaps_induction (P := fun f => f ∈ Submodule.span ℂ _) (hρ v)
      (fun _ ha w => smul_mem_span_characters (hR ha) w) fun _ _ => add_mem
  refine (iSup_le fun χ w hw => ?_ : _ ≤ ⨆ d, weightVectors ρ (powerCharacter d)) hv
  by_cases h0 : w = 0
  · exact h0 ▸ zero_mem _
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_eq_one ℂ h0
  have hχ : (fun t => ξ (ρ t w)) = χ := funext fun t => by
    rw [hw t, map_smul, hξ, smul_eq_mul, mul_one]
  obtain ⟨n, hn⟩ := RegularFunctions.exists_eq_zpow χ
    (regularMaps_complex.1 (hχ ▸ linearMap_comp_mem_regularMaps ξ (hρ w)))
  exact Submodule.mem_iSup_of_mem n fun t => (hw t).trans (congrArg (· • w) (hn t))

/-- A linear map that keeps the weights commutes with the actions. -/
theorem map_apply_of_mem_weightVectors {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {ρ' : ℂˣ →* Module.End ℂ V'}
    (hρ : ∀ v, (fun t => ρ t v) ∈ regularMaps (RegularFunctions.units ℂ).toSubalgebra V)
    {L : V →ₗ[ℂ] V'} (hL : ∀ d, ∀ v ∈ weightVectors ρ (powerCharacter d),
      L v ∈ weightVectors ρ' (powerCharacter d)) (t : ℂˣ) (v : V) : L (ρ t v) = ρ' t (L v) :=
  LinearMap.congr_fun ((isInternal_weightVectors hρ).linearMap_ext (f := L ∘ₗ ρ t)
    (g := ρ' t ∘ₗ L) fun d v hv => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hv t, map_smul, hL d v hv t]) v

/-! ### The representation of a grading -/

/-- The powers of the coordinate are regular. -/
theorem powerCharacter_mem (d : ℤ) :
    (powerCharacter d : ℂˣ → ℂ) ∈ (RegularFunctions.units ℂ).toSubalgebra := by
  have h := (RegularFunctions.laurentToUnits ℂ (LaurentPolynomial.T d)).2
  convert h using 1
  funext t
  exact ((RegularFunctions.eval_laurentToUnits _ t).trans (LaurentPolynomial.eval₂_T _ _ d)).symm

variable {W : ℤ → Submodule ℂ V} (hW : DirectSum.IsInternal W)

/-- **The representation of a grading**: a number `t` acts in degree `d` by `t ^ d`. -/
def gradedRep : ℂˣ →* Module.End ℂ V where
  toFun t := hW.diag fun d => powerCharacter d t
  map_one' := hW.linearMap_ext fun d v hv => by
    rw [hW.diag_apply_of_mem _ hv, map_one, one_smul]
    rfl
  map_mul' s t := hW.linearMap_ext fun d v hv => by
    rw [hW.diag_apply_of_mem _ hv, map_mul, Module.End.mul_apply, hW.diag_apply_of_mem _ hv,
      map_smul, hW.diag_apply_of_mem _ hv, mul_comm, mul_smul]

/-- The representation on a part. -/
theorem gradedRep_of_mem (t : ℂˣ) {d : ℤ} {v : V} (hv : v ∈ W d) :
    gradedRep hW t v = powerCharacter d t • v :=
  hW.diag_apply_of_mem _ hv

/-- The parts are the weight spaces. -/
theorem weightVectors_gradedRep (d : ℤ) :
    weightVectors (gradedRep hW) (powerCharacter d) = W d :=
  (congrFun (((iSupIndep_weightVectors (gradedRep hW)).comp
    powerCharacter_injective).le_iff_eq_of_iSup_eq_top hW.submodule_iSup_eq_top |>.1
      fun _ _ hv t => gradedRep_of_mem hW t hv) d).symm

/-- The representation of a grading is algebraic. -/
theorem gradedRep_mem_regularMaps (v : V) : (fun t => gradedRep hW t v) ∈
    regularMaps (RegularFunctions.units ℂ).toSubalgebra V := by
  refine Submodule.iSup_induction W
    (motive := fun v => (fun t => gradedRep hW t v) ∈ regularMaps _ V)
    (hW.submodule_iSup_eq_top ▸ Submodule.mem_top : v ∈ iSup W) (fun d v hv => ?_) ?_
    fun v w hv hw => ?_
  · simp only [gradedRep_of_mem hW _ hv]
    exact smul_vec_mem_regularMaps (powerCharacter_mem d) v
  · simp only [map_zero]
    exact zero_mem _
  · simp only [map_add]
    exact add_mem hv hw

end FurtherTheory.EquivariantSheaf
