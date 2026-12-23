/-
The twist and the braiding of the natural module of quantum `sl₂`.
-/
import Canon.QuantumGroup.RestrictedBraiding
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.QuantumGroup.RestrictedRMatrix

/-!
# The twist and the braiding of the natural module of quantum `sl₂`

For the Cartan datum of type `A₁` the one-letter word is the reduced word of the longest element
of the Weyl group (`CartanDatum.isLongestWord_singleton`).  Along it the twist of the natural
module of the restricted quantum group at `q = s ^ 2`, the Weyl module of highest weight `1`, is
the scalar `s ^ 3`, and the braiding `c` of the natural module with itself satisfies the Hecke
relation `c ∘ c = (s - s⁻³) c + s⁻² 1`.
-/

namespace QuantumGroup

open Tilting

namespace RestrictedUq

open TensorProduct

variable (B : Type*) [CommRing B] (s : Bˣ) (x : Fin 1 → ℤ) (hx : x default = 1)

include hx in
/-- The weight projections of the natural module of quantum `sl₂` are the coordinate
projections. -/
theorem weightProj_typeA_one_natural (y : Fin 1 → ℤ) :
    weightProj (WeylModule.action (CartanDatum.typeA 1) B (s ^ CartanDatum.index
        (CartanDatum.typeA 1)) x) y =
      WeylModule.naturalProj (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1))
        x hx y := by
  rw [weightProj, dif_pos (WeylModule.isCompl_weightSpace_natural _ B _ x hx y)]
  exact WeylModule.projection_weightSpace_natural _ B _ x hx y _

/-- The parameter `q_i` of type `A₁` at `q = s ^ 2` is `s ^ 2`. -/
theorem parameter_typeA_one :
    (s ^ CartanDatum.index (CartanDatum.typeA 1)) ^ (CartanDatum.typeA 1).d 0 = s ^ (2 : ℤ) := by
  rw [CartanDatum.index_typeA_one]
  exact pow_one _

/-- The values of the form of type `A₁`, scaled by the determinant `2`, on the weights `1` and
`-1` of the natural module. -/
theorem scaledWeightForm_typeA_one_natural :
    (CartanDatum.typeA 1).scaledWeightForm (fun _ => 1) (fun _ => 1) = 1 ∧
      (CartanDatum.typeA 1).scaledWeightForm (fun _ => -1) (fun _ => -1) = 1 ∧
      (CartanDatum.typeA 1).scaledWeightForm (fun _ => 1) (fun _ => -1) = -1 ∧
      (CartanDatum.typeA 1).scaledWeightForm (fun _ => -1) (fun _ => 1) = -1 := by
  simp [CartanDatum.scaledWeightForm_typeA_one]

include hx in
/-- The element `K_{2ρ}` multiplies the highest weight vector of the natural module of quantum
`sl₂` at `q = s ^ 2` by `s ^ 2`. -/
theorem action_K_twoRho_typeA_one_highestWeightVector :
    (WeylModule.action (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) x)
        (K (RootDatum.rootLattice (CartanDatum.typeA 1)) B
          (s ^ CartanDatum.index (CartanDatum.typeA 1)) (CartanDatum.typeA 1).twoRho)
        (WeylModule.highestWeightVector (CartanDatum.typeA 1) B
          (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) =
      (s : B) ^ 2 • (WeylModule.highestWeightVector (CartanDatum.typeA 1) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) := by
  rw [CartanDatum.twoRho_typeA_one, WeylModule.action_K_root_highestWeightVector _ B _ x hx]
  congr 1
  have h := congrArg (fun u : Bˣ => (u : B)) (parameter_typeA_one B s)
  simpa using h

include hx in
/-- The element `K_{2ρ}` multiplies the vector `F v₀` of the natural module of quantum `sl₂` at
`q = s ^ 2` by `s ^ (-2)`. -/
theorem action_K_twoRho_typeA_one_lowVector :
    (WeylModule.action (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) x)
        (K (RootDatum.rootLattice (CartanDatum.typeA 1)) B
          (s ^ CartanDatum.index (CartanDatum.typeA 1)) (CartanDatum.typeA 1).twoRho)
        (WeylModule.lowVector (CartanDatum.typeA 1) B
          (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) =
      ((s⁻¹ : Bˣ) : B) ^ 2 • (WeylModule.lowVector (CartanDatum.typeA 1) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) := by
  rw [CartanDatum.twoRho_typeA_one, WeylModule.action_K_root_lowVector _ B _ x hx]
  congr 1
  have h := congrArg (fun u : Bˣ => ((u⁻¹ : Bˣ) : B)) (parameter_typeA_one B s)
  simpa using h

include hx in
/-- The twist of the natural module of quantum `sl₂` at `q = s ^ 2`, along the one-letter word,
is the scalar `s ^ 3 = q^(3/2)`. -/
theorem twist_typeA_one_natural :
    twist (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) [0] =
      (s : B) ^ 3 • (1 : Module.End B _) := by
  have hP := funext (weightProj_typeA_one_natural B s x hx)
  have hv : (((s ^ CartanDatum.index (CartanDatum.typeA 1)) ^ (CartanDatum.typeA 1).d 0 :
      Bˣ) : B) = (s : B) ^ 2 := by
    have h := congrArg (fun u : Bˣ => (u : B)) (parameter_typeA_one B s)
    simpa using h
  have hv' : ((((s ^ CartanDatum.index (CartanDatum.typeA 1)) ^ (CartanDatum.typeA 1).d 0)⁻¹ :
      Bˣ) : B) = ((s⁻¹ : Bˣ) : B) ^ 2 := by
    have h := congrArg (fun u : Bˣ => ((u⁻¹ : Bˣ) : B)) (parameter_typeA_one B s)
    simpa using h
  ext w
  rw [WeylModule.eq_smul_add_smul _ B _ x hx w, map_add, map_smul,
    map_smul, twist, rMatrix_singleton_eq_rMatrixAlong, rMatrixAlong_eq_rMatrix, hP,
    WeylModule.mul'_comm_rMatrix_natural_hw _ B _ x hx _ _ 0 _ _
      (action_K_twoRho_typeA_one_highestWeightVector B s x hx),
    WeylModule.mul'_comm_rMatrix_natural_low _ B _ x hx _ _ 0 _ _ _
      (action_K_twoRho_typeA_one_highestWeightVector B s x hx)
      (action_K_twoRho_typeA_one_lowVector B s x hx),
    (scaledWeightForm_typeA_one_natural).1, (scaledWeightForm_typeA_one_natural).2.1,
    (scaledWeightForm_typeA_one_natural).2.2.1, hv, hv']
  have h1 : ((s ^ (1 : ℤ) : Bˣ) : B) * (s : B) ^ 2 = (s : B) ^ 3 := by
    rw [zpow_one]
    ring
  have h2 : ((s ^ (1 : ℤ) : Bˣ) : B) * ((s⁻¹ : Bˣ) : B) ^ 2 +
      ((s ^ (-1 : ℤ) : Bˣ) : B) * ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 2) * (s : B) ^ 2 =
        (s : B) ^ 3 := by
    rw [zpow_one, zpow_neg_one]
    have h := s.inv_mul
    linear_combination ((s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 2 * (s : B)) * h
  rw [h1, h2, LinearMap.smul_apply, Module.End.one_apply, smul_add, smul_comm _ ((s : B) ^ 3),
    smul_comm _ ((s : B) ^ 3)]

include hx in
/-- The braiding of the natural module with itself on `v₀ ⊗ v₀`: the scalar `s = q^(1/2)`. -/
theorem braiding_typeA_one_natural_hw_hw :
    braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) B (s ^
        CartanDatum.index (CartanDatum.typeA 1)) x) (WeylModule.action (CartanDatum.typeA 1) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) [0] ((WeylModule.highestWeightVector
        (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) ⊗ₜ[B]
        (WeylModule.highestWeightVector (CartanDatum.typeA 1) B (s ^ CartanDatum.index
        (CartanDatum.typeA 1)) x)) =
      (s : B) • ((WeylModule.highestWeightVector (CartanDatum.typeA 1) B (s ^ CartanDatum.index
          (CartanDatum.typeA 1)) x) ⊗ₜ[B] (WeylModule.highestWeightVector (CartanDatum.typeA 1)
          B (s ^ CartanDatum.index (CartanDatum.typeA 1)) x)) := by
  have hP := funext (weightProj_typeA_one_natural B s x hx)
  rw [braiding, rMatrix_singleton_eq_rMatrixAlong,
    rMatrixAlong_eq_rMatrix, hP, LinearMap.comp_apply,
    WeylModule.endTensorEnd_rMatrix_natural_hw_hw, scaledWeightForm_typeA_one_natural.1]
  simp

include hx in
/-- The braiding of the natural module with itself on `v₀ ⊗ v₁`. -/
theorem braiding_typeA_one_natural_hw_low :
    braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) B (s ^
        CartanDatum.index (CartanDatum.typeA 1)) x) (WeylModule.action (CartanDatum.typeA 1) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) [0] ((WeylModule.highestWeightVector
        (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) ⊗ₜ[B]
        (WeylModule.lowVector (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1))
        x)) =
      ((s⁻¹ : Bˣ) : B) • ((WeylModule.lowVector (CartanDatum.typeA 1) B (s ^ CartanDatum.index
          (CartanDatum.typeA 1)) x) ⊗ₜ[B] (WeylModule.highestWeightVector (CartanDatum.typeA 1)
          B (s ^ CartanDatum.index (CartanDatum.typeA 1)) x)) := by
  have hP := funext (weightProj_typeA_one_natural B s x hx)
  rw [braiding, rMatrix_singleton_eq_rMatrixAlong,
    rMatrixAlong_eq_rMatrix, hP, LinearMap.comp_apply,
    WeylModule.endTensorEnd_rMatrix_natural_hw_low, scaledWeightForm_typeA_one_natural.2.2.1]
  simp

include hx in
/-- The braiding of the natural module with itself on `v₁ ⊗ v₀`. -/
theorem braiding_typeA_one_natural_low_hw :
    braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) B (s ^
        CartanDatum.index (CartanDatum.typeA 1)) x) (WeylModule.action (CartanDatum.typeA 1) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) [0] ((WeylModule.lowVector
        (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) ⊗ₜ[B]
        (WeylModule.highestWeightVector (CartanDatum.typeA 1) B (s ^ CartanDatum.index
        (CartanDatum.typeA 1)) x)) =
      ((s⁻¹ : Bˣ) : B) • ((WeylModule.highestWeightVector (CartanDatum.typeA 1) B (s ^
          CartanDatum.index (CartanDatum.typeA 1)) x) ⊗ₜ[B] (WeylModule.lowVector
          (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) x)) +
        ((s : B) - ((s⁻¹ : Bˣ) : B) ^ 3) • ((WeylModule.lowVector (CartanDatum.typeA 1) B (s ^
            CartanDatum.index (CartanDatum.typeA 1)) x) ⊗ₜ[B] (WeylModule.highestWeightVector
            (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) x)) := by
  have hP := funext (weightProj_typeA_one_natural B s x hx)
  rw [braiding, rMatrix_singleton_eq_rMatrixAlong,
    rMatrixAlong_eq_rMatrix, hP, LinearMap.comp_apply,
    WeylModule.endTensorEnd_rMatrix_natural_low_hw, scaledWeightForm_typeA_one_natural.2.2.1,
    scaledWeightForm_typeA_one_natural.2.2.2, parameter_typeA_one]
  simp
  congr 1
  have h := s.inv_mul
  linear_combination (s : B) * h

include hx in
/-- The braiding of the natural module with itself on `v₁ ⊗ v₁`. -/
theorem braiding_typeA_one_natural_low_low :
    braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) B (s ^
        CartanDatum.index (CartanDatum.typeA 1)) x) (WeylModule.action (CartanDatum.typeA 1) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) [0] ((WeylModule.lowVector
        (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) ⊗ₜ[B]
        (WeylModule.lowVector (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1))
        x)) =
      (s : B) • ((WeylModule.lowVector (CartanDatum.typeA 1) B (s ^ CartanDatum.index
          (CartanDatum.typeA 1)) x) ⊗ₜ[B] (WeylModule.lowVector (CartanDatum.typeA 1) B (s ^
          CartanDatum.index (CartanDatum.typeA 1)) x)) := by
  have hP := funext (weightProj_typeA_one_natural B s x hx)
  rw [braiding, rMatrix_singleton_eq_rMatrixAlong,
    rMatrixAlong_eq_rMatrix, hP, LinearMap.comp_apply,
    WeylModule.endTensorEnd_rMatrix_natural_low_low, scaledWeightForm_typeA_one_natural.2.1]
  simp

include hx in
/-- The braiding `c` of the natural module with itself satisfies the Hecke relation
`c ∘ c = (s - s⁻³) c + s⁻² 1`, that is `(c - s) (c + s⁻³) = 0`; in particular it is
invertible. -/
theorem braiding_typeA_one_natural_hecke :
    braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) B (s ^
        CartanDatum.index (CartanDatum.typeA 1)) x) (WeylModule.action (CartanDatum.typeA 1) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) [0] ∘ₗ
        braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) B (s
            ^ CartanDatum.index (CartanDatum.typeA 1)) x) (WeylModule.action (CartanDatum.typeA
            1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) x) [0] =
      ((s : B) - ((s⁻¹ : Bˣ) : B) ^ 3) • braiding (CartanDatum.typeA 1) s
          (WeylModule.action (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1))
          x) (WeylModule.action (CartanDatum.typeA 1) B (s ^ CartanDatum.index
          (CartanDatum.typeA 1)) x) [0] +
        ((s⁻¹ : Bˣ) : B) ^ 2 • LinearMap.id := by
  have h := s.inv_mul
  refine WeylModule.tmul_ext_natural _ B _ x hx ?_ ?_ ?_ ?_
  all_goals
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, braiding_typeA_one_natural_hw_hw B s x hx,
      braiding_typeA_one_natural_hw_low B s x hx, braiding_typeA_one_natural_low_hw B s x hx,
      braiding_typeA_one_natural_low_low B s x hx, map_add, map_smul, smul_add, smul_smul]
  all_goals
    match_scalars <;>
    first
    | ring1
    | linear_combination (((s⁻¹ : Bˣ) : B) ^ 2) * h


end RestrictedUq

end QuantumGroup
