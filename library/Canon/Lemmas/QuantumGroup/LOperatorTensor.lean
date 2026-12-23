/-
The L-operators of a quantum group, tensor products and the coproduct.
-/
import Canon.Lemmas.QuantumGroup.LOperator
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion

/-!
# L-operators and tensor products

The L-operators `L⁺ = (π ⊗ 1) R` and `L⁻ = (π ⊗ 1) R₂₁` of modules of type one satisfy the laws
that the two coproduct identities of the universal R-matrix give, and both define the same
operator on the tensor product of two modules.

## Main results

* `Uq.lPlusOp_tensor`, `Uq.lMinusOp_tensor`: the L-operators of a tensor product.
* `Uq.comul_lPlusOp`, `Uq.comul_lMinusOp`: the coproduct of the L-operators.
* `Uq.lPlusOp_act_eq_conj_lMinusOp_act`: the two operators on `V ⊗ W` agree.
-/

open scoped TensorProduct
open Hopf (firstLeg secondLeg)

namespace QuantumGroup

namespace Uq

section legs

variable (k : Type*) [CommRing k] (W : Type*) [AddCommGroup W] [Module k W] (X : Type*) [Ring X]
  [Algebra k X]

/-- An element of `End W ⊗ X` placed on the legs `1` and `2` of `End W ⊗ (X ⊗ X)`. -/
noncomputable abbrev legOneTwo : Module.End k W ⊗[k] X →ₐ[k] Module.End k W ⊗[k] (X ⊗[k] X) :=
  Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
    (Algebra.TensorProduct.includeLeft : X →ₐ[k] X ⊗[k] X)

/-- An element of `End W ⊗ X` placed on the legs `1` and `3` of `End W ⊗ (X ⊗ X)`. -/
noncomputable abbrev legOneThree : Module.End k W ⊗[k] X →ₐ[k] Module.End k W ⊗[k] (X ⊗[k] X) :=
  Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
    (Algebra.TensorProduct.includeRight : X →ₐ[k] X ⊗[k] X)

end legs

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ} {χ : Λ → Λ → kˣ}

/-- A bound for the nilpotency of legs can be increased. -/
theorem IsLegNilpotent.mono {T : Type*} [Ring T] [Algebra k T] {ψ₁ ψ₂ : Uq k q R →ₐ[k] T}
    {N M : ℕ} (h : IsLegNilpotent ψ₁ ψ₂ N) (hNM : N ≤ M) : IsLegNilpotent ψ₁ ψ₂ M :=
  h.imp (fun h w hw => h w (hNM.trans hw)) (fun h w hw => h w (hNM.trans hw))

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {σ : Uq k q R →ₐ[k] Module.End k V} {π : Uq k q R →ₐ[k] Module.End k W}

section placement

variable {X : Type*} [Ring X] [Algebra k X]

/-- An element `f ⊗ 1` placed on the first factor commutes with any element placed on the
second. -/
theorem commute_map_includeLeft_tmul_one (f : Module.End k V) (z : Module.End k W ⊗[k] X) :
    Commute
      (Algebra.TensorProduct.map ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
        (Algebra.TensorProduct.includeLeft (S := k) (B := Module.End k W))) (AlgHom.id k X)
        (f ⊗ₜ[k] 1))
      (Algebra.TensorProduct.map ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
        Algebra.TensorProduct.includeRight) (AlgHom.id k X) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | tmul g c =>
    simp [commute_iff_eq, Algebra.TensorProduct.includeRight_apply, ← map_mul]

/-- An element placed on the first factor commutes with an element `g ⊗ 1` placed on the
second. -/
theorem commute_map_includeRight_tmul_one (z : Module.End k V ⊗[k] X) (g : Module.End k W) :
    Commute
      (Algebra.TensorProduct.map ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
        (Algebra.TensorProduct.includeLeft (S := k) (B := Module.End k W))) (AlgHom.id k X) z)
      (Algebra.TensorProduct.map ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
        Algebra.TensorProduct.includeRight) (AlgHom.id k X) (g ⊗ₜ[k] 1)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | tmul f c =>
    simp [commute_iff_eq, Algebra.TensorProduct.includeRight_apply, ← map_mul]

/-- An element placed on the legs `1` and `2` commutes with `1 ⊗ (1 ⊗ c)`. -/
theorem commute_map_includeLeft_one_tmul (z : Module.End k W ⊗[k] X) (c : X) :
    Commute (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
      (Algebra.TensorProduct.includeLeft : X →ₐ[k] X ⊗[k] X) z)
      (1 ⊗ₜ[k] ((1 : X) ⊗ₜ[k] c)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | tmul f d => simp [commute_iff_eq]

/-- An element placed on the legs `1` and `3` commutes with `1 ⊗ (c ⊗ 1)`. -/
theorem commute_map_includeRight_one_tmul (z : Module.End k W ⊗[k] X) (c : X) :
    Commute (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
      (Algebra.TensorProduct.includeRight : X →ₐ[k] X ⊗[k] X) z)
      (1 ⊗ₜ[k] (c ⊗ₜ[k] (1 : X))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | tmul f d => simp [commute_iff_eq]

end placement

variable [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k V]
  [FiniteDimensional k W] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hχ : IsTorusForm q R χ) (hσ : IsTypeOne χ σ) (hπ : IsTypeOne χ π)

section tensor

omit [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k V]
  [FiniteDimensional k W] in
/-- The sum of the left legs of two factors is the left leg of the tensor product. -/
private theorem lift_comp_comul_leftLeg
    (h : ∀ x y, Commute ((firstLeg k V W (Uq k q R)).comp (leftLeg σ) x) ((secondLeg k V W (Uq k q
        R)).comp (leftLeg π) y)) :
    (Algebra.TensorProduct.lift ((firstLeg k V W (Uq k q R)).comp (leftLeg σ)) ((secondLeg k V W
        (Uq k q R)).comp (leftLeg π)) h).comp
        (comul k q R) = leftLeg (Hopf.tensorRep σ π) := by
  refine AlgHom.ext fun u => ?_
  rw [AlgHom.comp_apply, leftLeg_apply, Hopf.tensorRep_apply]
  rw [show Coalgebra.comul (R := k) u = comul k q R u from rfl]
  induction comul k q R u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | tmul a b =>
    simp [Hopf.firstLeg, Hopf.secondLeg, Algebra.TensorProduct.includeRight_apply, ← map_mul]

omit [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k V]
  [FiniteDimensional k W] in
/-- The left legs of the two factors commute. -/
private theorem commute_first_second_leftLeg (x y : Uq k q R) :
    Commute ((firstLeg k V W (Uq k q R)).comp (leftLeg σ) x) ((secondLeg k V W (Uq k q R)).comp
        (leftLeg π) y) :=
  commute_map_includeLeft_tmul_one (σ x) (π y ⊗ₜ 1)

omit [Fintype I] [DecidableEq I] in
/-- The diagonal factor of a tensor product. -/
theorem torusFactor_tensor :
    torusFactor hχ (hσ.tensor hχ hπ) =
      (firstLeg k V W (Uq k q R)) (torusFactor hχ hσ) * (secondLeg k V W (Uq k q R)) (torusFactor
          hχ hπ) := by
  refine legEval_injective (TensorProduct.ext ?_)
  refine (hσ.isInternal hχ).tensor_ext (N := Uq k q R →ₗ[k] (V ⊗[k] W) ⊗[k] Uq k q R)
    (hπ.isInternal hχ) fun x y v hv w hw => ?_
  refine LinearMap.ext fun u => ?_
  simp only [Hopf.firstLeg, Hopf.secondLeg, map_mul, Module.End.mul_apply, TensorProduct.mk_apply,
      LinearMap.compr₂ₛₗ_apply, torusFactor,
    legEval_torusElement hχ (hσ.tensor hχ hπ) _ (tmul_mem_torusWeightSpace hχ hv hw),
    legEval_map_includeRight, legEval_torusElement hχ hπ _ hw, LinearMap.rTensor_tmul,
    legEval_map_includeLeft, legEval_torusElement hχ hσ _ hv, LinearMap.flip_apply]
  rw [← K_mul_K, mul_assoc]

omit [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k V]
  [FiniteDimensional k W] in
/-- Placing on the first factor fixes the right leg. -/
private theorem first_comp_includeRight :
    (firstLeg k V W (Uq k q R)).comp Algebra.TensorProduct.includeRight =
      (Algebra.TensorProduct.includeRight :
        Uq k q R →ₐ[k] Module.End k (V ⊗[k] W) ⊗[k] Uq k q R) :=
  AlgHom.ext fun u => by simp [Hopf.firstLeg, Algebra.TensorProduct.includeRight_apply]

omit [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k V]
  [FiniteDimensional k W] in
/-- Placing on the second factor fixes the right leg. -/
private theorem second_comp_includeRight :
    (secondLeg k V W (Uq k q R)).comp Algebra.TensorProduct.includeRight =
      (Algebra.TensorProduct.includeRight :
        Uq k q R →ₐ[k] Module.End k (V ⊗[k] W) ⊗[k] Uq k q R) :=
  AlgHom.ext fun u => by simp [Hopf.secondLeg, Algebra.TensorProduct.includeRight_apply]

include hC hq

/-- **`(Δ ⊗ 1) R = R₁₃ R₂₃`**: `L⁺` of a tensor product. -/
theorem lPlusOp_tensor :
    lPlusOp hχ (hσ.tensor hχ hπ) = (firstLeg k V W (Uq k q R)) (lPlusOp hχ hσ) * (secondLeg k V W
        (Uq k q R)) (lPlusOp hχ hπ) := by
  obtain ⟨N₁, h₁, -⟩ := exists_isLegNilpotent hC hq σ
  obtain ⟨N₂, h₂, -⟩ := exists_isLegNilpotent hC hq π
  have hN₁ := (h₁.map (T' := Module.End k (V ⊗[k] W) ⊗[k] Uq k q R) (firstLeg k V W (Uq k q
      R))).mono (le_max_left N₁ N₂)
  have hN₂ := (h₂.map (T' := Module.End k (V ⊗[k] W) ⊗[k] Uq k q R) (secondLeg k V W (Uq k q
      R))).mono (le_max_right N₁ N₂)
  have hD := (isLegDiagonal_torusFactor hχ hπ).map (T' := Module.End k (V ⊗[k] W) ⊗[k] Uq k q R)
      (secondLeg k V W (Uq k q R))
  rw [first_comp_includeRight] at hN₁
  rw [second_comp_includeRight] at hN₂ hD
  have e₁ := map_legRMatrix hC hq (commute_leftLeg σ) h₁ (D := torusFactor hχ hσ)
    (T' := Module.End k (V ⊗[k] W) ⊗[k] Uq k q R) (firstLeg k V W (Uq k q R))
  have e₂ := map_legRMatrix hC hq (commute_leftLeg π) h₂ (D := torusFactor hχ hπ)
    (T' := Module.End k (V ⊗[k] W) ⊗[k] Uq k q R) (secondLeg k V W (Uq k q R))
  have main := legRMatrix_comul_fst hC hq commute_first_second_leftLeg
    (fun x y => by
      rw [← first_comp_includeRight]
      exact (commute_leftLeg σ x y).map (firstLeg k V W (Uq k q R)))
    (fun x y => by
      rw [← second_comp_includeRight]
      exact (commute_leftLeg π x y).map (secondLeg k V W (Uq k q R)))
    hN₁ hN₂ (D₁₃ := (firstLeg k V W (Uq k q R)) (torusFactor hχ hσ)) hD
    (fun i => (commute_map_includeLeft_tmul_one (σ (E k q R i)) _).symm)
  rw [lift_comp_comul_leftLeg, ← torusFactor_tensor hχ hσ hπ] at main
  rw [first_comp_includeRight] at e₁
  rw [second_comp_includeRight] at e₂
  exact main.trans (congrArg₂ (· * ·) e₁ e₂).symm

/-- **`(1 ⊗ Δ) R = R₁₃ R₁₂`**, read in `R₂₁`: `L⁻` of a tensor product. -/
theorem lMinusOp_tensor :
    lMinusOp hχ (hσ.tensor hχ hπ) = (secondLeg k V W (Uq k q R)) (lMinusOp hχ hπ) * (firstLeg k V W
        (Uq k q R)) (lMinusOp hχ hσ) := by
  obtain ⟨N₁, -, h₁⟩ := exists_isLegNilpotent hC hq σ
  obtain ⟨N₂, -, h₂⟩ := exists_isLegNilpotent hC hq π
  have hN₁ := (h₁.map (T' := Module.End k (V ⊗[k] W) ⊗[k] Uq k q R) (firstLeg k V W (Uq k q
      R))).mono (le_max_left N₁ N₂)
  have hN₂ := (h₂.map (T' := Module.End k (V ⊗[k] W) ⊗[k] Uq k q R) (secondLeg k V W (Uq k q
      R))).mono (le_max_right N₁ N₂)
  have hD := ((isLegDiagonal_torusFactor hχ hσ).symm (commute_leftLeg σ)).map (T' := Module.End k
      (V ⊗[k] W) ⊗[k] Uq k q R) (firstLeg k V W (Uq k q R))
  rw [first_comp_includeRight] at hN₁ hD
  rw [second_comp_includeRight] at hN₂
  have hDD : torusFactor hχ (hσ.tensor hχ hπ) =
      (secondLeg k V W (Uq k q R)) (torusFactor hχ hπ) * (firstLeg k V W (Uq k q R)) (torusFactor
          hχ hσ) := by
    refine legEval_injective (TensorProduct.ext ?_)
    refine (hσ.isInternal hχ).tensor_ext (N := Uq k q R →ₗ[k] (V ⊗[k] W) ⊗[k] Uq k q R)
      (hπ.isInternal hχ) fun x y v hv w hw => ?_
    refine LinearMap.ext fun u => ?_
    simp only [Hopf.firstLeg, Hopf.secondLeg, map_mul, Module.End.mul_apply,
        TensorProduct.mk_apply, LinearMap.compr₂ₛₗ_apply, torusFactor,
      legEval_torusElement hχ (hσ.tensor hχ hπ) _ (tmul_mem_torusWeightSpace hχ hv hw),
      legEval_map_includeRight, legEval_torusElement hχ hπ _ hw, LinearMap.rTensor_tmul,
      legEval_map_includeLeft, legEval_torusElement hχ hσ _ hv, LinearMap.flip_apply]
    rw [add_comm, ← K_mul_K, mul_assoc]
  have e₁ := map_legRMatrix hC hq (fun x y => (commute_leftLeg σ y x).symm) h₁
    (D := torusFactor hχ hσ) (T' := Module.End k (V ⊗[k] W) ⊗[k] Uq k q R) (firstLeg k V W (Uq k q
        R))
  have e₂ := map_legRMatrix hC hq (fun x y => (commute_leftLeg π y x).symm) h₂
    (D := torusFactor hχ hπ) (T' := Module.End k (V ⊗[k] W) ⊗[k] Uq k q R) (secondLeg k V W (Uq k q
        R))
  have main := legRMatrix_comul_snd hC hq
    (fun x y => by
      rw [← first_comp_includeRight]
      exact ((commute_leftLeg σ y x).symm).map (firstLeg k V W (Uq k q R)))
    (fun x y => by
      rw [← second_comp_includeRight]
      exact ((commute_leftLeg π y x).symm).map (secondLeg k V W (Uq k q R)))
    commute_first_second_leftLeg hN₁ hN₂ (D₁₃ := (secondLeg k V W (Uq k q R)) (torusFactor hχ hπ))
        hD
    (fun i => commute_map_includeRight_tmul_one _ (π (F k q R i)))
  rw [lift_comp_comul_leftLeg, ← hDD] at main
  rw [first_comp_includeRight] at e₁
  rw [second_comp_includeRight] at e₂
  exact main.trans (congrArg₂ (· * ·) e₂ e₁).symm

end tensor

section comul

omit [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k W] in
/-- The two legs in `U ⊗ U` commute. -/
private theorem commute_leg₁₂_leg₁₃ (x y : Uq k q R) :
    Commute ((legOneTwo k W (Uq k q R)).comp Algebra.TensorProduct.includeRight x)
      ((legOneThree k W (Uq k q R)).comp Algebra.TensorProduct.includeRight y) := by
  simp [commute_iff_eq, Algebra.TensorProduct.includeRight_apply]

omit [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k W] in
/-- The sum of the two legs in `U ⊗ U` is the coproduct of the right leg. -/
private theorem lift_comp_comul_right :
    (Algebra.TensorProduct.lift ((legOneTwo k W (Uq k q R)).comp Algebra.TensorProduct.includeRight)
        ((legOneThree k W (Uq k q R)).comp Algebra.TensorProduct.includeRight)
            commute_leg₁₂_leg₁₃).comp
        (comul k q R) =
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
        (Bialgebra.comulAlgHom k (Uq k q R))).comp Algebra.TensorProduct.includeRight := by
  refine AlgHom.ext fun u => ?_
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Bialgebra.comulAlgHom_apply]
  rw [show Coalgebra.comul (R := k) u = comul k q R u from rfl]
  induction comul k q R u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | tmul a b => simp [Algebra.TensorProduct.includeRight_apply]

omit [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k W] in
/-- The map `1 ⊗ g` fixes the left leg. -/
private theorem map_comp_leftLeg (g : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R) :
    (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) g).comp (leftLeg π) =
      (legOneTwo k W (Uq k q R)).comp (leftLeg π) :=
  AlgHom.ext fun u => by simp [Algebra.TensorProduct.one_def]

include hC hq

/-- **`(1 ⊗ Δ) R = R₁₃ R₁₂`** for `L⁺`. -/
theorem comul_lPlusOp :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
        (Bialgebra.comulAlgHom k (Uq k q R)) (lPlusOp hχ hπ) =
      (legOneThree k W (Uq k q R)) (lPlusOp hχ hπ) * (legOneTwo k W (Uq k q R)) (lPlusOp hχ hπ) :=
          by
  obtain ⟨N, h, -⟩ := exists_isLegNilpotent hC hq π
  have hN := h.map (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R)) (legOneThree k W (Uq k q R))
  rw [map_comp_leftLeg Algebra.TensorProduct.includeRight] at hN
  have hc := commute_leftLeg π
  have h₁₃ : ∀ x y, Commute ((legOneTwo k W (Uq k q R)).comp (leftLeg π) x)
      ((legOneThree k W (Uq k q R)).comp Algebra.TensorProduct.includeRight y) := fun x y => by
    rw [← map_comp_leftLeg Algebra.TensorProduct.includeRight]
    exact (hc x y).map (legOneThree k W (Uq k q R))
  have main := legRMatrix_comul_snd hC hq (fun x y => (hc x y).map (legOneTwo k W (Uq k q R))) h₁₃
    commute_leg₁₂_leg₁₃ (h.map (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R)) (legOneTwo k W
        (Uq k q R))) hN
    (D₁₃ := (legOneThree k W (Uq k q R)) (torusFactor hχ hπ))
    ((isLegDiagonal_torusFactor hχ hπ).map
      (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R)) (legOneTwo k W (Uq k q R)))
    (fun i => commute_map_includeLeft_one_tmul _ _)
  have e₁ := map_legRMatrix hC hq hc h (D := torusFactor hχ hπ)
    (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R)) (legOneTwo k W (Uq k q R))
  have e₂ := map_legRMatrix hC hq hc h (D := torusFactor hχ hπ)
    (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R)) (legOneThree k W (Uq k q R))
  have e₀ := map_legRMatrix hC hq hc h (D := torusFactor hχ hπ)
    (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R))
    (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
      (Bialgebra.comulAlgHom k (Uq k q R)))
  have hDD : Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
      (Bialgebra.comulAlgHom k (Uq k q R)) (torusFactor hχ hπ) =
        (legOneThree k W (Uq k q R)) (torusFactor hχ hπ) * (legOneTwo k W (Uq k q R)) (torusFactor
            hχ hπ) := by
    simp [torusFactor, map_torusElement, torusElement_mul, comul_apply]
  rw [map_comp_leftLeg Algebra.TensorProduct.includeRight] at e₂
  rw [map_comp_leftLeg (Bialgebra.comulAlgHom k (Uq k q R)), ← lift_comp_comul_right,
    hDD] at e₀
  exact e₀.trans (main.trans (congrArg₂ (· * ·) e₂ e₁).symm)

/-- **`(Δ ⊗ 1) R = R₁₃ R₂₃`** for `L⁻`. -/
theorem comul_lMinusOp :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
        (Bialgebra.comulAlgHom k (Uq k q R)) (lMinusOp hχ hπ) =
      (legOneTwo k W (Uq k q R)) (lMinusOp hχ hπ) * (legOneThree k W (Uq k q R)) (lMinusOp hχ hπ)
          := by
  obtain ⟨N, -, h⟩ := exists_isLegNilpotent hC hq π
  have hN := h.map (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R)) (legOneThree k W (Uq k q R))
  rw [map_comp_leftLeg Algebra.TensorProduct.includeRight] at hN
  have hc := fun x y => (commute_leftLeg π y x).symm
  have h₂₃ : ∀ x y, Commute ((legOneThree k W (Uq k q R)).comp Algebra.TensorProduct.includeRight x)
      ((legOneTwo k W (Uq k q R)).comp (leftLeg π) y) := fun x y => by
    rw [← map_comp_leftLeg Algebra.TensorProduct.includeRight]
    exact (hc x y).map (legOneThree k W (Uq k q R))
  have hD := ((isLegDiagonal_torusFactor hχ hπ).symm (commute_leftLeg π)).map
    (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R)) (legOneThree k W (Uq k q R))
  rw [map_comp_leftLeg Algebra.TensorProduct.includeRight] at hD
  have main := legRMatrix_comul_fst hC hq (commute_leg₁₂_leg₁₃ (W := W))
    (ψ₃ := (legOneTwo k W (Uq k q R)).comp (leftLeg π)) (fun x y => (hc x y).map (legOneTwo k W (Uq
        k q R)))
    h₂₃ (h.map (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R)) (legOneTwo k W (Uq k q R))) hN
    (D₁₃ := (legOneTwo k W (Uq k q R)) (torusFactor hχ hπ)) hD (fun i =>
        commute_map_includeRight_one_tmul _ _)
  have e₁ := map_legRMatrix hC hq hc h (D := torusFactor hχ hπ)
    (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R)) (legOneTwo k W (Uq k q R))
  have e₂ := map_legRMatrix hC hq hc h (D := torusFactor hχ hπ)
    (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R)) (legOneThree k W (Uq k q R))
  have e₀ := map_legRMatrix hC hq hc h (D := torusFactor hχ hπ)
    (T' := Module.End k W ⊗[k] (Uq k q R ⊗[k] Uq k q R))
    (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
      (Bialgebra.comulAlgHom k (Uq k q R)))
  have hDD : Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
      (Bialgebra.comulAlgHom k (Uq k q R)) (torusFactor hχ hπ) =
        (legOneTwo k W (Uq k q R)) (torusFactor hχ hπ) * (legOneThree k W (Uq k q R)) (torusFactor
            hχ hπ) := by
    simp [torusFactor, map_torusElement, torusElement_mul, comul_apply]
  rw [map_comp_leftLeg Algebra.TensorProduct.includeRight] at e₂
  rw [map_comp_leftLeg (Bialgebra.comulAlgHom k (Uq k q R)), ← lift_comp_comul_right,
    hDD] at e₀
  exact e₀.trans (main.trans (congrArg₂ (· * ·) e₁ e₂).symm)

end comul

section act

include hC hq

/-- The two L-operators give the same operator on the tensor product of two modules. -/
theorem lPlusOp_act_eq_conj_lMinusOp_act :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) π (lPlusOp hχ hσ)) =
      (TensorProduct.comm k W V).conj (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) σ (lMinusOp hχ hπ))) := by
  obtain ⟨N₁, h₁, -⟩ := exists_isLegNilpotent hC hq σ
  obtain ⟨N₂, -, h₂⟩ := exists_isLegNilpotent hC hq π
  let A : Module.End k V ⊗[k] Uq k q R →ₐ[k] Module.End k (V ⊗[k] W) :=
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) π)
  let B : Module.End k W ⊗[k] Uq k q R →ₐ[k] Module.End k (V ⊗[k] W) :=
    (((TensorProduct.comm k W V).conjAlgEquiv k).toAlgHom).comp
      ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) σ))
  change A (lPlusOp hχ hσ) = B (lMinusOp hχ hπ)
  rw [lPlusOp, lMinusOp, map_legRMatrix hC hq (commute_leftLeg σ) h₁,
    map_legRMatrix hC hq (fun x y => (commute_leftLeg π y x).symm) h₂]
  congr 1
  · exact AlgHom.ext fun u => TensorProduct.ext' fun v w => by
      simp [A, B, Algebra.TensorProduct.includeRight_apply, Module.endTensorEndAlgHom_apply]
  · exact AlgHom.ext fun u => TensorProduct.ext' fun v w => by
      simp [A, B, Algebra.TensorProduct.includeRight_apply, Module.endTensorEndAlgHom_apply]
  · refine (hσ.isInternal hχ).tensor_ext (hπ.isInternal hχ) fun x y v hv w hw => ?_
    simp [A, B, torusFactor, endTensor_map_torusElement hχ hσ π _ hv,
      endTensor_map_torusElement hχ hπ σ _ hw, K_apply_of_mem hv, K_apply_of_mem hw,
      hχ.symm x y]

end act

end Uq

end QuantumGroup
