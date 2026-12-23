import Canon.Other.Proofs.Lemmas.FiniteType.TopologicallyFreeBraiding

/-!
# Comparisons of the actions in legs on iterated tensor products

Reassociating, permuting and removing a unit factor carry the action of a series on a tensor product
of three modules to the action of its image under a map of legs on another tensor product.

## Main results

* `Canon.FiniteType.BraidedPair.quadAction_comparisons`: the five maps of the pentagon.
* `Canon.FiniteType.BraidedPair.tripleAction_permute`: transpositions and cyclic permutations.
* `Canon.FiniteType.BraidedPair.actSeries_tripleAction_unit`: the three counits.
-/

open scoped TensorProduct
open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.BraidedPair

open Canon.FiniteType.EnvelopingPower Canon.FiniteType.TopologicallyFreeModule
open LinearSeries (ser ser_mul const_comp_const const_comp_const_assoc const_whisker)

universe u

-- the actions on fourfold tensor products need a deeper search for instances
set_option maxSynthPendingDepth 2

section Legs

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g] {n m : ℕ}

theorem actSeries_intertwine_threefold {A₁ A₂ A₃ B : Type*} [AddCommGroup A₁] [Module k A₁]
    [AddCommGroup A₂] [Module k A₂] [AddCommGroup A₃] [Module k A₃] [AddCommGroup B] [Module k B]
    (a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k ((A₁ ⊗[k] A₂) ⊗[k] A₃)))
    (b : EnvelopingPower k g m →ₐ[k] PowerSeries (Module.End k B)) (f : Fin n → Option (Fin m))
    (φ : (A₁ ⊗[k] A₂) ⊗[k] A₃ →ₗ[k] B)
    (h : ∀ i x N a₁ a₂ a₃,
      φ (PowerSeries.coeff N (a (legFibre f i x)) ((a₁ ⊗ₜ a₂) ⊗ₜ a₃)) =
        PowerSeries.coeff N (b (leg i x)) (φ ((a₁ ⊗ₜ a₂) ⊗ₜ a₃)))
    (u : PowerSeries (EnvelopingPower k g m)) :
    LinearSeries.comp (actSeries a (legMapSeries f u)) (LinearSeries.const φ) =
      LinearSeries.comp (LinearSeries.const φ) (actSeries b u) :=
  actSeries_intertwine_const (a := a.comp (legMap f)) φ (fun i x N ↦ LinearMap.congr_fun
    (TensorProduct.ext_threefold (g := φ ∘ₗ ser ((a.comp (legMap f)) (leg i x)) N)
      (h := ser (b (leg i x)) N ∘ₗ φ) fun a₁ a₂ a₃ ↦ by
      simpa [legMap, ser] using h i x N a₁ a₂ a₃)) u

theorem actSeries_intertwine_fourfold {A₁ A₂ A₃ A₄ B : Type*} [AddCommGroup A₁] [Module k A₁]
    [AddCommGroup A₂] [Module k A₂] [AddCommGroup A₃] [Module k A₃] [AddCommGroup A₄]
    [Module k A₄] [AddCommGroup B] [Module k B]
    (a : EnvelopingPower k g n →ₐ[k]
      PowerSeries (Module.End k (((A₁ ⊗[k] A₂) ⊗[k] A₃) ⊗[k] A₄)))
    (b : EnvelopingPower k g m →ₐ[k] PowerSeries (Module.End k B)) (f : Fin n → Option (Fin m))
    (φ : ((A₁ ⊗[k] A₂) ⊗[k] A₃) ⊗[k] A₄ →ₗ[k] B)
    (h : ∀ i x N a₁ a₂ a₃ a₄,
      φ (PowerSeries.coeff N (a (legFibre f i x)) (((a₁ ⊗ₜ a₂) ⊗ₜ a₃) ⊗ₜ a₄)) =
        PowerSeries.coeff N (b (leg i x)) (φ (((a₁ ⊗ₜ a₂) ⊗ₜ a₃) ⊗ₜ a₄)))
    (u : PowerSeries (EnvelopingPower k g m)) :
    LinearSeries.comp (actSeries a (legMapSeries f u)) (LinearSeries.const φ) =
      LinearSeries.comp (LinearSeries.const φ) (actSeries b u) :=
  actSeries_intertwine_const (a := a.comp (legMap f)) φ (fun i x N ↦ LinearMap.congr_fun
    (TensorProduct.ext_fourfold (g := φ ∘ₗ ser ((a.comp (legMap f)) (leg i x)) N)
      (h := ser (b (leg i x)) N ∘ₗ φ) fun a₁ a₂ a₃ a₄ ↦ by
      simpa [legMap, ser] using h i x N a₁ a₂ a₃ a₄)) u

end Legs

section Modules

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  (W X Y Z : TopologicallyFreeModule k g)

theorem actionSeries_tensor_tmul (x : g) (N : ℕ) (a : X.space) (b : Y.space) :
    (tensor X Y).actionSeries x N (a ⊗ₜ[k] b) =
      X.actionSeries x N a ⊗ₜ b + a ⊗ₜ Y.actionSeries x N b :=
  LinearMap.congr_fun (congrFun (actionSeries_tensor X Y x) N) (a ⊗ₜ b)

theorem pairAction_leg_tmul (x : g) (N : ℕ) (a : X.space) (b : Y.space) :
    PowerSeries.coeff N (pairAction X Y (leg 0 x)) (a ⊗ₜ[k] b) = X.actionSeries x N a ⊗ₜ b ∧
      PowerSeries.coeff N (pairAction X Y (leg 1 x)) (a ⊗ₜ[k] b) = a ⊗ₜ Y.actionSeries x N b :=
  ⟨LinearMap.congr_fun (congrFun (ser_pairAction_leg X Y x).1 N) _,
    LinearMap.congr_fun (congrFun (ser_pairAction_leg X Y x).2 N) _⟩

theorem tripleAction_leg_tmul (x : g) (N : ℕ) (a : X.space) (b : Y.space) (c : Z.space) :
    PowerSeries.coeff N (tripleAction X Y Z (leg 0 x)) ((a ⊗ₜ[k] b) ⊗ₜ[k] c) =
        (X.actionSeries x N a ⊗ₜ b) ⊗ₜ c ∧
      PowerSeries.coeff N (tripleAction X Y Z (leg 1 x)) ((a ⊗ₜ[k] b) ⊗ₜ[k] c) =
        (a ⊗ₜ Y.actionSeries x N b) ⊗ₜ c ∧
      PowerSeries.coeff N (tripleAction X Y Z (leg 2 x)) ((a ⊗ₜ[k] b) ⊗ₜ[k] c) =
        (a ⊗ₜ b) ⊗ₜ Z.actionSeries x N c :=
  ⟨LinearMap.congr_fun (congrFun (tripleAction_leg X Y Z x).1 N) _,
    LinearMap.congr_fun (congrFun (tripleAction_leg X Y Z x).2.1 N) _,
    LinearMap.congr_fun (congrFun (tripleAction_leg X Y Z x).2.2 N) _⟩

/-- The four legs of the action on `(((U ⊗ V) ⊗ W) ⊗ S)[[ℏ]]`. -/
def quadLegs : Fin 4 → g →ₗ⁅k⁆
    PowerSeries (Module.End k (((W.space ⊗[k] X.space) ⊗[k] Y.space) ⊗[k] Z.space)) :=
  Fin.lastCases
    ((PowerSeries.mapAlgHom
      (Module.End.lTensorAlgHom k Z.space
        ((W.space ⊗[k] X.space) ⊗[k] Y.space))).toLieHom.comp Z.action)
    fun i ↦ (AlgHom.toLieHom ((PowerSeries.mapAlgHom
      (Module.End.rTensorAlgHom k ((W.space ⊗[k] X.space) ⊗[k] Y.space) Z.space)).comp
        (tripleAction W X Y))).comp (leg i)

/-- The action of `U(g)^{⊗4}` on `(((U ⊗ V) ⊗ W) ⊗ S)[[ℏ]]`, a leg on each factor. -/
def quadAction : EnvelopingPower k g 4 →ₐ[k]
    PowerSeries (Module.End k (((W.space ⊗[k] X.space) ⊗[k] Y.space) ⊗[k] Z.space)) :=
  lift (quadLegs W X Y Z) fun i j h x y ↦ by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl h
      | cast j =>
        simp only [quadLegs, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact (commute_rTensor_lTensor _ _).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [quadLegs, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact commute_rTensor_lTensor _ _
      | cast j =>
        simp only [quadLegs, Fin.lastCases_castSucc]
        exact (commute_leg (k := k) (fun e ↦ h (congrArg Fin.castSucc e)) x y).map
          ((PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k
            ((W.space ⊗[k] X.space) ⊗[k] Y.space) Z.space)).comp (tripleAction W X Y))

theorem quadAction_leg_tmul (x : g) (N : ℕ) (a : W.space) (b : X.space) (c : Y.space)
    (d : Z.space) :
    PowerSeries.coeff N (quadAction W X Y Z (leg 0 x)) (((a ⊗ₜ[k] b) ⊗ₜ[k] c) ⊗ₜ[k] d) =
        ((W.actionSeries x N a ⊗ₜ b) ⊗ₜ c) ⊗ₜ d ∧
      PowerSeries.coeff N (quadAction W X Y Z (leg 1 x)) (((a ⊗ₜ[k] b) ⊗ₜ[k] c) ⊗ₜ[k] d) =
        ((a ⊗ₜ X.actionSeries x N b) ⊗ₜ c) ⊗ₜ d ∧
      PowerSeries.coeff N (quadAction W X Y Z (leg 2 x)) (((a ⊗ₜ[k] b) ⊗ₜ[k] c) ⊗ₜ[k] d) =
        ((a ⊗ₜ b) ⊗ₜ Y.actionSeries x N c) ⊗ₜ d ∧
      PowerSeries.coeff N (quadAction W X Y Z (leg 3 x)) (((a ⊗ₜ[k] b) ⊗ₜ[k] c) ⊗ₜ[k] d) =
        ((a ⊗ₜ b) ⊗ₜ c) ⊗ₜ Z.actionSeries x N d := by
  rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
    show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
    show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl, show (3 : Fin 4) = Fin.last 3 from rfl]
  simp only [quadAction, lift_leg, quadLegs, Fin.lastCases_last, Fin.lastCases_castSucc,
    LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply,
    PowerSeries.coeff_map]
  obtain ⟨h₀, h₁, h₂⟩ := tripleAction_leg_tmul W X Y x N a b c
  exact ⟨congrArg (· ⊗ₜ[k] d) h₀, congrArg (· ⊗ₜ[k] d) h₁, congrArg (· ⊗ₜ[k] d) h₂, rfl⟩

/-- The five comparisons of actions in the pentagon. -/
theorem quadAction_comparisons (u : PowerSeries (EnvelopingPower k g 3)) :
    (fun N ↦ (actSeries (tripleAction W X Y) u N).rTensor Z.space) =
      actSeries (quadAction W X Y Z) (legMapSeries ![some 0, some 1, some 2, none] u) ∧
    LinearSeries.comp
        (actSeries (quadAction W X Y Z) (legMapSeries ![some 0, some 1, some 1, some 2] u))
        (LinearSeries.const
          ((TensorProduct.assoc k W.space X.space Y.space).toLinearMap.rTensor Z.space)) =
      LinearSeries.comp (LinearSeries.const
          ((TensorProduct.assoc k W.space X.space Y.space).toLinearMap.rTensor Z.space))
        (actSeries (B := Module.End k ((W.space ⊗[k] (X.space ⊗[k] Y.space)) ⊗[k] Z.space))
          (tripleAction W (tensor X Y) Z) u) ∧
    LinearSeries.comp
        (actSeries (quadAction W X Y Z) (legMapSeries ![none, some 0, some 1, some 2] u))
        (LinearSeries.const ((TensorProduct.assoc k W.space (X.space ⊗[k] Y.space)
          Z.space).toLinearMap ∘ₗ
            (TensorProduct.assoc k W.space X.space Y.space).toLinearMap.rTensor Z.space)) =
      LinearSeries.comp (LinearSeries.const ((TensorProduct.assoc k W.space (X.space ⊗[k] Y.space)
          Z.space).toLinearMap ∘ₗ
            (TensorProduct.assoc k W.space X.space Y.space).toLinearMap.rTensor Z.space))
        (fun N ↦ (actSeries (tripleAction X Y Z) u N).lTensor W.space) ∧
    actSeries (tripleAction (tensor W X) Y Z) u =
      actSeries (quadAction W X Y Z) (legMapSeries ![some 0, some 0, some 1, some 2] u) ∧
    LinearSeries.comp
        (actSeries (quadAction W X Y Z) (legMapSeries ![some 0, some 1, some 2, some 2] u))
        (LinearSeries.const
          (TensorProduct.assoc k (W.space ⊗[k] X.space) Y.space Z.space).toLinearMap) =
      LinearSeries.comp (LinearSeries.const
          (TensorProduct.assoc k (W.space ⊗[k] X.space) Y.space Z.space).toLinearMap)
        (actSeries (B := Module.End k ((W.space ⊗[k] X.space) ⊗[k] (Y.space ⊗[k] Z.space)))
          (tripleAction W X (tensor Y Z)) u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k
        ((W.space ⊗[k] X.space) ⊗[k] Y.space) Z.space)).comp (tripleAction W X Y) =
        (quadAction W X Y Z).comp (legMap ![some 0, some 1, some 2, none]) :=
      algHom_ext (n := 3) (B := PowerSeries
          (Module.End k (((W.space ⊗[k] X.space) ⊗[k] Y.space) ⊗[k] Z.space))) fun i x ↦ by
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        have hi : ∀ j : Fin 3, quadAction W X Y Z (leg j.castSucc x) =
            PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k _ Z.space)
              (tripleAction W X Y (leg j x)) := fun j ↦ by
          simp [quadAction, quadLegs, Fin.lastCases_castSucc]
        rw [← hi]
        fin_cases i <;> simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four]
    rw [legMapSeries, ← actSeries_legMap, ← h]
    exact funext fun N ↦ (actSeries_mapAlgHom (tripleAction W X Y)
      (Module.End.rTensorAlgHom k ((W.space ⊗[k] X.space) ⊗[k] Y.space) Z.space) u N).symm
  · refine actSeries_intertwine_fourfold _ _ _ _ (fun i x N a b c d ↦ ?_) u
    obtain ⟨h₀, h₁, h₂⟩ := tripleAction_leg_tmul W (tensor X Y) Z x N a (b ⊗ₜ[k] c) d
    rw [actionSeries_tensor_tmul] at h₁
    fin_cases i
    · refine Eq.trans ?_ h₀.symm
      simp [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four, quadAction_leg_tmul]
      rfl
    · refine Eq.trans (b := (a ⊗ₜ[k] (X.actionSeries x N b ⊗ₜ c + b ⊗ₜ Y.actionSeries x N c))
        ⊗ₜ[k] d) ?_ h₁.symm
      simp [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four, quadAction_leg_tmul,
        TensorProduct.tmul_add, TensorProduct.add_tmul]
    · refine Eq.trans ?_ h₂.symm
      simp [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four, quadAction_leg_tmul]
      rfl
  · rw [show (fun N ↦ (actSeries (tripleAction X Y Z) u N).lTensor W.space) =
        actSeries ((PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k
          ((X.space ⊗[k] Y.space) ⊗[k] Z.space) W.space)).comp (tripleAction X Y Z)) u from
      funext fun N ↦ (actSeries_mapAlgHom (tripleAction X Y Z) (Module.End.lTensorAlgHom k
        ((X.space ⊗[k] Y.space) ⊗[k] Z.space) W.space) u N).symm]
    refine actSeries_intertwine_fourfold _ _ _ _ (fun i x N a b c d ↦ ?_) u
    fin_cases i <;>
      simp [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four, tripleAction_leg_tmul,
        quadAction_leg_tmul, PowerSeries.mapAlgHom_apply, TensorProduct.liftAux_tmul]
  · rw [legMapSeries, ← actSeries_legMap]
    refine congrArg (actSeries · u) (algHom_ext (n := 3) fun i x ↦ PowerSeries.ext fun N ↦
      TensorProduct.ext_fourfold fun a b c d ↦ ?_)
    obtain ⟨h₀, h₁, h₂⟩ := tripleAction_leg_tmul (tensor W X) Y Z x N (a ⊗ₜ[k] b) c d
    rw [actionSeries_tensor_tmul] at h₀
    fin_cases i
    · refine h₀.trans (Eq.trans (b := ((W.actionSeries x N a ⊗ₜ[k] b +
        a ⊗ₜ[k] X.actionSeries x N b) ⊗ₜ[k] c) ⊗ₜ[k] d) rfl ?_)
      change _ = PowerSeries.coeff N (quadAction W X Y Z
        (legMap ![some 0, some 0, some 1, some 2] (leg 0 x))) _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four, quadAction_leg_tmul,
        TensorProduct.add_tmul]
    · refine h₁.trans ?_
      change _ = PowerSeries.coeff N (quadAction W X Y Z
        (legMap ![some 0, some 0, some 1, some 2] (leg 1 x))) _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four, quadAction_leg_tmul]
      rfl
    · refine h₂.trans ?_
      change _ = PowerSeries.coeff N (quadAction W X Y Z
        (legMap ![some 0, some 0, some 1, some 2] (leg 2 x))) _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_four, quadAction_leg_tmul]
      rfl
  · refine actSeries_intertwine_fourfold _ _ _ _ (fun i x N a b c d ↦ ?_) u
    obtain ⟨h₀, h₁, h₂⟩ := tripleAction_leg_tmul W X (tensor Y Z) x N a b (c ⊗ₜ[k] d)
    rw [actionSeries_tensor_tmul] at h₂
    fin_cases i
    · refine Eq.trans ?_ h₀.symm
      simp [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four, quadAction_leg_tmul]
      rfl
    · refine Eq.trans ?_ h₁.symm
      simp [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four, quadAction_leg_tmul]
      rfl
    · refine Eq.trans (b := (a ⊗ₜ[k] b) ⊗ₜ[k] (Y.actionSeries x N c ⊗ₜ[k] d +
        c ⊗ₜ[k] Z.actionSeries x N d)) ?_ h₂.symm
      simp [legFibre_apply, Finset.sum_filter, Fin.sum_univ_four, quadAction_leg_tmul,
        TensorProduct.tmul_add]

theorem tripleAction_permute (u : PowerSeries (EnvelopingPower k g 3)) :
    LinearSeries.comp (actSeries (tripleAction X Y Z) (legMapSeries ![some 1, some 0, some 2] u))
        (LinearSeries.const
          ((TensorProduct.comm k X.space Y.space).toLinearMap.rTensor Z.space)) =
      LinearSeries.comp (LinearSeries.const
          ((TensorProduct.comm k X.space Y.space).toLinearMap.rTensor Z.space))
        (actSeries (tripleAction Y X Z) u) ∧
    LinearSeries.comp (actSeries (tripleAction X Y Z) (legMapSeries ![some 0, some 2, some 1] u))
        (LinearSeries.const (moveLast X Y Z)) =
      LinearSeries.comp (LinearSeries.const (moveLast X Y Z))
        (actSeries (tripleAction X Z Y) u) ∧
    LinearSeries.comp (actSeries (tripleAction X Y Z) (legMapSeries ![some 2, some 0, some 1] u))
        (LinearSeries.const
          ((TensorProduct.comm k X.space (Y.space ⊗[k] Z.space)).toLinearMap ∘ₗ
            (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap)) =
      LinearSeries.comp (LinearSeries.const
          ((TensorProduct.comm k X.space (Y.space ⊗[k] Z.space)).toLinearMap ∘ₗ
            (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap))
        (actSeries (tripleAction Y Z X) u) ∧
    LinearSeries.comp (actSeries (tripleAction X Y Z) (legMapSeries ![some 1, some 2, some 0] u))
        (LinearSeries.const
          ((TensorProduct.assoc k Z.space X.space Y.space).symm.toLinearMap ∘ₗ
            (TensorProduct.comm k (X.space ⊗[k] Y.space) Z.space).toLinearMap)) =
      LinearSeries.comp (LinearSeries.const
          ((TensorProduct.assoc k Z.space X.space Y.space).symm.toLinearMap ∘ₗ
            (TensorProduct.comm k (X.space ⊗[k] Y.space) Z.space).toLinearMap))
        (actSeries (tripleAction Z X Y) u) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine actSeries_intertwine_threefold _ _ _ _ (fun i x N a b c ↦ ?_) u <;>
    fin_cases i <;>
    simp [legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, tripleAction_leg_tmul, moveLast]

theorem actionSeries_tensor_tensor_eq (x : g) :
    (tensor (tensor X Y) Z).actionSeries x =
      actSeries (B := Module.End k ((X.space ⊗[k] Y.space) ⊗[k] Z.space)) (tripleAction X Y Z)
        (PowerSeries.C (∑ i, leg i x)) := by
  rw [actionSeries_tensor_eq (tensor X Y) Z x]
  refine (pairAction_tensor_left X Y Z _).trans (congrArg (actSeries _) ?_)
  rw [PowerSeries.map_C]
  refine congrArg _ ?_
  simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_two]

/-- The action of an invertible invariant series in three legs on a triple tensor product. -/
def tripleIso (Φ : (PowerSeries (EnvelopingPower k g 3))ˣ) (h : IsInvariantSeries Φ.val) :
    tensor (tensor X Y) Z ≅ tensor (tensor X Y) Z :=
  invariantIso _ (tripleAction X Y Z) (actionSeries_tensor_tensor_eq X Y Z) Φ h

variable {X Y Z} {X' Y' Z' : TopologicallyFreeModule k g}

theorem tripleAction_natural (u : PowerSeries (EnvelopingPower k g 3)) :
    (∀ f : X ⟶ X', LinearSeries.comp (actSeries (tripleAction X Y Z) u)
        (fun N ↦ ((f.series N).rTensor Y.space).rTensor Z.space) =
      LinearSeries.comp (fun N ↦ ((f.series N).rTensor Y.space).rTensor Z.space)
        (actSeries (tripleAction X' Y Z) u)) ∧
    (∀ f : Y ⟶ Y', LinearSeries.comp (actSeries (tripleAction X Y Z) u)
        (fun N ↦ ((f.series N).lTensor X.space).rTensor Z.space) =
      LinearSeries.comp (fun N ↦ ((f.series N).lTensor X.space).rTensor Z.space)
        (actSeries (tripleAction X Y' Z) u)) ∧
    ∀ f : Z ⟶ Z', LinearSeries.comp (actSeries (tripleAction X Y Z) u)
        (fun N ↦ (f.series N).lTensor (X.space ⊗[k] Y.space)) =
      LinearSeries.comp (fun N ↦ (f.series N).lTensor (X.space ⊗[k] Y.space))
        (actSeries (tripleAction X Y Z') u) := by
  refine ⟨fun f ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩ <;>
    refine actSeries_intertwine _ (fun i x ↦ ?_) u <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, (tripleAction_leg _ _ _ x).1,
      (tripleAction_leg _ _ _ x).2.1, (tripleAction_leg _ _ _ x).2.2, LinearSeries.comp_rTensor,
      LinearSeries.comp_lTensor, LinearSeries.comp_lTensor_rTensor,
      show LinearSeries.comp (_ : ℕ → _) f.series = _ from f.comm x]

variable (X Y)

/-- The three counits of a series, read on tensor products with the unit. -/
theorem actSeries_tripleAction_unit (u : PowerSeries (EnvelopingPower k g 3)) :
    LinearSeries.comp (actSeries (tripleAction (unit k g) X Y) u)
        (LinearSeries.const ((TensorProduct.lid k X.space).toLinearMap.rTensor Y.space)) =
      LinearSeries.comp
        (LinearSeries.const ((TensorProduct.lid k X.space).toLinearMap.rTensor Y.space))
        (actSeries (pairAction X Y) (legMapSeries ![some 1, some 2] u)) ∧
    LinearSeries.comp (actSeries (tripleAction X (unit k g) Y) u)
        (LinearSeries.const ((TensorProduct.rid k X.space).toLinearMap.rTensor Y.space)) =
      LinearSeries.comp
        (LinearSeries.const ((TensorProduct.rid k X.space).toLinearMap.rTensor Y.space))
        (actSeries (pairAction X Y) (legMapSeries ![some 0, some 2] u)) ∧
    LinearSeries.comp (actSeries (tripleAction X Y (unit k g)) u)
        (LinearSeries.const (TensorProduct.rid k (X.space ⊗[k] Y.space)).toLinearMap) =
      LinearSeries.comp
        (LinearSeries.const (TensorProduct.rid k (X.space ⊗[k] Y.space)).toLinearMap)
        (actSeries (pairAction X Y) (legMapSeries ![some 0, some 1] u)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine actSeries_intertwine_const (b := (pairAction X Y).comp (legMap ![some 1, some 2]))
      ((TensorProduct.lid k X.space).toLinearMap.rTensor Y.space) (fun i x N ↦ LinearMap.congr_fun
      (f := ((TensorProduct.lid k X.space).toLinearMap.rTensor Y.space) ∘ₗ
        ser (tripleAction (unit k g) X Y (leg i x)) N)
      (g := ser (((pairAction X Y).comp (legMap ![some 1, some 2])) (leg i x)) N ∘ₗ
        ((TensorProduct.lid k X.space).toLinearMap.rTensor Y.space))
      (TensorProduct.ext_threefold fun (r : k) a b ↦ ?_)) u
    obtain ⟨h₀, h₁, h₂⟩ := tripleAction_leg_tmul (unit k g) X Y x N r a b
    rw [actionSeries_unit] at h₀
    fin_cases i
    · refine (congrArg ((TensorProduct.lid k X.space).toLinearMap.rTensor Y.space) h₀).trans ?_
      change ((0 : k) • a) ⊗ₜ[k] b = _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, ser]
    · refine (congrArg ((TensorProduct.lid k X.space).toLinearMap.rTensor Y.space) h₁).trans ?_
      change (r • X.actionSeries x N a) ⊗ₜ[k] b = _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, pairAction_leg_tmul, ser]
    · refine (congrArg ((TensorProduct.lid k X.space).toLinearMap.rTensor Y.space) h₂).trans ?_
      change (r • a) ⊗ₜ[k] Y.actionSeries x N b = _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, pairAction_leg_tmul, ser]
  · refine actSeries_intertwine_const (b := (pairAction X Y).comp (legMap ![some 0, some 2]))
      ((TensorProduct.rid k X.space).toLinearMap.rTensor Y.space) (fun i x N ↦ LinearMap.congr_fun
      (f := ((TensorProduct.rid k X.space).toLinearMap.rTensor Y.space) ∘ₗ
        ser (tripleAction X (unit k g) Y (leg i x)) N)
      (g := ser (((pairAction X Y).comp (legMap ![some 0, some 2])) (leg i x)) N ∘ₗ
        ((TensorProduct.rid k X.space).toLinearMap.rTensor Y.space))
      (TensorProduct.ext_threefold fun a (r : k) b ↦ ?_)) u
    obtain ⟨h₀, h₁, h₂⟩ := tripleAction_leg_tmul X (unit k g) Y x N a r b
    rw [actionSeries_unit] at h₁
    fin_cases i
    · refine (congrArg ((TensorProduct.rid k X.space).toLinearMap.rTensor Y.space) h₀).trans ?_
      change (r • X.actionSeries x N a) ⊗ₜ[k] b = _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, pairAction_leg_tmul, ser]
    · refine (congrArg ((TensorProduct.rid k X.space).toLinearMap.rTensor Y.space) h₁).trans ?_
      change ((0 : k) • a) ⊗ₜ[k] b = _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, ser]
    · refine (congrArg ((TensorProduct.rid k X.space).toLinearMap.rTensor Y.space) h₂).trans ?_
      change (r • a) ⊗ₜ[k] Y.actionSeries x N b = _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, pairAction_leg_tmul, ser]
  · refine actSeries_intertwine_const (b := (pairAction X Y).comp (legMap ![some 0, some 1]))
      (TensorProduct.rid k (X.space ⊗[k] Y.space)).toLinearMap (fun i x N ↦ LinearMap.congr_fun
      (f := (TensorProduct.rid k (X.space ⊗[k] Y.space)).toLinearMap ∘ₗ
        ser (tripleAction X Y (unit k g) (leg i x)) N)
      (g := ser (((pairAction X Y).comp (legMap ![some 0, some 1])) (leg i x)) N ∘ₗ
        (TensorProduct.rid k (X.space ⊗[k] Y.space)).toLinearMap)
      (TensorProduct.ext_threefold fun a b (r : k) ↦ ?_)) u
    obtain ⟨h₀, h₁, h₂⟩ := tripleAction_leg_tmul X Y (unit k g) x N a b r
    rw [actionSeries_unit] at h₂
    fin_cases i
    · refine (congrArg (TensorProduct.rid k (X.space ⊗[k] Y.space)) h₀).trans ?_
      change r • (X.actionSeries x N a ⊗ₜ[k] b) = _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, pairAction_leg_tmul, ser]
    · refine (congrArg (TensorProduct.rid k (X.space ⊗[k] Y.space)) h₁).trans ?_
      change r • (a ⊗ₜ[k] Y.actionSeries x N b) = _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, pairAction_leg_tmul, ser]
    · refine (congrArg (TensorProduct.rid k (X.space ⊗[k] Y.space)) h₂).trans ?_
      change (0 : k) • (a ⊗ₜ[k] b) = _
      simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, ser]

end Modules

end Canon.FiniteType.BraidedPair
