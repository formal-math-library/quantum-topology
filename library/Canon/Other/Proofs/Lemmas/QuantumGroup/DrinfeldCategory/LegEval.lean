import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalAction
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.LegCalculus
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.CasimirOperator

/-!
# Series in several legs acting on tensor products of weight representations

Homomorphisms out of a tensor power of an enveloping algebra that are intertwined on the legs are
intertwined on all series. The extended Lie algebra of a root datum acts in three and in four legs
on the bracketed tensor products of as many weight representations.

## Main definitions

* `Canon.WeightRepresentation.extendEval`: the action of one leg more.
* `Canon.WeightRepresentation.tripleEval`: the action of three legs.
* `Canon.WeightRepresentation.quadEval`: the action of four legs.

## Main results

* `Canon.WeightRepresentation.adicEval_legMapSeries_intertwine`
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxSynthPendingDepth 3

namespace Canon.WeightRepresentation

open FiniteType EnvelopingPower SerreAlgebra

attribute [local instance] endAlgebra endAlgebra_isScalarTower

universe u v w

section General

variable {k : Type*} [Field k] {g : Type*} [LieRing g] [LieAlgebra k g] {m n : ℕ}
  {M N : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [AddCommGroup N]
  [Module (PowerSeries k) N]

/-- Maps that intertwine the actions of the legs intertwine the actions of all elements. -/
theorem intertwine_of_legs {ρ : EnvelopingPower k g n →ₐ[k] Module.End (PowerSeries k) M}
    {ρ' : EnvelopingPower k g n →ₐ[k] Module.End (PowerSeries k) N}
    {f : M →ₗ[PowerSeries k] N} (h : ∀ i x, f ∘ₗ ρ (leg i x) = ρ' (leg i x) ∘ₗ f)
    (a : EnvelopingPower k g n) : f ∘ₗ ρ a = ρ' a ∘ₗ f :=
  (BraidedPair.adjoin_leg (k := k) (g := g) (n := n)).ge.trans
    (Algebra.adjoin_le (by rintro _ ⟨⟨i, x⟩, rfl⟩; exact h i x) :
      _ ≤ intertwiner f ρ ρ') (Algebra.mem_top (x := a))

/-- The action of one leg more on a tensor product. -/
def extendEval (ρ : EnvelopingPower k g n →ₐ[k] Module.End (PowerSeries k) M)
    (σ : g →ₗ⁅k⁆ Module.End (PowerSeries k) N) :
    EnvelopingPower k g (n + 1) →ₐ[k] Module.End (PowerSeries k) (M ⊗[PowerSeries k] N) :=
  EnvelopingPower.lift
    (Fin.snoc (fun i => rightFactor.toLieHom.comp (ρ.toLieHom.comp (leg i)))
      (leftFactor.toLieHom.comp σ))
    fun i j h x y => by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · exact absurd rfl h
      · exact (commute_factors _ _).symm
      · exact commute_factors _ _
      · exact ((commute_leg (fun e => h (congrArg Fin.castSucc e)) x y).map ρ).map rightFactor

/-- The old legs of one leg more. -/
theorem extendEval_leg_castSucc (ρ : EnvelopingPower k g n →ₐ[k] Module.End (PowerSeries k) M)
    (σ : g →ₗ⁅k⁆ Module.End (PowerSeries k) N) (i : Fin n) (x : g) :
    extendEval ρ σ (leg i.castSucc x) = (ρ (leg i x)).rTensor N := by
  rw [extendEval, EnvelopingPower.lift_leg, Fin.snoc_castSucc]
  rfl

/-- The new leg of one leg more. -/
theorem extendEval_leg_last (ρ : EnvelopingPower k g n →ₐ[k] Module.End (PowerSeries k) M)
    (σ : g →ₗ⁅k⁆ Module.End (PowerSeries k) N) (x : g) :
    extendEval ρ σ (leg (Fin.last n) x) = (σ x).lTensor M := by
  rw [extendEval, EnvelopingPower.lift_leg, Fin.snoc_last]
  rfl

variable [Module.Free (PowerSeries k) M] [Module.Finite (PowerSeries k) M]
  [Module.Free (PowerSeries k) N] [Module.Finite (PowerSeries k) N]

/-- A series moved by a map of legs is intertwined with the series itself when the legs are. -/
theorem adicEval_legMapSeries_intertwine
    (ρ : EnvelopingPower k g m →ₐ[k] Module.End (PowerSeries k) M)
    (ρ' : EnvelopingPower k g n →ₐ[k] Module.End (PowerSeries k) N)
    (p : Fin m → Option (Fin n)) (f : M →ₗ[PowerSeries k] N)
    (h : ∀ i x, f ∘ₗ (∑ j with p j = some i, ρ (leg j x)) = ρ' (leg i x) ∘ₗ f)
    (u : PowerSeries (EnvelopingPower k g n)) :
    f ∘ₗ adicEval ρ (legMapSeries p u) = adicEval ρ' u ∘ₗ f := by
  rw [show legMapSeries p u = PowerSeries.mapAlgHom (legMap p) u from
    PowerSeries.ext fun l => by simp [legMapSeries, PowerSeries.mapAlgHom_apply], adicEval_map]
  refine adicEval_intertwine _ _ f (intertwine_of_legs fun i x => ?_) u
  rw [AlgHom.comp_apply, legMap_apply_leg, map_sum]
  exact h i x

/-- A series is intertwined with its image under a map of legs when the legs are. -/
theorem adicEval_intertwine_legMapSeries
    (ρ : EnvelopingPower k g n →ₐ[k] Module.End (PowerSeries k) M)
    (ρ' : EnvelopingPower k g m →ₐ[k] Module.End (PowerSeries k) N)
    (p : Fin m → Option (Fin n)) (f : M →ₗ[PowerSeries k] N)
    (h : ∀ i x, f ∘ₗ ρ (leg i x) = (∑ j with p j = some i, ρ' (leg j x)) ∘ₗ f)
    (u : PowerSeries (EnvelopingPower k g n)) :
    f ∘ₗ adicEval ρ u = adicEval ρ' (legMapSeries p u) ∘ₗ f := by
  rw [show legMapSeries p u = PowerSeries.mapAlgHom (legMap p) u from
    PowerSeries.ext fun l => by simp [legMapSeries, PowerSeries.mapAlgHom_apply], adicEval_map]
  refine adicEval_intertwine _ _ f (intertwine_of_legs fun i x => ?_) u
  rw [AlgHom.comp_apply, legMap_apply_leg, map_sum]
  exact h i x

/-- What commutes with all coefficients commutes with the value of a series. -/
theorem commute_adicEval {A : Type*} [Ring A] [Algebra k A]
    (ρ : A →ₐ[k] Module.End (PowerSeries k) M) {a : A} {u : PowerSeries A}
    (h : ∀ l, Commute a (PowerSeries.coeff l u)) : Commute (ρ a) (adicEval ρ u) := by
  have hc : Commute (PowerSeries.C a) u := PowerSeries.ext fun l => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
    exact (h l).eq
  simpa using hc.map (adicEval ρ)

/-- The value of a series on the left factor. -/
theorem adicEval_rTensor {A : Type*} [Ring A] [Algebra k A]
    (ρ : A →ₐ[k] Module.End (PowerSeries k) M) (u : PowerSeries A) :
    (adicEval ρ u).rTensor N = adicEval ((rightFactor (N := N)).comp ρ) u := by
  refine AlgHom.congr_fun (φ₁ := (rightFactor (N := N)).comp (adicEval ρ))
    (adicEval_eq _ _ (fun a => ?_) ?_) u
  · simp
  · simp only [AlgHom.comp_apply, adicEval_X, rightFactor_apply, LinearMap.rTensor_smul]
    rw [Module.End.one_eq_id, LinearMap.rTensor_id, ← Module.End.one_eq_id]

/-- The value of a series on the right factor. -/
theorem adicEval_lTensor {A : Type*} [Ring A] [Algebra k A]
    (ρ : A →ₐ[k] Module.End (PowerSeries k) N) (u : PowerSeries A) :
    (adicEval ρ u).lTensor M = adicEval ((leftFactor (M := M)).comp ρ) u := by
  refine AlgHom.congr_fun (φ₁ := (leftFactor (M := M)).comp (adicEval ρ))
    (adicEval_eq _ _ (fun a => ?_) ?_) u
  · simp
  · simp only [AlgHom.comp_apply, adicEval_X, leftFactor_apply, LinearMap.lTensor_smul]
    rw [Module.End.one_eq_id, LinearMap.lTensor_id, ← Module.End.one_eq_id]

end General

section Legs

variable {k : Type u} [Field k] [CharZero k] {I : Type w} [DecidableEq I] [Fintype I]
  {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ X) (hD : D.IsFiniteType)
  (U V W Z : WeightRepresentation R (1 : (PowerSeries k)ˣ))

/-- The action of three legs on a bracketed tensor product. -/
def tripleEval : EnvelopingPower k (D.lieAlgebra k × (ι → k)) 3 →ₐ[k]
    Module.End (PowerSeries k) ((U.space ⊗[PowerSeries k] V.space) ⊗[PowerSeries k] W.space) :=
  extendEval (pairEval b hD U V) (extendedAction W b hD)

/-- The action of four legs on a bracketed tensor product. -/
def quadEval : EnvelopingPower k (D.lieAlgebra k × (ι → k)) 4 →ₐ[k]
    Module.End (PowerSeries k)
      (((U.space ⊗[PowerSeries k] V.space) ⊗[PowerSeries k] W.space) ⊗[PowerSeries k] Z.space) :=
  extendEval (tripleEval b hD U V W) (extendedAction Z b hD)

variable {U V W Z}

/-- The values of the action of three legs. -/
theorem tripleEval_leg (x : D.lieAlgebra k × (ι → k)) :
    tripleEval b hD U V W (leg 0 x) =
        ((extendedAction U b hD x).rTensor V.space).rTensor W.space ∧
      tripleEval b hD U V W (leg 1 x) =
        ((extendedAction V b hD x).lTensor U.space).rTensor W.space ∧
      tripleEval b hD U V W (leg 2 x) =
        (extendedAction W b hD x).lTensor (U.space ⊗[PowerSeries k] V.space) :=
  ⟨(extendEval_leg_castSucc _ _ (0 : Fin 2) x).trans (by rw [(pairEval_leg U V x).1]),
    (extendEval_leg_castSucc _ _ (1 : Fin 2) x).trans (by rw [(pairEval_leg U V x).2]),
    extendEval_leg_last _ _ x⟩

/-- The values of the action of four legs. -/
theorem quadEval_leg (x : D.lieAlgebra k × (ι → k)) :
    quadEval b hD U V W Z (leg 0 x) =
        (((extendedAction U b hD x).rTensor V.space).rTensor W.space).rTensor Z.space ∧
      quadEval b hD U V W Z (leg 1 x) =
        (((extendedAction V b hD x).lTensor U.space).rTensor W.space).rTensor Z.space ∧
      quadEval b hD U V W Z (leg 2 x) =
        ((extendedAction W b hD x).lTensor (U.space ⊗[PowerSeries k] V.space)).rTensor Z.space ∧
      quadEval b hD U V W Z (leg 3 x) = (extendedAction Z b hD x).lTensor
        ((U.space ⊗[PowerSeries k] V.space) ⊗[PowerSeries k] W.space) :=
  ⟨(extendEval_leg_castSucc _ _ (0 : Fin 3) x).trans (by rw [(tripleEval_leg b hD x).1]),
    (extendEval_leg_castSucc _ _ (1 : Fin 3) x).trans (by rw [(tripleEval_leg b hD x).2.1]),
    (extendEval_leg_castSucc _ _ (2 : Fin 3) x).trans (by rw [(tripleEval_leg b hD x).2.2]),
    extendEval_leg_last _ _ x⟩

/-- The extended action on a tensor of two vectors. -/
theorem extendedAction_tensor_tmul (x : D.lieAlgebra k × (ι → k)) (v : V.space) (w : W.space) :
    extendedAction (tensor V W) b hD x (v ⊗ₜ[PowerSeries k] w) =
      extendedAction V b hD x v ⊗ₜ w + v ⊗ₜ extendedAction W b hD x w :=
  (LinearMap.congr_fun (extendedAction_tensor V W b hD x) (v ⊗ₜ w)).trans (by simp)

variable (R) in
/-- The extended Lie algebra acts by zero on the unit. -/
theorem extendedAction_unit (x : D.lieAlgebra k × (ι → k)) :
    extendedAction (unit R (1 : (PowerSeries k)ˣ)) b hD x = 0 := by
  obtain ⟨x, c⟩ := x
  have hl : lieAction (unit R (1 : (PowerSeries k)ˣ)) = 0 :=
    SerreAlgebra.lieHom_ext (fun i => (lieAction_gen _ i).2.1.trans rfl)
      fun i => (lieAction_gen _ i).2.2.trans rfl
  have hc : ∀ l, centralScalar (unit R (1 : (PowerSeries k)ˣ)) b hD l = 0 := fun l => by
    refine (unit R _).ext_weight fun μ v hv => ?_
    rw [centralScalar, (unit R _).weightScalar_apply _ hv]
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp [centralValue]
    · rw [unit_weightSpace_eq_bot R _ hμ, Submodule.mem_bot] at hv
      rw [hv, smul_zero]
      rfl
  refine ((extendedAction_apply _ b hD x c).trans (congrArg₂ (· + ·) (LieHom.congr_fun hl x)
    (Finset.sum_eq_zero fun l _ => ?_))).trans (add_zero _)
  rw [endAlgebra_smul, hc, smul_zero]

end Legs

end Canon.WeightRepresentation

end
