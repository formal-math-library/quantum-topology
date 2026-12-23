import Canon.Other.Proofs.CharacterVariety.CurveLift
import Canon.Other.Proofs.Lemmas.CharacterVariety.ReducedCoordinateRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.Jacobian

/-!
# Tangent vectors at a character

A traceless cocycle `u` of a representation `ρ` in `SL(2, ℂ)`, twisted by the adjoint action, is
the velocity of the representation `g ↦ (1 + ε u g) ρ g` over the dual numbers. When the character
ring is reduced it gives the derivation `t g ↦ trace (u g * ρ g)` of the coordinate ring at the
character of `ρ`.

## Main results

* `tangentRep`: the representation over the dual numbers;
* `exists_mem_pointDerivations`: the derivation at the character.
-/

noncomputable section

open Matrix TrivSqZeroExt
open scoped MatrixGroups

namespace Canon.CharacterVariety.Tangent

universe u

variable {π : Type u} [Group π]

/-- The space of complex two-by-two matrices. -/
abbrev M₂ : Type :=
  Matrix (Fin 2) (Fin 2) ℂ

/-- The adjoint action of a matrix of determinant one. -/
def adjointAction (A : SL(2, ℂ)) : M₂ →ₗ[ℂ] M₂ :=
  LinearMap.mulLeft ℂ (A : M₂) ∘ₗ
    LinearMap.mulRight ℂ ((A⁻¹ : SL(2, ℂ)) : M₂)

theorem adjointAction_apply (A : SL(2, ℂ)) (X : M₂) :
    adjointAction A X = (A : M₂) * X *
      ((A⁻¹ : SL(2, ℂ)) : M₂) :=
  (mul_assoc _ _ _).symm

theorem coe_inv_mul_coe (A : SL(2, ℂ)) :
    ((A⁻¹ : SL(2, ℂ)) : M₂) * (A : M₂) = 1 := by
  rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]

theorem coe_mul_coe_inv (A : SL(2, ℂ)) :
    (A : M₂) * ((A⁻¹ : SL(2, ℂ)) : M₂) = 1 := by
  rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]

@[simp]
theorem adjointAction_one (X : M₂) : adjointAction 1 X = X := by
  simp [adjointAction_apply]

theorem adjointAction_mul (A B : SL(2, ℂ)) (X : M₂) :
    adjointAction (A * B) X = adjointAction A (adjointAction B X) := by
  simp only [adjointAction_apply, _root_.mul_inv_rev, SpecialLinearGroup.coe_mul, mul_assoc]

theorem adjointAction_inv_apply (A : SL(2, ℂ)) (X : M₂) :
    adjointAction A⁻¹ (adjointAction A X) = X := by
  rw [← adjointAction_mul, inv_mul_cancel, adjointAction_one]

theorem trace_adjointAction (A : SL(2, ℂ)) (X : M₂) :
    (adjointAction A X).trace = X.trace := by
  rw [adjointAction_apply, trace_mul_cycle, coe_inv_mul_coe, one_mul]

/-- The adjoint action keeps the trace form. -/
theorem trace_adjointAction_mul (A : SL(2, ℂ)) (X Y : M₂) :
    (adjointAction A X * adjointAction A Y).trace = (X * Y).trace := by
  rw [← trace_adjointAction A (X * Y)]
  congr 1
  simp only [adjointAction_apply, mul_assoc]
  simp only [← mul_assoc ((A⁻¹ : SL(2, ℂ)) : M₂) (A : M₂),
    coe_inv_mul_coe, one_mul]

theorem adjointAction_mul_coe (A : SL(2, ℂ)) (X : M₂) :
    adjointAction A X * (A : M₂) = (A : M₂) * X := by
  rw [adjointAction_apply, mul_assoc, coe_inv_mul_coe, mul_one]

/-- The traceless cocycles of a representation, twisted by the adjoint action. -/
def cocycles (ρ : π →* SL(2, ℂ)) : Submodule ℂ (π → M₂) where
  carrier := {u | (∀ x, (u x).trace = 0) ∧ ∀ x y, u (x * y) = u x + adjointAction (ρ x) (u y)}
  add_mem' {u v} hu hv := by
    refine ⟨fun x => by simp [trace_add, hu.1, hv.1], fun x y => ?_⟩
    simp only [Pi.add_apply, hu.2, hv.2, map_add]
    abel
  zero_mem' := ⟨fun x => by simp, fun x y => by simp⟩
  smul_mem' c u hu := ⟨fun x => by simp [trace_smul, hu.1], fun x y => by simp [hu.2, smul_add]⟩

theorem mem_cocycles {ρ : π →* SL(2, ℂ)} {u : π → M₂} :
    u ∈ cocycles ρ ↔
      (∀ x, (u x).trace = 0) ∧ ∀ x y, u (x * y) = u x + adjointAction (ρ x) (u y) :=
  Iff.rfl

/-- The coboundary of a matrix. -/
def coboundary (ρ : π →* SL(2, ℂ)) :
    M₂ →ₗ[ℂ] π → M₂ :=
  LinearMap.pi fun x => adjointAction (ρ x) - LinearMap.id

@[simp]
theorem coboundary_apply (ρ : π →* SL(2, ℂ)) (X : M₂) (x : π) :
    coboundary ρ X x = adjointAction (ρ x) X - X :=
  rfl

theorem coboundary_mem (ρ : π →* SL(2, ℂ)) (X : M₂) :
    coboundary ρ X ∈ cocycles ρ := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · simp [trace_sub, trace_adjointAction]
  · simp [adjointAction_mul, map_sub]

variable {ρ : π →* SL(2, ℂ)} {u : π → M₂}

theorem map_one_of_mem (hu : u ∈ cocycles ρ) : u 1 = 0 := by
  simpa using hu.2 1 1

theorem map_inv_of_mem (hu : u ∈ cocycles ρ) (x : π) :
    u x⁻¹ = -adjointAction (ρ x)⁻¹ (u x) := by
  have := hu.2 x⁻¹ x
  rw [inv_mul_cancel, map_one_of_mem hu, map_inv] at this
  exact eq_neg_of_add_eq_zero_left this.symm

/-- The representation over the dual numbers of velocity `u`. -/
def tangentRep (hu : u ∈ cocycles ρ) : π →* SL(2, DualNumber ℂ) where
  toFun x := Relator.tangentOne (u x) (hu.1 x) * Relator.constDual (ρ x)
  map_one' := by
    rw [map_one, map_one, mul_one]
    ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Relator.coe_tangentOne, map_one_of_mem hu]
  map_mul' x y := by
    have h : ∀ {U V : M₂} (hU : U.trace = 0) (hV : V.trace = 0), U = V →
        Relator.tangentOne U hU = Relator.tangentOne V hV := fun _ _ e => by subst e; rfl
    rw [h (hu.1 (x * y)) (by rw [trace_add, hu.1, trace_adjointAction, hu.1, add_zero]) (hu.2 x y),
      ← Relator.tangentOne_mul (hu.1 x) ((trace_adjointAction _ _).trans (hu.1 y)),
      h ((trace_adjointAction (ρ x) _).trans (hu.1 y)) (Relator.trace_conj (hu.1 y) _)
        (adjointAction_apply _ _), ← Relator.constDual_conj_tangentOne _ (hu.1 y), map_mul, map_mul]
    group

theorem trace_tangentRep (hu : u ∈ cocycles ρ) (x : π) :
    (tangentRep hu x : Matrix (Fin 2) (Fin 2) (DualNumber ℂ)).trace =
      inl (ρ x : M₂).trace +
        (u x * (ρ x : M₂)).trace • DualNumber.eps := by
  refine TrivSqZeroExt.ext ?_ ?_ <;>
    simp [tangentRep, Relator.coe_tangentOne, Relator.coe_constDual, SpecialLinearGroup.coe_mul,
      trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The character of `ρ`, as a point of the character variety. -/
def point (ρ : π →* SL(2, ℂ)) : characterVariety π :=
  ⟨character ρ, Set.mem_range_self ρ⟩

theorem regularTraceFunction_point (ρ : π →* SL(2, ℂ)) (g : π) :
    (regularTraceFunction π g).1 (point ρ) = (ρ g : M₂).trace :=
  rfl

/-- The trace functions generate the coordinate ring. -/
theorem adjoin_regularTraceFunction :
    Algebra.adjoin ℂ (Set.range (regularTraceFunction π)) = ⊤ := by
  refine Subalgebra.map_injective (f := (coordinateRing π).val) Subtype.val_injective ?_
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
  rfl

/-- The derivations of the coordinate ring at a character, as linear forms. -/
def pointDerivations (χ : characterVariety π) : Submodule ℂ (Module.Dual ℂ (coordinateRing π)) where
  carrier := {D | ∀ f h, D (f * h) = f.1 χ * D h + h.1 χ * D f}
  add_mem' {D E} hD hE f h := by simp [hD f h, hE f h]; ring
  zero_mem' f h := by simp
  smul_mem' c D hD f h := by simp [hD f h]; ring

theorem pointDerivation_one {χ : characterVariety π} {D : Module.Dual ℂ (coordinateRing π)}
    (hD : D ∈ pointDerivations χ) : D 1 = 0 := by
  simpa using hD 1 1

/-- Derivations at a character that agree on generators agree. -/
theorem pointDerivation_ext {χ : characterVariety π} {D E : Module.Dual ℂ (coordinateRing π)}
    (hD : D ∈ pointDerivations χ) (hE : E ∈ pointDerivations χ) {s : Set (coordinateRing π)}
    (hs : Algebra.adjoin ℂ s = ⊤) (h : ∀ f ∈ s, D f = E f) : D = E := by
  refine LinearMap.ext fun f => ?_
  have hf : f ∈ Algebra.adjoin ℂ s := hs ▸ Algebra.mem_top
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact h f hf
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, pointDerivation_one hD,
      pointDerivation_one hE]
  | add f k _ _ hf hk => rw [map_add, map_add, hf, hk]
  | mul f k _ _ hf hk => rw [hD, hE, hf, hk]

/-- With a reduced character ring a cocycle gives a derivation at the character, the velocity of
its traces. -/
theorem exists_mem_pointDerivations [Group.FG π] [IsReduced (characterRing π)]
    (hu : u ∈ cocycles ρ) : ∃ D ∈ pointDerivations (point ρ), ∀ g,
      D (regularTraceFunction π g) = (u g * (ρ g : M₂)).trace := by
  obtain ⟨e, he⟩ := exists_equiv_coordinateRing (G := π)
  let ψ : coordinateRing π →ₐ[ℂ] DualNumber ℂ :=
    ((evalRepresentation (tangentRep hu)).comp (characterRing π).val).comp e.symm.toAlgHom
  have hψ : ∀ g, ψ (regularTraceFunction π g) = inl (ρ g : M₂).trace +
      (u g * (ρ g : M₂)).trace • DualNumber.eps := fun g => by
    have h : e.symm (regularTraceFunction π g) = traceElement π g :=
      e.symm_apply_eq.2 (Subtype.ext (he g).symm)
    rw [← trace_tangentRep hu]
    show evalRepresentation (tangentRep hu) (e.symm (regularTraceFunction π g)).1 = _
    rw [h]
    exact evalRepresentation_trace _ g
  have hfst : ∀ f, fst (ψ f) = f.1 (point ρ) := fun f => by
    have : ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp ψ) =
        (Pi.evalAlgHom ℂ (fun _ => ℂ) (point ρ)).comp (coordinateRing π).val := by
      refine AlgHom.ext_of_adjoin_eq_top adjoin_regularTraceFunction ?_
      rintro _ ⟨g, rfl⟩
      show fst (ψ _) = _
      rw [hψ]
      simp [regularTraceFunction_point]
    exact DFunLike.congr_fun this f
  refine ⟨
    { toFun := fun f => snd (ψ f)
      map_add' := fun f h => by simp
      map_smul' := fun c f => by simp }, fun f h => ?_, fun g => ?_⟩
  · show snd (ψ (f * h)) = _
    rw [map_mul, DualNumber.snd_mul, hfst, hfst]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    ring
  · show snd (ψ _) = _
    rw [hψ]
    simp

end Canon.CharacterVariety.Tangent
