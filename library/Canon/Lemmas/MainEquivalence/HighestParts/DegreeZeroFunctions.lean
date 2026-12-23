import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.SatakeTheory.CentreAutomorphism.Centre
import Canon.Lemmas.SatakeCategory.DualGroup.Characters
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# Functions of degree zero for the centre

Let the centre of a connected group `G` in characteristic zero be diagonalisable.  The functions on
`G` are graded by the characters of the centre.  A point whose conjugation keeps the functions of
degree zero is central: in each degree there is a class function `w ≠ 0`, a part of the character of
a representation, and for `h` of the opposite degree conjugation keeps `w` and `h w`, so it keeps
`h`.

## Main results

* `LanglandsStatement.IsCentreInclusion.commute_functional`: functionals on the centre are central.
* `MainEquivalence.commute_of_forall_degreeZero`: the points that keep the functions of degree zero.
-/

universe u

open FDComod HopfAlgebra SatakeTheory SatakeCategory WithConv
open Coalgebra (comul)
open LanglandsStatement (IsCentreInclusion)
open scoped TensorProduct

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Functionals on the centre are central. -/
theorem LanglandsStatement.IsCentreInclusion.commute_functional {Hz : Type u} [CommRing Hz]
    [HopfAlgebra k Hz] {i : H →ₐc[k] Hz} (hi : IsCentreInclusion i) (ψ : Hz →ₗ[k] k)
    (θ : WithConv (H →ₗ[k] k)) : Commute (toConv (ψ ∘ₗ (i : H →ₐ[k] Hz).toLinearMap)) θ := by
  have hz : IsCentralPoint (toConv (i : H →ₐ[k] Hz)) := (hi.2.2 Hz _).1 fun _ ha => ha
  have h (M : FDComod k H) : act (ψ ∘ₗ (i : H →ₐ[k] Hz).toLinearMap) M ∈ homSubmodule M M :=
    (commutesWithCoaction_iff _ M).1 ((isCentralPoint_iff_commutesWithCoaction _).1 hz M) ψ
  exact (act_mem_homSubmodule_iff_commute (ψ ∘ₗ (i : H →ₐ[k] Hz).toLinearMap)).1 h θ

namespace MainEquivalence

variable {Γ : Type} [AddCommGroup Γ] {φ : H →ₐc[k] AddMonoidAlgebra k Γ} {x : Γ}

/-- The matrix coefficients of a vector of weight `x` have degree `x`. -/
private theorem lTensor_comul_coeffMap {M : FDComod k H} {v : M} (hv : v ∈ weightSpace φ M x)
    (ξ : M →ₗ[k] k) :
    (φ : H →ₐ[k] AddMonoidAlgebra k Γ).toLinearMap.lTensor H (comul (R := k) (coeffMap M ξ v)) =
      coeffMap M ξ v ⊗ₜ[k] AddMonoidAlgebra.single x (1 : k) := by
  have h (t : M ⊗[k] H) : TensorProduct.lid k (H ⊗[k] H) (ξ.rTensor _
      (TensorProduct.assoc k M H H (M.coact.rTensor H t))) = (coeffMap M ξ).rTensor H t := by
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w a =>
      simp only [LinearMap.rTensor_tmul, coeffMap_apply]
      induction M.coact w with
      | zero => simp
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | tmul w b => simp [TensorProduct.smul_tmul']
  rw [coeffMap_apply, comul_lid_rTensor, ← M.coassoc_apply, h, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  exact (congrArg _ (mem_weightSpace.1 hv)).trans (LinearMap.rTensor_tmul ..)

/-- Products of functions of opposite degrees have degree zero. -/
private theorem lTensor_comul_mul {a b : H}
    (ha : (φ : H →ₐ[k] AddMonoidAlgebra k Γ).toLinearMap.lTensor H (comul (R := k) a) =
      a ⊗ₜ[k] AddMonoidAlgebra.single x (1 : k))
    (hb : (φ : H →ₐ[k] AddMonoidAlgebra k Γ).toLinearMap.lTensor H (comul (R := k) b) =
      b ⊗ₜ[k] AddMonoidAlgebra.single (-x) (1 : k)) :
    (φ : H →ₐ[k] AddMonoidAlgebra k Γ).toLinearMap.lTensor H (comul (R := k) (a * b)) =
      (a * b) ⊗ₜ[k] 1 := by
  have h (s t : H ⊗[k] H) := map_mul (Algebra.TensorProduct.map (AlgHom.id k H)
    (φ : H →ₐ[k] AddMonoidAlgebra k Γ)) s t
  rw [Bialgebra.comul_mul]
  refine (h _ _).trans ((congrArg₂ (· * ·) ha hb).trans ?_)
  rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
    mul_one, AddMonoidAlgebra.one_def]

/-- There are class functions of each degree. -/
private theorem exists_classFunction [CharZero k] (hφ : IsCentreInclusion φ) (p : H →ₐ[k] k)
    (x : Γ) : ∃ w ≠ 0, pointConjugationEquiv p w = w ∧
      (φ : H →ₐ[k] AddMonoidAlgebra k Γ).toLinearMap.lTensor H (comul (R := k) w) =
        w ⊗ₜ[k] AddMonoidAlgebra.single x (1 : k) := by
  obtain ⟨a, ha⟩ := hφ.1 (.single x 1)
  obtain ⟨M, hM⟩ := exists_mem_coeffSpan (k := k) a
  have hω (θ : WithConv (H →ₗ[k] k)) : Commute (toConv (weightFunctional φ x)) θ :=
    hφ.commute_functional _ θ
  have hc (α β : WithConv (H →ₗ[k] k)) :
      (α * β).ofConv (character M) = (β * α).ofConv (character M) := by
    rw [apply_character, apply_character, act_mul, act_mul, LinearMap.trace_comp_comm']
  generalize hω' : toConv (weightFunctional φ x) = ω at hω
  have hw (ψ : WithConv (H →ₗ[k] k)) := apply_formTranslate ψ ω (character M)
  refine ⟨formTranslate k H ω (character M), fun h => ?_, ?_, ?_⟩
  · have h₁ : weightSpace φ M x = ⊥ := by
      have h₂ := (hw 1).symm.trans (congrArg _ h)
      rw [one_mul, map_zero, ← hω'] at h₂
      exact Submodule.finrank_eq_zero.1
        (Nat.cast_eq_zero.1 ((coeff_map_character φ M x).symm.trans h₂))
    have h₂ : coeffSpan M ≤ LinearMap.ker (weightFunctional φ x) := iSup_le fun ξ => by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, ← apply_act, (Submodule.eq_bot_iff _).1 h₁ _
        (act_weightFunctional_mem φ M x v), map_zero]
    have h₃ : (φ a).coeff x = 0 := h₂ hM
    rw [ha] at h₃
    simp at h₃
  · refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
    rw [map_sub, sub_eq_zero]
    refine (apply_pointConjugation p (toConv ψ) _).trans
      ((hw _).trans (Eq.trans ?_ (hw (toConv ψ)).symm))
    rw [mul_assoc, mul_assoc, hc, mul_assoc, mul_assoc, (hω _).eq,
      ← mul_assoc (toConv (pointInv p).toLinearMap), toConv_pointInv_mul_toLinearMap, one_mul]
  · have h : formTranslate k H ω (character M) = ∑ i, coeffMap M ((Module.finBasis k M).coord i)
        (act (weightFunctional φ x) M (Module.finBasis k M i)) := by
      rw [character, map_sum, ← hω']
      exact Finset.sum_congr rfl fun i _ => (coeffMap_act ..).symm
    rw [h, map_sum, map_sum, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ =>
      lTensor_comul_coeffMap (act_weightFunctional_mem φ M x _) _

/-- **A point that commutes with the functions of degree zero is central.** -/
theorem commute_of_forall_degreeZero [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hφ : IsCentreInclusion φ) (p : H →ₐ[k] k)
    (hp : ∀ h : H, (φ : H →ₐ[k] AddMonoidAlgebra k Γ).toLinearMap.lTensor H
      (comul (R := k) h) = h ⊗ₜ[k] (1 : AddMonoidAlgebra k Γ) → pointConjugationEquiv p h = h)
    (θ : WithConv (H →ₗ[k] k)) : Commute (toConv p.toLinearMap) θ := by
  have := isDomain_of_connectedSpace k H
  have h₁ (a : H) : pointConjugationEquiv p a = a := by
    obtain ⟨M, hM⟩ := exists_mem_coeffSpan (k := k) a
    have h : coeffSpan M ≤ LinearMap.eqLocus
        (pointConjugationEquiv p : H →ₐc[k] H).toCoalgHom.toLinearMap LinearMap.id :=
      iSup_le fun ξ => by
        rw [LinearMap.range_le_iff_comap, eq_top_iff, ← iSup_weightSpace φ M]
        refine iSup_le fun x v hv => ?_
        obtain ⟨w, hw, hw₁, hw₂⟩ := exists_classFunction hφ p (-x)
        have h := hp _ (lTensor_comul_mul (lTensor_comul_coeffMap hv ξ) hw₂)
        rw [map_mul, hw₁] at h
        exact mul_right_cancel₀ hw h
    exact h hM
  have h₂ : toConv p.toLinearMap * θ * toConv (pointInv p).toLinearMap = θ :=
    ofConv_injective (LinearMap.ext fun a =>
      (apply_pointConjugation p θ a).symm.trans (congrArg θ.ofConv (h₁ a)))
  have h := congrArg (· * toConv p.toLinearMap) h₂
  rwa [mul_assoc, toConv_pointInv_mul_toLinearMap, mul_one] at h

end MainEquivalence
