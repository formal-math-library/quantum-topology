import Canon.Lemmas.VonNeumann.Modular.StandardForm
import Canon.Lemmas.VonNeumann.Modular.UnitaryComparison

/-!
# Standard positions with a cyclic separating vector

A conjugation and a self-dual cone that contain a cyclic separating vector in the manner of a
standard form are the modular conjugation and the natural cone of that vector. Two such positions
of isomorphic algebras are carried into each other by a unitary.

## Main results

* `TomitaTakesaki.IsConeConjugation.exists_unitary`: the unitary.
* `TomitaTakesaki.IsConeConjugation.eq_one_of_isometry`: it is unique.
-/

universe u

open Filter Topology
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace TomitaTakesaki

open VonNeumannAlgebra

variable {H H' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- A conjugation `j` and a cone `C` in standard position for `M` with the vector `Ω` of the
cone. -/
structure IsConeConjugation (M : VonNeumannAlgebra H) (Ω : H) (j : H ≃ₗᵢ⋆[ℂ] H) (C : Set H) :
    Prop where
  /-- The conjugation is an involution. -/
  involutive : ∀ v, j (j v) = v
  /-- It sends the algebra into the commutant. -/
  mem_commutant : ∀ a ∈ M, antiConj j a ∈ M.commutant
  /-- It sends the commutant into the algebra. -/
  mem : ∀ b ∈ M.commutant, antiConj j b ∈ M
  /-- The cone is self-dual. -/
  selfDual : C = {ξ | ∀ η ∈ C, 0 ≤ ⟪ξ, η⟫_ℂ}
  /-- The conjugation fixes the cone. -/
  fixed : ∀ ξ ∈ C, j ξ = ξ
  /-- The vector lies in the cone. -/
  self_mem : Ω ∈ C
  /-- The cone is invariant under `a j a j`. -/
  mul_mem : ∀ a ∈ M, ∀ ξ ∈ C, a (j (a (j ξ))) ∈ C

namespace IsConeConjugation

variable {M : VonNeumannAlgebra H} {Ω : H} {j : H ≃ₗᵢ⋆[ℂ] H} {C : Set H}

/-- The conjugation is the modular one. -/
theorem eq_J (h : IsConeConjugation M Ω j C) (hΩ : IsCyclicSeparating M Ω) (v : H) :
    j v = hΩ.subspace.J v := by
  refine hΩ.J_eq_of_positive j h.involutive (h.fixed Ω h.self_mem) h.mem_commutant h.mem
    (fun a ha has => ?_) v
  rw [inner_isSelfAdjoint has]
  have hm := h.mul_mem a ha Ω h.self_mem
  rw [h.fixed Ω h.self_mem] at hm
  have hΩC := h.self_mem
  rw [h.selfDual] at hΩC
  exact hΩC _ hm

/-- The cone is the natural one. -/
theorem eq_naturalCone (h : IsConeConjugation M Ω j C) (hΩ : IsCyclicSeparating M Ω) :
    C = hΩ.naturalCone := by
  refine hΩ.naturalCone_eq_of_selfDual h.selfDual fun a ha => ?_
  have hm := h.mul_mem a ha Ω h.self_mem
  rwa [h.fixed Ω h.self_mem, h.eq_J hΩ] at hm

/-- **Standard positions of isomorphic algebras are unitarily equivalent.** -/
theorem exists_unitary (h : IsConeConjugation M Ω j C) (hΩ : IsCyclicSeparating M Ω)
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (H' →L[ℂ] H')) (hπ : IsNormalMap fun x => π x)
    (hinj : Function.Injective π) {Ω' : H'} {j' : H' ≃ₗᵢ⋆[ℂ] H'} {C' : Set H'}
    (h' : IsConeConjugation (IsNormalMap.range π hπ) Ω' j' C')
    (hΩ' : IsCyclicSeparating (IsNormalMap.range π hπ) Ω') :
    ∃ U : H ≃ₗᵢ[ℂ] H', (∀ (x : M.toStarSubalgebra) v, U ((x : H →L[ℂ] H) v) = π x (U v)) ∧
      (∀ v, U (j v) = j' (U v)) ∧ ∀ ξ, ξ ∈ C ↔ U ξ ∈ C' := by
  obtain ⟨U, hU, hη⟩ := hΩ.exists_unitary π hπ hinj hΩ'
  rw [← h'.eq_naturalCone hΩ'] at hη
  have hU' : ∀ (x : M.toStarSubalgebra) v, U.symm (π x v) = (x : H →L[ℂ] H) (U.symm v) :=
    fun x v => U.injective (by rw [U.apply_symm_apply, hU, U.apply_symm_apply])
  let k : H ≃ₗᵢ⋆[ℂ] H := (U.trans j').trans U.symm
  have hk : ∀ v, k v = U.symm (j' (U v)) := fun _ => rfl
  have hpull : IsConeConjugation M Ω k (U ⁻¹' C') := by
    refine ⟨fun v => ?_, fun a ha => mem_commutant_iff.2 fun g hg => ?_, fun b hb => ?_, ?_,
      fun ξ hξ => ?_, hη, fun a ha ξ hξ => ?_⟩
    · rw [hk, hk, U.apply_symm_apply, h'.involutive, U.symm_apply_apply]
    · refine ContinuousLinearMap.ext fun v => U.injective ?_
      have e := congrArg (fun A : H' →L[ℂ] H' => A (U v)) (mem_commutant_iff.1
        (h'.mem_commutant (π ⟨a, ha⟩) (IsNormalMap.mem_range.2 ⟨_, rfl⟩)) (π ⟨g, hg⟩)
        (IsNormalMap.mem_range.2 ⟨_, rfl⟩))
      simp only [mul_apply_eq_comp, antiConj_apply] at e ⊢
      rw [hU ⟨g, hg⟩, hk, hk, U.apply_symm_apply, hU ⟨a, ha⟩, U.apply_symm_apply, e, hk, hk,
        U.apply_symm_apply, hU ⟨a, ha⟩, U.apply_symm_apply, hU ⟨g, hg⟩]
    · let b' : H' →L[ℂ] H' := (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L b) ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hb' : ∀ v, b' v = U (b (U.symm v)) := fun _ => rfl
      have hmem : b' ∈ (IsNormalMap.range π hπ).commutant := by
        refine mem_commutant_iff.2 fun g hg => ContinuousLinearMap.ext fun v => ?_
        obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
        have e := congrArg (fun A : H →L[ℂ] H => A (U.symm v)) (mem_commutant_iff.1 hb _ x.2)
        simp only [mul_apply_eq_comp] at e ⊢
        rw [hb', hb', hU', ← hU, e]
      obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 (h'.mem b' hmem)
      have e : antiConj k b = x := ContinuousLinearMap.ext fun v => U.injective (by
        rw [hU x v, hx, antiConj_apply, antiConj_apply, hb', hk, U.apply_symm_apply, hk])
      rw [e]
      exact x.2
    · refine Set.ext fun ξ => ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      conv_lhs => rw [h'.selfDual]
      refine ⟨fun hξ η hη' => ?_, fun hξ η hη' => ?_⟩
      · rw [← U.inner_map_map]
        exact hξ _ hη'
      · rw [← U.apply_symm_apply η, U.inner_map_map]
        exact hξ _ (by rwa [U.apply_symm_apply])
    · rw [hk, h'.fixed _ hξ, U.symm_apply_apply]
    · show U (a (k (a (k ξ)))) ∈ C'
      rw [hU ⟨a, ha⟩, hk, U.apply_symm_apply, hU ⟨a, ha⟩, hk, U.apply_symm_apply]
      exact h'.mul_mem _ (IsNormalMap.mem_range.2 ⟨_, rfl⟩) _ hξ
  refine ⟨U, hU, fun v => ?_, fun ξ => ?_⟩
  · rw [h.eq_J hΩ, ← hpull.eq_J hΩ, hk, U.apply_symm_apply]
  · rw [h.eq_naturalCone hΩ, ← hpull.eq_naturalCone hΩ, Set.mem_preimage]

/-- **An isometry of the commutant that preserves the cone is the identity.** -/
theorem eq_one_of_isometry (h : IsConeConjugation M Ω j C) (hΩ : IsCyclicSeparating M Ω)
    {w : H →L[ℂ] H} (hnorm : ∀ v, ‖w v‖ = ‖v‖) (hw : w ∈ M.commutant)
    (hC : ∀ ξ ∈ C, w ξ ∈ C) : w = 1 := by
  have hd : Dense (Submodule.span ℂ C : Set H) := dense_of_forall_inner fun v hv =>
    eq_zero_of_inner_selfDual h.selfDual fun η hη => hv η (Submodule.subset_span hη)
  have hwj : antiConj j w = w := by
    refine ContinuousLinearMap.ext_on hd fun ξ hξ => ?_
    rw [antiConj_apply, h.fixed ξ hξ, h.fixed _ (hC ξ hξ)]
  have hwM : w ∈ M := hwj ▸ h.mem w hw
  have hiso : star w * w = 1 := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
    rw [mul_apply_eq_comp, one_apply_eq_self, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact LinearIsometry.inner_map_map ⟨w.toLinearMap, hnorm⟩ u v
  have hstar : star w = w := by
    have hc : antiConj j (star w) = w := ContinuousLinearMap.ext fun v => by
      rw [antiConj_apply, h.eq_J hΩ, h.eq_J hΩ, ← StandardSubspace.conjOp_apply,
        hΩ.conjOp_center hwM hw]
    refine ContinuousLinearMap.ext fun v => j.injective ?_
    have e := (congrArg (fun A : H →L[ℂ] H => A (j v)) hc).trans
      (congrArg (fun A : H →L[ℂ] H => A (j v)) hwj).symm
    simpa [h.involutive] using e
  have hww : ∀ v, w (w v) = v := fun v => by
    have := congrArg (fun A : H →L[ℂ] H => A v) hiso
    rwa [hstar] at this
  refine ContinuousLinearMap.ext_on hd fun η hη => ?_
  have hm := h.mul_mem (1 - w) (sub_mem (one_mem M) hwM) η hη
  have hjf : ∀ v, j ((1 - w) (j v)) = (1 - w) v := fun v => by
    have := congrArg (fun A : H →L[ℂ] H => A v) hwj
    simp only [antiConj_apply] at this
    simp [h.involutive, this]
  rw [hjf] at hm
  set d := η - w η
  have h2d : (1 - w) ((1 - w) η) = d + d := by
    simp only [sub_apply, one_apply_eq_self, map_sub, hww, d]
    abel
  rw [h2d] at hm
  have hneg : w (d + d) = -(d + d) := by
    simp only [d, map_add, map_sub, hww]
    abel
  have hwd := hC _ hm
  rw [hneg] at hwd
  rw [h.selfDual] at hm
  have h0 := hm _ hwd
  rw [inner_neg_right] at h0
  have hd0 : ⟪d + d, d + d⟫_ℂ = 0 :=
    le_antisymm (neg_nonneg.1 h0) (by rw [inner_self_eq_norm_sq_to_K]; positivity)
  have : d = 0 := by
    have := inner_self_eq_zero.1 hd0
    rw [← two_smul ℂ] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  exact (sub_eq_zero.1 this).symm

end IsConeConjugation

end TomitaTakesaki
