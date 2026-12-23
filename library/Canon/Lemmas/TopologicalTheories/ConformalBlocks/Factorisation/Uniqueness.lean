/-
The sewing elements of a label and its dual are unique up to a scalar.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Existence

/-!
# Uniqueness of sewing elements

The element of degree zero is an invariant of the two top levels, so it is unique up to a scalar.
If it vanishes, the element of the least degree `d` left is killed by the positive modes of the
first factor, so `L 0` has on it the lowest energy and also this energy plus `d`: all vanish.

## Main results

* `FarTopology.ConformalBlocks.IsSewingElements.exists_eq_smul`: uniqueness up to a scalar.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {n K : ℕ} {hN : 2 ≤ n + 2}

/-- A sequence of tensors with the recursion and the energy of sewing elements, which vanishes in
degree zero and below, vanishes. -/
theorem eq_zero_of_nonpos_eq_zero (b : Propagation.LevelLabel n K) {M' : Type*} [AddCommGroup M']
    [Module ℂ M'] {f : ℤ → sl (Fin (n + 2)) ℂ →ₗ[ℂ] Module.End ℂ M'}
    {δ : ℤ → slModule hN (labelEquiv n K b) ⊗[ℂ] M'} (h0 : ∀ d ≤ 0, δ d = 0)
    (henergy : ∀ d, (sugawaraOperator hN (labelEquiv n K b) 0).rTensor M' (δ d) =
      ((conformalWeight (labelEquiv n K b) : ℂ) + d) • δ d)
    (hsew : ∀ m d x, (modeMap (slRep hN (labelEquiv n K b)) m x).rTensor M' (δ (d + m)) +
      (f (-m) x).lTensor (slModule hN (labelEquiv n K b)) (δ d) = 0) : ∀ d, δ d = 0 := by
  obtain ⟨Δ, hv, hsing, -⟩ := exists_sugawara_zero_eigenvalue
    (Module.finBasis ℂ (sl (Fin (n + 2)) ℂ)) (fun _ _ => rfl) traceForm_nondegenerate
    (isIntegrableModule_slRep hN b) (isSmoothModule_slRep hN _)
  have hΔ : Δ = (conformalWeight (labelEquiv n K b) : ℂ) :=
    smul_left_injective ℂ (isIntegrableModule_slRep hN b).ne_zero
      (hv.symm.trans (sugawaraOperator_zero_slHighestVector hN _))
  subst hΔ
  have key : ∀ d : ℕ, δ d = 0 := fun d => by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact h0 0 le_rfl
      have hker : δ d ∈ (⨅ p : {m : ℤ // 0 < m} × sl (Fin (n + 2)) ℂ, LinearMap.ker
          ((modeMap (slRep hN (labelEquiv n K b)) p.1.1 p.2).rTensor M')) ⊓
          ⨅ q : Empty, LinearMap.ker ((q.elim : Module.End ℂ M').lTensor
            (slModule hN (labelEquiv n K b))) := by
        simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, IsEmpty.forall_iff,
          and_true]
        rintro ⟨⟨m, hm⟩, x⟩
        have h := hsew m (d - m) x
        rw [sub_add_cancel] at h
        suffices hlow : δ ((d : ℤ) - m) = 0 by rwa [hlow, map_zero, add_zero] at h
        rcases le_or_gt ((d : ℤ) - m) 0 with hle | hlt
        · exact h0 _ hle
        · obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le hlt.le
          rw [he]
          exact ih e (by omega)
      rw [TensorProduct.iInf_ker_rTensor_inf_iInf_ker_lTensor] at hker
      obtain ⟨z, hz⟩ := hker
      have hlow : (sugawaraOperator hN (labelEquiv n K b) 0).rTensor M' (δ d) =
          (conformalWeight (labelEquiv n K b) : ℂ) • δ d := by
        rw [← hz]
        clear hz
        induction z with
        | zero => simp
        | tmul s t =>
          simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, Submodule.subtype_apply,
            TensorProduct.smul_tmul']
          congr 1
          exact hsing _ <| Currents.mem_singularVectors.2 fun m hm x =>
            LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 s.2 (⟨m, hm⟩, x))
        | add p q hp hq => simp only [map_add, hp, hq, smul_add]
      have h2 := (henergy d).symm.trans hlow
      rw [add_smul, add_eq_left] at h2
      exact (smul_eq_zero.1 h2).resolve_left (by exact_mod_cast hd.ne')
  intro d
  rcases le_or_gt d 0 with hle | hlt
  · exact h0 d hle
  · obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hlt.le
    exact key e

/-- **Sewing elements are unique up to a scalar**: for a label and its dual, two families of
sewing elements differ by one non-zero number. -/
theorem IsSewingElements.exists_eq_smul {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {a : LevelLabel hN K}
    {γ γ' : ℤ → slModule hN a.weight ⊗[ℂ] slModule hN (ModularFunctor.LabelSet.dual a).weight}
    (h : IsSewingElements hN a.weight (ModularFunctor.LabelSet.dual a).weight γ)
    (h' : IsSewingElements hN a.weight (ModularFunctor.LabelSet.dual a).weight γ') :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ d, γ' d = c • γ d := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, hb⟩ := (labelEquiv n K).surjective a.weight
  have hd : (ModularFunctor.LabelSet.dual a).weight = labelEquiv n K b.rev :=
    Subtype.ext <| (congrArg dualWeight (congrArg Subtype.val hb)).symm.trans
      (labelEquiv_rev_coe b).symm
  revert γ γ'
  rw [hd, ← hb]
  rintro γ γ' ⟨hneg, hne, hE, hS⟩ ⟨hneg', hne', hE', hS'⟩
  obtain ⟨z₀, -, -, hz₀⟩ := exists_invariant_topPair (fun _ _ => rfl)
    (isIntegrableModule_slRep hN b) (isIntegrableModule_slRep hN b.rev) rfl
  obtain ⟨z, hz, hzi⟩ := exists_invariant_topInclusion (isSmoothModule_slRep hN _)
    (isSmoothModule_slRep hN _) hneg fun m d x => hS m d x
  obtain ⟨z', hz', hzi'⟩ := exists_invariant_topInclusion (isSmoothModule_slRep hN _)
    (isSmoothModule_slRep hN _) hneg' fun m d x => hS' m d x
  obtain ⟨r, rfl⟩ := hz₀ z hzi
  obtain ⟨r', rfl⟩ := hz₀ z' hzi'
  have hr : r ≠ 0 := fun e => hne (by rw [hz, e, zero_smul, map_zero])
  have hr' : r' ≠ 0 := fun e => hne' (by rw [hz', e, zero_smul, map_zero])
  refine ⟨r' / r, div_ne_zero hr' hr, fun d => sub_eq_zero.1 ?_⟩
  refine eq_zero_of_nonpos_eq_zero b (δ := fun d => γ' d - (r' / r) • γ d)
    (f := modeMap (slRep hN (labelEquiv n K b.rev))) (fun e he => ?_) (fun e => ?_)
    (fun m e x => ?_) d
  · rcases he.lt_or_eq with hlt | rfl
    · rw [hneg e hlt, hneg' e hlt, smul_zero, sub_zero]
    · rw [hz, hz', map_smul, map_smul, smul_smul, div_mul_cancel₀ r' hr, sub_self]
  · simp only [map_sub, map_smul, hE e, hE' e, smul_sub, smul_comm (r' / r)]
  · simp only [map_sub, map_smul]
    exact (sub_add_sub_comm _ _ _ _).trans ((congrArg₂ (· - ·) (hS' m e x)
      ((smul_add _ _ _).symm.trans ((congrArg (HSMul.hSMul (r' / r)) (hS m e x)).trans
        (smul_zero _)))).trans (sub_zero _))

end FarTopology.ConformalBlocks

end
