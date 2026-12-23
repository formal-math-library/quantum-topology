import Canon.Lemmas.Links3.Proofs.QuantumGroup.HighestWeightModule
import Canon.Lemmas.StandardForms.CanonicalBasis.Presented
import Canon.Published3.QuantumGroup.HighestWeightProjection

/-!
# The ideal and the projection of an integrable highest weight module

The proofs take the module `V(λ)` as the quotient of the quantum group of the root lattice by a left
ideal, `Canon.QuantumGroup.highestWeightIdeal`.  This ideal is the annihilator of the generator of
the module presented by the relations of a highest weight vector.  The projection of the negative
part onto `V(λ)` is the official one, along the isomorphism of the two modules `V(λ)`.

## Main results

* `smul_vector_eq_zero_iff`: the ideal.
* `apply_projHighestWeight`: the projection.
-/

open QuantumGroup QuantumGroup.IntegrableModule StandardForms.CanonicalBasis

namespace Published3.Links.HighestWeightModule

variable {I : Type*} {C : CartanDatum I}

/-- **The ideal** of the proofs is the annihilator of the generator of the presented module, for a
weight with the values `n i` on the simple coroots. -/
theorem smul_vector_eq_zero_iff {wt : (I →₀ ℤ) →+ ℤ} {n : I → ℕ}
    (h : ∀ i, wt (Finsupp.single i 1) = (C.d i : ℤ) * n i)
    (u : RationalQuantumGroup (RootDatum.rootLattice C)) :
    u • PresentedModule.vector (RootDatum.rootLattice C) wt = 0 ↔
      Uq.genericEquiv C u ∈ Canon.QuantumGroup.highestWeightIdeal C.toOther n := by
  have hd (i : I) : (C.d i : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (C.d_pos i).ne'
  have hn (i : I) : corootValue (RootDatum.rootLattice C) wt i = n i := by
    change (wt (Finsupp.single i 1) / (C.d i : ℤ)).toNat = n i
    rw [h, Int.mul_ediv_cancel_left _ (hd i), Int.toNat_natCast]
  have hK (μ : I →₀ ℤ) : Canon.VermaModule.weightExp C.toOther (fun l => (n l : ℤ)) μ = wt μ := by
    induction μ using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single i m =>
      rw [← mul_one m, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_zsmul, h,
        Canon.VermaModule.weightExp, Finsupp.linearCombination_single, one_smul]
      rfl
  constructor
  · intro hu
    replace hu : u ∈ presentationIdeal (RootDatum.rootLattice C) wt := by
      refine (Submodule.Quotient.mk_eq_zero _).1 (Eq.trans ?_ hu)
      exact congrArg _ (mul_one u).symm
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with (⟨i, rfl⟩ | ⟨μ, rfl⟩) | ⟨i, rfl⟩
      · exact Ideal.subset_span (Or.inl (Or.inl ⟨i, (Uq.genericEquiv_E C i).symm⟩))
      · refine (Submodule.Quotient.mk_eq_zero _).1 ?_
        refine (Canon.QuantumGroup.HighestWeightModule.mk_eq_smul _).trans ?_
        rw [map_sub, Uq.genericEquiv_K, AlgEquiv.commutes, sub_smul, algebraMap_smul,
          Canon.QuantumGroup.K_smul_highestWeightVector, hK]
        exact sub_self _
      · exact Ideal.subset_span (Or.inr ⟨i, by rw [map_pow, Uq.genericEquiv_F, hn]⟩)
    | zero => exact map_zero (Uq.genericEquiv C) ▸ zero_mem _
    | add a b _ _ ha hb => exact map_add (Uq.genericEquiv C) a b ▸ add_mem ha hb
    | smul c a _ ha => exact map_mul (Uq.genericEquiv C) c a ▸ Ideal.mul_mem_left _ _ ha
  · intro hu
    obtain ⟨y, rfl⟩ := (Uq.genericEquiv C).symm.surjective u
    rw [AlgEquiv.apply_symm_apply] at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · rw [← Uq.genericEquiv_E, AlgEquiv.symm_apply_apply]
        exact presented_E_smul_vector i
      · rw [map_sub, AlgEquiv.commutes, Canon.QuantumGroup.Ki_eq, ← Uq.genericEquiv_K,
          AlgEquiv.symm_apply_apply, sub_smul, algebraMap_smul]
        refine sub_eq_zero.2 ((presented_vector_mem_weightSpace _).trans ?_)
        change ((genericParameter ℚ ^ wt (Finsupp.single i 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • _ = _
        rw [h, zpow_mul, zpow_natCast]
        rfl
      · beta_reduce
        rw [← Uq.genericEquiv_F, map_pow, AlgEquiv.symm_apply_apply, ← hn]
        exact presented_F_pow_smul_vector i
    | zero => rw [map_zero, zero_smul]
    | add a b _ _ ha hb => rw [map_add, add_smul, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_eq_mul, map_mul, mul_smul, ha, smul_zero]

variable {P : Type*} [AddCommGroup P] {W : WeightLattice C P} {lam : P} {hlam : W.IsDominant lam}

/-- **The projection** of the negative part onto `V(λ)` is the official one, along the isomorphism
of the two modules `V(λ)`. -/
theorem apply_projHighestWeight
    {e : Canon.QuantumGroup.HighestWeightModule C.toOther (fun i => (W.coroot i lam).toNat)
        ≃ₗ[RatFunc ℚ] IntegrableModule W lam hlam}
    (he : e (Canon.QuantumGroup.highestWeightVector C.toOther _) =
      IntegrableModule.vector W lam hlam)
    (hs : ∀ (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) v,
      e (Uq.genericEquiv C u • v) = u • e v) (x : Canon.NegativeHalf C.toOther) :
    e (Canon.QuantumGroup.projHighestWeight C.toOther _ x) =
      highestWeightProjection W lam hlam (LusztigAlgebraB.ofOther C x) := by
  have hF (i : I) (v : IntegrableModule W lam hlam) :
      Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • v =
        LusztigAlgebraB.theta C i • v :=
    (DFunLike.congr_fun (IntegrableModule.rep_F C (labels W lam) (RootDatum.rootLattice C)
      (RootForm.rootWeight_root C (labels W lam)) i) _).trans (IntegrableModule.opF_apply C _ i v)
  induction x using Canon.NegativeHalf.induction_left with
  | one =>
    rw [Canon.QuantumGroup.projHighestWeight_one, he, map_one]
    exact (one_smul _ _).symm
  | theta l x ih =>
    rw [Canon.QuantumGroup.projHighestWeight_theta_mul, ← Uq.genericEquiv_F, hs, ih, hF, map_mul,
      LusztigAlgebraB.ofOther_theta, ← smul_eq_mul, map_smul]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha =>
    rw [map_smul, map_smul, ha, map_smul]
    exact (LinearMap.map_smul_of_tower _ c _).symm

end Published3.Links.HighestWeightModule
