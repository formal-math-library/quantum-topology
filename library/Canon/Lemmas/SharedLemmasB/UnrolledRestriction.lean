import Canon.Lemmas.QuantumGroup.SemiRestricted.HopfComparison
import Canon.QuantumGroup.SemiRestricted

/-!
# Weight modules of the unrolled quantum group without `H`

A weight module of the unrolled quantum group `U_q^H sl(2)` becomes a weight module of `U_q sl(2)`
when the action of `H` is forgotten. Both categories are graded by `ℂ / 2ℤ`, the first by the
weights and the second by the central element `K ^ r`. The two gradings agree:
`SharedLemmasB.hasDegree_forgetH_iff`.
-/

open Module.End QuantumGroup UnrolledSl2

namespace SharedLemmasB

variable {r : ℕ}

/-- A weight module of the unrolled quantum group with the action of `H` forgotten. -/
noncomputable def forgetH (X : WeightModuleB r) : SemiRestricted.WeightRep r :=
  ⟨{ V := X.obj.V, ρ := X.obj.ρ.comp (SemiRestricted.toUnrolled (rootQ r)) }, by
    obtain ⟨hE, hF, hK, -⟩ := SemiRestricted.toUnrolled_generators (q := rootQ r)
    refine ⟨top_unique (X.property.1.ge.trans (iSup_le fun μ v hv =>
      Submodule.mem_iSup_of_mem (CGP.qPow r μ) (mem_eigenspace_iff.2 ?_))), ?_, ?_⟩
    · rw [AlgHom.comp_apply, hK]
      exact X.property.2.1 μ v (mem_eigenspace_iff.1 hv)
    · rw [AlgHom.comp_apply, hE]
      exact X.property.2.2.1
    · rw [AlgHom.comp_apply, hF]
      exact X.property.2.2.2⟩

/-- The central element `K ^ r` acts on a vector of weight `μ` by `exp (π i μ)`. -/
theorem K_pow_apply (hr : r ≠ 0) (X : WeightModuleB r) {μ : ℂ} {v : X.obj.V}
    (hv : X.obj.ρ H v = μ • v) :
    (X.obj.ρ K ^ r) v = Complex.exp (Real.pi * Complex.I * μ) • v := by
  have h (n : ℕ) : (X.obj.ρ K ^ n) v = CGP.qPow r μ ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, X.property.2.1 μ v hv,
        smul_smul, pow_succ]
  rw [h, CGP.qPow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hr)]

/-- **The gradings** by the weights and by `K ^ r` agree. -/
theorem hasDegree_forgetH_iff (hr : r ≠ 0) (X : WeightModuleB r)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    SemiRestricted.WeightRep.hasDegree r g (forgetH X) ↔ WeightModuleB.hasDegree r g X := by
  have hd : SemiRestricted.WeightRep.hasDegree r g (forgetH X) ↔
      ∀ x : ℂ, (QuotientAddGroup.mk x : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g →
        X.obj.ρ K ^ r = Complex.exp (Real.pi * Complex.I * x) • (1 : Module.End ℂ X.obj.V) := by
    rw [← (SemiRestricted.toUnrolled_generators (q := rootQ r)).2.2.1]
    exact Iff.rfl
  have hexp (μ x : ℂ) : Complex.exp (Real.pi * Complex.I * μ) =
      Complex.exp (Real.pi * Complex.I * x) ↔
        (QuotientAddGroup.mk μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = QuotientAddGroup.mk x := by
    have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
    rw [Complex.exp_eq_exp_iff_exists_int, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨fun ⟨n, h⟩ => ⟨-n, mul_left_cancel₀ hπ ?_⟩, fun ⟨n, h⟩ => ⟨-n, ?_⟩⟩
    · push_cast [zsmul_eq_mul]
      linear_combination h
    · rw [zsmul_eq_mul] at h
      push_cast
      linear_combination (Real.pi * Complex.I) * h
  refine hd.trans ⟨?_, ?_⟩
  · intro h μ hμ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have h1 := K_pow_apply hr X hv.apply_eq_smul
    rw [h x rfl] at h1
    exact ((hexp _ _).1 (smul_left_injective ℂ hv.2 h1)).symm
  · rintro h x rfl
    have hS : eigenspace (X.obj.ρ K ^ r) (Complex.exp (Real.pi * Complex.I * x)) = ⊤ :=
      top_unique (X.property.1.ge.trans (iSup_le fun μ v hv => mem_eigenspace_iff.2 ?_))
    · exact LinearMap.ext fun v => mem_eigenspace_iff.1 (hS ▸ Submodule.mem_top)
    obtain rfl | hv0 := eq_or_ne v 0
    · simp
    rw [K_pow_apply hr X (mem_eigenspace_iff.1 hv), (hexp μ x).2
      (h μ (hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩))]

end SharedLemmasB
