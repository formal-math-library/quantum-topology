import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Tori are reductive

The characters of a torus are eigenvectors of all translations, so the unit is the only unipotent
point.

## Main results

* `HopfAlgebra.isReductive_addMonoidAlgebra`: a torus is reductive.
-/

open TensorProduct HopfPoint

namespace HopfAlgebra

/-- The unit is the only unipotent point of a torus. -/
theorem eq_counit_of_isUnipotentPoint {k K Λ : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup Λ] {h : K ⊗[k] AddMonoidAlgebra k Λ →ₐ[K] K} (hu : IsUnipotentPoint K h) :
    h = Bialgebra.counitAlgHom K (K ⊗[k] AddMonoidAlgebra k Λ) := by
  have key (l : Λ) : h (1 ⊗ₜ[k] .single l 1) = 1 := by
    set x : K ⊗[k] AddMonoidAlgebra k Λ := 1 ⊗ₜ[k] .single l 1 with hx
    have hεx : Bialgebra.counitAlgHom K (K ⊗[k] AddMonoidAlgebra k Λ) x = 1 := by
      rw [hx, counit_one_tmul, AddMonoidAlgebra.counit_single]
      simp
    have hpow (n : ℕ) : (((rightTranslation K h).toLinearMap - 1) ^ n) x = (h x - 1) ^ n • x := by
      induction n with
      | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
      | succ n ih =>
        have ht : translate h x = h x • x := by
          rw [hx, translate_one_tmul, AddMonoidAlgebra.comul_single]
          simp [TensorProduct.smul_tmul']
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, sub_one_apply]
        rw [show rightTranslation K h x = h x • x from ht, pow_succ, mul_smul, sub_smul, one_smul]
    obtain ⟨n, hn⟩ := hu x
    rw [hpow] at hn
    have h₁ := congrArg (Bialgebra.counitAlgHom K (K ⊗[k] AddMonoidAlgebra k Λ)) hn
    rw [map_smul, hεx, map_zero, smul_eq_mul, mul_one] at h₁
    exact sub_eq_zero.1 (IsNilpotent.eq_zero ⟨n, h₁⟩)
  have h₂ : (h.restrictScalars k).comp Algebra.TensorProduct.includeRight =
      ((Bialgebra.counitAlgHom K (K ⊗[k] AddMonoidAlgebra k Λ)).restrictScalars k).comp
        Algebra.TensorProduct.includeRight := by
    refine AddMonoidAlgebra.algHom_ext (fun l => (key l).trans ?_) (Subsingleton.elim _ _)
    simp
  exact baseChange_algHom_ext (DFunLike.congr_fun h₂)

/-- **Tori are reductive.** -/
theorem isReductive_addMonoidAlgebra (k Λ : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [AddCommGroup Λ] [Module.Finite ℤ Λ] : IsReductive k (AddMonoidAlgebra k Λ) := by
  have : AddMonoid.FG Λ := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  have : Algebra.FiniteType k (AddMonoidAlgebra k Λ) := AddMonoidAlgebra.finiteType_of_fg k Λ
  refine ⟨smooth_of_charZero, ⟨⟨isHopfIdeal_ker_counit _ _, smooth_quotient_ker_counit _ _,
    connectedSpace_quotient_ker_counit _ _, fun R _ _ g h hh => ?_⟩, fun h hh => ?_⟩,
    fun J hJ => ?_⟩
  · rw [(forall_mem_ker_counit_iff h).1 hh, mul_one, mul_inv_cancel]
    exact (forall_mem_ker_counit_iff 1).2 rfl
  · rw [eq_counitAlgHom_of_forall_mem_ker hh]
    intro b
    refine ⟨1, ?_⟩
    rw [pow_one]
    change translate _ b - b = 0
    rw [translate_counit]
    exact sub_self b
  · have := hJ.1.smooth
    have : Algebra.FiniteType (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] AddMonoidAlgebra k Λ) :=
      Algebra.FiniteType.baseChange _
    exact ker_counit_le_of_forall_eq_counit hJ.1.isHopfIdeal fun h hh =>
      eq_counit_of_isUnipotentPoint (hJ.2 h hh)

end HopfAlgebra
