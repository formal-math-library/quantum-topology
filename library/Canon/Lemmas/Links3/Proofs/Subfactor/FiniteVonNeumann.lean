import Canon.Bridge.Proofs.Subfactor.Algebra
import Canon.Lemmas.Links3.Proofs.Subfactor.LeftMultiplications
import Canon.Lemmas.Subfactor.Transport.Normality

/-!
# Finite von Neumann algebras and II₁ factors with and without a Hilbert space

Some proofs describe a finite von Neumann algebra `M` without a Hilbert space, as a C⋆-algebra with
a faithful trace whose unit ball is complete for the norm of the trace. The left multiplications of
such an `M` on `L²(M)` form an official von Neumann algebra with a trace, and every official von
Neumann algebra with a trace arises in this way. The II₁ factors of the proofs are the official
ones.

## Main definitions

* `Published3.Links.FiniteVonNeumann.leftAlgebra M`: the left multiplications on `L²(M)`.
* `Published3.Links.FiniteVonNeumann.leftAlgebraEquiv M`: `M` and its left multiplications.

## Main results

* `Published3.Links.FiniteVonNeumann.isTrace_leftAlgebra`
* `Published3.Links.FiniteVonNeumann.exists_finiteVonNeumannAlgebra`
* `Published3.Links.FiniteVonNeumann.iIOneFactor_iff_isIIOneFactor`
-/

open scoped ComplexOrder InnerProductSpace
open Filter Topology Canon Canon.FiniteVonNeumannAlgebra

universe u v

namespace Published3.Links.FiniteVonNeumann

open LeftMultiplications (vectorTrace vectorTrace_leftMul)

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- A vector of `L²(M)` that is bounded relative to `M` is the image of an element of `M`. -/
theorem exists_toL2_eq {ξ : L2 M} {C : ℝ} (hC : 0 < C)
    (h : ∀ a b : M, ‖⟪toL2 (a * b), ξ⟫_ℂ‖ ≤ C * ‖toL2 a‖ * ‖toL2 b‖) : ∃ a : M, toL2 a = ξ := by
  let _ := CStarAlgebra.spectralOrder M
  have := CStarAlgebra.spectralOrderedRing M
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1
    (BoundedVector.mem_closure_image_closedBall (tracePos M) toL2 inner_toL2 hC.le
      (denseRange_toL2 ξ) h)
  choose x hx hvx using hv
  set c : ℂ := ((C⁻¹ : ℝ) : ℂ) with hc
  have hball : ∀ n, ‖c • x n‖ ≤ 1 := fun n => by
    rw [norm_smul, hc, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hC.le),
      inv_mul_le_one₀ hC]
    exact mem_closedBall_zero_iff.1 (hx n)
  have htend : Tendsto (fun n => toL2 (c • x n)) atTop (𝓝 (c • ξ)) := by
    simp only [map_smul, hvx]
    exact hlim.const_smul c
  obtain ⟨a, -, halim⟩ := FiniteVonNeumannAlgebra.complete_unitBall _ hball fun ε hε => by
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 htend.cauchySeq _ (Real.sqrt_pos.2 hε)
    refine ⟨K, fun m hm n hn => ?_⟩
    rw [← norm_toL2_sq, map_sub, ← dist_eq_norm]
    calc _ < Real.sqrt ε ^ 2 := by gcongr; exact hK m hm n hn
      _ = ε := Real.sq_sqrt hε.le
  have hlim' : Tendsto (fun n => toL2 (c • x n)) atTop (𝓝 (toL2 a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := halim.sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    rw [← norm_toL2_sq, Real.sqrt_sq (norm_nonneg _), map_sub]
  refine ⟨(C : ℂ) • a, ?_⟩
  rw [map_smul, tendsto_nhds_unique hlim' htend, smul_smul, hc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hC.ne', Complex.ofReal_one, one_smul]

/-- The adjoint of a right multiplication is the right multiplication by the adjoint. -/
theorem inner_rightMul (b : M) (η ζ : L2 M) :
    ⟪rightMul b η, ζ⟫_ℂ = ⟪η, rightMul (star b) ζ⟫_ℂ := by
  refine denseRange_toL2.induction_on₂
    (p := fun η ζ => ⟪rightMul b η, ζ⟫_ℂ = ⟪η, rightMul (star b) ζ⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y => ?_) η ζ
  rw [rightMul_toL2, rightMul_toL2, inner_toL2, inner_toL2, star_mul, tr_mul_comm, ← mul_assoc,
    tr_mul_comm]

variable (M) in
/-- The left multiplications on `L²(M)` by the elements of a finite von Neumann algebra `M`. They
form a von Neumann algebra. -/
noncomputable def leftAlgebra : VonNeumannAlgebra (L2 M) where
  toStarSubalgebra := (leftMul (M := M)).range
  centralizer_centralizer' := by
    refine Set.Subset.antisymm (fun T hT => ?_) Set.subset_centralizer_centralizer
    have happ : ∀ b : M, T (toL2 b) = rightMul b (T (toL2 1)) := fun b => by
      have h := hT (rightMul b) (by rintro _ ⟨a, rfl⟩; exact leftMul_comp_rightMul a b)
      simpa using congrArg (fun R : L2 M →L[ℂ] L2 M => R (toL2 1)) h.symm
    obtain ⟨a, h⟩ := exists_toL2_eq (ξ := T (toL2 1)) (C := ‖T‖ + 1) (by positivity)
      fun a b => by
        rw [← rightMul_toL2, inner_rightMul, ← happ]
        refine (norm_inner_le_norm _ _).trans ?_
        calc ‖toL2 a‖ * ‖T (toL2 (star b))‖ ≤ ‖toL2 a‖ * (‖T‖ * ‖toL2 b‖) := by
              gcongr
              exact (T.le_opNorm _).trans_eq (by rw [norm_toL2_star])
          _ ≤ (‖T‖ + 1) * ‖toL2 a‖ * ‖toL2 b‖ := by
              nlinarith [mul_nonneg (norm_nonneg (toL2 a)) (norm_nonneg (toL2 b))]
    refine ⟨a, ContinuousLinearMap.ext fun η => congrFun (denseRange_toL2.equalizer
      (leftMul a).continuous T.continuous (funext fun b => ?_)) η⟩
    simp only [Function.comp_apply]
    rw [happ, ← h, rightMul_toL2, leftMul_toL2]

variable (M) in
/-- A finite von Neumann algebra is isomorphic to the von Neumann algebra of its left
multiplications. -/
noncomputable def leftAlgebraEquiv : M ≃⋆ₐ[ℂ] (leftAlgebra M).toStarSubalgebra :=
  StarAlgEquiv.ofInjective leftMul leftMul_injective

variable (M) in
/-- The functional of the vector of `1` is a trace on the left multiplications, and it restricts to
the trace of `M`. -/
theorem isTrace_leftAlgebra : (leftAlgebra M).IsTrace (vectorTrace M) := by
  refine ⟨⟨fun n => if n = 0 then toL2 1 else 0, ?_, fun x _ => ?_⟩, ?_, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp [Finset.notMem_singleton.1 hn]
  · rw [tsum_eq_single 0 fun n hn => by simp [hn]]
    rfl
  · rw [← map_one leftMul, vectorTrace_leftMul, tr_one]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change vectorTrace M (leftMul x * leftMul y) = vectorTrace M (leftMul y * leftMul x)
    rw [← map_mul, ← map_mul, vectorTrace_leftMul, vectorTrace_leftMul, tr_mul_comm]
  · rintro _ ⟨x, rfl⟩ h
    change vectorTrace M (star (leftMul x) * leftMul x) = 0 at h
    rw [← map_star, ← map_mul, vectorTrace_leftMul] at h
    change leftMul x = 0
    rw [eq_zero_of_trace_star_mul_self_re_le_zero (a := x) (by rw [h]; rfl), map_zero]

/-- Every official von Neumann algebra with a trace is isomorphic to a finite von Neumann algebra of
the proofs, by an isomorphism that preserves the trace. -/
theorem exists_finiteVonNeumannAlgebra {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} (hτ : N.IsTrace τ) :
    ∃ (M : Type v) (_ : CStarAlgebra M) (_ : FiniteVonNeumannAlgebra M)
      (θ : M ≃⋆ₐ[ℂ] N.toStarSubalgebra), ∀ x, tr x = τ (θ x) := by
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  have hsq : ∀ x ∈ N, τ (star x * x) = ((‖VonNeumannAlgebra.ampApply Ξ x‖ ^ 2 : ℝ) : ℂ) :=
    fun x hx => by rw [hΞ _ (mul_mem (star_mem hx) hx), VonNeumannAlgebra.vecSum_star_mul_self]
  have hre : ∀ a ∈ N, ∀ b ∈ N, (τ (star (a - b) * (a - b))).re =
      ‖VonNeumannAlgebra.ampApply Ξ (a - b)‖ ^ 2 := fun a ha b hb => by
    rw [hsq _ (sub_mem ha hb), Complex.ofReal_re]
  have : IsClosed (N.toStarSubalgebra : Set (H →L[ℂ] H)) := Canon.VonNeumannAlgebra.isClosed N
  let _ : CStarAlgebra N.toStarSubalgebra := StarSubalgebra.cstarAlgebra N.toStarSubalgebra
  refine ⟨N.toStarSubalgebra, inferInstance,
    { tr :=
        { toFun := fun a => τ a
          map_add' := fun a b => hτ.map_add a.2 b.2
          map_smul' := fun c a => hτ.map_smul c a.2 }
      tr_mul_comm := fun a b => hτ.mul_comm a.2 b.2
      tr_one := hτ.map_one
      tr_star_mul_self_pos := fun a ha => by
        show 0 < τ (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H))
        rw [hsq _ a.2]
        exact_mod_cast pow_pos (norm_pos_iff.2 fun h => ha (Subtype.ext (hΞf _ a.2 h))) 2
      complete_unitBall := fun x hx hc => ?_ }, StarAlgEquiv.refl ℂ _, fun x => rfl⟩
  have hcauchy : CauchySeq fun n => VonNeumannAlgebra.ampApply Ξ (x n : H →L[ℂ] H) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨K, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← VonNeumannAlgebra.ampApply_sub]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le
      (by rw [← hre _ (x m).2 _ (x n).2]; exact hK m hm n hn)
  obtain ⟨a, ha, ha1, hlim⟩ :=
    VonNeumannAlgebra.exists_limit_ampApply N Ξ hΞf (fun n => (x n).2) hx hcauchy
  exact ⟨⟨a, ha⟩, ha1, hlim.congr fun n => (hre _ (x n).2 _ ha).symm⟩

section Factor

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : VonNeumannAlgebra H}

omit [FiniteVonNeumannAlgebra M] in
/-- A C⋆-algebra has trivial centre exactly when a von Neumann algebra isomorphic to it is a
factor. -/
theorem center_eq_iff_isFactorB (θ : M ≃⋆ₐ[ℂ] N.toStarSubalgebra) :
    Set.center M = Set.range (algebraMap ℂ M) ↔ N.IsFactorB := by
  have hsurj := EquivLike.surjective θ
  have hinj := EquivLike.injective θ
  have hscalar : ∀ c : ℂ, (θ (algebraMap ℂ M c) : H →L[ℂ] H) = c • 1 := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    rfl
  refine ⟨fun h z hz hz' => ?_, fun h => Set.Subset.antisymm (fun z hz => ?_) ?_⟩
  · obtain ⟨w, hw⟩ := hsurj ⟨z, hz⟩
    have hc : w ∈ Set.center M := Semigroup.mem_center_iff.2 fun y => hinj (by
      rw [map_mul, map_mul, hw]
      exact Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hz' _ (θ y).2))
    rw [h] at hc
    obtain ⟨c, rfl⟩ := hc
    exact ⟨c, (congrArg Subtype.val hw).symm.trans (hscalar c)⟩
  · obtain ⟨c, hc⟩ := h (θ z) (θ z).2 (VonNeumannAlgebra.mem_commutant_iff.2 fun g hg => by
      obtain ⟨y, hy⟩ := hsurj ⟨g, hg⟩
      have := congrArg θ (Semigroup.mem_center_iff.1 hz y)
      rw [map_mul, map_mul, hy] at this
      exact congrArg Subtype.val this)
    exact ⟨c, hinj (Subtype.ext ((hscalar c).trans hc.symm))⟩
  · rintro _ ⟨c, rfl⟩
    exact Semigroup.mem_center_iff.2 fun g => (Algebra.commutes c g).symm

/-- **Factors of type II₁.** A finite von Neumann algebra of the proofs is a II₁ factor exactly when
the official von Neumann algebras isomorphic to it, on any Hilbert space, are factors of type II₁.
One of these is `leftAlgebra M`, and every official factor of type II₁ occurs
(`exists_finiteVonNeumannAlgebra`). -/
theorem iIOneFactor_iff_isIIOneFactor (θ : M ≃⋆ₐ[ℂ] N.toStarSubalgebra) :
    IIOneFactor M ↔ N.IsIIOneFactor := by
  refine ⟨fun h => ⟨(center_eq_iff_isFactorB θ).1 h.center_eq, fun hfin =>
    h.not_finiteDimensional ?_, ?_⟩, fun h => ⟨(center_eq_iff_isFactorB θ).2 h.1, fun hfin =>
    h.2.1 ?_⟩⟩
  · exact Module.Finite.of_injective θ.toAlgEquiv.toLinearMap θ.injective
  · exact (isTrace_leftAlgebra M).exists_isTrace_of_starAlgEquiv
      ((center_eq_iff_isFactorB (leftAlgebraEquiv M)).1 h.center_eq)
      ((leftAlgebraEquiv M).symm.trans θ)
  · exact Module.Finite.of_surjective θ.toAlgEquiv.toLinearMap θ.surjective

end Factor

end Published3.Links.FiniteVonNeumann
