import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.FlipExtension

/-!
# Vectors with a nonzero pairing twisted by the flip

A nonzero projection of `L 0` does not annihilate all elements of `L 1` of expectation zero, unless
the Jones projection is `1`. So for orthogonal projections `f`, `g` of `L 0` there are `a`, `b`
with `x = f a ⊠ 1` and `y = g b ⊠ 1` nonzero, orthogonal to `L 0 ⊠ L 0` and with `x* y = 0`. As the
flip of `y` commutes with `x`, its twisted pairing with `x` does not vanish.

## Main results

* `FarTopology.Subfactor.exists_mul_ne_zero_of_cexp_eq_zero`
* `FarTopology.Subfactor.exists_flipWitness`
* `FarTopology.Subfactor.flip_conj_mem_vnAlg`
-/

open scoped InnerProductSpace
open SmallIndexSubfactors VonNeumannAlgebra Subfactor Subfactor.Tower

universe u

namespace FarTopology.Subfactor

/-- An element of `T 0` with nonzero trace does not annihilate all elements of `T 1` of expectation
zero on the left, if the Markov constant is not `1`. -/
theorem exists_mul_ne_zero_of_cexp_eq_zero {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (h : IsAlgebraicJonesTower T e tr) (hτ : tr (e 1) ≠ 1) {f : B} (hf : f ∈ T 0)
    (htf : tr f ≠ 0) : ∃ a ∈ T 1, cexp T tr 0 a = 0 ∧ f * a ≠ 0 := by
  by_contra hc
  push Not at hc
  have hcx : ∀ z ∈ T 1, f * z = f * cexp T tr 0 z := fun z hz => by
    have hE : cexp T tr 0 z ∈ T 1 := h.mono 0 (cexp_mem T tr 0 z)
    have := hc (z - cexp T tr 0 z) (sub_mem hz hE) (by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (cexp T tr 0 z),
        cexp_add h hz ((T 1).smul_mem hE _), cexp_smul h _ hE,
        cexp_of_mem h (cexp_mem T tr 0 z), neg_one_smul, add_neg_cancel])
    rwa [mul_sub, sub_eq_zero] at this
  obtain ⟨n, u, v, huv⟩ := exists_isBasisPair h
  obtain ⟨w, hw⟩ : ∃ w, f = e 1 * w := by
    refine ⟨∑ i, f * cexp T tr 0 (u i) * v i, ?_⟩
    conv_lhs => rw [← mul_one f, ← huv.2.2, Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, hcx _ (huv.1 i), ← mul_assoc]
    exact congrArg (· * v i)
      (h.e_commute 0 (mul_mem hf (cexp_mem T tr 0 _))).symm
  have h1 : e 1 * f = f := by rw [hw, ← mul_assoc, h.e_mul_self 0]
  have h2 : tr f = tr f * tr (e 1) := by
    nth_rw 1 [← h1]
    rw [show e 1 * f = f * e 1 from h.e_commute 0 hf, h.markov 0 f (h.mono 0 hf)]
    ring
  exact hτ (mul_left_cancel₀ htf (by rw [mul_one, ← h2]))

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : VectorTower E)

/-- Conjugation by the flip unitary preserves the von Neumann algebra of the tensor square. -/
theorem flip_conj_mem_vnAlg {x : (A.tensorData A).Space →L[ℂ] (A.tensorData A).Space}
    (hx : x ∈ (A.tensorData A).vnAlg) :
    flipUnitary A * x * flipUnitary A ∈ (A.tensorData A).vnAlg := by
  refine mem_bicommutant_iff.2 fun g hg => ?_
  have h := mem_bicommutant_iff.1 hx (flipUnitary A * g * flipUnitary A) fun a ha => by
    obtain ⟨c, rfl⟩ := (A.tensorData A).mem_repAlg_iff.1 ha
    have e := hg _ ((A.tensorData A).mem_repAlg_iff.2 ⟨flipElem A c, rfl⟩)
    rw [← flipUnitary_conj_rep] at e
    have e' := congrArg (fun z => flipUnitary A * z * flipUnitary A) e
    simp only [← mul_assoc, flipUnitary_mul_self, one_mul] at e' ⊢
    simp only [mul_assoc, flipUnitary_mul_self, mul_one] at e' ⊢
    exact e'
  have h' := congrArg (fun z => flipUnitary A * z * flipUnitary A) h
  simp only [← mul_assoc, flipUnitary_mul_self, one_mul] at h' ⊢
  simp only [mul_assoc, flipUnitary_mul_self, mul_one] at h' ⊢
  exact h'

/-- A pure operator `a ⊠ 1` with `a` of expectation zero is orthogonal to `L 0 ⊠ L 0`. -/
theorem inner_rep_pure_mul_eq_zero {a : E →L[ℂ] E} (ha : a ∈ A.level 1)
    (hEa : cexp (fun k => (A.level k).toStarSubalgebra) A.tr 0 a = 0)
    {q : (A.tensorData A).Space →L[ℂ] (A.tensorData A).Space}
    (hq : q ∈ (A.tensorData A).subAlg (mixedLevel A A 0 0)) :
    ⟪(A.tensorData A).Ω,
      ((A.tensorData A).rep (A.pure A (A.mem_union ha) (A.mem_union (one_mem (A.level 0)))) * q)
        (A.tensorData A).Ω⟫_ℂ = 0 := by
  set D := A.tensorData A
  set c := A.pure A (A.mem_union ha) (A.mem_union (one_mem (A.level 0))) with hc
  rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, ← TracialData.rep_star, TracialData.rep_Ω]
  have hsub : D.vec '' (mixedLevel A A 0 0 : Set D.alg) ⊆
      {η | ⟪D.vec (star c), η⟫_ℂ = 0} := by
    rintro _ ⟨w, hw, rfl⟩
    show ⟪D.vec (star c), D.vec w⟫_ℂ = 0
    rw [TracialData.inner_vec, star_star, A.tensorData_tr A, MulMemClass.coe_mul]
    refine tensorAlg_induction (P := fun z => ⟪A.tensorVecTrace A,
        ((c : TensorSpace E E →L[ℂ] TensorSpace E E) * z) (A.tensorVecTrace A)⟫_ℂ = 0)
      (fun p hp r hr => ?_)
      (fun u v hu hv => by rw [mul_add, add_apply, inner_add_right, hu, hv, add_zero])
      ((mem_mixedLevel A A).1 hw)
    rw [hc, show ((A.pure A (A.mem_union ha) (A.mem_union (one_mem (A.level 0))) : D.alg) :
      TensorSpace E E →L[ℂ] TensorSpace E E) = opTensor a 1 from rfl, opTensor_mul,
      A.inner_opTensor A, ← tr_cexp_mul A.algebraic ha hp, hEa, zero_mul, map_zero, zero_mul]
  exact closure_minimal hsub (isClosed_eq (by fun_prop) continuous_const)
    (TracialData.apply_Ω_mem_closure hq)

/-- **A pairing twisted by the flip that does not vanish.** -/
theorem exists_flipWitness {f g : E →L[ℂ] E} (hf : f ∈ A.level 0) (hg : g ∈ A.level 0)
    (hfs : star f = f) (hfg : f * g = 0) (htf : A.tr f ≠ 0) (htg : A.tr g ≠ 0)
    (hτ : A.tr (A.proj 1) ≠ 1) :
    ∃ x ∈ (A.tensorData A).subAlg (mixedLevel A A 1 0),
      ∃ y ∈ (A.tensorData A).subAlg (mixedLevel A A 1 0),
        (∀ q ∈ (A.tensorData A).subAlg (mixedLevel A A 0 0),
          ⟪(A.tensorData A).Ω, (x * q) (A.tensorData A).Ω⟫_ℂ = 0) ∧
        (∀ q ∈ (A.tensorData A).subAlg (mixedLevel A A 0 0),
          ⟪(A.tensorData A).Ω, (y * q) (A.tensorData A).Ω⟫_ℂ = 0) ∧
        star x * y = 0 ∧
        ⟪(A.tensorData A).Ω, (star (x * (flipUnitary A * y * flipUnitary A)) *
          (flipUnitary A * y * flipUnitary A * x)) (A.tensorData A).Ω⟫_ℂ ≠ 0 := by
  have h := A.algebraic
  let T : ℕ → StarSubalgebra ℂ (E →L[ℂ] E) := fun k => (A.level k).toStarSubalgebra
  obtain ⟨a, ha, hEa, ha0⟩ := exists_mul_ne_zero_of_cexp_eq_zero h hτ hf htf
  obtain ⟨b, hb, hEb, hb0⟩ := exists_mul_ne_zero_of_cexp_eq_zero h hτ hg htg
  have hfa : f * a ∈ A.level 1 := mul_mem (h.mono 0 hf) ha
  have hgb : g * b ∈ A.level 1 := mul_mem (h.mono 0 hg) hb
  have hu := A.mem_union hfa
  have hv := A.mem_union hgb
  have h1 := A.mem_union (one_mem (A.level 0))
  refine ⟨_, TracialData.rep_mem_subAlg (pure_mem_mixedLevel A A hfa (one_mem _)), _,
    TracialData.rep_mem_subAlg (pure_mem_mixedLevel A A hgb (one_mem _)),
    fun q hq => inner_rep_pure_mul_eq_zero A hfa (by rw [cexp_mul_left h hf ha, hEa, mul_zero]) hq,
    fun q hq => inner_rep_pure_mul_eq_zero A hgb (by rw [cexp_mul_left h hg hb, hEb, mul_zero]) hq,
    ?_, ?_⟩
  · rw [← TracialData.rep_star, ← TracialData.rep_mul, ← map_zero (A.tensorData A).repHom]
    refine congrArg (A.tensorData A).rep (Subtype.ext ?_)
    show star (opTensor (f * a) (1 : E →L[ℂ] E)) * opTensor (g * b) 1 = 0
    rw [star_opTensor, opTensor_mul, star_mul, hfs, ← mul_assoc, mul_assoc (star a) f g, hfg]
    exact ext_tensorVec fun x y => by simp
  · rw [flipUnitary_conj_rep_pure A hv h1, ← TracialData.rep_mul, ← TracialData.rep_mul,
      ← TracialData.rep_star, ← TracialData.rep_mul, TracialData.inner_Ω_rep, A.tensorData_tr A]
    simp only [VectorTower.pure, MulMemClass.coe_mul, StarMemClass.coe_star]
    rw [opTensor_mul, opTensor_mul, star_opTensor, opTensor_mul, A.inner_opTensor A, mul_one,
      one_mul, mul_one, one_mul]
    obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos 1 (f * a) hfa ha0
    obtain ⟨s, hs, hs'⟩ := h.tr_star_mul_self_pos 1 (g * b) hgb hb0
    rw [hr', hs']
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.ofReal_ne_zero.2 hs.ne')

end FarTopology.Subfactor
