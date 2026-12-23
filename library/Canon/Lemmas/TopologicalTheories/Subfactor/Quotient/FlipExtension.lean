import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.Flip
import Canon.Lemmas.Subfactor.TowerFourier
import Canon.Lemmas.Subfactor.TowerPositive
import Canon.Lemmas.VonNeumann.TraceStarEquiv

/-!
# The flip does not extend to the overfactor

An element of `L 1 ⊠ L 0` that commutes with `L 0 ⊠ 1` and is orthogonal to `1 ⊠ L 0` is zero when
`L 0` has scalar relative commutant in `L 1`. An automorphism of the factor `L 1 ⊠ L 0` extending
the flip of `L 0 ⊠ L 0` would carry `a ⊠ 1`, `a` orthogonal to `L 0`, to such an element, so there
is none when `L 0 ≠ L 1`.

## Main result

* `FarTopology.Subfactor.false_of_flip_extends`
-/

open scoped InnerProductSpace
open SmallIndexSubfactors VonNeumannAlgebra Subfactor.Tower

namespace FarTopology.Subfactor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : VectorTower E)

/-- An element of `L 1 ⊠ L 0` commuting with `L 0 ⊠ 1` and orthogonal to `1 ⊠ L 0` is zero. -/
theorem eq_zero_of_commute_left (hsc : A.HasScalarCommutant 0 1)
    {x : (A.tensorData A).Space →L[ℂ] (A.tensorData A).Space}
    (hx : x ∈ (A.tensorData A).subAlg (mixedLevel A A 1 0))
    (hcomm : ∀ p (hp : p ∈ A.level 0),
      x * (A.tensorData A).rep (A.pure A (A.mem_union hp) (A.mem_union (one_mem (A.level 0)))) =
        (A.tensorData A).rep (A.pure A (A.mem_union hp) (A.mem_union (one_mem (A.level 0)))) * x)
    (horth : ∀ b (hb : b ∈ A.level 0), ⟪x (A.tensorData A).Ω,
      (A.tensorData A).vec (A.pure A (A.mem_union (one_mem (A.level 0))) (A.mem_union hb))⟫_ℂ = 0) :
    x = 0 := by
  have hxV := TracialData.subAlg_le_vnAlg _ hx
  obtain ⟨J, hJvec, hJ⟩ := A.exists_embedding A
  set ξ := J (x (A.tensorData A).Ω) with hξ
  have hpair : ∀ c : (A.tensorData A).alg, ⟪x (A.tensorData A).Ω, (A.tensorData A).vec c⟫_ℂ =
      ⟪ξ, (c : TensorSpace E E →L[ℂ] TensorSpace E E) (A.tensorVecTrace A)⟫_ℂ := fun c => by
    rw [hξ, ← hJvec, hJ]
  have hop : ∀ a ∈ A.level 1, ∀ b ∈ A.level 0,
      ⟪ξ, tensorVec (a A.vec) (b A.vec)⟫_ℂ = 0 := fun a ha b hb => by
    have hcl : ∀ p ∈ A.level 0, ∀ p' ∈ A.level 1, ⟪sliceFst (b A.vec) ξ, (p * p') A.vec⟫_ℂ =
        ⟪sliceFst (b A.vec) ξ, (p' * p) A.vec⟫_ℂ := fun p hp p' hp' => by
      rw [inner_sliceFst, inner_sliceFst]
      have h := TracialData.inner_vec_star_mul_apply_Ω hxV
        (b := star (A.pure A (A.mem_union hp) (A.mem_union (one_mem (A.level 0)))))
        (by
          have hstar : star (A.pure A (A.mem_union hp) (A.mem_union (one_mem (A.level 0)))) =
              A.pure A (A.mem_union (star_mem hp)) (A.mem_union (one_mem (A.level 0))) :=
            Subtype.ext (by simp [VectorTower.pure, star_opTensor])
          rw [hstar]
          exact (hcomm _ (star_mem hp)).symm)
        (A.pure A (A.mem_union hp') (A.mem_union hb))
      rw [star_star, ← inner_conj_symm, ← inner_conj_symm ((A.tensorData A).vec _) (x _),
        (starRingEnd ℂ).injective.eq_iff, hpair, hpair] at h
      simpa [VectorTower.pure, opTensor_mul, VectorTower.tensorVecTrace] using h
    have h1 := A.inner_eq_mul_of_central (Nat.zero_le 1) hsc hcl ha
    rw [inner_sliceFst, inner_sliceFst] at h1
    have h2 := horth b hb
    rw [hpair] at h2
    rw [h1, show ⟪ξ, tensorVec A.vec (b A.vec)⟫_ℂ = 0 by
      simpa [VectorTower.pure, VectorTower.tensorVecTrace] using h2, zero_mul]
  refine (A.tensorData A).eq_zero_of_apply_Ω_eq_zero hxV ?_
  have hsub : (A.tensorData A).vec '' (mixedLevel A A 1 0 : Set (A.tensorData A).alg) ⊆
      {η | ⟪x (A.tensorData A).Ω, η⟫_ℂ = 0} := by
    rintro _ ⟨c, hc, rfl⟩
    show ⟪_, (A.tensorData A).vec c⟫_ℂ = 0
    rw [hpair]
    refine tensorAlg_induction (P := fun z => ⟪ξ, z (A.tensorVecTrace A)⟫_ℂ = 0)
      (fun a ha b hb => ?_) (fun u v hu hv => by rw [add_apply, inner_add_right, hu, hv, add_zero])
      ((mem_mixedLevel A A).1 hc)
    simpa [VectorTower.tensorVecTrace] using hop a ha b hb
  exact (inner_self_eq_zero (𝕜 := ℂ)).1 (closure_minimal hsub
    (isClosed_eq (by fun_prop) continuous_const) (TracialData.apply_Ω_mem_closure hx))

/-- The exchange carries a pure operator to the exchanged one, on the space of the square. -/
theorem flipUnitary_conj_rep_pure {p q : E →L[ℂ] E} (hp : p ∈ A.union) (hq : q ∈ A.union) :
    flipUnitary A * (A.tensorData A).rep (A.pure A hp hq) * flipUnitary A =
      (A.tensorData A).rep (A.pure A hq hp) :=
  (flipUnitary_conj_rep A _).trans
    (congrArg (A.tensorData A).rep (Subtype.ext (vectorFlip_conj_opTensor p q)))

/-- The inner product of two pure vectors. -/
theorem inner_vec_pure {p q p' q' : E →L[ℂ] E} (hp : p ∈ A.union) (hq : q ∈ A.union)
    (hp' : p' ∈ A.union) (hq' : q' ∈ A.union) :
    ⟪(A.tensorData A).vec (A.pure A hp hq), (A.tensorData A).vec (A.pure A hp' hq')⟫_ℂ =
      A.tr (star p * p') * A.tr (star q * q') := by
  rw [TracialData.inner_vec, A.tensorData_tr A]
  simp only [VectorTower.pure, MulMemClass.coe_mul, StarMemClass.coe_star, star_opTensor,
    opTensor_mul]
  exact A.inner_opTensor A _ _

/-- An automorphism that exchanges two families of operators kills what commutes with one and is
orthogonal at a tracial vector to the other, when this makes an operator zero. -/
theorem coe_eq_zero_of_exchange {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} {Ω : H} (hR : R.IsFactorB)
    (htr : R.IsTrace fun x => ⟪Ω, x Ω⟫_ℂ) (θ : R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)
    {ι : Type*} {g g' : ι → R.toStarSubalgebra} (hg : ∀ i, (θ (g i)).1 = (g' i).1)
    (hg' : ∀ i, (θ (g' i)).1 = (g i).1)
    (hzero : ∀ x ∈ R, (∀ i, x * (g i).1 = (g i).1 * x) →
      (∀ i, ⟪x Ω, (g' i).1 Ω⟫_ℂ = 0) → x = 0)
    {w : R.toStarSubalgebra} (hw : ∀ i, w.1 * (g' i).1 = (g' i).1 * w.1)
    (horth : ∀ i, ⟪w.1 Ω, (g i).1 Ω⟫_ℂ = 0) : w.1 = 0 := by
  have h0 : (θ w).1 = 0 := by
    refine hzero _ (θ w).2 (fun i => ?_) fun i => ?_
    · rw [← hg' i, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, ← map_mul, ← map_mul,
        show w * g' i = g' i * w from Subtype.ext (hw i)]
    · have e : ⟪Ω, (θ (star w * g i)).1 Ω⟫_ℂ = ⟪Ω, (star w * g i).1 Ω⟫_ℂ :=
        htr.apply_starAlgEquiv hR htr θ (star w * g i)
      rw [map_mul, map_star] at e
      simp only [MulMemClass.coe_mul, StarMemClass.coe_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hg] at e
      exact e.trans (horth i)
  have e : w = 0 := EquivLike.injective θ ((Subtype.ext h0).trans (map_zero θ).symm)
  rw [e]; rfl

/-- **The flip does not extend.** No automorphism of the factor `L 1 ⊠ L 0` restricts to the flip
on `L 0 ⊠ L 0`. -/
theorem false_of_flip_extends (hsc : A.HasScalarCommutant 0 1) (hne : A.level 0 ≠ A.level 1)
    {R : VonNeumannAlgebra (A.tensorData A).Space}
    (hRdef : R = (A.tensorData A).subAlg (mixedLevel A A 1 0)) (hR : R.IsFactorB)
    (θ : R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)
    (hθ : ∀ z : R.toStarSubalgebra, (z : (A.tensorData A).Space →L[ℂ] (A.tensorData A).Space) ∈
        (A.tensorData A).subAlg (mixedLevel A A 0 0) →
      (θ z : (A.tensorData A).Space →L[ℂ] (A.tensorData A).Space) =
        flipUnitary A * z * flipUnitary A) : False := by
  have h := A.algebraic
  have h1 : (1 : E →L[ℂ] E) ∈ A.level 0 := one_mem _
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ A.level 1, y ∉ A.level 0 := by
    by_contra hc
    push Not at hc
    exact hne (SetLike.ext fun z => ⟨fun hz => h.mono 0 hz, hc z⟩)
  let T : ℕ → StarSubalgebra ℂ (E →L[ℂ] E) := fun k => (A.level k).toStarSubalgebra
  have hc1 : cexp T A.tr 0 y ∈ T 1 := h.mono 0 (cexp_mem T A.tr 0 y)
  obtain ⟨a, ha, hEa, ha0⟩ : ∃ a ∈ A.level 1, cexp T A.tr 0 a = 0 ∧ a ≠ 0 := by
    refine ⟨y - cexp T A.tr 0 y, sub_mem hy hc1, ?_, fun e => hy0 ?_⟩
    · rw [sub_eq_add_neg, ← neg_one_smul ℂ (cexp T A.tr 0 y),
        cexp_add h hy ((T 1).smul_mem hc1 _), cexp_smul h _ hc1,
        cexp_of_mem h (cexp_mem T A.tr 0 y), neg_one_smul, add_neg_cancel]
    · rw [show y = cexp T A.tr 0 y from sub_eq_zero.1 e]
      exact cexp_mem T A.tr 0 y
  have hmem : ∀ {p q : E →L[ℂ] E} (hp : p ∈ A.level 1) (hq : q ∈ A.level 0),
      (A.tensorData A).rep (A.pure A (A.mem_union hp) (A.mem_union hq)) ∈ R := fun hp hq =>
    hRdef ▸ TracialData.rep_mem_subAlg (pure_mem_mixedLevel A A hp hq)
  have hflip : ∀ {p q : E →L[ℂ] E} (hp : p ∈ A.level 0) (hq : q ∈ A.level 0),
      (θ ⟨_, hmem (h.mono 0 hp) hq⟩).1 =
        (A.tensorData A).rep (A.pure A (A.mem_union hq) (A.mem_union hp)) := fun {p q} hp hq => by
    rw [hθ _ (TracialData.rep_mem_subAlg (pure_mem_mixedLevel A A hp hq))]
    exact flipUnitary_conj_rep_pure A _ _
  have hw0 := coe_eq_zero_of_exchange (ι := {p // p ∈ A.level 0}) hR
    (hRdef ▸ TracialData.isTrace_subAlg _) θ
    (g := fun p => ⟨_, hmem (h.mono 0 p.2) h1⟩) (g' := fun p => ⟨_, hmem (h.mono 0 h1) p.2⟩)
    (fun p => hflip p.2 h1) (fun p => hflip h1 p.2)
    (fun x hx hc ho => eq_zero_of_commute_left A hsc (hRdef.le hx) (fun p hp => hc ⟨p, hp⟩)
      fun b hb => by simpa only [TracialData.rep_Ω] using ho ⟨b, hb⟩)
    (w := ⟨_, hmem ha h1⟩) (fun p => by
      rw [← TracialData.rep_mul, ← TracialData.rep_mul]
      exact congrArg (A.tensorData A).rep
        (Subtype.ext (by simp [VectorTower.pure, opTensor_mul])))
    fun p => by
      rw [TracialData.rep_Ω, TracialData.rep_Ω, inner_vec_pure,
        ← tr_cexp_mul h (star_mem ha) p.2, cexp_star h ha, hEa, star_zero, zero_mul, map_zero,
        zero_mul]
  have e2 := congrArg (fun z => z (A.tensorData A).Ω) hw0
  simp only [TracialData.rep_Ω, zero_apply] at e2
  obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos 1 a ha ha0
  have e3 := inner_vec_pure A (A.mem_union ha) (A.mem_union h1) (A.mem_union ha) (A.mem_union h1)
  rw [e2, inner_zero_left, hr', star_one, one_mul, h.tr_one, mul_one] at e3
  exact hr.ne' (Complex.ofReal_eq_zero.1 e3.symm)

end FarTopology.Subfactor
