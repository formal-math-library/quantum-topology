import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenCrossing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.PlatMembership

/-!
# Conjugations by the Cartan and quasi parts of a clasp on the completed core

Conjugating two neighbouring legs by the Cartan part `D^{±1}` of the R-matrix and exchanging them
takes a transmuted pair of weights `γ`, `δ` to a scalar times one of weights `δ`, `γ` times even
`K`, so it preserves the completion of the braided core that keeps track of the mixed form. With
the crossings, this gives the conjugations by `D^{±2}`, by the quasi-R-matrix and by its exchange
twisted by `D`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 7.11 and 8.7.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.swap_odd_conj_mem_evenMixedCompletion`: the criterion.
* `Canon.FormalQuantumGroup.IsStandardData.cartanUnit_sq_conj_mem`, `lowerFactor_conj_mem`,
  `upperFactor_conj_mem`: the conjugations.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {n : ℕ} {p q : Fin n} (h : IsStandardData D d w)

include h in
/-- Conjugation by `D` of a pair of weight elements. -/
theorem IsStandardData.cartanUnit_conj_pair {γ δ : I →₀ ℤ} {x y : FormalQuantumGroup D.a d}
    (hx : IsRootWeight D d γ (rootLeg D.a d 0 x)) (hy : IsRootWeight D d δ (rootLeg D.a d 0 y)) :
    (cartanUnit D d : RootPower D.a d 2) *
        (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 x) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 y)) *
        (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2) =
      rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (x * K D.a d δ)) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d γ * y)) :=
  h.cartanFactor_conj_pair hx hy

include h in
/-- Conjugation by `D⁻¹` of a pair of weight elements. -/
theorem IsStandardData.cartanUnit_inv_conj_pair {γ δ : I →₀ ℤ} {x y : FormalQuantumGroup D.a d}
    (hx : IsRootWeight D d γ (rootLeg D.a d 0 x)) (hy : IsRootWeight D d δ (rootLeg D.a d 0 y)) :
    (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2) *
        (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 x) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 y)) *
        (cartanUnit D d : RootPower D.a d 2) =
      rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (x * K D.a d (-δ))) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d (-γ) * y)) := by
  have hx' : IsRootWeight D d γ (rootLeg D.a d 0 (x * K D.a d (-δ))) := by
    rw [map_mul]; simpa using hx.mul (isRootWeight_rootLeg_K (-δ))
  have hy' : IsRootWeight D d δ (rootLeg D.a d 0 (K D.a d (-γ) * y)) := by
    rw [map_mul]; simpa using (isRootWeight_rootLeg_K (-γ)).mul hy
  have e := h.cartanUnit_conj_pair hx' hy'
  rw [mul_assoc x, ← mul_assoc (K D.a d γ), K_mul_K, K_mul_K, neg_add_cancel, add_neg_cancel,
    K_zero_eq_one, mul_one, one_mul] at e
  rw [← e, mul_assoc (cartanUnit D d : RootPower D.a d 2), Units.inv_mul_cancel_left,
    Units.inv_mul_cancel_right]

include h in
/-- Exchanging the legs after a conjugation that multiplies each leg by an odd multiple of `K` of
the weight of the other preserves the completion of the braided core that keeps track of the mixed
form. -/
theorem IsStandardData.swap_odd_conj_mem_evenMixedCompletion (hq : (q : ℕ) = p + 1) (hpq : p ≠ q)
    (τ : ℤ) (P : (RootPower D.a d 2)ˣ)
    (hP : ∀ (γ δ : I →₀ ℤ) (x y : FormalQuantumGroup D.a d),
      IsRootWeight D d γ (rootLeg D.a d 0 x) → IsRootWeight D d δ (rootLeg D.a d 0 y) →
      (P : RootPower D.a d 2) * (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 x) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 y)) * (↑P⁻¹ : RootPower D.a d 2) =
        rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (x * K D.a d ((2 * τ + 1) • δ))) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d ((2 * τ + 1) • γ) * y)))
    {x : RootPower D.a d n} (hx : x ∈ evenMixedCompletion D d w n) :
    rootPlace D.a d (Equiv.swap p q).toEmbedding
        (rootPlace D.a d (pairLeg hpq) (P : RootPower D.a d 2) * x *
          rootPlace D.a d (pairLeg hpq) (↑P⁻¹ : RootPower D.a d 2)) ∈
      evenMixedCompletion D d w n := by
  have hodd : ∀ γ : I →₀ ℤ, (2 * τ + 1) • γ = τ • γ + τ • γ + γ := fun γ ↦ by module
  have hKK : ∀ θ : I →₀ ℤ, Commute (P : RootPower D.a d 2)
      (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (K D.a d θ)) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d θ))) := fun θ ↦ by
    have e := hP 0 0 _ _ (isRootWeight_rootLeg_K θ) (isRootWeight_rootLeg_K θ)
    rw [smul_zero, K_zero_eq_one, mul_one, one_mul] at e
    exact (Units.mul_inv_eq_iff_eq_mul P).1 e
  set f₂ : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2 :=
    (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap ∘ₗ
      LinearMap.mulLeft (PowerSeries ℂ) (P : RootPower D.a d 2) ∘ₗ
        LinearMap.mulRight (PowerSeries ℂ) (↑P⁻¹ : RootPower D.a d 2) with hf₂
  have hpair : ∀ (γ δ : I →₀ ℤ) (x y : FormalQuantumGroup D.a d),
      IsRootWeight D d γ (rootLeg D.a d 0 x) → IsRootWeight D d δ (rootLeg D.a d 0 y) →
      f₂ (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 x) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 y)) =
        rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (K D.a d ((2 * τ + 1) • γ) * y)) *
          rootPlace D.a d (singleLeg 1)
            (rootLeg D.a d 0 (x * K D.a d ((2 * τ + 1) • δ))) := fun γ δ x y hx hy ↦ by
    rw [hf₂, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, ← mul_assoc, hP γ δ x y hx hy, AlgHom.toLinearMap_apply,
      map_mul (rootPlace D.a d (pairLeg _)), rootPlace_swap_zero, rootPlace_swap_one]
    exact (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq
  have hwtK : ∀ {γ : I →₀ ℤ} {z : FormalQuantumGroup D.a d} (θ : I →₀ ℤ),
      IsRootWeight D d γ (rootLeg D.a d 0 z) →
      IsRootWeight D d γ (rootLeg D.a d 0 (K D.a d θ * z)) :=
    fun θ hz ↦ by rw [map_mul]; simpa using (isRootWeight_rootLeg_K θ).mul hz
  rw [evenMixedCompletion, mixedPower_eq_parameterSpan] at hx ⊢
  refine map_mem_mixedCompletion_of_pair h.isFiniteType (pbwScaleRoot_mem D)
    (linearIndependent_braidedBasis_evenMonomial h _) hpq hq
    ((rootPlace D.a d (Equiv.swap p q).toEmbedding).toLinearMap ∘ₗ
      LinearMap.mulRight (PowerSeries ℂ) (rootPlace D.a d (pairLeg hpq) (↑P⁻¹ : RootPower D.a d 2))
        ∘ₗ LinearMap.mulLeft (PowerSeries ℂ)
          (rootPlace D.a d (pairLeg hpq) (P : RootPower D.a d 2)))
    f₂ (fun u z hu hv ↦ ?_) (fun z θ ↦ ?_) (P := Unit) (ν := fun _ ↦ 0)
    (fun _ ↦ Set.toFinite _) (β := fun J _ ↦ pbwWeight D (J 1)) (fun _ _ ↦ Set.toFinite _)
    (fun J ↦ ?_) (Q := Unit)
    (β' := fun M _ ↦ pbwWeight D ((M 1).1, 0, (M 1).2.2)) (fun _ _ ↦ Set.toFinite _)
    (fun M ↦ ?_) hx
  · simp only [hf₂, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    rw [← mul_assoc _ (legTensor D.a d n u),
      ← (commute_legTensor_rootPlace_pairLeg hpq hu hv _).eq]
    simp only [map_mul, rootPlace_swap_legTensor hu hv, rootPlace_swap_pairLeg, mul_assoc]
  · simp only [hf₂, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    conv_lhs => rw [mul_assoc z, IsCrossingFamily.legTensor_two_const,
      ← (Commute.units_inv_left (hKK θ)).eq, ← IsCrossingFamily.legTensor_two_const, ← mul_assoc,
      ← mul_assoc, map_mul, IsCrossingFamily.rootPlace_swap_K]
    simp only [mul_assoc]
  · obtain ⟨j₀, j₁, hj⟩ : ∃ j₀ j₁, J = ![j₀, j₁] := ⟨J 0, J 1, List.ofFn_inj.1 rfl⟩
    subst hj
    rw [Fin.sum_univ_two, Fin.prod_univ_two, braidedBasis_pair]
    set γ := pbwWeight D j₀ with hγ
    set δ := pbwWeight D j₁ with hδ
    set a := evenMonomial D d w j₀
    set b := evenMonomial D d w j₁
    have ha := isRootWeight_evenMonomial h j₀
    have hb := isRootWeight_evenMonomial h j₁
    refine hasWeightExpansion_of_pairs (fun J ↦ isRootWeight_evenMonomial h J)
      (t := fun _ : Unit ↦ f₂ _) (by simpa using hasAdicSum_sum_univ fun _ : Unit ↦ f₂ _)
      fun _ ↦ ⟨T (D.form ((2 * τ + 1) • γ) δ), δ, γ,
        rootLeg D.a d 0 b * rootLeg D.a d 0 (K D.a d (τ • γ + τ • γ)),
        rootLeg D.a d 0 a * rootLeg D.a d 0 (K D.a d ((τ + 1) • δ + (τ + 1) • δ)),
        (pbwScaleRoot D j₁ • rootLeg D.a d 0 b) * rootLeg D.a d 0 (K D.a d (τ • γ + τ • γ)),
        (pbwScaleRoot D j₀ • rootLeg D.a d 0 a) *
          rootLeg D.a d 0 (K D.a d ((τ + 1) • δ + (τ + 1) • δ)),
        rfl, add_comm _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using mul_mem_weightSpan_of_gen h.rootLeg_evenMonomial_mul_mem
        (Submodule.subset_span ⟨⟨j₁, rfl⟩, rfl⟩) (h.K_add_self_mem_weightSpan (τ • γ))
    · simpa using mul_mem_weightSpan_of_gen h.rootLeg_evenMonomial_mul_mem
        (Submodule.subset_span ⟨⟨j₀, rfl⟩, rfl⟩) (h.K_add_self_mem_weightSpan ((τ + 1) • δ))
    · simpa using mul_mem_weightLattice_of_gen h.smul_rootLeg_evenMonomial_mul_mem
        (Submodule.subset_span ⟨⟨j₁, rfl⟩, rfl⟩) (h.K_add_self_mem_weightLattice (τ • γ))
    · simpa using mul_mem_weightLattice_of_gen h.smul_rootLeg_evenMonomial_mul_mem
        (Submodule.subset_span ⟨⟨j₀, rfl⟩, rfl⟩) (h.K_add_self_mem_weightLattice ((τ + 1) • δ))
    · rw [← mul_assoc, ← map_mul (rootPlace D.a d (singleLeg (0 : Fin 2))), ← map_mul,
        hpair γ δ (a * K D.a d δ) b
          (by rw [map_mul]; simpa using ha.mul (isRootWeight_rootLeg_K δ)) hb,
        map_mul, hb.K_mul h.coe_scaling, ← parameterHom_T, map_smul, smul_mul_assoc]
      simp only [mul_assoc, ← map_mul, K_mul_K, hodd,
        show δ + (τ • δ + τ • δ + δ) = (τ + 1) • δ + (τ + 1) • δ by module]
      rfl
    · simp only [rootPochhammer_zero, smul_mul_assoc, map_smul, mul_smul_comm, smul_smul]
      simp
  · refine ⟨fun _ ↦ _, by simpa using hasAdicSum_sum_univ fun _ : Unit ↦ f₂ _, fun _ ↦ ?_⟩
    obtain ⟨hx₀, hx₁⟩ := And.intro (isRootWeight_mixedMonomial h (M 0))
      (isRootWeight_mixedMonomial h (M 1))
    rw [← mixedPower_eq_parameterSpan, braidedBasis,
      show ((0 : MixedIndex w → I →₀ ℤ) ∘ M) = 0 from rfl, transmutedTensor_zero, legTensor_pair,
      hpair _ _ _ _ hx₀ hx₁]
    exact ⟨(hwtK _ hx₁).isLegWeight_pair _, pair_mem_mixedPower
      (h.K_mul_mem_mixedLattice _ (mixedMonomial_mem _))
      (h.mul_mem_mixedLattice (mixedMonomial_mem _) (K_mem_mixedLattice _))⟩

include h in
/-- Exchanging the legs fixes `D`. -/
theorem IsStandardData.rootPlace_swap_cartanUnit :
    rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
        (cartanUnit D d : RootPower D.a d 2) = cartanUnit D d := by
  rw [cartanUnit, Units.val_mk, rootPlace_pairLeg_one_zero_rootMk, flip_cartanFactor,
    Matrix.transpose_nonsing_inv, h.gramMatrix_transpose]

include h in
/-- Exchanging two legs fixes the placed `D` and its inverse. -/
theorem IsStandardData.rootPlace_swap_placed_cartanUnit (hpq : p ≠ q) :
    rootPlace D.a d (Equiv.swap p q).toEmbedding
        (rootPlace D.a d (pairLeg hpq) (cartanUnit D d : RootPower D.a d 2)) =
      rootPlace D.a d (pairLeg hpq) (cartanUnit D d : RootPower D.a d 2) ∧
    rootPlace D.a d (Equiv.swap p q).toEmbedding
        (rootPlace D.a d (pairLeg hpq) (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2)) =
      rootPlace D.a d (pairLeg hpq) (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2) := by
  have e : Units.map (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toMonoidHom
      (cartanUnit D d) = cartanUnit D d := Units.ext h.rootPlace_swap_cartanUnit
  rw [rootPlace_swap_pairLeg hpq, rootPlace_swap_pairLeg hpq, h.rootPlace_swap_cartanUnit]
  refine ⟨rfl, congrArg (rootPlace D.a d (pairLeg hpq)) ?_⟩
  exact congrArg (fun u ↦ ((u⁻¹ : (RootPower D.a d 2)ˣ) : RootPower D.a d 2)) e

omit [Fintype I] [DecidableEq I] in
/-- Exchanging twice two legs. -/
theorem rootPlace_swap_swap (x : RootPower D.a d n) :
    rootPlace D.a d (Equiv.swap p q).toEmbedding
      (rootPlace D.a d (Equiv.swap p q).toEmbedding x) = x := by
  rw [rootPlace_rootPlace, show (Equiv.swap p q).toEmbedding.trans (Equiv.swap p q).toEmbedding =
    Function.Embedding.refl (Fin n) from Function.Embedding.ext fun i ↦ Equiv.swap_apply_self p q i,
    rootPlace_refl, AlgHom.id_apply]

section Factors

variable (hq : (q : ℕ) = p + 1) (hpq : p ≠ q) {x : RootPower D.a d n}
  (hx : x ∈ evenMixedCompletion D d w n)

include h hq hx in
/-- Conjugating by `D` and exchanging the legs. -/
theorem IsStandardData.swap_cartanUnit_conj_mem :
    rootPlace D.a d (Equiv.swap p q).toEmbedding
        (rootPlace D.a d (pairLeg hpq) (cartanUnit D d : RootPower D.a d 2) * x *
          rootPlace D.a d (pairLeg hpq) (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2)) ∈
      evenMixedCompletion D d w n :=
  h.swap_odd_conj_mem_evenMixedCompletion hq hpq 0 (cartanUnit D d)
    (fun γ δ u v hu hv ↦ by simpa using h.cartanUnit_conj_pair hu hv) hx

include h hq hx in
/-- Conjugating by `D⁻¹` and exchanging the legs. -/
theorem IsStandardData.swap_cartanUnit_inv_conj_mem :
    rootPlace D.a d (Equiv.swap p q).toEmbedding
        (rootPlace D.a d (pairLeg hpq) (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2) * x *
          rootPlace D.a d (pairLeg hpq) (cartanUnit D d : RootPower D.a d 2)) ∈
      evenMixedCompletion D d w n := by
  have e := h.swap_odd_conj_mem_evenMixedCompletion hq hpq (-1) (cartanUnit D d)⁻¹
    (fun γ δ u v hu hv ↦ by simpa using h.cartanUnit_inv_conj_pair hu hv) hx
  rwa [inv_inv] at e

include h hq hx in
/-- Conjugations by `D²` and its inverse preserve the completed core. -/
theorem IsStandardData.cartanUnit_sq_conj_mem :
    let Q := Units.map (rootPlace D.a d (pairLeg hpq)).toMonoidHom (cartanUnit D d ^ 2)
    (Q : RootPower D.a d n) * x * ↑Q⁻¹ ∈ evenMixedCompletion D d w n ∧
      (↑Q⁻¹ : RootPower D.a d n) * x * Q ∈ evenMixedCompletion D d w n := by
  obtain ⟨eC, eC'⟩ := h.rootPlace_swap_placed_cartanUnit hpq
  have h1 := h.swap_cartanUnit_conj_mem hq hpq (h.swap_cartanUnit_conj_mem hq hpq hx)
  have h2 := h.swap_cartanUnit_inv_conj_mem hq hpq (h.swap_cartanUnit_inv_conj_mem hq hpq hx)
  simp only [map_mul (rootPlace D.a d (Equiv.swap p q).toEmbedding), eC, eC', rootPlace_swap_swap]
    at h1 h2
  refine ⟨?_, ?_⟩
  · simpa [sq, map_mul, mul_assoc, ← map_inv] using h1
  · simpa [sq, map_mul, mul_assoc, ← map_inv] using h2

include h hq hx in
/-- Conjugations by `D⁻¹ R` and its inverse preserve the completed core. -/
theorem IsStandardData.lowerFactor_conj_mem :
    let Q := Units.map (rootPlace D.a d (pairLeg hpq)).toMonoidHom
      ((cartanUnit D d)⁻¹ * rootRMatrix h)
    (Q : RootPower D.a d n) * x * ↑Q⁻¹ ∈ evenMixedCompletion D d w n ∧
      (↑Q⁻¹ : RootPower D.a d n) * x * Q ∈ evenMixedCompletion D d w n := by
  obtain ⟨eC, eC'⟩ := h.rootPlace_swap_placed_cartanUnit hpq
  have h1 := h.swap_cartanUnit_inv_conj_mem hq hpq
    (h.swap_conj_mem_evenMixedCompletion hq hx)
  have h2 := h.conj_swap_mem_evenMixedCompletion hq (h.swap_cartanUnit_conj_mem hq hpq hx)
  simp only [map_mul (rootPlace D.a d (Equiv.swap p q).toEmbedding), eC, eC', rootPlace_swap_swap,
    coe_legBead_of_ne h hpq, coe_legBead_inv_of_ne h hpq] at h1 h2
  refine ⟨?_, ?_⟩
  · simpa [map_mul, mul_assoc, ← map_inv] using h1
  · simpa [map_mul, mul_assoc, ← map_inv] using h2

include h hq hx in
/-- Conjugations by `R₂₁ D⁻¹` and its inverse preserve the completed core. -/
theorem IsStandardData.upperFactor_conj_mem :
    let Q := Units.map (rootPlace D.a d (pairLeg hpq)).toMonoidHom
      (Units.map (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toMonoidHom
        (rootRMatrix h) * (cartanUnit D d)⁻¹)
    (Q : RootPower D.a d n) * x * ↑Q⁻¹ ∈ evenMixedCompletion D d w n ∧
      (↑Q⁻¹ : RootPower D.a d n) * x * Q ∈ evenMixedCompletion D d w n := by
  obtain ⟨eC, eC'⟩ := h.rootPlace_swap_placed_cartanUnit hpq
  have h1 := h.swap_conj_mem_evenMixedCompletion hq (h.swap_cartanUnit_inv_conj_mem hq hpq hx)
  have h2 := h.swap_cartanUnit_conj_mem hq hpq (h.conj_swap_mem_evenMixedCompletion hq hx)
  simp only [map_mul (rootPlace D.a d (Equiv.swap p q).toEmbedding), eC, eC', rootPlace_swap_swap,
    coe_legBead_of_ne h hpq, coe_legBead_inv_of_ne h hpq, rootPlace_swap_pairLeg hpq] at h1 h2
  refine ⟨?_, ?_⟩
  · simpa [map_mul, mul_assoc, ← map_inv] using h1
  · simpa [map_mul, mul_assoc, ← map_inv] using h2

end Factors

end Canon.FormalQuantumGroup

end
