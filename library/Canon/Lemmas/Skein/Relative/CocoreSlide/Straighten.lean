/-
Straightening a local diffeomorphism of the plane by a diffeomorphism with small support.
-/
import Canon.Lemmas.PlaneIsotopy.Linearize

/-!
# Straightening a local diffeomorphism of the plane

A map `β` into the plane which is smooth near a point `p₀`, with injective derivative there, is
carried near `p₀` to its affine approximation at `p₀` by a diffeomorphism `H` of the plane which
is the identity outside any given disc about `β p₀`.

The inverse of `H` is written down directly: it is `v ↦ v + χ (v - β p₀) • ψ (v - β p₀)`, where
`ψ z = β (p₀ + A⁻¹ z) - β p₀ - z` is the difference between `β`, read in the linear coordinate
of its derivative `A`, and its affine approximation, and `χ` is a cut-off function of small
support.  The map `ψ` vanishes to first order at the origin, so the cut-off perturbation is a
contraction (`PlaneIsotopy.exists_cutoff_perturbation`) and the sum with the identity is a
diffeomorphism.

## Main results

* `Skein.Dent.exists_contDiff_straighten`: the straightening diffeomorphism.
-/

open Set Function Metric
open scoped ContDiff NNReal

namespace Skein

namespace Dent

/-- **Straightening.**  A map `β` into the plane which is smooth near a point `p₀` with
injective derivative there is carried to its affine approximation at `p₀`, near `p₀`, by a
diffeomorphism of the plane which is the identity outside any given disc about `β p₀`. -/
theorem exists_contDiff_straighten {β : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U) (hβ : ContDiffOn ℝ ∞ β U)
    (hinj : Injective (fderiv ℝ β p₀)) {r : ℝ} (hr : 0 < r) :
    ∃ (δ : ℝ) (H H₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)), 0 < δ ∧
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H₁ ∧ (∀ v, H₁ (H v) = v) ∧ (∀ v, H (H₁ v) = v) ∧
      (∀ v, r ≤ dist v (β p₀) → H v = v) ∧
      ∀ q : ℝ × ℝ, ‖q‖ ≤ δ → H (β (p₀ + q)) = β p₀ + fderiv ℝ β p₀ q := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the derivative of `β` at `p₀` as a linear equivalence
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  let A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.linearEquivOfInjective (fderiv ℝ β p₀ : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      hinj hdim).toContinuousLinearEquiv
  have hA : ∀ q, A q = fderiv ℝ β p₀ q := fun q => rfl
  have hβat : ContDiffAt ℝ ∞ β p₀ := hβ.contDiffAt (hU.mem_nhds hp₀)
  have hβ' : HasFDerivAt β (fderiv ℝ β p₀) p₀ := (hβat.differentiableAt hn).hasFDerivAt
  -- the difference between `β`, read in the coordinate `A`, and its affine approximation
  set y₀ : EuclideanSpace ℝ (Fin 2) := β p₀ with hy₀
  set ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z => β (p₀ + A.symm z) - y₀ - z with hψ
  set U₀ : Set (EuclideanSpace ℝ (Fin 2)) := {z | p₀ + A.symm z ∈ U} with hU₀
  have hcA : Continuous fun z : EuclideanSpace ℝ (Fin 2) => p₀ + A.symm z :=
    continuous_const.add A.symm.continuous
  have hU₀o : IsOpen U₀ := hU.preimage hcA
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U₀ := by
    change p₀ + A.symm 0 ∈ U
    rwa [map_zero, add_zero]
  have hψsm : ContDiffOn ℝ ∞ ψ U₀ := by
    have h1 : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => β (p₀ + A.symm z)) U₀ :=
      hβ.comp (contDiff_const.add A.symm.contDiff).contDiffOn fun z hz => hz
    exact (h1.sub contDiffOn_const).sub contDiffOn_id
  have hψ0 : ψ 0 = 0 := by
    simp only [hψ, map_zero, add_zero, hy₀, sub_self]
  have hψ' : HasFDerivAt ψ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => p₀ + A.symm z)
        (A.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) 0 :=
      A.symm.hasFDerivAt.const_add p₀
    have h2 : HasFDerivAt β (fderiv ℝ β p₀) (p₀ + A.symm 0) := by
      rwa [map_zero, add_zero]
    have h3 := ((h2.comp 0 h1).sub_const y₀).sub (hasFDerivAt_id 0)
    have h4 : (fderiv ℝ β p₀).comp (A.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext z : 1
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.id_apply, zero_apply]
      rw [← hA, A.apply_symm_apply, sub_self]
    rw [h4] at h3
    exact h3
  -- the cut-off perturbation
  obtain ⟨ρ, hρ, hρr, -, -, χ, -, -, hχin, hχout, hsm, hlip⟩ :=
    PlaneIsotopy.exists_cutoff_perturbation hU₀o h0 hψsm hψ0 hψ' (R := r / 2) (by positivity)
  set u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => χ x • ψ x with hu
  have hK : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hbij : Bijective fun x => x + u x :=
    PlaneIsotopy.bijective_id_add_of_lipschitzWith hK hlip
  have hGsm : ContDiff ℝ ∞ fun x => x + u x := contDiff_id.add hsm
  have hGinv : ContDiff ℝ ∞ (Equiv.ofBijective _ hbij).symm :=
    PlaneIsotopy.contDiff_symm_of_bijective hGsm hbij fun x =>
      PlaneIsotopy.exists_equiv_hasFDerivAt_id_add hK hlip (hsm.differentiable hn) x
  have hGfix : ∀ z, χ z = 0 → (Equiv.ofBijective _ hbij).symm z = z := by
    intro z hz
    rw [Equiv.symm_apply_eq]
    change z = z + χ z • ψ z
    rw [hz, zero_smul, add_zero]
  -- the bound on the derivative
  have hAn : 0 ≤ ‖(A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
  refine ⟨ρ / (‖(A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ + 1),
    fun v => y₀ + (Equiv.ofBijective _ hbij).symm (v - y₀),
    fun v => y₀ + ((v - y₀) + u (v - y₀)), by positivity,
    contDiff_const.add (hGinv.comp (contDiff_id.sub contDiff_const)),
    contDiff_const.add (hGsm.comp (contDiff_id.sub contDiff_const)), fun v => ?_, fun v => ?_,
    fun v hv => ?_, fun q hq => ?_⟩
  · have h1 := (Equiv.ofBijective _ hbij).apply_symm_apply (v - y₀)
    simp only [Equiv.ofBijective_apply] at h1
    simp only [add_sub_cancel_left]
    rw [h1]
    abel
  · have h1 := (Equiv.ofBijective _ hbij).symm_apply_apply (v - y₀)
    simp only [Equiv.ofBijective_apply] at h1
    simp only [add_sub_cancel_left]
    rw [h1]
    abel
  · have hz : χ (v - y₀) = 0 := by
      refine hχout _ fun hmem => ?_
      rw [mem_closedBall_zero_iff, ← dist_eq_norm] at hmem
      linarith
    change y₀ + (Equiv.ofBijective _ hbij).symm (v - y₀) = v
    rw [hGfix _ hz]
    abel
  · have hq' : ‖A q‖ ≤ ρ := by
      have h1 : ‖A q‖ ≤ ‖(A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ * ‖q‖ :=
        (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).le_opNorm q
      have h2 : ‖(A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ * ‖q‖ ≤
          ‖(A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ *
            (ρ / (‖(A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ + 1)) :=
        mul_le_mul_of_nonneg_left hq hAn
      have h3 : ‖(A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ *
          (ρ / (‖(A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ + 1)) ≤ ρ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      exact h1.trans (h2.trans h3)
    have hG : A q + u (A q) = β (p₀ + q) - y₀ := by
      change A q + χ (A q) • ψ (A q) = β (p₀ + q) - y₀
      rw [hχin _ (mem_closedBall_zero_iff.2 hq'), one_smul]
      simp only [hψ, A.symm_apply_apply]
      abel
    have h1 : (Equiv.ofBijective _ hbij).symm (β (p₀ + q) - y₀) = A q := by
      rw [Equiv.symm_apply_eq]
      exact hG.symm
    change y₀ + (Equiv.ofBijective _ hbij).symm (β (p₀ + q) - y₀) = y₀ + fderiv ℝ β p₀ q
    rw [h1, hA]

end Dent

end Skein
