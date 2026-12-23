/-
Images and multiples of coordinate systems.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Transfer
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Approximation

/-!
# Changing coordinate systems

A coordinate system at points of a Riemann surface may be multiplied by a number, and an embedding
carries it to one at the images of the points.

## Main results

* `StableMappingClass.Moduli.IsCoordinateSystem.exists_scaled`
* `StableMappingClass.Moduli.IsCoordinateSystem.exists_image`
-/

open Function Set Metric Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {M X σ : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace X]
  [ChartedSpace ℂ X] [RiemannSurface X] {p : σ → M} {z : σ → OpenPartialHomeomorph M ℂ}

/-- A coordinate system times a number. -/
theorem IsCoordinateSystem.exists_scaled [IsManifold 𝓘(ℂ) ω M] (hz : IsCoordinateSystem p z)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) : ∃ z' : σ → OpenPartialHomeomorph M ℂ,
      IsCoordinateSystem p z' ∧ ∀ s v, (z' s).symm v = (z s).symm (κ * v) := by
  have h0 : (κ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hκ.ne')
  have hA : ∀ v, (affineHomeomorph 0 h0).symm v = κ * v := fun v => by
    show (κ : ℂ)⁻¹⁻¹ * (-0 + v) = κ * v
    rw [inv_inv, neg_zero, zero_add]
  have hin : ∀ v ∈ closedBall (0 : ℂ) 1, (κ : ℂ) * v ∈ closedBall (0 : ℂ) 1 := fun v hv => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    exact mul_le_one₀ hκ1 (norm_nonneg v) (mem_closedBall_zero_iff.1 hv)
  have hsymm : ∀ s v, ((z s).transHomeomorph (affineHomeomorph 0 h0)).symm v = (z s).symm (κ * v) :=
    fun s v => congrArg (z s).symm (hA v)
  refine ⟨fun s => (z s).transHomeomorph (affineHomeomorph 0 h0), ⟨fun s =>
    ⟨transHomeomorph_affine_mem_maximalAtlas (hz.1 s).1 _ _, (hz.1 s).2.1, ?_, fun v hv => ?_⟩,
    fun s t hst => ?_⟩, hsymm⟩
  · show 0 + (κ : ℂ)⁻¹ * z s (p s) = 0
    rw [(hz.1 s).2.2.1, mul_zero, add_zero]
  · show (affineHomeomorph 0 h0).symm v ∈ (z s).target
    rw [hA]
    exact (hz.1 s).2.2.2 (hin v hv)
  · refine (hz.2 hst).mono ?_ ?_ <;>
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨κ * v, hin v hv, (hsymm _ v).symm⟩

/-- The image of a coordinate system under an embedding. -/
theorem IsCoordinateSystem.exists_image (hz : IsCoordinateSystem p z) {j : M → X} {A : Set M}
    (hA : IsOpen A) (hj : ∀ x ∈ A, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω j x) (hinj : InjOn j A)
    (hzA : ∀ s, (z s).symm '' closedBall 0 1 ⊆ A) :
    ∃ c : σ → OpenPartialHomeomorph X ℂ, IsCoordinateSystem (fun s => j (p s)) c ∧
      ∀ s v, (c s).symm v = j ((z s).symm v) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨s₀⟩⟩
  · exact ⟨isEmptyElim, ⟨fun s => isEmptyElim s, fun s => isEmptyElim s⟩, fun s => isEmptyElim s⟩
  have : Nonempty M := ⟨p s₀⟩
  have hj' : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω j A := fun x => hj x x.2
  obtain ⟨H, hHs, hHt, hHj⟩ := exists_openPartialHomeomorph_image hA hinj
    fun x hx => hj'.isLocalHomeomorphOn.map_nhds_eq hx
  have hzero : ∀ s, (z s).symm 0 = p s := fun s => by
    rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]
  let c : σ → OpenPartialHomeomorph X ℂ := fun s => H.symm.trans (z s)
  have hsymm : ∀ s v, (c s).symm v = j ((z s).symm v) := fun s v =>
    congrFun hHj _
  have htgt : ∀ s, (c s).target = (z s).target ∩ (z s).symm ⁻¹' A := fun s => by
    rw [← hHs]
    exact (H.symm.trans_target (z s))
  have hd : ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c s).symm (c s).target := fun s v hv => by
    rw [htgt] at hv
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z s).symm v :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (hz.1 s).1).contMDiffAt
        ((z s).open_target.mem_nhds hv.1)).mdifferentiableAt (by simp)
    exact (((hj _ hv.2).mdifferentiableAt (by simp)).comp v h1 |>.congr_of_eventuallyEq
      (Eventually.of_forall (hsymm s))).mdifferentiableWithinAt
  have hball : ∀ s, ∀ v ∈ closedBall (0 : ℂ) 1, v ∈ (c s).target := fun s v hv => by
    rw [htgt]
    exact ⟨(hz.1 s).2.2.2 hv, hzA s ⟨v, hv, rfl⟩⟩
  have h0 : ∀ s, (c s).symm 0 = j (p s) := fun s => by rw [hsymm, hzero]
  have h0' : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  refine ⟨c, ⟨fun s => ⟨?_, ?_, ?_, fun v hv => hball s v hv⟩, fun s t hst => ?_⟩, hsymm⟩
  · exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      (contMDiffOn_omega_of_mdifferentiableOn (c s).open_source
        (mdifferentiableOn_symm_of_holomorphic (π := (c s).symm) (hd s)))
      (contMDiffOn_omega_of_mdifferentiableOn (c s).open_target (hd s))
  · show j (p s) ∈ _
    exact h0 s ▸ (c s).map_target (hball s 0 h0')
  · show c s (j (p s)) = 0
    rw [← h0, (c s).right_inv (hball s 0 h0')]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, he⟩
    rw [hsymm, hsymm] at he
    refine Set.disjoint_left.1 (hz.2 hst) ⟨v, hv, rfl⟩ ⟨w, hw, ?_⟩
    exact hinj (hzA t ⟨w, hw, rfl⟩) (hzA s ⟨v, hv, rfl⟩) he

/-- The points of a coordinate system are different. -/
theorem IsCoordinateSystem.injective (hz : IsCoordinateSystem p z) : Injective p := by
  intro s t hst
  have hzero : ∀ s, p s ∈ (z s).symm '' closedBall 0 1 := fun s =>
    ⟨0, mem_closedBall_self zero_le_one, by rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]⟩
  by_contra h
  exact Set.disjoint_left.1 (hz.2 h) (hzero s) (hst ▸ hzero t)

end StableMappingClass.Moduli
