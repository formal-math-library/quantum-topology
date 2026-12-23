/-
Developed flat bundles with a symmetric propagator.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SelfLoop
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.HolonomyMap
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.KernelAutomorphism

/-!
# Developed flat bundles with a symmetric propagator

If the holonomy lies in the group of the eight quaternions `±1, ±i, ±j, ±k`, its rotations are
diagonal and commute with each other, so that the propagator kernel is diagonal in its two indices.

* `StatementNotions.Berger.IsDevelopment.kernel_symm`: the kernel is symmetric in its indices.
-/

open Metric Module Set MulOpposite Filter Gauge Gauge.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

theorem turn_unitJ_single (i : Fin 3) : turn unitJ (EuclideanSpace.single i 1) =
    (![-1, 1, -1] i : ℝ) • EuclideanSpace.single i 1 := by
  rw [turn_unitJ]
  ext j
  fin_cases i <;> fin_cases j <;> simp

/-- The rotations of the group with eight elements are diagonal. -/
theorem exists_turn_single_eq {γ : S3} (hγ : γ ∈ dihedral 1) (i : Fin 3) :
    ∃ ε : ℝ, turn γ (EuclideanSpace.single i 1) = ε • EuclideanSpace.single i 1 := by
  obtain ⟨θ, ⟨s, hs⟩, hγ⟩ := hγ
  have hsin : Real.sin (2 * θ) = 0 := by
    rw [show 2 * θ = s * Real.pi by push_cast at hs; linarith, Real.sin_int_mul_pi]
  have hc : ∃ ε : ℝ,
      turn (circle θ) (EuclideanSpace.single i 1) = ε • EuclideanSpace.single i 1 := by
    refine ⟨![1, Real.cos (2 * θ), Real.cos (2 * θ)] i, ?_⟩
    fin_cases i
    · exact (turn_circle_zero θ).trans (one_smul _ _).symm
    · exact (turn_circle_one θ).trans (by rw [hsin, zero_smul, add_zero]; rfl)
    · exact (turn_circle_two θ).trans (by rw [hsin, neg_zero, zero_smul, zero_add]; rfl)
  obtain ⟨ε, hε⟩ := hc
  rcases hγ with rfl | rfl
  · exact ⟨ε, hε⟩
  · exact ⟨_, by rw [turn_mul, turn_unitJ_single, map_smul, hε, smul_smul]⟩

/-- The rotations of the group with eight elements commute. -/
theorem turn_turn_comm {b c : S3} (hb : b ∈ dihedral 1) (hc : c ∈ dihedral 1)
    (a : EuclideanSpace ℝ (Fin 3)) : turn b (turn c a) = turn c (turn b a) := by
  have h : (turn b).toLinearMap ∘ₗ (turn c).toLinearMap =
      (turn c).toLinearMap ∘ₗ (turn b).toLinearMap :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => by
      obtain ⟨ε, hε⟩ := exists_turn_single_eq hb i
      obtain ⟨δ, hδ⟩ := exists_turn_single_eq hc i
      simp [hε, hδ, smul_smul, mul_comm]
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) => T a) h

private theorem sign_mul_sign {i j : Fin 3} (hij : i ≠ j) :
    (![1, -1, -1] i * ![1, -1, -1] j : ℝ) = -1 ∨ (![-1, 1, -1] i * ![-1, 1, -1] j : ℝ) = -1 := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP} {Γ : Subgroup S3}
  {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}

/-- The propagator kernel is diagonal in its indices along the lift. -/
theorem IsDevelopment.kernel_single_of_ne (hd : IsDevelopment Θ Γ ρ π σ) (hΘ : IsAcyclic Θ)
    (hL : IsPropagatorKernel Θ g o B L) (hρ : ∀ γ ∈ Γ, ρ γ ∈ dihedral 1) {x y : S3}
    (hxy : π x ≠ π y) (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    {i j : Fin 3} (hij : i ≠ j) :
    L (σ x) (σ y) v (rightFrame (1 : S3) (EuclideanSpace.single i 1))
      (rightFrame (1 : S3) (EuclideanSpace.single j 1)) = 0 := by
  have h : ∀ b ∈ dihedral 1, ∀ ε δ : ℝ, ε * δ = -1 →
      turn b (EuclideanSpace.single i 1) = ε • EuclideanSpace.single i 1 →
      turn b (EuclideanSpace.single j 1) = δ • EuclideanSpace.single j 1 →
      L (σ x) (σ y) v (rightFrame (1 : S3) (EuclideanSpace.single i 1))
        (rightFrame (1 : S3) (EuclideanSpace.single j 1)) = 0 := by
    intro b hb ε δ hεδ h1 h2
    have h3 := hd.kernel_turn hΘ hL (b := b) (fun γ hγ => turn_turn_comm hb (hρ γ hγ)) hxy v
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [h1, h2, map_smul, map_smul] at h3
    have h4 : ∀ (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (ξ ζ : EuclideanSpace ℝ (Fin 3)), T (ε • ξ) (δ • ζ) = -T ξ ζ := fun T ξ ζ => by
      rw [map_smul, map_smul, smul_apply, smul_smul, mul_comm, hεδ, neg_one_smul]
    exact self_eq_neg.1 (h3.symm.trans (h4 _ _ _))
  have hi : ∀ i, turn (circle (Real.pi / 2)) (EuclideanSpace.single i 1) =
      (![1, -1, -1] i : ℝ) • EuclideanSpace.single i 1 := fun i => by
    have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
    fin_cases i
    · exact (turn_circle_zero _).trans (one_smul _ _).symm
    · exact (turn_circle_one _).trans (by simp [h1])
    · exact (turn_circle_two _).trans (by simp [h1])
  have hi1 : circle (Real.pi / 2) ∈ dihedral 1 :=
    circle_mem_dihedral_iff.2 ⟨1, by push_cast; ring⟩
  rcases sign_mul_sign hij with h0 | h0
  · exact h _ hi1 _ _ h0 (hi i) (hi j)
  · exact h _ (unitJ_mem_dihedral 1) _ _ h0 (turn_unitJ_single i) (turn_unitJ_single j)

/-- The propagator kernel is symmetric in its indices along the lift. -/
theorem IsDevelopment.kernel_symm (hd : IsDevelopment Θ Γ ρ π σ) (hΘ : IsAcyclic Θ)
    (hL : IsPropagatorKernel Θ g o B L) (hρ : ∀ γ ∈ Γ, ρ γ ∈ dihedral 1) {x y : S3}
    (hxy : π x ≠ π y) (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (ξ ζ : EuclideanSpace ℝ (Fin 3)) : L (σ x) (σ y) v ξ ζ = L (σ x) (σ y) v ζ ξ := by
  let T := (L (σ x) (σ y) v).toLinearMap₁₂
  let b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (rightFrame (1 : S3))
  have h : T = T.flip := b.ext fun i => b.ext fun j => by
    by_cases hij : i = j
    · rw [hij]
      rfl
    · have hb : ∀ i, b i = rightFrame (1 : S3) (EuclideanSpace.single i 1) := fun i =>
        (Basis.map_apply _ _ i).trans (congrArg (rightFrame (1 : S3)) (by simp))
      rw [hb, hb]
      exact (hd.kernel_single_of_ne hΘ hL hρ hxy v hij).trans
        (hd.kernel_single_of_ne hΘ hL hρ hxy v (Ne.symm hij)).symm
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ =>
    T ξ ζ) h

end StatementNotions.Berger

end
