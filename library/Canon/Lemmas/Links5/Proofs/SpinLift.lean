/-
The spin groups of the classical limit are the spin lifts of the published notion.
-/
import Canon.Lemmas.Links5.Proofs.SpinLift.Lifts
import Canon.Lemmas.Links5.Proofs.SpinLift.Signs

/-!
# Spin groups are spin lifts

The proof of the classical limit lifts the Fuchsian group of a punctured surface of finite area to
`SL(2, ℝ)` by conditions on the cusps and on the simple closed curves
(`Skein.RogerYang.Classical.IsSpinGroup`).  The published notion `Published5.IsSpinLift` lifts the
group for a spin structure of the surface, by a condition on all closed curves.  The two agree for
the spin structure that the surface has as a surface immersed in space.

## Main statements

* `Links5.SpinLift.eq_of_isSpinGroup`: a spin group is equal to the spin lift.
* `Links5.SpinLift.isSpinLift_iff_isSpinGroup`: the two notions agree.
-/

open UpperHalfPlane Teichmuller Set Skein.RogerYang.Classical
open scoped Manifold ContDiff MatrixGroups EuclideanSpace

namespace Links5.SpinLift

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [ConnectedSpace S]
  {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ Γ' : Subgroup SL(2, ℝ)}

/-- **A spin group is the spin lift** for the spin structure of the immersed surface. -/
theorem eq_of_isSpinGroup [T2Space S] (hι : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ι)
    (hιi : Function.Injective ι) (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j)
    (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (ho : Manifold.IsOrientableB (𝓡 2) S) {v₀ : Manifold.PuncturedTangentBundle (𝓡 2) S}
    (h : IsSpinGroup ι j N p Γ)
    (h' : Published5.IsSpinLift (puncturedSpin hι hj hN hinj htr ho v₀) p Γ') : Γ = Γ' := by
  obtain ⟨o⟩ := ho
  have key : ∀ γ : C(Circle, S), Function.Injective γ →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => γ (Circle.exp t)) →
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
      ∃ (l : C(ℝ, ℍ)) (M : SL(2, ℝ)), (∀ s, p (l s) = γ (Circle.exp (2 * Real.pi * s))) ∧
        M • l 0 = l 1 ∧ M ∈ Γ ∧ M ∈ Γ' := fun γ hγ hsm hreg => by
    obtain ⟨l, T, hl, hc, hl', hT⟩ := exists_lift h'.isUniformization h'.isLocalDiffeomorph hsm hreg
    refine ⟨l, _, hl, ?_, signMatrix_mul_mem h hι hιi hγ hsm hreg hl hc hl' hT,
      signMatrix_mul_mem_of_isSpinLift hι hj hN hinj htr _ h' hsm hreg hl hc hl' hT⟩
    have h1 : T • l 0 = l 1 := by
      obtain ⟨g, -, -, rfl, H⟩ := hT
      exact (H 1 (right_mem_Icc.2 zero_le_one)).1
    rcases Int.units_eq_one_or (curveSign ι j N γ) with e | e
    · rw [e, map_one, one_mul, h1]
    · rw [e, signMatrix_neg_one, neg_one_mul, neg_smul_eq, h1]
  exact le_antisymm
    (le_of_forall_simple finrank_euclideanSpace_fin o h.isUniformization h.neg_one_notMem
      h'.isUniformization h'.neg_one_notMem key)
    (le_of_forall_simple finrank_euclideanSpace_fin o h'.isUniformization h'.neg_one_notMem
      h.isUniformization h.neg_one_notMem fun γ hγ hsm hreg =>
        let ⟨l, M, hl, hM, h1, h2⟩ := key γ hγ hsm hreg
        ⟨l, M, hl, hM, h2, h1⟩)

/-- **Spin groups are spin lifts.**  Let a punctured surface with a complete metric of finite area
be immersed in space with a transverse field.  A subgroup of `SL(2, ℝ)` is a spin group exactly when
it is the spin lift of the Fuchsian group for the spin structure of the immersed surface. -/
theorem isSpinLift_iff_isSpinGroup [IsManifold (𝓡 2) ∞ Sbar] [CompactSpace Sbar] [T2Space Sbar]
    {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) (hpA : IsFiniteAreaUniformization p)
    (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) (hι : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ι)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (ho : Manifold.IsOrientableB (𝓡 2) S) (v₀ : Manifold.PuncturedTangentBundle (𝓡 2) S) :
    Published5.IsSpinLift (puncturedSpin hι hj hN hinj htr ho v₀) p Γ ↔ IsSpinGroup ι j N p Γ := by
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  obtain ⟨Δ, hΔ⟩ := hpA.1
  constructor <;> intro h
  · obtain ⟨D, Ψ, -, -, h'⟩ := exists_isSpinGroup hS hpA hj hN hinj htr
    rwa [← eq_of_isSpinGroup hι hS.2.1.injective hj hN hinj htr ho h' h]
  · obtain ⟨Γ', h', -⟩ := Published5.SpinLiftModel.existsUnique_isSpinLift
      (puncturedSpin hι hj hN hinj htr ho v₀) hΔ hp
    rwa [eq_of_isSpinGroup hι hS.2.1.injective hj hN hinj htr ho h h']

end Links5.SpinLift
