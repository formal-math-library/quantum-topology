/-
Smooth functions on an immersed periodic image extend to the ambient space.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth extension from the image of an immersion

A smooth function on the source of a smooth map that is an immersion at the points of a compact set,
and injective there up to periods of the function, is the restriction of a smooth function on the
target.

## Main results

* `MicrolocalSheaf.exists_contDiff_forall_eq`.
-/

open Set Function Filter Topology
open scoped ContDiff Manifold

namespace MicrolocalSheaf

variable {P V F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Extension from an immersed image.** A smooth function `h` on a vector space extends along a
smooth map `J` from the image of a compact set `K`, if `J` is an immersion at the points of `K` and
if any two points of `K` with the same image differ by a common period of `J` and `h`. -/
theorem exists_contDiff_forall_eq {J : P → V} {h : P → F} (hJ : ContDiff ℝ ∞ J)
    (hh : ContDiff ℝ ∞ h) {K : Set P} (hK : IsCompact K)
    (hd : ∀ p ∈ K, Injective (fderiv ℝ J p))
    (hper : ∀ p ∈ K, ∀ q ∈ K, J p = J q → ∀ r, J (r + (p - q)) = J r ∧ h (r + (p - q)) = h r) :
    ∃ g : V → F, ContDiff ℝ ∞ g ∧ ∀ p ∈ K, g (J p) = h p := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  suffices H : ∀ y : V, ∃ U ∈ 𝓝 y, ∃ g : V → F, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ g U ∧
      ∀ z ∈ U, g z ∈ {c | ∀ p ∈ K, J p = z → h p = c} by
    obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, V)
      (t := fun z => {c | ∀ p ∈ K, J p = z → h p = c}) (n := ⊤)
      (fun z c hc c' hc' a b _ _ hab p hp hpz => by
        rw [← hc p hp hpz, ← hc' p hp hpz, ← add_smul, hab, one_smul]) H
    exact ⟨g, g.contMDiff.contDiff, fun p hp => (hg (J p) p hp rfl).symm⟩
  intro y
  by_cases hy : ∃ p ∈ K, J p = y
  · obtain ⟨p₀, hp₀, rfl⟩ := hy
    -- a smooth left inverse of `J` near the point
    obtain ⟨Q, hQ⟩ := (fderiv ℝ J p₀ : P →ₗ[ℝ] V).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (hd p₀ hp₀))
    let R : V →L[ℝ] P := LinearMap.toContinuousLinearMap Q
    have hf : ContDiff ℝ ∞ (fun p => R (J p)) := R.contDiff.comp hJ
    have hf' : HasFDerivAt (fun p => R (J p)) (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) p₀ := by
      have h1 : HasFDerivAt (fun p => R (J p)) (R.comp (fderiv ℝ J p₀)) p₀ :=
        R.hasFDerivAt.comp p₀ (hJ.differentiable (by simp) p₀).hasFDerivAt
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => DFunLike.congr_fun hQ v)
    let φ := hf.contDiffAt.toOpenPartialHomeomorph _ hf' (by simp)
    have hφ : ∀ p, φ p = R (J p) := fun p => rfl
    have hp₀φ : p₀ ∈ φ.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hf' (by simp)
    -- the points where the differential is invertible
    let O : Set P := {p | fderiv ℝ (fun p => R (J p)) p ∈ range ((↑) : (P ≃L[ℝ] P) → P →L[ℝ] P)}
    have hO : IsOpen O := ContinuousLinearEquiv.isOpen.preimage (hf.continuous_fderiv (by simp))
    have hO' : IsOpen (φ.target ∩ φ.symm ⁻¹' O) := φ.symm.isOpen_inter_preimage hO
    have hσ : ContDiffOn ℝ ∞ φ.symm (φ.target ∩ φ.symm ⁻¹' O) := fun y hy => by
      obtain ⟨e, he⟩ := hy.2
      exact (φ.contDiffAt_symm hy.1 (he ▸ (hf.differentiable (by simp) _).hasFDerivAt)
        hf.contDiffAt).contDiffWithinAt
    have hW : R ⁻¹' (φ.target ∩ φ.symm ⁻¹' O) ∈ 𝓝 (J p₀) :=
      (hO'.preimage R.continuous).mem_nhds ⟨φ.map_source hp₀φ, by
        change φ.symm (φ p₀) ∈ O
        rw [φ.left_inv hp₀φ]
        exact ⟨_, hf'.fderiv.symm⟩⟩
    -- the points of `K` far from the fibre
    let N' : Set P := {p | ∃ p₁ ∈ K, J p₁ = J p₀ ∧ p - (p₁ - p₀) ∈ φ.source}
    have hN' : IsOpen N' := by
      have : N' = ⋃ p₁ ∈ {p₁ | p₁ ∈ K ∧ J p₁ = J p₀}, (fun p => p - (p₁ - p₀)) ⁻¹' φ.source := by
        ext p
        simp [N', and_assoc]
      rw [this]
      exact isOpen_biUnion fun p₁ _ => φ.open_source.preimage (continuous_id.sub continuous_const)
    have hU : (J '' (K \ N'))ᶜ ∈ 𝓝 (J p₀) := by
      refine ((hK.diff hN').image hJ.continuous).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨p, ⟨hp, hpN'⟩, hpJ⟩
      exact hpN' ⟨p, hp, hpJ, by simpa using hp₀φ⟩
    refine ⟨_, inter_mem hU hW, fun z => h (φ.symm (R z)), ?_, ?_⟩
    · exact (hh.comp_contDiffOn (hσ.comp R.contDiff.contDiffOn fun z hz => hz.2)).contMDiffOn
    · rintro z ⟨hz, -⟩ p hp rfl
      have hpN : p ∈ N' := by_contra fun hn => hz ⟨p, ⟨hp, hn⟩, rfl⟩
      obtain ⟨p₁, hp₁, hJp, hpφ⟩ := hpN
      obtain ⟨h1, h2⟩ := hper p₁ hp₁ p₀ hp₀ hJp (p - (p₁ - p₀))
      rw [sub_add_cancel] at h1 h2
      change h p = h (φ.symm (R (J p)))
      rw [h1, ← hφ, φ.left_inv hpφ, h2]
  · refine ⟨(J '' K)ᶜ, (hK.image hJ.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨p, hp, hpy⟩ => hy ⟨p, hp, hpy⟩, 0, contMDiffOn_const, fun z hz p hp hpz =>
      (hz ⟨p, hp, hpz⟩).elim⟩

end MicrolocalSheaf
