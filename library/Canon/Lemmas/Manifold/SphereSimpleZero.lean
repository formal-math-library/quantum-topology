import Canon.Lemmas.Brouwer.FixedPoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.TietzeExtension

/-!
# A map from the sphere to Euclidean space has no lone simple zero

A continuous map `S^n → ℝ^n` cannot be a local homeomorphism at its only zero: the map would give
a retraction of a ball onto its boundary. In particular a smooth map with exactly one zero has a
singular differential there, so a sphere cannot cross the zero set of a submersion exactly once.

## Main results

* `SphereZero.not_openPartialHomeomorph_at_only_zero`: the topological statement.
* `SphereZero.not_injective_mfderiv_at_only_zero`: the smooth statement.
* `SphereZero.tangentConeAt_subset_range_mfderiv`: a sphere in space meeting the zero set of a
  submersion at one point is tangent to it there.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace SphereZero

variable {n : ℕ}

/-- No continuous map from the `n`-sphere to `n`-space agrees near its only zero with a partial
homeomorphism. -/
theorem not_openPartialHomeomorph_at_only_zero {h : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)}
    (hc : Continuous h) {x₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (h₀ : ∀ x, h x = 0 → x = x₀)
    (φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (EuclideanSpace ℝ (Fin n))) (hφ : x₀ ∈ φ.source)
    (hφ₀ : φ x₀ = 0) (heq : EqOn h φ φ.source) : False := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (hφ₀ ▸ φ.map_source hφ : (0 : EuclideanSpace ℝ (Fin n)) ∈ φ.target))
  have hmem (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : r • (z : EuclideanSpace ℝ (Fin n)) ∈ φ.target :=
    hball (by simp [norm_smul, mem_sphere_zero_iff_norm.1 z.2, abs_of_pos hr])
  let γ (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := φ.symm (r • (z : EuclideanSpace ℝ (Fin n)))
  have hγh (z) : h (γ z) = r • (z : EuclideanSpace ℝ (Fin n)) :=
    (heq (φ.map_target (hmem z))).trans (φ.right_inv (hmem z))
  let σ := stereographic' n x₀
  have hγσ (z) : γ z ∈ σ.source := by
    simp only [σ, stereographic'_source, mem_compl_iff, mem_singleton_iff]
    intro hz
    have := hγh z
    rw [hz, heq hφ, hφ₀] at this
    exact ne_zero_of_mem_unit_sphere z ((smul_eq_zero.1 this.symm).resolve_left hr.ne')
  have hγc : Continuous γ :=
    φ.continuousOn_symm.comp_continuous (continuous_subtype_val.const_smul r) hmem
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension (isClosed_sphere.isClosedEmbedding_subtypeVal)
    (⟨fun z => σ (γ z), σ.continuousOn.comp_continuous hγc hγσ⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, EuclideanSpace ℝ (Fin n)))
  have huniv (y : EuclideanSpace ℝ (Fin n)) : y ∈ σ.target := by simp [σ]
  let k (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := h (σ.symm (G y))
  have hk₀ (y) : k y ≠ 0 := fun hy => by
    have := σ.map_target (huniv (G y))
    simp only [σ, stereographic'_source, mem_compl_iff, mem_singleton_iff] at this
    exact this (h₀ _ hy)
  have hkc : Continuous k :=
    hc.comp (σ.continuousOn_symm.comp_continuous G.continuous fun y => huniv (G y))
  refine Brouwer.not_exists_retraction (r := fun y => ‖k y‖⁻¹ • k y)
    ((hkc.norm.inv₀ fun y => norm_ne_zero_iff.2 (hk₀ y)).smul hkc).continuousOn
    (fun y _ => norm_smul_inv_norm (𝕜 := ℝ) (hk₀ y)) fun y hy => ?_
  have hGy : G y = σ (γ ⟨y, mem_sphere_zero_iff_norm.2 hy⟩) :=
    congrArg (fun f : C(_, _) => f ⟨y, mem_sphere_zero_iff_norm.2 hy⟩) hG
  simp only [k, hGy, σ.left_inv (hγσ _), hγh]
  rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne',
    one_smul]

/-- The differential of a smooth map from the `n`-sphere to `n`-space is not injective at the only
zero of the map. -/
theorem not_injective_mfderiv_at_only_zero {h : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)}
    (hs : ContMDiff (𝓡 n) (𝓡 n) ∞ h) {x₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hx : h x₀ = 0) (h₀ : ∀ x, h x = 0 → x = x₀) :
    ¬ Injective (mfderiv (𝓡 n) (𝓡 n) h x₀) := by
  intro hinj
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) h x₀
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofInjectiveEndo (D : _ →ₗ[ℝ] _) hinj).toContinuousLinearEquiv
  have hd : HasFDerivAt (h ∘ c.symm) (L : _ →L[ℝ] _) (c x₀) := by
    have := (hs.mdifferentiableAt (by decide) (x := x₀)).hasMFDerivAt.2
    have hL : (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = D :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [hL]
    simp [writtenInExtChartAt, chartAt_self_eq] at this
    exact this.hasFDerivAt Filter.univ_mem
  have hcd : ContDiffAt ℝ ∞ (h ∘ c.symm) (c x₀) := by
    have := (contMDiffAt_iff.1 (hs x₀)).2
    simpa [c, contDiffWithinAt_univ, chartAt_self_eq] using this
  let ψ := hcd.toOpenPartialHomeomorph (h ∘ c.symm) hd (by decide)
  refine not_openPartialHomeomorph_at_only_zero hs.continuous h₀ (c.trans ψ) ?_ ?_ ?_
  · exact ⟨mem_chart_source _ x₀, hcd.mem_toOpenPartialHomeomorph_source hd (by decide)⟩
  · simp [ψ, c.left_inv (mem_chart_source _ x₀), hx]
  · intro x hx'
    simp [ψ, c.left_inv hx'.1]

/-- A sphere in `(n+1)`-space that meets the zero set of a map to `n`-space in a single point, at
which the map is a submersion, is tangent to the zero set there. -/
theorem tangentConeAt_subset_range_mfderiv {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ f)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ ∞ F)
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hinj : Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) f x₀))
    (hsurj : Surjective (fderiv ℝ F (f x₀))) (hx : F (f x₀) = 0)
    (h₀ : ∀ x, F (f x) = 0 → x = x₀) {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : ∀ y ∈ s, F y = 0) {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : v ∈ tangentConeAt ℝ s (f x₀)) :
    ∃ w, mfderiv (𝓡 n) (𝓡 (n + 1)) f x₀ w = v := by
  by_contra hnot
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡 n) (𝓡 (n + 1)) f x₀
  let Q := fderiv ℝ F (f x₀)
  have hFd : DifferentiableAt ℝ F (f x₀) := (hF.differentiable (by simp)).differentiableAt
  have hQv : Q v = 0 := by
    have := tangentConeAt_mono (by rintro _ ⟨y, hy, rfl⟩; exact hs y hy : F '' s ⊆ {0})
      (hFd.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hv)
    refine tangentConeAt_subset_zero (fun hacc => ?_) this
    obtain ⟨y, ⟨-, rfl⟩, hy⟩ := accPt_iff_nhds.1 hacc univ Filter.univ_mem
    exact hy hx.symm
  have hv₀ : v ≠ 0 := fun h => hnot ⟨0, (map_zero P).trans h.symm⟩
  have hker : Module.finrank ℝ (LinearMap.ker Q.toLinearMap) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker Q.toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at this
    omega
  have hcomp : Injective (Q.comp P) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hQv⟩ : LinearMap.ker Q.toLinearMap)
      (fun h => hv₀ (congrArg Subtype.val h))).1 hker ⟨P w, hw⟩
    have ht' : t • v = P w := congrArg Subtype.val ht
    by_cases h : t = 0
    · exact hinj (a₁ := w) (a₂ := 0)
        ((ht'.symm.trans (by rw [h, zero_smul])).trans (map_zero P).symm)
    · exact (hnot ⟨t⁻¹ • w, (map_smul P _ _).trans (by rw [← ht', inv_smul_smul₀ h])⟩).elim
  refine not_injective_mfderiv_at_only_zero (h := F ∘ f) (hF.contMDiff.comp hf) hx h₀ ?_
  rw [(hFd.hasFDerivAt.hasMFDerivAt.comp x₀
    (hf.mdifferentiableAt (by decide)).hasMFDerivAt).mfderiv]
  exact hcomp

end SphereZero
