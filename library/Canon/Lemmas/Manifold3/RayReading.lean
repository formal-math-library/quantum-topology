/-
The field of a ray along a surface.
-/
import Canon.Lemmas.Manifold3.PlaneEnd
import Canon.Lemmas.Manifold3.QuotientField

/-!
# The field of a ray along a surface

## Main results

* `Manifold3.IsRayChart.exists_reading`: the constant field of a ray, read on the surface.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The linear field of a zero is an involution. -/
theorem saddle_comp_saddle (n : ℕ) :
    (saddle n : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ saddle n =
      LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  ext i
  by_cases hi : (i : ℕ) < n <;> simp [saddle, hi]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  {k : S × ℝ → V} {w : ∀ y : V, TangentSpace (𝓡 3) y} {K : Set S} {c : V}
  {n : ℕ} {e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))} {p : S} {T : ℝ}

/-- A smooth chart has injective derivatives. -/
theorem injective_mfderiv_chart (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ V) {y : V}
    (hy : y ∈ e.source) : Function.Injective (mfderiv (𝓡 3) (𝓡 3) e y) :=
  have h : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  (h.mfderiv hy).injective

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- In a chart of the surface the end has injective derivatives. -/
theorem injective_mfderiv_planeEnd (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k)
    {z : ℂ} (hz : z ∈ planeDomain p) (t : ℝ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeEnd k p) (z, t)) := by
  have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (surfacePoint p) z) := by
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => chartAt ℂ p p + z) z
        (ContinuousLinearMap.id ℝ ℂ) := ((hasFDerivAt_id z).const_add _).hasMFDerivAt
    have h3 := mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) p
    have h4 := (h3.symm.mdifferentiableAt hz).hasMFDerivAt.comp z h2
    exact h4.mfderiv ▸ (h3.symm.mfderiv hz).injective
  rintro ⟨Z, α⟩ ⟨Z', α'⟩ hv
  have h5 := ((hk (surfacePoint p z, t)).mfderivToContinuousLinearEquiv (by simp)).injective
    (((mfderiv_planeEnd hk hz Z α).symm.trans hv).trans (mfderiv_planeEnd hk hz Z' α'))
  obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
  exact Prod.ext (h1 h6) h7

/-- **The field of a ray on the surface** at a time up to zero, in a chart: its component along the
surface has a zero at the ray only, of the sign of the gradient-like field. -/
theorem IsRayChart.exists_reading (h : IsRayChart k w K c n e)
    (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k)
    (hw : ∀ q, w (k q) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k q ((0 : ℂ), (1 : ℝ)))
    (hp : p ∈ K) (hT : T ≤ 0) :
    ∃ (Z : ℂ → ℂ) (α : ℂ → ℝ) (L : ℂ →L[ℝ] ℂ),
      (∀ᶠ z in 𝓝 0, planeEnd k p (z, T) ∈ e.source ∧ ContinuousAt Z z ∧ ContinuousAt α z ∧
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeEnd k p) (z, T) (Z z, α z) =
          rayField e (e (k (p, 0))) (planeEnd k p (z, T))) ∧
      Z 0 = 0 ∧ 1 < α 0 ∧ HasFDerivAt Z L 0 ∧ 0 < L.det * (saddle n).det := by
  have hp0 : surfacePoint p 0 = p := by simp [surfacePoint]
  have hs0 : planeEnd k p (0, T) ∈ e.source := by
    rw [planeEnd, hp0]
    exact h.end_mem_source p hp T (hT.trans zero_le_one)
  -- the end near the ray, with the time `T` at zero
  let E : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => (e ∘ planeEnd k p) (q + (0, T))
  have hE0 : E 0 = Real.exp T • e (k (p, 0)) := by
    show e (planeEnd k p (0 + (0, T))) = _
    rw [zero_add, planeEnd, hp0]
    exact h.apply_end p hp T (hT.trans zero_le_one)
  have hfE : ∀ z : ℂ, fderiv ℝ E (z, 0) = fderiv ℝ (e ∘ planeEnd k p) (z, T) := fun z => by
    rw [fderiv_comp_add_right]
    simp
  have hev : ∀ᶠ z : ℂ in 𝓝 0, z ∈ planeDomain p ∧ planeEnd k p (z, T) ∈ e.source := by
    refine Eventually.and ((isOpen_planeDomain p).mem_nhds (zero_mem_planeDomain p)) ?_
    have h1 : ContinuousAt (fun z : ℂ => planeEnd k p (z, T)) 0 :=
      ContinuousAt.comp (g := planeEnd k p)
        (contMDiffAt_planeEnd hk (zero_mem_planeDomain p)).continuousAt
        (continuous_id.prodMk continuous_const).continuousAt
    exact h1.eventually (e.open_source.mem_nhds hs0)
  have hEs : ContDiffAt ℝ 2 E 0 := by
    have h1 := contDiffAt_comp_planeEnd hk (zero_mem_planeDomain p) h.mem_maximalAtlas hs0
    refine ContDiffAt.comp (0 : ℂ × ℝ) (g := e ∘ planeEnd k p) ?_
      (contDiff_id.add contDiff_const).contDiffAt
    simpa using h1.of_le (by norm_cast)
  have hb : Function.Bijective (fderiv ℝ E 0) := by
    have h1 : Function.Injective (fderiv ℝ E 0) := fun v v' hv => by
      have h2 : fderiv ℝ (e ∘ planeEnd k p) (0, T) v = fderiv ℝ (e ∘ planeEnd k p) (0, T) v' := by
        rw [← hfE 0]
        exact hv
      rw [fderiv_comp_planeEnd hk (zero_mem_planeDomain p) h.mem_maximalAtlas hs0,
        fderiv_comp_planeEnd hk (zero_mem_planeDomain p) h.mem_maximalAtlas hs0] at h2
      exact injective_mfderiv_planeEnd hk (zero_mem_planeDomain p) T
        (injective_mfderiv_chart h.mem_maximalAtlas hs0 h2)
    refine ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ E 0 : ℂ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) ?_).1 h1⟩
    simp [Complex.finrank_real_complex]
  have hx : saddle n (E 0) = E 0 := by
    rw [hE0, map_smul, h.saddle_end p hp]
  obtain ⟨Z, α, L, h1, hZ0, hα0, hL, hdet⟩ := exists_quotient_field hEs hb hx (by
    filter_upwards [hev] with z hz
    have h2 : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeEnd k p) (z, T) ((0 : ℂ), (1 : ℝ)) =
        w (planeEnd k p (z, T)) :=
      (mfderiv_planeEnd hk hz.1 0 1).trans ((congrArg (fun v : ℂ =>
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k (surfacePoint p z, T) (v, (1 : ℝ)))
        (map_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (surfacePoint p) z))).trans (hw _).symm)
    have h3 := (fderiv_comp_planeEnd hk hz.1 h.mem_maximalAtlas hz.2 (0, 1)).trans
      ((congrArg _ h2).trans (h.apply_field _ hz.2))
    rw [hfE, h3]
    simp [E])
  have hr : (0 : ℝ) < 2 * Real.exp (-T) := by positivity
  refine ⟨fun z => (2 * Real.exp (-T)) • Z z, fun z => 2 * Real.exp (-T) * α z,
    (2 * Real.exp (-T)) • L, ?_, ?_, ?_, hL.fun_const_smul _, ?_⟩
  · filter_upwards [hev, h1] with z hz ⟨hZ, hα, hz1⟩
    refine ⟨hz.2, hZ.fun_const_smul _, continuousAt_const.mul hα,
      injective_mfderiv_chart h.mem_maximalAtlas hz.2 ?_⟩
    have h2 : fderiv ℝ (e ∘ planeEnd k p) (z, T) ((2 * Real.exp (-T)) • (Z z, α z)) =
        (2 : ℝ) • e (k (p, 0)) := by
      rw [map_smul, ← hfE, hz1, hE0, smul_smul, mul_assoc, ← Real.exp_add]
      simp
    exact (fderiv_comp_planeEnd hk hz.1 h.mem_maximalAtlas hz.2 _).symm.trans
      (h2.trans (mfderiv_rayField h.mem_maximalAtlas hz.2 _).symm)
  · simp [hZ0]
  · have h2 : 1 ≤ Real.exp (-T) := Real.one_le_exp (by linarith)
    simp only [hα0]
    linarith
  · have h2 : (saddle n).det * (saddle n).det = 1 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_comp, saddle_comp_saddle, LinearMap.det_id]
    have h3 : ((2 * Real.exp (-T)) • L).det = (2 * Real.exp (-T)) ^ 2 * L.det := by
      have h4 := LinearMap.det_smul (2 * Real.exp (-T)) (L : ℂ →ₗ[ℝ] ℂ)
      rwa [Complex.finrank_real_complex] at h4
    rw [h3, hdet, mul_assoc, h2]
    positivity

end Manifold3

end
