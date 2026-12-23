import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The product of the circle and the 2-sphere

`S¹ × S²` is the quotient of `ℝ³ ∖ 0` by multiplication with `exp (2π)`. The local inverses of the
quotient map form an oriented atlas, so it is a closed orientable 3-manifold.
-/

noncomputable section

open Set Metric Topology Filter

namespace Canon

namespace CircleProdSphere

/-- The space `ℝ³`. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The quotient map `ℝ³ → S¹ × S²`, with an arbitrary direction at the origin. -/
def quotientMap (v : Space) : Circle × sphere (0 : Space) 1 :=
  (Circle.exp (Real.log ‖v‖),
    if hv : v = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
    else ⟨‖v‖⁻¹ • v, by simp [norm_smul, norm_ne_zero_iff.2 hv]⟩)

/-- Spherical coordinates `(t, u) ↦ eᵗ • u`. -/
def polar (p : ℝ × sphere (0 : Space) 1) : Space :=
  Real.exp p.1 • (p.2 : Space)

theorem isOpenEmbedding_polar : IsOpenEmbedding polar := by
  let h : ℝ × sphere (0 : Space) 1 ≃ₜ ({0}ᶜ : Set Space) :=
    ((Real.expOrderIso.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.prodComm _ _)).trans (homeomorphUnitSphereProd Space).symm
  exact (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp h.isOpenEmbedding

theorem quotientMap_polar (p : ℝ × sphere (0 : Space) 1) :
    quotientMap (polar p) = (Circle.exp p.1, p.2) := by
  have hu : ‖(p.2 : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2.2
  have hn : ‖polar p‖ = Real.exp p.1 := by simp [polar, norm_smul, hu, Real.abs_exp]
  have h0 : polar p ≠ 0 := norm_ne_zero_iff.1 (hn ▸ (Real.exp_pos _).ne')
  refine Prod.ext (by simp [quotientMap, hn]) (Subtype.ext ?_)
  simp only [quotientMap, dif_neg h0, hn]
  simp [polar, smul_smul]

/-- The atlas of local inverses of the quotient map. -/
def atlas : Set (OpenPartialHomeomorph (Circle × sphere (0 : Space) 1) Space) :=
  {e | (∀ x ∈ e.source, quotientMap (e x) = x) ∧ (0 : Space) ∉ e.target}

theorem exists_mem_atlas (x : Circle × sphere (0 : Space) 1) : ∃ e ∈ atlas, x ∈ e.source := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective x.1
  obtain ⟨f, htf, hf⟩ := isLocalHomeomorph_circleExp t
  have : Nonempty (ℝ × sphere (0 : Space) 1) := ⟨(0, x.2)⟩
  let j := isOpenEmbedding_polar.toOpenPartialHomeomorph polar
  refine ⟨(f.symm.prod (OpenPartialHomeomorph.refl _)).trans j, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    simp [j] at hy ⊢
    rw [quotientMap_polar, hf, f.right_inv hy]
  · intro h0
    obtain ⟨p, hp⟩ : (0 : Space) ∈ range polar := by simpa [j] using h0.1
    exact smul_ne_zero (Real.exp_pos p.1).ne' (ne_of_mem_sphere p.2.2 one_ne_zero) hp
  · simp [j, ← ht, hf, f.map_source htf]

/-- Two nonzero vectors with the same image differ by a power of `exp (2π)`. -/
theorem exists_int_smul {v w : Space} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : quotientMap v = quotientMap w) :
    ∃ k : ℤ, Real.log ‖v‖ = Real.log ‖w‖ + k * (2 * Real.pi) ∧
      v = Real.exp (k * (2 * Real.pi)) • w := by
  simp only [quotientMap, dif_neg hv, dif_neg hw, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h.1
  refine ⟨k, hk, ?_⟩
  have hv' := norm_pos_iff.2 hv
  have hw' := norm_pos_iff.2 hw
  have he : Real.exp (k * (2 * Real.pi)) = ‖v‖ * ‖w‖⁻¹ := by
    have h1 : (k : ℝ) * (2 * Real.pi) = Real.log ‖v‖ - Real.log ‖w‖ := by linarith
    rw [h1, Real.exp_sub, Real.exp_log hv', Real.exp_log hw', div_eq_mul_inv]
  rw [he, ← smul_smul, ← h.2, smul_smul, mul_inv_cancel₀ hv'.ne', one_smul]

theorem isOrientationPreservingAt_transition
    {e e' : OpenPartialHomeomorph (Circle × sphere (0 : Space) 1) Space}
    (he : e ∈ atlas) (he' : e' ∈ atlas) {x : Circle × sphere (0 : Space) 1}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    IsOrientationPreservingAt (e' ∘ e.symm) (e x) := by
  let W := (e.symm.trans e').source
  have hxW : e x ∈ W := by simp [W, e.map_source hx, e.left_inv hx, hx']
  let g : Space → Space := e' ∘ e.symm
  have hne : ∀ y ∈ W, y ≠ 0 ∧ g y ≠ 0 := fun y hy ↦
    ⟨fun h ↦ he.2 ((congrArg (· ∈ e.target) h).mp hy.1),
      fun h ↦ he'.2 ((congrArg (· ∈ e'.target) h).mp (e'.map_source hy.2))⟩
  have hq : ∀ y ∈ W, quotientMap (g y) = quotientMap y := fun y hy ↦ by
    have h1 := he.1 _ (e.map_target hy.1)
    rw [e.right_inv hy.1] at h1
    exact (he'.1 _ hy.2).trans h1.symm
  obtain ⟨k, hk, -⟩ := exists_int_smul (hne _ hxW).2 (hne _ hxW).1 (hq _ hxW)
  have hc : ContinuousAt (fun y ↦ Real.log ‖g y‖ - Real.log ‖y‖) (e x) :=
    (((e.symm.trans e').continuousAt hxW).norm.log (norm_ne_zero_iff.2 (hne _ hxW).2)).sub
      (continuousAt_id.norm.log (norm_ne_zero_iff.2 (hne _ hxW).1))
  have hnear := hc.eventually (ball_mem_nhds _ (Real.two_pi_pos))
  have heq : g =ᶠ[𝓝 (e x)] fun y ↦ Real.exp (k * (2 * Real.pi)) • y := by
    filter_upwards [hnear, (e.symm.trans e').open_source.mem_nhds hxW] with y hy hyW
    obtain ⟨m, hm, hgy⟩ := exists_int_smul (hne _ hyW).2 (hne _ hyW).1 (hq _ hyW)
    suffices m = k by rw [hgy, this]
    simp only [Real.dist_eq, g, hm, hk] at hy hm hk
    rw [abs_lt] at hy
    have h1 : ((m - k : ℤ) : ℝ) < 1 := by
      push_cast
      nlinarith [Real.two_pi_pos]
    have h2 : (-1 : ℝ) < ((m - k : ℤ) : ℝ) := by
      push_cast
      nlinarith [Real.two_pi_pos]
    norm_cast at h1 h2
    omega
  let L : Space ≃L[ℝ] Space :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 _ (Real.exp_pos (k * (2 * Real.pi))).ne')
  refine HasLocalClass.congr ((isOrientationPreservingAt_linear_iff L (e x)).2 ?_) heq.symm
  have : (L : Space →L[ℝ] Space) = Real.exp (k * (2 * Real.pi)) • ContinuousLinearMap.id ℝ Space := by
    ext v : 1
    simp [L]
  rw [this, ContinuousLinearMap.det]
  simp [LinearMap.det_smul, Real.exp_pos]

end CircleProdSphere

/-- `S¹ × S²` is a closed 3-manifold. -/
theorem isClosedTopologicalManifold_circleProdSphere :
    IsClosedTopologicalManifold 3 (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨inferInstance, inferInstance, inferInstance,
    eq_univ_of_forall fun x ↦ (CircleProdSphere.exists_mem_atlas x).imp fun _ h ↦ h.2⟩

/-- `S¹ × S²` is orientable. -/
theorem isOrientableManifold_circleProdSphere :
    IsOrientableManifold 3 (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨isClosedTopologicalManifold_circleProdSphere.isTopologicalManifoldWithBoundary,
    CircleProdSphere.atlas, fun x _ ↦ CircleProdSphere.exists_mem_atlas x,
    fun _ he _ he' _ hx ↦
      CircleProdSphere.isOrientationPreservingAt_transition he he' hx.1 hx.2⟩

end Canon

end
