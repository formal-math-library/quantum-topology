/-
The sign of a map of a surface read in two charts.
-/
import Canon.Lemmas.Skein.SignedHeight.BaseSign
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The sign of a map of a surface in two charts

For a map `g` of a surface `F` and charts `e` around a point `y` and `e'` around `g y` with
values in the plane, `Skein.SignedHeight.mapSign e e' g y` is the sign of the Jacobian
determinant of `e' ∘ g ∘ e⁻¹` at `e y`.  For the identity map it is the sign of the change of
charts (`Skein.SignedHeight.baseSign`).  The signs are multiplicative under composition, equal
to `1` or `-1` for diffeomorphisms, and locally constant in smooth families.  They tell how a
lift of `g` to a fibred three-manifold over `F` has to treat the heights of flat fibre charts.

## Main results

* `Skein.SignedHeight.mapSign_comp`: multiplicativity.
* `Skein.SignedHeight.mapSign_eq_one_or`: the sign of a diffeomorphism is `1` or `-1`.
* `Skein.SignedHeight.eventually_mapSign_eq`: the sign of a smooth family of maps is locally
  constant in the parameter and the point.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SignedHeight

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {e e' e'' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- The sign of a real function which is continuous at a point where it does not vanish is
constant near the point. -/
theorem eventually_sign_eq {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x₀ : X}
    (hf : ContinuousAt f x₀) (h0 : f x₀ ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, Real.sign (f x) = Real.sign (f x₀) := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · filter_upwards [hf.eventually_lt continuousAt_const hneg] with v hv
    rw [Real.sign_of_neg hv, Real.sign_of_neg hneg]
  · filter_upwards [continuousAt_const.eventually_lt hf hpos] with v hv
    rw [Real.sign_of_pos hv, Real.sign_of_pos hpos]

/-- The sign of the map `g` of the surface at the point `y`, read in the chart `e` around `y`
and the chart `e'` around `g y`: the sign of the Jacobian determinant of `e' ∘ g ∘ e⁻¹` at
`e y`. -/
def mapSign (e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (g : F → F) (y : F) : ℝ :=
  Real.sign (fderiv ℝ (fun v => e' (g (e.symm v))) (e y)).det

omit [ChartedSpace H' F] in
/-- The sign of the identity map is the sign of the change of charts. -/
theorem mapSign_id (e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (y : F) :
    mapSign e e' id y = baseSign e e' y :=
  rfl

/-- A smooth map of the surface read in two smooth charts is smooth. -/
theorem IsSmoothChart.contDiffAt_map (he : IsSmoothChart J e) (he' : IsSmoothChart J e')
    {g : F → F} {y : F} (hg : ContMDiffAt J J ∞ g y) (hy : y ∈ e.source)
    (hy' : g y ∈ e'.source) : ContDiffAt ℝ ∞ (fun v => e' (g (e.symm v))) (e y) := by
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm (e y) :=
    he.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))
  have h2 : ContMDiffAt J J ∞ g (e.symm (e y)) := by rw [e.left_inv hy]; exact hg
  have h3 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e' (g (e.symm (e y))) := by
    rw [e.left_inv hy]
    exact he'.1.contMDiffAt (e'.open_source.mem_nhds hy')
  exact contMDiffAt_iff_contDiffAt.1 (h3.comp (e y) (h2.comp (e y) h1))

/-- **The signs of maps of the surface are multiplicative.** -/
theorem mapSign_comp (he : IsSmoothChart J e) (he' : IsSmoothChart J e')
    (he'' : IsSmoothChart J e'') {g g' : F → F} {y : F} (hg : ContMDiffAt J J ∞ g y)
    (hg' : ContMDiffAt J J ∞ g' (g y)) (hy : y ∈ e.source) (hy' : g y ∈ e'.source)
    (hy'' : g' (g y) ∈ e''.source) :
    mapSign e e'' (g' ∘ g) y = mapSign e e' g y * mapSign e' e'' g' (g y) := by
  have hc : ContinuousAt (fun v => g (e.symm v)) (e y) := by
    have h1 : ContinuousAt e.symm (e y) := e.continuousAt_symm (e.map_source hy)
    have h2 : ContinuousAt g (e.symm (e y)) := by rw [e.left_inv hy]; exact hg.continuousAt
    exact h2.comp h1
  have hev : (fun v => e'' ((g' ∘ g) (e.symm v))) =ᶠ[𝓝 (e y)]
      (fun w => e'' (g' (e'.symm w))) ∘ fun v => e' (g (e.symm v)) := by
    have h3 : (fun v => g (e.symm v)) ⁻¹' e'.source ∈ 𝓝 (e y) :=
      hc.preimage_mem_nhds (e'.open_source.mem_nhds (by
        show g (e.symm (e y)) ∈ e'.source
        rw [e.left_inv hy]; exact hy'))
    filter_upwards [h3] with v hv
    simp only [Function.comp_apply]
    rw [e'.left_inv hv]
  have hd1 : DifferentiableAt ℝ (fun v => e' (g (e.symm v))) (e y) :=
    (he.contDiffAt_map he' hg hy hy').differentiableAt (by simp)
  have hval : e' (g (e.symm (e y))) = e' (g y) := by rw [e.left_inv hy]
  have hd2 : DifferentiableAt ℝ (fun w => e'' (g' (e'.symm w))) (e' (g (e.symm (e y)))) := by
    rw [hval]
    exact (he'.contDiffAt_map he'' hg' hy' hy'').differentiableAt (by simp)
  have hcomp := fderiv_comp (e y) hd2 hd1
  rw [mapSign, hev.fderiv_eq, hcomp, hval, mapSign, mapSign, mul_comm, ← real_sign_mul]
  congr 1
  exact LinearMap.det_comp _ _

/-! ### Diffeomorphisms -/

/-- The sign of a diffeomorphism of the surface times the sign of its inverse at the image point
is `1`. -/
theorem mapSign_mul_mapSign_symm (he : IsSmoothChart J e) (he' : IsSmoothChart J e')
    (g : F ≃ₘ⟮J, J⟯ F) {y : F} (hy : y ∈ e.source) (hy' : g y ∈ e'.source) :
    mapSign e e' g y * mapSign e' e g.symm (g y) = 1 := by
  have hy'' : g.symm (g y) ∈ e.source := by rw [g.symm_apply_apply]; exact hy
  rw [← mapSign_comp he he' he g.contMDiff.contMDiffAt g.symm.contMDiff.contMDiffAt hy hy' hy'']
  have h1 : (g.symm ∘ g : F → F) = id := funext g.symm_apply_apply
  rw [h1, mapSign_id, baseSign_self e hy]

/-- The sign of a diffeomorphism of the surface is `1` or `-1`. -/
theorem mapSign_eq_one_or (he : IsSmoothChart J e) (he' : IsSmoothChart J e')
    (g : F ≃ₘ⟮J, J⟯ F) {y : F} (hy : y ∈ e.source) (hy' : g y ∈ e'.source) :
    mapSign e e' g y = 1 ∨ mapSign e e' g y = -1 := by
  have h := mapSign_mul_mapSign_symm he he' g hy hy'
  rcases Real.sign_apply_eq (fderiv ℝ (fun v => e' (g (e.symm v))) (e y)).det with h1 | h1 | h1
  · exact Or.inr h1
  · rw [mapSign, h1, zero_mul] at h
    exact absurd h (by norm_num)
  · exact Or.inl h1

/-- The square of the sign of a diffeomorphism of the surface is `1`. -/
theorem mapSign_mul_self (he : IsSmoothChart J e) (he' : IsSmoothChart J e')
    (g : F ≃ₘ⟮J, J⟯ F) {y : F} (hy : y ∈ e.source) (hy' : g y ∈ e'.source) :
    mapSign e e' g y * mapSign e e' g y = 1 := by
  rcases mapSign_eq_one_or he he' g hy hy' with h | h <;> rw [h] <;> norm_num

/-- The Jacobian determinant of a diffeomorphism of the surface read in smooth charts does not
vanish. -/
theorem det_fderiv_map_ne_zero (he : IsSmoothChart J e) (he' : IsSmoothChart J e')
    (g : F ≃ₘ⟮J, J⟯ F) {y : F} (hy : y ∈ e.source) (hy' : g y ∈ e'.source) :
    (fderiv ℝ (fun v => e' (g (e.symm v))) (e y)).det ≠ 0 := by
  intro h0
  have h := mapSign_mul_self he he' g hy hy'
  rw [mapSign, h0, Real.sign_zero, zero_mul] at h
  exact zero_ne_one h

/-! ### Families -/

/-- A smooth family of maps of the surface read in two smooth charts is smooth in the parameter
and the point together. -/
theorem IsSmoothChart.contDiffAt_family (he : IsSmoothChart J e) (he' : IsSmoothChart J e')
    {g : ℝ → F → F} {t₀ : ℝ} {y₀ : F}
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × F => g q.1 q.2) (t₀, y₀))
    (hy : y₀ ∈ e.source) (hy' : g t₀ y₀ ∈ e'.source) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => e' (g q.1 (e.symm q.2)))
      (t₀, e y₀) := by
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm (e y₀) :=
    he.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓘(ℝ, ℝ).prod J) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (q.1, e.symm q.2)) (t₀, e y₀) :=
    contMDiffAt_fst.prodMk (h1.comp (t₀, e y₀) contMDiffAt_snd)
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × F => g q.1 q.2)
      (t₀, e.symm (e y₀)) := by rw [e.left_inv hy]; exact hg
  have h4 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e' (g t₀ (e.symm (e y₀))) := by
    rw [e.left_inv hy]
    exact he'.1.contMDiffAt (e'.open_source.mem_nhds hy')
  have h5 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => e' (g q.1 (e.symm q.2))) (t₀, e y₀) :=
    h4.comp (t₀, e y₀) (h3.comp (t₀, e y₀) h2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h5
  exact contMDiffAt_iff_contDiffAt.1 h5

/-- **The sign of a smooth family of maps of the surface is locally constant** in the parameter
and the point, near a parameter and a point at which the Jacobian determinant does not
vanish. -/
theorem eventually_mapSign_eq (he : IsSmoothChart J e) (he' : IsSmoothChart J e')
    {g : ℝ → F → F} {t₀ : ℝ} {y₀ : F}
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × F => g q.1 q.2) (t₀, y₀))
    (hy : y₀ ∈ e.source) (hy' : g t₀ y₀ ∈ e'.source)
    (hne : (fderiv ℝ (fun v => e' (g t₀ (e.symm v))) (e y₀)).det ≠ 0) :
    ∀ᶠ q : ℝ × F in 𝓝 (t₀, y₀), mapSign e e' (g q.1) q.2 = mapSign e e' (g t₀) y₀ := by
  set Φ : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => e' (g q.1 (e.symm q.2)) with hΦ
  have hΦs : ContDiffAt ℝ ∞ Φ (t₀, e y₀) := he.contDiffAt_family he' hg hy hy'
  -- the partial differential in the point is the differential composed with the inclusion
  have hpart : ∀ᶠ q in 𝓝 (t₀, e y₀), fderiv ℝ (fun v => e' (g q.1 (e.symm v))) q.2 =
      (fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) := by
    filter_upwards [(hΦs.of_le (m := 1) (by simp)).eventually (by simp)] with q hq
    have hd : DifferentiableAt ℝ Φ q := hq.differentiableAt (by simp)
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => (q.1, v))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ q) (q.1, q.2) := hd.hasFDerivAt
    exact (h2.comp q.2 h1).fderiv
  have hcont : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      ((fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).det)
      (t₀, e y₀) := by
    have h1 : ContinuousAt (fderiv ℝ Φ) (t₀, e y₀) :=
      (hΦs.fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : Continuous fun L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) :=
      continuous_id.clm_comp continuous_const
    exact ContinuousLinearMap.continuous_det.continuousAt.comp (h2.continuousAt.comp h1)
  have h0 : ((fderiv ℝ Φ (t₀, e y₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).det ≠ 0 := by
    rw [← hpart.self_of_nhds]
    exact hne
  have hev : ∀ᶠ q in 𝓝 (t₀, e y₀),
      Real.sign (fderiv ℝ (fun v => e' (g q.1 (e.symm v))) q.2).det =
        Real.sign (fderiv ℝ (fun v => e' (g t₀ (e.symm v))) (e y₀)).det := by
    filter_upwards [hpart, eventually_sign_eq hcont h0] with q hq1 hq2
    rw [hq1, hq2, ← hpart.self_of_nhds]
  have hce : ContinuousAt (fun q : ℝ × F => (q.1, e q.2)) (t₀, y₀) :=
    continuousAt_fst.prodMk ((e.continuousAt hy).comp continuousAt_snd)
  exact hce.eventually hev

end Skein.SignedHeight
