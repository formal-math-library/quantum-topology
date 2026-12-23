/-
The points of a smooth path of pointed curves move continuously.
-/
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath

/-!
# Points along smooth paths

The coordinate at a point of a pointed curve has an invertible differential on the surface.  By
the inverse function theorem the zero of the coordinate, and so the point, depends continuously
on the time of a smooth path.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.bijective_mfderiv_of_mem_maximalAtlas`.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.continuous_point`.
-/

open Set Filter Function Topology BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- A chart of a complex structure has invertible differentials on the surface. -/
theorem bijective_mfderiv_of_mem_maximalAtlas (C : ComplexStructure S.surface)
    {e : OpenPartialHomeomorph C.Curve ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve)
    {x : S.surface.carrier} (hx : x ∈ e.source) :
    Bijective (mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) e x) := by
  let χ := chartAt ℂ (M := C.Curve) x
  have hχm : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve :=
    IsManifold.chart_mem_maximalAtlas (M := C.Curve) x
  have hxχ : x ∈ χ.source := mem_chart_source ℂ (M := C.Curve) x
  have hsm : ∀ {φ ψ : OpenPartialHomeomorph C.Curve ℂ},
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve → ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve →
      ∀ {y : C.Curve}, y ∈ φ.source → y ∈ ψ.source →
        DifferentiableAt ℝ (φ.symm.trans ψ) (φ y) := by
    intro φ ψ hφ hψ y hy hy'
    have h := IsManifold.compatible_of_mem_maximalAtlas hφ hψ
    have hg : ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source := by
      simpa [contDiffPregroupoid] using h.1
    have hmem : φ y ∈ (φ.symm.trans ψ).source :=
      ⟨φ.map_source hy, show φ.symm (φ y) ∈ ψ.source by rwa [φ.left_inv hy]⟩
    exact ((hg.contDiffAt ((φ.symm.trans ψ).open_source.mem_nhds hmem)).restrict_scalars
      ℝ).differentiableAt (by simp)
  set g := χ.symm.trans e with hg
  set k := e.symm.trans χ with hk
  have hgd : DifferentiableAt ℝ g (χ x) := hsm hχm he hxχ hx
  have hkd : DifferentiableAt ℝ k (e x) := hsm he hχm hx hxχ
  have hgx : g (χ x) = e x := congrArg e (χ.left_inv hxχ)
  have hev : k ∘ g =ᶠ[𝓝 (χ x)] id := by
    have hmem : χ x ∈ χ.target ∩ χ.symm ⁻¹' e.source :=
      ⟨χ.map_source hxχ, show χ.symm (χ x) ∈ e.source by rwa [χ.left_inv hxχ]⟩
    filter_upwards [(χ.symm.isOpen_inter_preimage e.open_source).mem_nhds hmem] with z hz
    show χ (e.symm (e (χ.symm z))) = z
    rw [e.left_inv hz.2, χ.right_inv hz.1]
  have hinj : Injective (fderiv ℝ g (χ x)) := by
    have hc := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id, fderiv_comp (χ x) (hgx.symm ▸ hkd) hgd] at hc
    intro a b hab
    simpa using (DFunLike.congr_fun hc a).symm.trans
      ((congrArg (fderiv ℝ k (g (χ x))) hab).trans (DFunLike.congr_fun hc b))
  have hbij : Bijective (fderiv ℝ g (χ x)) :=
    ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ g (χ x)).toLinearMap) hinj⟩
  have hχd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (M := S.surface.carrier) χ x :=
    (((C.contMDiffOn_chart χ (chart_mem_atlas ℂ (M := C.Curve) x))).contMDiffAt
      (χ.open_source.mem_nhds hxχ)).mdifferentiableAt (by simp)
  have heq : (e : S.surface.carrier → ℂ) =ᶠ[𝓝 x] g ∘ χ := by
    filter_upwards [χ.open_source.mem_nhds hxχ] with y hy
    exact congrArg e (χ.left_inv hy).symm
  rw [heq.mfderiv_eq, mfderiv_comp x hgd.mdifferentiableAt hχd, mfderiv_eq_fderiv]
  exact hbij.comp (Manifold.Orientation.PreservesAt.bijective_mfderiv
    (C.preservesAt_chart χ (chart_mem_atlas ℂ (M := C.Curve) x) x hxχ))

/-- **The points of a smooth path of pointed curves move continuously.** -/
theorem IsSmoothPath.continuous_point {c : ℝ → PointedCurve S m} (hc : IsSmoothPath c)
    (i : PointIndex S m) : Continuous fun τ => (c τ).point i := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨U, hU, hdom, hsmooth⟩ := hc.2 t i
  set x := (c t).point i with hx
  set f : ℝ × S.surface.carrier → ℂ := fun q => (c q.1).coord i q.2
  set φ := extChartAt (𝓡 2) x
  set v := φ x
  set F : ℝ × EuclideanSpace ℝ (Fin 2) → ℂ := fun p => f (p.1, φ.symm p.2)
  have hφ : φ.symm v = x := φ.left_inv (mem_extChartAt_source x)
  have hψ : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (p.1, φ.symm p.2)) (t, v) := by
    refine (contMDiffAt_iff_contDiffAt.2 contDiffAt_fst).prodMk ?_
    exact ((contMDiffOn_extChartAt_symm x).contMDiffAt
      (extChartAt_target_mem_nhds x)).comp (t, v) (contMDiffAt_iff_contDiffAt.2 contDiffAt_snd)
  have hF : ContDiffAt ℝ ∞ F (t, v) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (t, v) (g := f) (I' := (𝓘(ℝ, ℝ).prod (𝓡 2))) ?_ hψ)
    rw [hφ]
    exact hsmooth.contMDiffAt hU
  have hFd : DifferentiableAt ℝ F (t, v) := hF.differentiableAt (by simp)
  set L := fderiv ℝ F (t, v)
  have hslice : HasFDerivAt (fun w => F (t, w))
      (L.comp ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))) v :=
    hFd.hasFDerivAt.comp v ((hasFDerivAt_const t v).prodMk (hasFDerivAt_id v))
  have hsrc : x ∈ (c t).coordDomain i := ((c t).insertion.2 i).2.1
  have hbij : Bijective
      (L.comp ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))) := by
    have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ((c t).coord i) x :=
      (((c t).contMDiffOn_coord i).contMDiffAt
        (((c t).insertion.coord i).open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
    have hb := bijective_mfderiv_of_mem_maximalAtlas (c t).complexStructure
      ((c t).insertion.2 i).1 (x := x) hsrc
    have he : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ((c t).coord i) x = fderiv ℝ (fun w => F (t, w)) v := by
      rw [hd.mfderiv]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        modelWithCornersSelf_coe, range_id, fderivWithin_univ, Function.id_comp]
      rfl
    rw [← hslice.fderiv]
    exact he ▸ hb
  set G : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × ℂ := fun p => (p.1, F p)
  have hG : HasStrictFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ _).prod L) (t, v) :=
    hasStrictFDerivAt_fst.prodMk (hF.hasStrictFDerivAt (by simp))
  have hGb : Bijective ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).prod L) := by
    refine ⟨fun p q h => ?_, fun r => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      change p.1 = q.1 at h1
      change L p = L q at h2
      have key : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2), L p = L (p.1, 0) + L (0, p.2) := fun p => by
        rw [← map_add]; simp
      rw [key p, key q, h1, add_right_inj] at h2
      exact Prod.ext h1 (hbij.1 h2)
    · obtain ⟨w, hw⟩ := hbij.2 (r.2 - L (r.1, 0))
      refine ⟨(r.1, w), Prod.ext rfl ?_⟩
      change L (r.1, w) = r.2
      have hw' : L (0, w) = r.2 - L (r.1, 0) := hw
      rw [show (r.1, w) = ((r.1, 0) : ℝ × EuclideanSpace ℝ (Fin 2)) + (0, w) by simp, map_add,
        hw', add_sub_cancel]
  let A : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℂ :=
    (LinearEquiv.ofBijective
      (((ContinuousLinearMap.fst ℝ ℝ _).prod L : _ →L[ℝ] ℝ × ℂ) : _ →ₗ[ℝ] ℝ × ℂ)
      hGb).toContinuousLinearEquiv
  have hA : HasStrictFDerivAt G (A : _ →L[ℝ] ℝ × ℂ) (t, v) := hG
  have h0 : G (t, v) = (t, 0) := Prod.ext rfl (by
    show (c t).coord i (φ.symm v) = 0
    rw [hφ]
    exact ((c t).insertion.2 i).2.2)
  refine tendsto_def.2 fun N hN => ?_
  have hnear : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (p.1, φ.symm p.2)) ⁻¹'
      (U ∩ univ ×ˢ N) ∈ 𝓝 (t, v) := by
    refine hψ.continuousAt.preimage_mem_nhds ?_
    rw [hφ]
    exact inter_mem hU (prod_mem_nhds univ_mem hN)
  have himage := image_mem_map (m := G) hnear
  rw [hA.map_nhds_eq_of_equiv, h0] at himage
  filter_upwards [((continuous_id.prodMk (continuous_const (y := (0 : ℂ)))).tendsto t).eventually
    himage] with τ hτ
  obtain ⟨⟨σ, w⟩, ⟨hwU, -, hwN⟩, hw⟩ := hτ
  obtain ⟨rfl, hw0⟩ := Prod.ext_iff.1 hw
  have hpt : φ.symm w = (c σ).point i := by
    obtain ⟨-, hs, hz⟩ := (c σ).insertion.2 i
    exact ((c σ).insertion.coord i).injOn (hdom _ hwU) hs (hw0.trans hz.symm)
  show (c σ).point i ∈ N
  exact hpt ▸ hwN

end FarTopology.ConformalBlocks.PointedCurve

end
