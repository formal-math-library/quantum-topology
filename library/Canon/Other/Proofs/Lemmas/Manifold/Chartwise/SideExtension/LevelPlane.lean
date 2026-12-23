import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothableDisc
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A level disc is a smoothly embedded plane

Let the zero set of a function `G` without critical zeros be, where a second function is
nonnegative, a topological disc whose edge is where that function vanishes. Then the open disc is
the image of the plane under an smooth embedding with smooth local left inverses: the charts of
the zero set, pulled back to the round disc, are straightened by a homeomorphism of the disc.

## Main results

* `Canon.Chartwise.exists_levelPlane`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of a function at a point, read in the chart at that point. -/
theorem mfderiv_eq_fderiv_chartAt {f : N → ℝ} {y : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v =
      fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) y).symm)
        (chartAt (EuclideanSpace ℝ (Fin 3)) y y) v := by
  rw [hf.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- Near a regular point a function is the last coordinate of a chart. -/
theorem exists_levelCoordinates {O : Set N} (hO : IsOpen O) {G : N → ℝ}
    (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O) {y : N} (hy : y ∈ O) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)) :
    ∃ ψ : OpenPartialHomeomorph N (ℂ × ℝ), y ∈ ψ.source ∧ ψ.source ⊆ O ∧
      (∀ x ∈ ψ.source, (ψ x).2 = G x) ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ψ.symm ψ.target := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) y
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := IsManifold.chart_mem_maximalAtlas y
  have hye : y ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin 3)) y
  set V := e.target ∩ e.symm ⁻¹' O
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hO
  have hp : e y ∈ V := ⟨e.map_source hye, by rwa [mem_preimage, e.left_inv hye]⟩
  set g : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun u => G (e.symm u)
  have hg : ContDiffOn ℝ ∞ g V := contMDiffOn_iff_contDiffOn.1
    (hG.comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left) fun u hu => hu.2)
  have hgd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v = fderiv ℝ g (e y) v :=
    mfderiv_eq_fderiv_chartAt ((hG.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)) v
  rw [hgd] at hv
  set d : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ := fderiv ℝ g (e y)
  -- the kernel is a plane
  have hdim : Module.finrank ℝ d.ker = Module.finrank ℝ ℂ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker d.toLinearMap
    have h2 : LinearMap.range d.toLinearMap = ⊤ := LinearMap.range_eq_top.2 fun t =>
      ⟨(t / d v) • v, by
        change d ((t / d v) • v) = t
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    rw [h2, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h1
    rw [Complex.finrank_real_complex]
    change Module.finrank ℝ (LinearMap.ker d.toLinearMap) = 2
    omega
  let w : (EuclideanSpace ℝ (Fin 3)) := (d v)⁻¹ • v
  have hw : d w = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  let π : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] d.ker :=
    (ContinuousLinearMap.id ℝ _ - d.smulRight w).codRestrict _ fun u => by
    rw [LinearMap.mem_ker]
    change d (u - d u • w) = 0
    rw [map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]
  let L : d.ker ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq hdim
  let f : (EuclideanSpace ℝ (Fin 3)) → ℂ × ℝ := fun u => (L (π u), g u)
  have hf : ContDiffOn ℝ ∞ f V := (L.contDiff.comp π.contDiff).contDiffOn.prodMk hg
  have hfd : fderiv ℝ f (e y) = ((L : d.ker →L[ℝ] ℂ).comp π).prod d :=
    (((L : d.ker →L[ℝ] ℂ).comp π).hasFDerivAt.prodMk
      ((hg.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hbij : Bijective (fderiv ℝ f (e y)) := by
    rw [hfd]
    have hi : Injective (((L : d.ker →L[ℝ] ℂ).comp π).prod d) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hu
      have h3 : (π u : (EuclideanSpace ℝ (Fin 3))) = 0 := by
        rw [show π u = 0 from L.map_eq_zero_iff.1 h1]; rfl
      have h4 : u - d u • w = 0 := h3
      rwa [show d u = 0 from h2, zero_smul, sub_zero] at h4
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (((L : d.ker →L[ℝ] ℂ).comp π).prod d).toLinearMap) (by
        rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self,
          finrank_euclideanSpace_fin])).1 hi⟩
  obtain ⟨ψ', hyψ, hψV, hψf, hψs, hψs'⟩ := exists_smoothChart hV hf hp hbij
  refine ⟨e.trans ψ', ⟨hye, hyψ⟩, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · have : e.symm (e x) ∈ O := (hψV hx.2).2
    rwa [e.left_inv hx.1] at this
  · change (ψ' (e x)).2 = G x
    rw [hψf (show e x ∈ ψ'.source from hx.2)]
    change G (e.symm (e x)) = G x
    rw [e.left_inv hx.1]
  · exact hψs.contMDiffOn.comp
      ((contMDiffOn_of_mem_maximalAtlas he).mono fun x hx => hx.1) fun x hx => hx.2
  · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      (hψs'.contMDiffOn.mono fun u hu => hu.1) fun u hu => hu.2

/-- A map of the plane with a smooth left inverse that agrees with it on both sides has regular
points. -/
private theorem isRegularAt_of_leftInverse {a b : ℂ → ℂ} {x : ℂ} (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b (a x)) (hba : ∀ᶠ u in 𝓝 x, b (a u) = u) : IsRegularAt a x := by
  refine IsRegularAt.of_injective rfl ha fun p q hpq => ?_
  have h1 : fderiv ℝ (b ∘ a) x = (fderiv ℝ b (a x)).comp (fderiv ℝ a x) :=
    fderiv_comp x (hb.differentiableAt (by simp)) (ha.differentiableAt (by simp))
  have h2 : fderiv ℝ (b ∘ a) x = ContinuousLinearMap.id ℝ ℂ :=
    (Filter.EventuallyEq.fderiv_eq (f₁ := b ∘ a) (f := id) hba).trans fderiv_id
  have := congrArg (fderiv ℝ b (a x)) hpq
  simpa [← ContinuousLinearMap.comp_apply, ← h1, h2] using this

/-- The open disc of a level disc is the image of the plane under a smooth embedding with smooth
local left inverses. -/
theorem exists_levelPlane [T2Space N] {O : Set N} (hO : IsOpen O) {G H : N → ℝ}
    (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O)
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N} (hφ : Continuous φ) (hinj : Injective φ)
    (hrange : range φ = {y | y ∈ O ∧ G y = 0 ∧ 0 ≤ H y})
    (hrim : ∀ p, H (φ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (hdG : ∀ y ∈ range φ, ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)) :
    ∃ j : ℂ → N, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j ∧ IsEmbedding j ∧
      range j = {y | y ∈ O ∧ G y = 0 ∧ 0 < H y} ∧
      ∀ z, ∃ P : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (j z) ∧ ∀ᶠ v in 𝓝 z, P (j v) = v := by
  classical
  let ι := Complex.orthonormalBasisOneI.repr
  let G₁ : ℂ → N := fun z => if h : ‖z‖ ≤ 1 then φ ⟨ι z, by simpa using h⟩
    else φ ⟨0, by simp⟩
  have hG₁ : ∀ z (h : ‖z‖ ≤ 1), G₁ z = φ ⟨ι z, by simpa using h⟩ := fun z h => dif_pos h
  have hG₁c : ContinuousOn G₁ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hφ.comp ((ι.continuous.comp continuous_subtype_val).subtype_mk fun z => ?_)).congr
      fun z => (hG₁ z (mem_closedBall_zero_iff.1 z.2)).symm
    exact mem_closedBall_zero_iff.2 (by simpa using mem_closedBall_zero_iff.1 z.2)
  have hG₁i : InjOn G₁ (ball 0 1) := fun a ha b hb hab => by
    rw [hG₁ a (mem_ball_zero_iff.1 ha).le, hG₁ b (mem_ball_zero_iff.1 hb).le] at hab
    exact ι.injective (Subtype.ext_iff.1 (hinj hab))
  have hG₁im : G₁ '' ball 0 1 = {y | y ∈ O ∧ G y = 0 ∧ 0 < H y} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hG₁ z (mem_ball_zero_iff.1 hz).le]
      obtain ⟨h1, h2, h3⟩ := hrange.subset (mem_range_self
        (⟨ι z, by simpa using (mem_ball_zero_iff.1 hz).le⟩ : closedBall _ 1))
      refine ⟨h1, h2, h3.lt_of_ne fun h => ?_⟩
      exact (mem_ball_zero_iff.1 hz).ne (by simpa using (hrim _).1 h.symm)
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨p, rfl⟩ := hrange.superset ⟨h1, h2, h3.le⟩
      have hp : ‖(p : EuclideanSpace ℝ (Fin 2))‖ < 1 :=
        (mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h => h3.ne' ((hrim p).2 h)
      refine ⟨ι.symm p, mem_ball_zero_iff.2 (by simpa using hp), ?_⟩
      rw [hG₁ _ (by simpa using hp.le)]
      exact congrArg φ (Subtype.ext (ι.apply_symm_apply _))
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, G₁ z ∈ O ∧ G (G₁ z) = 0 ∧ G₁ z ∈ range φ := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hG₁im.subset (mem_image_of_mem G₁ hz)
    exact ⟨h1, h2, hrange.superset ⟨h1, h2, h3.le⟩⟩
  -- charts of the zero set, pulled back to the disc
  have hex : ∀ z : ball (0 : ℂ) 1, ∃ ψ : OpenPartialHomeomorph N (ℂ × ℝ),
      G₁ z ∈ ψ.source ∧ ψ.source ⊆ O ∧ (∀ x ∈ ψ.source, (ψ x).2 = G x) ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ψ.symm ψ.target := fun z =>
    exists_levelCoordinates hO hG (hmem z z.2).1 (hdG _ (hmem z z.2).2.2).choose_spec
  choose ψ hzψ hψO hψG hψs hψs' using hex
  let V : ball (0 : ℂ) 1 → Set ℂ := fun w => ball 0 1 ∩ G₁ ⁻¹' (ψ w).source
  have hG₁o : ContinuousOn G₁ (ball 0 1) := hG₁c.mono ball_subset_closedBall
  have hV : ∀ w, IsOpen (V w) := fun w =>
    hG₁o.isOpen_inter_preimage isOpen_ball (ψ w).open_source
  let f : ball (0 : ℂ) 1 → ℂ → ℂ := fun w z => (ψ w (G₁ z)).1
  have hfG : ∀ w, ∀ z ∈ V w, ψ w (G₁ z) = (f w z, 0) := fun w z hz =>
    Prod.ext rfl ((hψG w _ hz.2).trans (hmem z hz.1).2.1)
  have hfc : ∀ w, ContinuousOn (f w) (V w) := fun w =>
    continuous_fst.comp_continuousOn
      ((ψ w).continuousOn.comp (hG₁o.mono inter_subset_left) fun z hz => hz.2)
  have hfi : ∀ w, InjOn (f w) (V w) := fun w a ha b hb h =>
    hG₁i ha.1 hb.1 ((ψ w).injOn ha.2 hb.2 (by rw [hfG w a ha, hfG w b hb, h]))
  let χ : ball (0 : ℂ) 1 → OpenPartialHomeomorph ℂ ℂ := fun w =>
    OpenPartialHomeomorph.ofContinuousOpenRestrict ((hfi w).toPartialEquiv _ (V w)) (hfc w)
      (fun U hU => by
        rw [domRestrict_eq, image_comp]
        refine isOpen_image_of_planeCharts hasPlaneCharts_plane hasPlaneCharts_plane ?_ ?_ ?_
        · exact (hV w).isOpenMap_subtype_val U hU
        · exact (hfc w).mono (Subtype.coe_image_subset _ _)
        · exact (hfi w).mono (Subtype.coe_image_subset _ _)) (hV w)
  have hsymm : ∀ w u, u ∈ (χ w).target →
      (u, 0) ∈ (ψ w).target ∧ G₁ ((χ w).symm u) = (ψ w).symm (u, 0) ∧
        (χ w).symm u ∈ V w := fun w u hu => by
    have hm : (χ w).symm u ∈ V w := (χ w).map_target hu
    have h1 : ψ w (G₁ ((χ w).symm u)) = (u, 0) := by
      rw [hfG w _ hm]; exact Prod.ext ((χ w).right_inv hu) rfl
    exact ⟨h1 ▸ (ψ w).map_source hm.2, by rw [← h1, (ψ w).left_inv hm.2], hm⟩
  have hinl : ContDiff ℝ ∞ fun u : ℂ => (u, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  have hfstψ : ∀ w, ∀ y ∈ (ψ w).source,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (ψ w x).1) y := fun w y hy =>
    contDiff_fst.contMDiff.contMDiffAt.comp y ((hψs w).contMDiffAt ((ψ w).open_source.mem_nhds hy))
  have hsym' : ∀ w, ∀ u ∈ (χ w).target,
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun v => (ψ w).symm (v, 0)) u := fun w u hu =>
    ((hψs' w).contMDiffAt ((ψ w).open_target.mem_nhds (hsymm w u hu).1)).comp u
      hinl.contMDiff.contMDiffAt
  have htrans : ∀ w w', ∀ z ∈ V w ∩ V w', ∀ (_ : χ w' z ∈ (χ w').target),
      ContDiffAt ℝ ∞ (χ w ∘ (χ w').symm) (χ w' z) := fun w w' z hz hu => by
    refine (contMDiffAt_iff_contDiffAt.1 ?_).congr_of_eventuallyEq
      (f := fun v => (ψ w ((ψ w').symm (v, 0))).1) ?_
    · refine ContMDiffAt.comp (g := fun y => (ψ w y).1) _ (hfstψ w _ ?_) (hsym' w' _ hu)
      rw [← (hsymm w' _ hu).2.1, (χ w').left_inv hz.2]
      exact hz.1.2
    · filter_upwards [(χ w').open_target.mem_nhds hu] with v hv
      change f w ((χ w').symm v) = _
      exact congrArg (fun y => (ψ w y).1) (hsymm w' v hv).2.1
  have hfam : IsSmoothFamily (range χ) := by
    rintro e ⟨w, rfl⟩ z hz e' ⟨w', rfl⟩ hz'
    have hu := (χ w').map_source hz'
    refine isRegularAt_of_leftInverse (b := χ w' ∘ (χ w).symm) (htrans w w' z ⟨hz, hz'⟩ hu) ?_ ?_
    · rw [comp_apply, (χ w').left_inv hz']
      exact htrans w' w z ⟨hz', hz⟩ ((χ w).map_source hz)
    · have hs : ∀ᶠ u in 𝓝 (χ w' z), (χ w').symm u ∈ (χ w).source :=
        ((χ w').continuousAt_symm hu).eventually_mem
          (by rw [(χ w').left_inv hz']; exact (χ w).open_source.mem_nhds hz)
      filter_upwards [(χ w').open_target.mem_nhds hu, hs] with u hu hus
      simp only [comp_apply, (χ w).left_inv hus, (χ w').right_inv hu]
  have hcov : ∀ z ∈ ball (0 : ℂ) 1, ∃ e ∈ range χ, z ∈ e.source := fun z hz =>
    ⟨χ ⟨z, hz⟩, mem_range_self _, show z ∈ V ⟨z, hz⟩ from ⟨hz, hzψ ⟨z, hz⟩⟩⟩
  obtain ⟨σ, hσc, hσS, hσb, hσr⟩ := hfam.exists_regular_disc hcov
  let u := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  have hu : ∀ z, u z ∈ ball (0 : ℂ) 1 := fun z => u.map_source (mem_univ z)
  let τ := invFunOn σ (ball 0 1)
  have hτ : InvOn τ σ (ball 0 1) (ball 0 1) := hσb.invOn_invFunOn
  have hτm : ∀ v ∈ ball (0 : ℂ) 1, τ v ∈ ball (0 : ℂ) 1 := fun v hv =>
    (invFunOn_pos (hσb.surjOn hv)).1
  let j : ℂ → N := fun z => G₁ (τ (u z))
  -- the local inverse of the straightening in a chart
  have hloc : ∀ v ∈ ball (0 : ℂ) 1, ∃ (w : ball (0 : ℂ) 1) (q q' : ℂ → ℂ), τ v ∈ V w ∧
      q (χ w (τ v)) = v ∧ ContDiffAt ℝ ∞ q (χ w (τ v)) ∧ q' v = χ w (τ v) ∧
      ContDiffAt ℝ ∞ q' v ∧
      (∀ᶠ a in 𝓝 v, q' a ∈ (χ w).target ∧ τ a = (χ w).symm (q' a) ∧ q (q' a) = a) ∧
      ∀ a ∈ V w, q (χ w a) = σ a := fun v hv => by
    obtain ⟨-, ⟨w, rfl⟩, hw⟩ := hcov _ (hτm v hv)
    have hreg := hσr _ (hτm v hv) _ (mem_range_self w) hw
    obtain ⟨q', hq', hq'0, -, hright⟩ := hreg.exists_inverse
    have hv' : σ ((χ w).symm (χ w (τ v))) = v := by rw [(χ w).left_inv hw, hτ.2 hv]
    refine ⟨w, σ ∘ (χ w).symm, q', hw, hv', hreg.contDiffAt, ?_, ?_, ?_, fun a ha => ?_⟩
    · simpa only [comp_apply, hv'] using hq'0
    · simpa only [comp_apply, hv'] using hq'.contDiffAt
    · rw [comp_apply, hv'] at hq' hq'0 hright
      have hev : ∀ᶠ a in 𝓝 v, q' a ∈ (χ w).target :=
        hq'.continuousAt.eventually_mem
          (by rw [hq'0]; exact (χ w).open_target.mem_nhds ((χ w).map_source hw))
      filter_upwards [hev, hright] with a ha hqa
      refine ⟨ha, ?_, hqa⟩
      have hb : (χ w).symm (q' a) ∈ ball (0 : ℂ) 1 := (hsymm w _ ha).2.2.1
      conv_lhs => rw [← hqa, comp_apply, hτ.1 hb]
    · change σ ((χ w).symm (χ w a)) = σ a
      rw [(χ w).left_inv ha]
  have hji : Injective j := fun a b hab =>
    u.injOn (mem_univ a) (mem_univ b)
      ((hτ.2 (hu a)).symm.trans ((congrArg σ (hG₁i (hτm _ (hu a)) (hτm _ (hu b)) hab)).trans
        (hτ.2 (hu b))))
  refine ⟨j, fun z => ?_, ?_, ?_, fun z => ?_⟩
  · obtain ⟨w, q, q', hw, -, -, hq'0, hq', hev, -⟩ := hloc _ (hu z)
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun a => (ψ w).symm (q' a, 0)) (u z) :=
      (hsym' w _ (hq'0 ▸ (χ w).map_source hw)).comp (u z) hq'.contMDiffAt
    refine (h1.comp z OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffAt)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(OpenPartialHomeomorph.contDiff_univUnitBall (E := ℂ)
      (n := ⊤)).continuous.continuousAt.eventually hev] with a ha
    change G₁ (τ (u a)) = (ψ w).symm (q' (u a), 0)
    rw [ha.2.1, (hsymm w _ ha.1).2.1]
  · -- a continuous inverse on the image, from the compact closed disc
    have hjc : Continuous j := continuous_iff_continuousAt.2 fun z => by
      obtain ⟨w, q, q', hw, -, -, hq'0, hq', hev, -⟩ := hloc _ (hu z)
      have h1 : ContinuousAt (fun a => (ψ w).symm (q' a, 0)) (u z) :=
        (hsym' w _ (hq'0 ▸ (χ w).map_source hw)).continuousAt.comp hq'.continuousAt
      refine (h1.comp (OpenPartialHomeomorph.contDiff_univUnitBall (E := ℂ)
        (n := ⊤)).continuous.continuousAt).congr ?_
      filter_upwards [(OpenPartialHomeomorph.contDiff_univUnitBall (E := ℂ)
        (n := ⊤)).continuous.continuousAt.eventually hev] with a ha
      change (ψ w).symm (q' (u a), 0) = G₁ (τ (u a))
      rw [ha.2.1, (hsymm w _ ha.1).2.1]
    have hG₁I : InjOn G₁ (closedBall 0 1) := fun a ha b hb hab => by
      rw [hG₁ a (mem_closedBall_zero_iff.1 ha), hG₁ b (mem_closedBall_zero_iff.1 hb)] at hab
      exact ι.injective (Subtype.ext_iff.1 (hinj hab))
    let inv : N → ℂ := fun y => u.symm (σ (invFunOn G₁ (closedBall 0 1) y))
    have hinv : ∀ a, inv (j a) = a := fun a => by
      change u.symm (σ (invFunOn G₁ _ (G₁ (τ (u a))))) = a
      rw [hG₁I.leftInvOn_invFunOn (ball_subset_closedBall (hτm _ (hu a))), hτ.2 (hu a),
        u.left_inv (mem_univ a)]
    have hsub : range j ⊆ G₁ '' closedBall 0 1 :=
      range_subset_iff.2 fun a => mem_image_of_mem _ (ball_subset_closedBall (hτm _ (hu a)))
    have hinvc : ContinuousOn inv (range j) := by
      refine u.continuousOn_symm.comp (hσc.comp
        ((continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hG₁c hG₁I).mono hsub) ?_) ?_
      · intro y hy
        exact (invFunOn_pos (hsub hy)).1
      · rintro _ ⟨a, rfl⟩
        change σ (invFunOn G₁ _ (G₁ (τ (u a)))) ∈ ball (0 : ℂ) 1
        rw [hG₁I.leftInvOn_invFunOn (ball_subset_closedBall (hτm _ (hu a))), hτ.2 (hu a)]
        exact hu a
    exact IsEmbedding.subtypeVal.comp (Homeomorph.isEmbedding
      { toEquiv := Equiv.ofInjective j hji
        continuous_toFun := hjc.subtype_mk _
        continuous_invFun := hinvc.domRestrict.congr fun y => by
          obtain ⟨_, a, rfl⟩ := y
          exact (hinv a).trans (Equiv.ofInjective_symm_apply hji a).symm })
  · rw [← hG₁im]
    refine subset_antisymm (range_subset_iff.2 fun z => mem_image_of_mem _ (hτm _ (hu z))) ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨u.symm (σ a), ?_⟩
    change G₁ (τ (u (u.symm (σ a)))) = G₁ a
    rw [u.right_inv (hσb.mapsTo ha), hτ.1 ha]
  · obtain ⟨w, q, q', hw, hq0, hq, -, -, -, hqσ⟩ := hloc _ (hu z)
    refine ⟨fun y => u.symm (q (ψ w y).1), ?_, ?_⟩
    · have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => q (ψ w y).1) (j z) :=
        hq.contMDiffAt.comp (j z) (hfstψ w _ hw.2)
      refine ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
        (isOpen_ball.mem_nhds ?_)).contMDiffAt).comp (j z) h1
      change q (f w (τ (u z))) ∈ ball (0 : ℂ) 1
      rw [show q (f w (τ (u z))) = u z from hq0]
      exact hu z
    · have hτc : ∀ᶠ a in 𝓝 z, τ (u a) ∈ V w := by
        have hc : ContinuousAt τ (u z) := by
          obtain ⟨w', q₁, q₁', hw', -, -, h0, hq₁', hev₁, -⟩ := hloc _ (hu z)
          refine (((χ w').continuousAt_symm (h0 ▸ (χ w').map_source hw')).comp
            hq₁'.continuousAt).congr ?_
          filter_upwards [hev₁] with a ha using ha.2.1.symm
        exact (hc.comp (OpenPartialHomeomorph.contDiff_univUnitBall (E := ℂ)
          (n := ⊤)).continuous.continuousAt).eventually_mem
          ((hV w).mem_nhds hw)
      filter_upwards [hτc] with a ha
      change u.symm (q (f w (τ (u a)))) = a
      rw [show q (f w (τ (u a))) = σ (τ (u a)) from hqσ _ ha, hτ.2 (hu a),
        u.left_inv (mem_univ a)]

end Canon.Chartwise
