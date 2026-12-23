import Canon.Other.Proofs.Knot.Sphere.Unknot
import Canon.Other.Proofs.Lemmas.Knot.Satellite.DiscShrink
import Canon.Other.Proofs.Lemmas.Knot.KnotCurve
import Canon.Other.Proofs.Lemmas.Manifold.Slab.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Group
import Canon.Other.Proofs.Lemmas.Topology.Plane.BandStraightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.CircleMove
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The rim of a thick disc is an unknot

A thick disc in the three-sphere, an open embedding of `ℂ × ℝ`, whose middle plane contains a
smoothly embedded disc has an unknot as rim: by the planar straightening theorem the rim moves
within the thick disc to the edge of a smooth disc. A regular level of a smooth function supplies
such discs.

## Main results

* `Canon.exists_immersedDisc_in_level`
* `Canon.isUnknotInSphere_thickDisc_rim`
-/

noncomputable section

open Set Metric Function Topology
open scoped ContDiff

namespace Canon

open Knot

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A regular level of a smooth function on space contains a smoothly embedded closed disc about
each of its points. -/
theorem exists_immersedDisc_in_level {f : E3 → ℝ} {O : Set E3} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) {x : E3} (hx : x ∈ O) (hreg : fderiv ℝ f x ≠ 0) :
    ∃ ψ : E2 → E3, ψ 0 = x ∧ ContDiffOn ℝ ∞ ψ (closedBall 0 1) ∧ InjOn ψ (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : E2) 1, Injective (fderivWithin ℝ ψ (closedBall 0 1) z)) ∧
      MapsTo ψ (closedBall 0 1) (O ∩ f ⁻¹' {f x}) := by
  set df := fderiv ℝ f x with hdf
  have hker : Module.finrank ℝ (LinearMap.ker df.toLinearMap) = 2 := by
    have hne : df.toLinearMap ≠ 0 := fun h => hreg (ContinuousLinearMap.ext fun v =>
      LinearMap.congr_fun h v)
    have hs : LinearMap.range df.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.surjective hne)
    have := df.toLinearMap.finrank_range_add_finrank_ker
    rw [hs, finrank_top, Module.finrank_self] at this
    simp only [finrank_euclideanSpace, Fintype.card_fin] at this
    omega
  obtain ⟨P, hP⟩ := (LinearMap.ker df.toLinearMap).exists_isCompl
  let π : E3 →ₗ[ℝ] E2 := (LinearEquiv.ofFinrankEq (R := ℝ) _ E2 (by rw [hker]; simp)).toLinearMap ∘ₗ
    (LinearMap.ker df.toLinearMap).projectionOnto P hP
  have hinjA : Injective (π.prod df.toLinearMap) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    have hvP : v ∈ P := by simpa [π] using h1
    exact (Submodule.disjoint_def.1 hP.disjoint) v (by simpa using h2) hvP
  let A : E3 ≃L[ℝ] E2 × ℝ :=
    (LinearEquiv.ofBijective (π.prod df.toLinearMap) ⟨hinjA,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinjA⟩).toContinuousLinearEquiv
  let p : E3 →L[ℝ] E2 := π.toContinuousLinearMap
  set Φ : E3 → E2 × ℝ := fun y => (p (y - x), f y) with hΦ
  have hΦc : ContDiffAt ℝ ∞ Φ x :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun y => p (y - x)) x).prodMk (hf.contDiffAt (hO.mem_nhds hx))
  have hdΦ : HasFDerivAt Φ (A : E3 →L[ℝ] E2 × ℝ) x := by
    have h1 : HasFDerivAt (fun y => p (y - x)) p x :=
      (p.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).congr_fderiv
        (ContinuousLinearMap.comp_id p)
    have h2 : HasFDerivAt f df x :=
      ((hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    exact (h1.prodMk h2).congr_fderiv (by ext v <;> rfl)
  let e := hΦc.toOpenPartialHomeomorph Φ hdΦ (by simp)
  have hec : ∀ y, e y = Φ y := fun y => rfl
  have hxe : x ∈ e.source := hΦc.mem_toOpenPartialHomeomorph_source hdΦ (by simp)
  have hΦx : Φ x = (0, f x) := by simp [hΦ]
  have hxt : (0, f x) ∈ e.target := hΦx ▸ e.map_source hxe
  have hsymm : e.symm (0, f x) = x := by rw [← hΦx]; exact e.left_inv hxe
  -- near the point, the inverse is smooth
  have hΦy : ∀ y ∈ O, ContDiffAt ℝ ∞ Φ y := fun y hy =>
    (by fun_prop : ContDiffAt ℝ ∞ (fun y => p (y - x)) y).prodMk (hf.contDiffAt (hO.mem_nhds hy))
  have hinvy : ∀ᶠ y in 𝓝 x, y ∈ O ∧
      fderiv ℝ Φ y ∈ range ((↑) : (E3 ≃L[ℝ] E2 × ℝ) → E3 →L[ℝ] E2 × ℝ) := by
    refine Filter.Eventually.and (hO.mem_nhds hx) ?_
    refine (hΦc.continuousAt_fderiv (by simp)).preimage_mem_nhds ?_
    rw [hdΦ.fderiv]
    exact A.nhds
  have h1 : ∀ᶠ q in 𝓝 ((0 : E2), f x), q ∈ e.target ∧ e.symm q ∈ O ∧
      ContDiffAt ℝ ∞ e.symm q := by
    have hc : ContinuousAt e.symm ((0 : E2), f x) := e.continuousAt_symm hxt
    rw [ContinuousAt, hsymm] at hc
    filter_upwards [e.open_target.mem_nhds hxt, hc.eventually hinvy] with q hq ⟨hqO, B, hB⟩
    refine ⟨hq, hqO, e.contDiffAt_symm hq (f₀' := B) ?_ (hΦy _ hqO)⟩
    rw [hB]
    exact ((hΦy _ hqO).differentiableAt (by simp)).hasFDerivAt
  have hι : Continuous fun u : E2 => (u, f x) := by fun_prop
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hι.continuousAt (x := 0) h1)
  set ψ : E2 → E3 := fun u => e.symm (r • u, f x) with hψ
  have hmem : ∀ u ∈ closedBall (0 : E2) 1, r • u ∈ closedBall (0 : E2) r := fun u hu => by
    rw [mem_closedBall_zero_iff] at hu ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hu
  have hat : ∀ u ∈ closedBall (0 : E2) 1, ContDiffAt ℝ ∞ ψ u := fun u hu =>
    (hball (hmem u hu)).2.2.comp u ((contDiffAt_id.const_smul r).prodMk contDiffAt_const)
  have hright : ∀ u : E2, (r • u, f x) ∈ e.target → Φ (ψ u) = (r • u, f x) := fun u hu => by
    rw [← hec]; exact e.right_inv hu
  refine ⟨ψ, by simp [hψ, hsymm], fun u hu => (hat u hu).contDiffWithinAt,
    fun u hu v hv h => ?_, fun u hu => ?_, fun u hu => ⟨(hball (hmem u hu)).2.1, ?_⟩⟩
  · have h' := congrArg Φ h
    rw [hright u (hball (hmem u hu)).1, hright v (hball (hmem v hv)).1] at h'
    exact smul_right_injective E2 hr.ne' (congrArg Prod.fst h')
  · have hd := (hat u hu).differentiableAt (by simp)
    have hu' : UniqueDiffWithinAt ℝ (closedBall (0 : E2) 1) u :=
      uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall _ one_ne_zero]) u hu
    rw [fderivWithin_eq_fderiv hu' hd]
    have he : (fun v => Φ (ψ v)) =ᶠ[𝓝 u] fun v => (r • v, f x) := by
      have hc : Continuous fun v : E2 => (r • v, f x) := by fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds (hball (hmem u hu)).1)] with v hv using hright v hv
    have hchain := ((hΦy _ (hball (hmem u hu)).2.1).differentiableAt (by simp)).hasFDerivAt.comp u
      hd.hasFDerivAt
    have hlin : HasFDerivAt (fun v : E2 => (r • v, f x))
        ((r • ContinuousLinearMap.id ℝ E2).prod 0) u :=
      (((hasFDerivAt_id u).const_smul r)).prodMk (hasFDerivAt_const _ _)
    have heq := (hchain.congr_of_eventuallyEq he.symm).unique hlin
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have := congrArg Prod.fst (DFunLike.congr_fun heq v)
    simp [hv] at this
    exact (smul_eq_zero.1 this.symm).resolve_left hr.ne'
  · exact congrArg Prod.snd (hright u (hball (hmem u hu)).1)

/-- The rim of a thick disc whose middle contains a smoothly embedded disc is an unknot. -/
theorem isUnknotInSphere_thickDisc_rim {d : ℂ × ℝ → SphereThree} (hd : IsOpenEmbedding d)
    {ψ : E2 → E3} (hψ : ContDiffOn ℝ ∞ ψ (closedBall 0 1)) (hψi : InjOn ψ (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : E2) 1, Injective (fderivWithin ℝ ψ (closedBall 0 1) z))
    (hψd : ∀ v ∈ closedBall (0 : E2) 1, toSphereThree (ψ v) ∈ range fun z : ℂ => d (z, 0)) :
    IsUnknotInSphere ((fun z => d (z, 0)) '' sphere 0 1) := by
  set d₀ : ℂ → SphereThree := fun z => d (z, 0) with hd₀
  have hd₀e : IsEmbedding d₀ := hd.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let L := Complex.orthonormalBasisOneI.repr
  let σ : ℂ → E2 := fun z => (1 / 2 : ℝ) • L z
  have hσ : ∀ z ∈ closedBall (0 : ℂ) 2, σ z ∈ closedBall (0 : E2) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    simp only [σ, norm_smul, LinearIsometryEquiv.norm_map]
    rw [Real.norm_of_nonneg (by norm_num)]
    linarith
  -- the smooth disc in the coordinates of the plane
  let G : ℂ → ℂ := fun z => invFun d₀ (toSphereThree (ψ (σ z)))
  have hG : ∀ z ∈ closedBall (0 : ℂ) 2, d₀ (G z) = toSphereThree (ψ (σ z)) := fun z hz =>
    invFun_eq (hψd _ (hσ z hz))
  have hGc : ContinuousOn G (closedBall 0 2) := by
    rw [hd₀e.isInducing.continuousOn_iff]
    exact (continuous_toSphereThree.comp_continuousOn
      (hψ.continuousOn.comp (by fun_prop) hσ)).congr hG
  have hGi : InjOn G (closedBall 0 2) := fun z hz w hw h => by
    have h' := congrArg d₀ h
    rw [hG z hz, hG w hw] at h'
    exact L.injective (smul_right_injective E2 (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (hψi (hσ z hz) (hσ w hw) (toSphereThree_injective h')))
  obtain ⟨P, M, hPout, hPG⟩ := exists_homeomorph_straighten_disc hGc hGi
  set c := G 0
  -- a round circle within the straightened disc
  obtain ⟨ρ, hρ, hρ1, hρM⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ u : ℂ, ‖u‖ ≤ 1 → ‖M.symm (ρ • u)‖ ≤ 1 := by
    set N := ‖(M.symm : ℂ →L[ℝ] ℂ)‖ with hN
    have hN0 : 0 ≤ N := norm_nonneg _
    refine ⟨1 / (N + 2), by positivity, by rw [div_lt_one (by positivity)]; linarith,
      fun u hu => ?_⟩
    have hb := (M.symm : ℂ →L[ℝ] ℂ).le_opNorm ((1 / (N + 2)) • u)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← hN] at hb
    refine hb.trans ?_
    calc N * (1 / (N + 2) * ‖u‖) ≤ N * (1 / (N + 2) * 1) := by gcongr
      _ ≤ 1 := by
        rw [mul_one, mul_one_div, div_le_one (by positivity)]
        linarith
  obtain ⟨h, R, hR, hhout, hhS⟩ := exists_homeomorph_unitCircle_onto c hρ hρ1
  obtain ⟨R', hR', hPout'⟩ : ∃ R', 0 < R' ∧ ∀ x, R' ≤ ‖x‖ → P.symm x = x := by
    obtain ⟨S, hS⟩ := ((isCompact_closedBall (0 : ℂ) 2).image_of_continuousOn hGc).isBounded
      |>.subset_closedBall 0
    refine ⟨max S 0 + 1, by positivity, fun x hx => P.injective ?_⟩
    rw [P.apply_symm_apply, hPout]
    rintro ⟨z, hz, rfl⟩
    have := mem_closedBall_zero_iff.1 (hS (mem_image_of_mem G (ball_subset_closedBall hz)))
    linarith [le_max_left S 0]
  have h₁ := areAmbientIsotopic_image_slab hd h hR hhout (sphere 0 1)
  rw [hhS] at h₁
  have h₂ := areAmbientIsotopic_image_slab hd P.symm hR' hPout' (sphere c ρ)
  -- which is the edge of a smooth disc
  let A : E2 →L[ℝ] E2 := (1 / 2 : ℝ) • ((L.toContinuousLinearEquiv : ℂ →L[ℝ] E2).comp
    ((M.symm : ℂ →L[ℝ] ℂ).comp (ρ • (L.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ))))
  have hA : ∀ v, A v = σ (M.symm (ρ • L.symm v)) := fun v => rfl
  have hAm : MapsTo A (closedBall 0 1) (closedBall 0 1) := fun v hv => by
    rw [hA]
    refine hσ _ (mem_closedBall_zero_iff.2 ((hρM _ ?_).trans one_le_two))
    rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 hv
  have hAi : Injective A := fun v w h => by
    rw [hA, hA] at h
    exact L.symm.injective (smul_right_injective ℂ hρ.ne' (M.symm.injective
      (L.injective (smul_right_injective E2 (by norm_num : (1 / 2 : ℝ) ≠ 0) h))))
  have hD : ContDiffOn ℝ ∞ (ψ ∘ A) (closedBall 0 1) := hψ.comp A.contDiff.contDiffOn hAm
  have hDi : InjOn (ψ ∘ A) (closedBall 0 1) := fun v hv w hw h =>
    hAi (hψi (hAm hv) (hAm hw) h)
  have hu : ∀ v ∈ closedBall (0 : E2) 1, UniqueDiffWithinAt ℝ (closedBall (0 : E2) 1) v :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall _ one_ne_zero])
  have hDimm : ∀ v ∈ closedBall (0 : E2) 1,
      Injective (fderivWithin ℝ (ψ ∘ A) (closedBall 0 1) v) := fun v hv => by
    rw [fderivWithin_comp v (hψ.differentiableOn (by simp) _ (hAm hv)) A.differentiableWithinAt
      hAm (hu v hv), A.fderivWithin (hu v hv)]
    exact (himm _ (hAm hv)).comp hAi
  obtain ⟨K, hK⟩ := exists_knot_concentric hD hDi hDimm one_pos le_rfl
  have hKu : K.1.IsUnknot :=
    isUnknot_of_disc hD hDi hDimm fun t => by rw [hK]; simp
  have himage : (fun z => d (z, 0)) '' (P.symm '' sphere c ρ) = K.1.sphereImage := by
    have hval : ∀ u : ℂ, ‖u‖ ≤ 1 → d₀ (P.symm (c + ρ • u)) = toSphereThree (ψ (A (L u))) := by
      intro u hu
      have hm := hρM u hu
      have e := hPG (M.symm (ρ • u)) (mem_closedBall_zero_iff.2 (by linarith))
      rw [M.apply_symm_apply] at e
      rw [← e, P.symm_apply_apply, hG _ (mem_closedBall_zero_iff.2 (by linarith)), hA,
        L.symm_apply_apply]
    rw [Link.sphereImage, Knot.image_eq_range, hK]
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [mem_sphere_iff_norm] at hw
      set u : ℂ := ρ⁻¹ • (w - c) with hu_def
      have hu1 : ‖u‖ = 1 := by simp [hu_def, hw, abs_of_pos hρ, hρ.ne']
      have hwu : w = c + ρ • u := by simp [hu_def, hρ.ne']
      refine ⟨ψ (A (L u)), ⟨u.arg / (2 * Real.pi), ?_⟩, ?_⟩
      · simp only [one_smul, comp_apply]
        congr 2
        have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
        ext j
        fin_cases j <;>
          simp [discEdge, L, Complex.cos_arg hu0, Complex.sin_arg, hu1,
            mul_div_cancel₀ _ Real.two_pi_pos.ne']
      · rw [hwu, ← hval u hu1.le]
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      simp only [one_smul, comp_apply]
      set u : ℂ := L.symm (discEdge t) with hu_def
      have hu1 : ‖u‖ = 1 := by rw [hu_def, LinearIsometryEquiv.norm_map, norm_discEdge]
      refine ⟨P.symm (c + ρ • u), ⟨c + ρ • u, ?_, rfl⟩, ?_⟩
      · simp [hu1, abs_of_pos hρ]
      · show d₀ _ = _
        rw [hval u hu1.le, hu_def, L.apply_symm_apply]
  rw [himage] at h₂
  have h₃ := (Link.IsIsotopicUnoriented.areAmbientIsotopic_sphereImage hKu).symm
  refine AreAmbientIsotopic.trans ?_ ((h₁.trans h₂).symm)
  rw [← Knot.sphereImage_unknot]
  exact h₃

end Canon
