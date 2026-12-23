import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleLevel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlaneExhaustion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PuncturedLoop
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Disc
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# A punctured surface is a plane or has a curve that does not separate

If all maps of a closed connected oriented surface to the circle lift to the line, what is left
of it outside a small round disc is a closed disc: maps to the circle of that piece extend over
the disc, as they do not turn round it. So the complement of a point is exhausted by discs and is
a plane. Otherwise a regular level of a map without lift has a circle that does not separate.

## Main result

* `Canon.exists_plane_or_nonseparating_curve`.
-/

noncomputable section

open Set Filter Function Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

variable (S : ClosedOrientedManifold 2)

/-- The complement of a point in a connected surface is connected. -/
theorem isConnected_compl_point [ConnectedSpace S.carrier] {e : ℂ → S.carrier}
    (he : Injective e) : IsConnected ({e 0}ᶜ : Set S.carrier) := by
  refine ⟨⟨e 1, fun h => one_ne_zero (he h)⟩, ?_⟩
  rw [compl_eq_univ_sdiff]
  exact isPreconnected_diff_singleton (E := EuclideanSpace ℝ (Fin 2))
    (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast one_lt_two)
    isOpen_univ isPreconnected_univ _

section Embedded

variable {n : ℕ} {ι : S.carrier → EuclideanSpace ℝ (Fin n)}
  (hι : IsClosedEmbedding ι) (hιs : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
  (himm : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x))

include hι hιs himm

/-- An embedded plane of the surface gives a patch of the embedded complement of a point off
it. -/
theorem exists_patch_compl_point {q : S.carrier} {g : ℂ → S.carrier} (hg : IsOpenEmbedding g)
    (hgs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ g) (hgi : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z))
    (hq : ∀ z, g z ≠ q) : ∃ φ : SurfacePatch (ι '' {q}ᶜ), ∀ z, φ z = ι (g z) := by
  refine ⟨{ toFun := ι ∘ g
            contDiff := (hιs.comp hgs).contDiff
            injective := hι.injective.comp hg.injective
            injective_fderiv := fun z => ?_
            mem := fun z => ⟨g z, hq z, rfl⟩
            exists_open_image := fun U hU => ?_ }, fun z => rfl⟩
  · rw [← mfderiv_eq_fderiv, mfderiv_comp z (hιs.mdifferentiable (by simp) _)
      (hgs.mdifferentiable (by simp) z)]
    exact (himm _).comp (hgi z)
  · obtain ⟨W, hW, hWU⟩ := hι.isInducing.isOpen_iff.1 (hg.isOpenMap U hU)
    refine ⟨W, hW, Set.ext fun y => ⟨?_, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨g z, hq z, rfl⟩, hWU.ge (mem_image_of_mem g hz)⟩
    · rintro ⟨⟨x, -, rfl⟩, hx⟩
      obtain ⟨z, hz, rfl⟩ := hWU.le hx
      exact ⟨z, hz, rfl⟩

/-- The embedded complement of a point is a smooth surface. -/
theorem isSmoothSurface_compl_point (q : S.carrier) : IsSmoothSurface (ι '' {q}ᶜ) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he, heq⟩ := Skein.exists_isPlaneChartAt finrank_euclideanSpace_fin (𝓡 2) x
    BoundarylessManifold.isInteriorPoint (isOpen_compl_singleton.mem_nhds hx)
  obtain ⟨φ, hφ⟩ := exists_patch_compl_point S hι hιs himm he.isOpenEmbedding he.contMDiff
    he.injective_mfderiv fun z => heq (mem_range_self z)
  exact ⟨φ, 0, (hφ 0).trans (congrArg ι he.apply_zero)⟩

/-- When all maps to the circle lift, the part of the embedded surface outside a round disc is a
closed disc. -/
theorem isClosedDisc_exterior [ConnectedSpace S.carrier] {q : S.carrier}
    (hlift : ∀ f : C(S.carrier, Circle), ∃ θ : C(S.carrier, ℝ), ∀ x, Circle.exp (θ x) = f x)
    {e : ℂ → S.carrier} (he : Skein.IsPlaneChartAt (𝓡 2) e q) {r : ℝ} (hr : 0 < r) :
    IsClosedDisc (ι '' {q}ᶜ) (ι '' (e '' ball 0 r)ᶜ) (ι '' (e '' sphere 0 r)) := by
  classical
  obtain rfl := he.apply_zero
  have hei := he.isOpenEmbedding.injective
  have hec := he.isOpenEmbedding.continuous
  set E := he.isOpenEmbedding.toOpenPartialHomeomorph e
  have hEs : ∀ z, E.symm (e z) = z := fun z =>
    he.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  have hEc : ∀ y ∈ range e, ContinuousAt E.symm y := fun y hy =>
    E.continuousAt_symm (by simpa [E] using hy)
  have hsub : (e '' ball (0 : ℂ) r)ᶜ ⊆ {e 0}ᶜ := fun y hy h =>
    hy ⟨0, mem_ball_self hr, h.symm⟩
  have hout : IsOpen (e '' closedBall (0 : ℂ) r)ᶜ :=
    ((isCompact_closedBall _ _).image hec).isClosed.isOpen_compl
  -- the retraction along the radii
  let ρ : ℂ → ℂ := fun z => (max (r / ‖z‖) 1 : ℝ) • z
  have hρ1 : ∀ z, r ≤ ‖z‖ → ρ z = z := fun z hz => by
    show (max (r / ‖z‖) 1 : ℝ) • z = z
    rw [max_eq_right ((div_le_one (hr.trans_le hz)).2 hz), one_smul]
  have hρ2 : ∀ z, z ≠ 0 → r ≤ ‖ρ z‖ := fun z hz => by
    show r ≤ ‖(max (r / ‖z‖) 1 : ℝ) • z‖
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_right _ _))]
    calc r = r / ‖z‖ * ‖z‖ := (div_mul_cancel₀ r (norm_ne_zero_iff.2 hz)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)
  let R : S.carrier → S.carrier := fun y => if y ∈ range e then e (ρ (E.symm y)) else y
  have hRmem : ∀ y ∈ ({e 0}ᶜ : Set S.carrier), R y ∈ (e '' ball (0 : ℂ) r)ᶜ := fun y hy => by
    by_cases h : y ∈ range e
    · obtain ⟨z, rfl⟩ := h
      simp only [R, if_pos (mem_range_self z), hEs]
      rintro ⟨u, hu, hue⟩
      rw [mem_ball_zero_iff, hei hue] at hu
      exact (hρ2 z fun h0 => hy (by rw [h0]; rfl)).not_gt hu
    · simp only [R, if_neg h]
      exact fun ⟨u, _, hu⟩ => h ⟨u, hu⟩
  have hRid : ∀ y ∈ (e '' ball (0 : ℂ) r)ᶜ, R y = y := fun y hy => by
    by_cases h : y ∈ range e
    · obtain ⟨z, rfl⟩ := h
      simp only [R, if_pos (mem_range_self z), hEs]
      rw [hρ1 z (le_of_not_gt fun hz => hy ⟨z, mem_ball_zero_iff.2 hz, rfl⟩)]
    · simp only [R, if_neg h]
  have hRc : ContinuousOn R {e 0}ᶜ := fun y hy => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : y ∈ range e
    · obtain ⟨z, rfl⟩ := h
      have hz : z ≠ 0 := fun h0 => hy (by rw [h0]; rfl)
      have hρc : ContinuousAt ρ z :=
        ((continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hz)).max
          continuousAt_const).smul continuousAt_id
      refine (ContinuousAt.comp (g := fun u => e (ρ u)) (f := E.symm) ?_
        (hEc _ (mem_range_self z))).congr (eventually_of_mem
          (he.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self z)) fun u hu => by
            simp only [R, if_pos hu, comp_apply])
      rw [hEs z]
      exact hec.continuousAt.comp hρc
    · refine continuousAt_id.congr (eventually_of_mem (hout.mem_nhds
        fun h' => h (image_subset_range _ _ h')) fun u hu => ?_)
      exact (hRid u fun h' => hu (image_mono ball_subset_closedBall h')).symm
  -- the fields of a region
  have hS := isSmoothSurface_compl_point S hι hιs himm (e 0)
  refine IsRegion.isClosedDisc
    ⟨((((he.isOpenEmbedding.isOpenMap _ isOpen_ball).isClosed_compl).isCompact).image
      hι.continuous), image_mono hsub, ?_, ?_, ?_, ?_, ?_, ?_⟩ hS ?_
  · -- connected
    rw [show (e '' ball (0 : ℂ) r)ᶜ = R '' {e 0}ᶜ from Set.ext fun y =>
      ⟨fun hy => ⟨y, hsub hy, hRid y hy⟩, by rintro ⟨u, hu, rfl⟩; exact hRmem u hu⟩]
    exact ((isConnected_compl_point S hei).image R hRc).image ι hι.continuous.continuousOn
  · exact ((isConnected_sphere (by simp [Complex.rank_real_complex]) _ hr.le).image e
      hec.continuousOn).image ι hι.continuous.continuousOn
  · refine image_mono fun y => ?_
    rintro ⟨z, hz, rfl⟩ ⟨u, hu, hue⟩
    rw [hei hue] at hu
    exact (mem_sphere_zero_iff_norm.1 hz).not_lt (mem_ball_zero_iff.1 hu)
  · -- maps to the circle lift
    intro f
    let f₁ : C(({e 0}ᶜ : Set S.carrier), Circle) :=
      f.comp ⟨fun y => ⟨ι (R y), mem_image_of_mem ι (hRmem y y.2)⟩,
        (hι.continuous.comp (hRc.comp_continuous continuous_subtype_val fun y => y.2)).subtype_mk _⟩
    obtain ⟨θ, hθ⟩ := S.exists_lift_round_puncture he.isOpenEmbedding f₁
    let χ : ℝ → ℝ := fun s => max 0 (min 1 (2 * s / r - 1))
    let Θ : ℂ → ℝ := fun z => if h : z = 0 then 0 else χ ‖z‖ * θ ⟨z, h⟩
    have hχ1 : ∀ s, r ≤ s → χ s = 1 := fun s hs => by
      have : 2 ≤ 2 * s / r := by rw [le_div_iff₀ hr]; linarith
      simp only [χ, min_eq_left (by linarith : (1 : ℝ) ≤ 2 * s / r - 1), max_eq_right zero_le_one]
    have hΘc : Continuous Θ := continuous_iff_continuousAt.2 fun z => by
      by_cases hz : z = 0
      · subst hz
        refine (continuousAt_const (y := (0 : ℝ))).congr (eventually_of_mem
          (ball_mem_nhds _ (half_pos hr)) fun u hu => ?_)
        by_cases h : u = 0
        · simp [Θ, h]
        · have h1 : 2 * ‖u‖ / r ≤ 1 := by
            rw [div_le_one hr]; linarith [mem_ball_zero_iff.1 hu]
          have h2 : χ ‖u‖ = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
          simp [Θ, h, h2]
      · refine ContinuousOn.continuousAt ?_ (isOpen_compl_singleton.mem_nhds hz)
        rw [continuousOn_iff_continuous_domRestrict]
        exact ((show Continuous χ by fun_prop).comp
          (continuous_norm.comp continuous_subtype_val)).mul θ.continuous |>.congr fun u => by
            simp [Set.domRestrict, Θ, show (u : ℂ) ≠ 0 from u.2]
    let F : S.carrier → Circle := fun y =>
      if h : y ∈ range e then Circle.exp (Θ (E.symm y))
      else f₁ ⟨y, fun h' => h ⟨0, h'.symm⟩⟩
    have hFout : ∀ y : ({e 0}ᶜ : Set S.carrier), (y : S.carrier) ∈ (e '' ball (0 : ℂ) r)ᶜ →
        F y = f₁ y := fun ⟨y, hy⟩ hyr => by
      by_cases h : y ∈ range e
      · obtain ⟨z, rfl⟩ := h
        have hz : z ≠ 0 := fun h0 => hy (by rw [h0]; rfl)
        have hzr : r ≤ ‖z‖ := le_of_not_gt fun h => hyr ⟨z, mem_ball_zero_iff.2 h, rfl⟩
        simp only [F, dif_pos (mem_range_self z), hEs, Θ, dif_neg hz, hχ1 _ hzr, one_mul]
        exact hθ ⟨z, hz⟩
      · simp only [F, dif_neg h]
    have hFc : Continuous F := continuous_iff_continuousAt.2 fun y => by
      by_cases h : y ∈ range e
      · exact ((Circle.exp.continuous.comp hΘc).continuousAt.comp (hEc y h)).congr
          (eventually_of_mem (he.isOpenEmbedding.isOpen_range.mem_nhds h) fun u hu => by
            simp only [F, dif_pos hu, comp_apply])
      · refine ContinuousOn.continuousAt ?_ (hout.mem_nhds fun h' => h (image_subset_range _ _ h'))
        have hsub' : (e '' closedBall (0 : ℂ) r)ᶜ ⊆ (e '' ball (0 : ℂ) r)ᶜ :=
          compl_subset_compl.2 (image_mono ball_subset_closedBall)
        rw [continuousOn_iff_continuous_domRestrict]
        exact (f₁.continuous.comp (continuous_subtype_val.subtype_mk fun u =>
          hsub (hsub' u.2))).congr fun u => (hFout ⟨u, hsub (hsub' u.2)⟩ (hsub' u.2)).symm
    obtain ⟨L, hL⟩ := hlift ⟨F, hFc⟩
    refine ⟨L.comp ⟨fun x => hι.isEmbedding.toHomeomorph.symm
      ⟨x, image_subset_range _ _ x.2⟩, hι.isEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)⟩, fun ⟨x, y, hy, hxy⟩ => ?_⟩
    subst hxy
    show Circle.exp (L (hι.isEmbedding.toHomeomorph.symm ⟨ι y, _⟩)) = _
    rw [show (⟨ι y, mem_range_self y⟩ : range ι) = hι.isEmbedding.toHomeomorph y from rfl,
      Homeomorph.symm_apply_apply, hL]
    show F y = _
    rw [hFout ⟨y, hsub hy⟩ hy]
    exact congrArg f (Subtype.ext (congrArg ι (hRid y hy)))
  · rintro _ ⟨y, hy, rfl⟩ hyC
    refine mem_of_superset (nhdsWithin_mono _ (image_subset_range _ _) ?_)
      (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
    rw [← hι.isInducing.map_nhds_eq]
    refine image_mem_map (hout.mem_nhds ?_)
    rintro ⟨z, hz, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact hy ⟨z, mem_ball_zero_iff.2 h, rfl⟩
    · exact hyC ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩, rfl⟩
  · -- half planes along the edge
    rintro _ ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩
    have hz₀r : ‖z₀‖ = r := mem_sphere_zero_iff_norm.1 hz₀
    set u := OpenPartialHomeomorph.univBall z₀ r
    have hu0 : u 0 = z₀ := OpenPartialHomeomorph.univBall_apply_zero _ _
    have hue : IsPlaneEmbedding u := IsPlaneEmbedding.univBall z₀ r
    have hune : ∀ z, u z ≠ 0 := fun z h0 => by
      have h1 : u z ∈ ball z₀ r := by
        rw [← OpenPartialHomeomorph.univBall_target z₀ hr]
        exact u.map_source (by simp [u])
      rw [h0, mem_ball, dist_zero_left, hz₀r] at h1
      exact lt_irrefl _ h1
    have hnorm : HasFDerivAt (fun z : ℂ => ‖u z‖ ^ 2 - r ^ 2)
        ((2 • innerSL ℝ z₀).comp (fderiv ℝ u 0)) 0 := by
      have h1 := (hue.contDiff.differentiable (by simp) 0).hasFDerivAt.norm_sq
      rw [hu0] at h1
      exact h1.sub_const _
    obtain ⟨χ, hχ, hχ0, hχc⟩ := exists_straighten (f := fun z => ‖u z‖ ^ 2 - r ^ 2)
      ((hue.contDiff.norm_sq ℝ).sub contDiff_const) (z₀ := 0) (by simp [hu0, hz₀r]) (by
        rw [hnorm.fderiv]
        intro h0
        obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ u 0 : ℂ →ₗ[ℝ] ℂ))).1 (hue.injective_fderiv 0) z₀
        have h1 := DFunLike.congr_fun h0 v
        have hv' : fderiv ℝ u 0 v = z₀ := hv
        simp [hv', hz₀r, hr.ne'] at h1)
    have hg : IsOpenEmbedding fun z => e (u (χ z)) := he.isOpenEmbedding.comp
      ((IsOpenEmbedding.of_continuous_injective_isOpenMap hue.contDiff.continuous hue.injective
        hue.isOpenMap).comp (.of_continuous_injective_isOpenMap hχ.contDiff.continuous
          hχ.injective hχ.isOpenMap))
    obtain ⟨φ, hφ⟩ := exists_patch_compl_point S hι hιs himm (q := e 0) hg
      (he.contMDiff.comp (hue.contDiff.comp hχ.contDiff).contMDiff) (fun z => by
        rw [show (fun z => e (u (χ z))) = e ∘ (u ∘ χ) from rfl, mfderiv_comp z
          (he.contMDiff.mdifferentiable (by simp) _)
          ((hue.contDiff.comp hχ.contDiff).contMDiff.mdifferentiable (n := ∞) (by simp) z),
          mfderiv_eq_fderiv]
        exact (he.injective_mfderiv _).comp ((hue.comp hχ).injective_fderiv z))
      fun z h => hune _ (hei h)
    refine ⟨φ, by rw [hφ, hχ0, hu0], fun z => ?_⟩
    obtain ⟨c, hc, hcz⟩ := hχc z
    rw [hφ, hι.injective.mem_set_image, hι.injective.mem_set_image, mem_compl_iff,
      hei.mem_set_image, hei.mem_set_image, mem_ball_zero_iff, mem_sphere_zero_iff_norm, not_lt]
    constructor
    · rw [← pow_le_pow_iff_left₀ hr.le (norm_nonneg _) two_ne_zero, ← sub_nonneg, hcz,
        mul_nonneg_iff_of_pos_left hc]
    · rw [← pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero, ← sub_eq_zero, hcz,
        mul_eq_zero, or_iff_right hc.ne']
  · -- no compact piece without edge
    intro K hK hKc hKne
    by_contra! hopen
    have hcl : IsClopen (ι ⁻¹' K) := ⟨hKc.isClosed.preimage hι.continuous,
      isOpen_iff_mem_nhds.2 fun y hy => by
        obtain ⟨u, hu, huy⟩ := hK hy
        obtain rfl := hι.injective huy
        have ht : Tendsto ι (𝓝 u) (𝓝[ι '' {e 0}ᶜ] ι u) := tendsto_nhdsWithin_iff.2
          ⟨hι.continuous.continuousAt, eventually_of_mem (isOpen_compl_singleton.mem_nhds hu)
            fun v hv => mem_image_of_mem ι hv⟩
        exact ht (hopen _ hy)⟩
    obtain ⟨x, hx⟩ := hKne
    obtain ⟨u, -, rfl⟩ := hK hx
    obtain ⟨v, hv, hv0⟩ := hK ((hcl.eq_univ ⟨u, hx⟩).ge (mem_univ (e 0)))
    exact hv (hι.injective hv0)

end Embedded

/-- When all maps to the circle lift, the complement of a point is a plane. -/
theorem exists_plane_of_forall_lift [ConnectedSpace S.carrier] (q : S.carrier)
    (hlift : ∀ f : C(S.carrier, Circle), ∃ θ : C(S.carrier, ℝ), ∀ x, Circle.exp (θ x) = f x) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → S.carrier, Injective φ ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧ range φ = {q}ᶜ := by
  obtain ⟨n, ι, hιs, hι, himm⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S.carrier)
  obtain ⟨e, he, -⟩ := Skein.exists_isPlaneChartAt finrank_euclideanSpace_fin (𝓡 2) q
    BoundarylessManifold.isInteriorPoint univ_mem
  refine exists_plane_range_eq_of_forall_compact S.orientation isOpen_compl_singleton
    fun K hKq hK => ?_
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 (he.isOpenEmbedding.continuous.continuousAt
    (x := 0) (hK.isClosed.isOpen_compl.mem_nhds fun h => hKq h he.apply_zero))
  obtain ⟨φ, hφ, -⟩ := isClosedDisc_exterior S hι hιs himm hlift he hr
  choose ψ hψq hψ using fun v : EuclideanSpace ℝ (Fin 2) =>
    φ.mem (Complex.orthonormalBasisOneI.repr.symm v)
  set A := Complex.orthonormalBasisOneI.repr.symm
  have hψinj : Injective ψ := fun a b h =>
    A.injective (φ.injective ((hψ a).symm.trans ((congrArg ι h).trans (hψ b))))
  have hψc : Continuous ψ := hι.isInducing.continuous_iff.2
    ((φ.continuous.comp A.continuous).congr fun v => (hψ v).symm)
  refine ⟨ψ, fun v => ?_, hψinj, range_subset_iff.2 hψq, fun x hx => ?_⟩
  · -- local diffeomorphism: read in a patch at the point
    obtain ⟨e', he', he'q⟩ := Skein.exists_isPlaneChartAt finrank_euclideanSpace_fin (𝓡 2) (ψ v)
      BoundarylessManifold.isInteriorPoint (isOpen_compl_singleton.mem_nhds (hψq v))
    obtain ⟨P, hP⟩ := exists_patch_compl_point S hι hιs himm he'.isOpenEmbedding he'.contMDiff
      he'.injective_mfderiv fun z => he'q (mem_range_self z)
    set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n) := fun y => φ (A y)
    set W := ψ ⁻¹' range e'
    have hW : IsOpen W := he'.isOpenEmbedding.isOpen_range.preimage hψc
    have hgP : ∀ y ∈ W, g y ∈ range P := fun y ⟨z, hz⟩ => ⟨z, by rw [hP, hz, hψ]⟩
    have hgs : ∀ y, ContDiffAt ℝ ∞ g y := fun y =>
      (φ.contDiff.comp A.toContinuousLinearEquiv.contDiff).contDiffAt
    have heq : ∀ y ∈ W, ψ y = e' (P.inv (g y)) := fun y hy => hι.injective (by
      rw [← hP, P.apply_inv (hgP y hy), hψ])
    have hvW : v ∈ W := ⟨0, he'.apply_zero⟩
    have hev : ∀ {y}, y ∈ W → ∀ᶠ y' in 𝓝 y, g y' ∈ range P := fun hy =>
      eventually_of_mem (hW.mem_nhds hy) hgP
    have hsm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ ψ W := fun y hy =>
      ((he'.contMDiff _).comp y (P.contDiffAt_inv_comp (hgs y) (hev hy)).contMDiffAt
        ).contMDiffWithinAt.congr (fun y' hy' => heq y' hy') (heq y hy)
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint (hW.mem_nhds hvW) hsm ?_
    have hd : Injective (fderiv ℝ (P.inv ∘ g) v) :=
      P.injective_fderiv_inv_comp (hgs v) (hev hvW) (by
      show Injective (fderiv ℝ (φ.toFun ∘ A.toContinuousLinearEquiv) v)
      rw [fderiv_comp v (φ.contDiff.differentiable (by simp) _)
        A.toContinuousLinearEquiv.differentiableAt, A.toContinuousLinearEquiv.fderiv]
      exact (φ.injective_fderiv _).comp A.injective)
    have hinj : Injective (differential (𝓡 2) (𝓡 2) ψ v) := by
      have h1 : ψ =ᶠ[𝓝 v] e' ∘ (P.inv ∘ g) := eventually_of_mem (hW.mem_nhds hvW) heq
      show Injective (mfderiv (𝓡 2) (𝓡 2) ψ v)
      rw [h1.mfderiv_eq, mfderiv_comp v (he'.contMDiff.mdifferentiable (by simp) _)
        ((P.contDiffAt_inv_comp (hgs v) (hev hvW)).contMDiffAt.mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv]
      exact (he'.injective_mfderiv _).comp hd
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (differential (𝓡 2) (𝓡 2) ψ v).toLinearMap)).1 hinj⟩
  · -- the compact set lies in the disc
    have hxB : x ∉ e '' ball 0 r := by
      rintro ⟨z, hz, rfl⟩
      exact hrK hz hx
    obtain ⟨z, -, hz⟩ := hφ.le (mem_image_of_mem ι hxB)
    exact ⟨A.symm z, hι.injective (by rw [hψ, A.apply_symm_apply, hz])⟩

/-- The complement of a point in a closed connected oriented surface is a plane, or some circle
off the point does not separate the surface. -/
theorem exists_plane_or_nonseparating_curve [ConnectedSpace S.carrier] (q : S.carrier) :
    (∃ φ : EuclideanSpace ℝ (Fin 2) → S.carrier, Function.Injective φ ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧ Set.range φ = {q}ᶜ) ∨
    ∃ γ : SimpleClosedCurve (𝓡 2) S.carrier, q ∉ γ.range ∧ IsPreconnected γ.rangeᶜ := by
  by_cases h : ∀ f : C(S.carrier, Circle), ∃ θ : C(S.carrier, ℝ), ∀ x, Circle.exp (θ x) = f x
  · exact Or.inl (exists_plane_of_forall_lift S q h)
  · obtain ⟨f, hf⟩ := not_forall.1 h
    exact Or.inr (exists_nonseparating_curve_of_no_lift S q f hf)

end Canon
