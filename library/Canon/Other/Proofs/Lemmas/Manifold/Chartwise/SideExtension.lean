import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Ball
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.GermExtension
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutBalls
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutGlue
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutNull
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutSurface
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition

/-!
# A germ along cut systems extends over the sides

Two regular sides in which spheres bound balls are diffeomorphic by an extension of a germ along
their edges as soon as a cut system of the edge, and its image, are null in the sides. Cutting both
sides along meridian discs of one curve after the other leaves two sides bounded by spheres.

## Main results

* `Canon.Chartwise.exists_extension_side`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {N' : Type*} [TopologicalSpace N'] [T2Space N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- The circles of a system of bands in a level are nowhere dense in it, so that the complement of
one of them is connected as soon as that of all of them is. -/
private lemma isConnected_diff_circle {S : Set N} {m : ℕ} {r R : ℝ} (hr1 : r < 1) (hR : 1 < R)
    {a : Fin m → ℂ → N} (ha : ∀ i, ContinuousOn (a i) {z | ‖z‖ ∈ Ioo r R})
    (hinj : ∀ i, InjOn (a i) {z | ‖z‖ ∈ Ioo r R}) (haS : ∀ i, MapsTo (a i) {z | ‖z‖ ∈ Ioo r R} S)
    (hdisj : Pairwise (Disjoint on fun i => a i '' sphere 0 1))
    (hconn : IsConnected (S \ ⋃ i, a i '' sphere 0 1)) (k : Fin m) :
    IsConnected (S \ a k '' sphere 0 1) := by
  refine hconn.subset_closure (sdiff_subset_sdiff_right (subset_iUnion_of_subset k subset_rfl)) ?_
  rintro x ⟨hx, hxk⟩
  by_cases hall : x ∈ ⋃ i, a i '' sphere 0 1
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hall
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    have hband : ∀ w ∈ sphere (0 : ℂ) 1, w ∈ {v : ℂ | ‖v‖ ∈ Ioo r R} := fun w hw =>
      ⟨hr1.trans_eq (mem_sphere_zero_iff_norm.1 hw).symm,
        (mem_sphere_zero_iff_norm.1 hw).trans_lt hR⟩
    have hopen : IsOpen {v : ℂ | ‖v‖ ∈ Ioo r R} := isOpen_Ioo.preimage continuous_norm
    set others := ⋃ j ∈ {j : Fin m | j ≠ i}, a j '' sphere 0 1
    have hcl : IsClosed others := (toFinite _).isClosed_biUnion fun j _ =>
      ((isCompact_sphere 0 1).image_of_continuousOn ((ha j).mono hband)).isClosed
    have hnot : a i z ∉ others := fun h => by
      obtain ⟨j, hj, hjz⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hdisj hj) hjz (mem_image_of_mem _ hz)
    have hlim : Tendsto (fun s : ℝ => a i (s • z)) (𝓝[≠] 1) (𝓝 (a i z)) := by
      refine ((ha i).continuousAt (hopen.mem_nhds (hband z hz))).tendsto.comp ?_
      simpa using ((continuous_id.smul continuous_const).tendsto (1 : ℝ)).mono_left
        nhdsWithin_le_nhds (f := fun s : ℝ => s • z)
    refine mem_closure_of_tendsto hlim ?_
    have h1 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s • z ∈ {v : ℂ | ‖v‖ ∈ Ioo r R} :=
      (((continuous_id.smul continuous_const).tendsto' (1 : ℝ) z (one_smul ℝ z)).eventually_mem
        (hopen.mem_nhds (hband z hz))).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), a i (s • z) ∈ othersᶜ :=
      hlim.eventually_mem (hcl.isOpen_compl.mem_nhds hnot)
    have h3 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), 0 < s :=
      (eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with s hs hs2 hs0 (hs1 : s ≠ 1)
    refine ⟨haS i hs, fun h => ?_⟩
    obtain ⟨j, w, hw, hjw⟩ := mem_iUnion.1 h
    rcases eq_or_ne j i with rfl | hj
    · have h4 := congrArg norm (hinj j (hband w hw) hs hjw)
      rw [norm_smul, hz1, mul_one, mem_sphere_zero_iff_norm.1 hw, Real.norm_of_nonneg hs0.le] at h4
      exact hs1 h4.symm
    · exact hs2 (mem_iUnion₂.2 ⟨j, hj, w, hw, hjw⟩)
  · exact subset_closure ⟨hx, hall⟩

/-- A germ along the edges of two regular sides in which spheres bound balls extends to a
diffeomorphism of the sides if a system of curves cutting the edge into a connected piece without
further handles, and its image, bound singular discs in the sides. -/
theorem exists_extension_side {h : N → ℝ} {h' : N' → ℝ} (hh : IsRegularSide h)
    (hh' : IsRegularSide h') (hb : SpheresBoundBalls {x | 0 < h x})
    (hb' : SpheresBoundBalls {y | 0 < h' y}) {φ : OpenPartialHomeomorph N N'}
    (hφ : IsSideGerm h h' φ) {n : ℕ} {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R)
    (a : Fin n → ℂ → N) (ha : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (a i) {z | ‖z‖ ∈ Ioo r R})
    (hinj : ∀ i, InjOn (a i) {z | ‖z‖ ∈ Ioo r R})
    (hleft : ∀ i, ∀ z : ℂ, ‖z‖ ∈ Ioo r R → ∃ P : N → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (a i z) ∧ ∀ᶠ v in 𝓝 z, P (a i v) = v)
    (ha0 : ∀ i, ∀ z : ℂ, ‖z‖ ∈ Ioo r R → h (a i z) = 0)
    (hdisj : Pairwise (Disjoint on fun i => a i '' sphere 0 1))
    (hconn : IsConnected ({x | h x = 0} \ ⋃ i, a i '' sphere 0 1))
    (hcard : homTwoCard {x // h x = 0} ≤ 2 ^ (2 * n))
    (hnull : ∀ i, ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, 0 ≤ h (F z)) ∧ ∀ z, ‖z‖ = 1 → F z = a i z)
    (hnull' : ∀ i, ∃ F : ℂ → N', ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, 0 ≤ h' (F z)) ∧ ∀ z, ‖z‖ = 1 → F z = φ (a i z)) :
    ∃ Ψ : OpenPartialHomeomorph N N', ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ Ψ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ.symm Ψ.target ∧ {x | 0 ≤ h x} ⊆ Ψ.source ∧
      Ψ '' {x | 0 ≤ h x} = {y | 0 ≤ h' y} ∧ ∀ᶠ x in 𝓝ˢ {x | h x = 0}, Ψ x = φ x := by
  induction n generalizing h h' φ r R with
  | zero =>
    have hS : IsCompact {x | h x = 0} := hh.isCompact.of_isClosed_subset
      (isClosed_singleton.preimage hh.contMDiff.continuous) fun _ hx => hx.ge
    have := isCompact_iff_compactSpace.1 hS
    have := isConnected_iff_connectedSpace.1 hh.isConnected_zeros
    have hman := isTopologicalManifoldWithBoundary_zeros hh.contMDiff hh.regular hS
    have := hman.locallyPathConnectedSpace
    have := hman.t2Space
    have : PathConnectedSpace {x | h x = 0} :=
      pathConnectedSpace_iff_connectedSpace.2 inferInstance
    exact exists_extension_ball hh hh' (nonempty_homeomorph_sphere_of_homTwoCard_eq_one hman
      (manifoldBoundary_zeros_eq_empty hh.contMDiff hh.regular)
      (le_antisymm (hcard.trans_eq (by simp)) (one_le_homTwoCard hman))) hb hb' hφ
  | succ n ih =>
    set A : Set ℂ := {z | ‖z‖ ∈ Ioo r R}
    have hband : ∀ z : ℂ, ‖z‖ = 1 → z ∈ A := fun z hz =>
      ⟨hr1.trans_eq hz.symm, hz.trans_lt hR⟩
    have hsph : sphere (0 : ℂ) 1 ⊆ A := fun z hz => hband z (mem_sphere_zero_iff_norm.1 hz)
    have hsrc : ∀ i, ∀ z ∈ A, a i z ∈ φ.source := fun i z hz => hφ.subset_source (ha0 i z hz)
    -- meridian charts of the first curve and of its image
    obtain ⟨F, hF, hF0, hF1⟩ := hnull 0
    obtain ⟨e, he1, he2, he3, he4, hrim⟩ :=
      exists_meridianChart hh hr hr1 hR (ha 0) (hinj 0) (hleft 0) (ha0 0) hF hF0 hF1
    have he : IsMeridianChart h e :=
      ⟨he1, he2, he3, fun p hp => (he4 p hp).1, fun p hp => (he4 p hp).2⟩
    obtain ⟨F', hF', hF'0, hF'1⟩ := hnull' 0
    obtain ⟨e', he'1, he'2, he'3, he'4, hrim'⟩ := exists_meridianChart hh' hr hr1 hR
      (a := fun z => φ (a 0 z)) (hφ.contMDiffOn.comp (ha 0) (hsrc 0))
      (fun x hx y hy hxy => hinj 0 hx hy (φ.injOn (hsrc 0 x hx) (hsrc 0 y hy) hxy))
      (fun z hz => by
        obtain ⟨P, hP, hPa⟩ := hleft 0 z hz
        have hsz := hsrc 0 z hz
        refine ⟨P ∘ φ.symm, ContMDiffAt.comp _ (by rwa [φ.left_inv hsz])
          (hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hsz))), ?_⟩
        filter_upwards [hPa, (isOpen_Ioo.preimage continuous_norm).mem_nhds hz] with v hv hvA
        simp [φ.left_inv (hsrc 0 v hvA), hv])
      (fun z hz => (hφ.eq_zero_iff (hsrc 0 z hz)).2 (ha0 0 z hz)) hF' hF'0 hF'1
    have hS : IsCompact {x | h x = 0} := hh.isCompact.of_isClosed_subset
      (isClosed_singleton.preimage hh.contMDiff.continuous) fun _ hx => hx.ge
    obtain ⟨Θ, hΘ, hΘD, hΘφ⟩ := he.exists_germ_through_disc
      (⟨he'1, he'2, he'3, fun p hp => (he'4 p hp).1, fun p hp => (he'4 p hp).2⟩ :
        IsMeridianChart h' e') hφ hS (by
        rw [hrim', ← image_image φ (fun z => e (z, (0 : ℝ))), hrim, image_image])
    have hΘeq : ∀ x, h x = 0 → Θ x = φ x := fun x hx => hΘφ.self_of_nhdsSet x hx
    have he' := he.trans_germ hΘ hΘD
    -- a slab missing the other curves
    set Z : Set N := ⋃ i : Fin n, a i.succ '' sphere 0 1
    have hZ : IsClosed Z := isClosed_iUnion_of_finite fun i =>
      ((isCompact_sphere 0 1).image_of_continuousOn ((ha _).continuousOn.mono hsph)).isClosed
    have hU : IsOpen ((e.trans Θ).source ∩ (e.source ∩ e ⁻¹' Zᶜ)) :=
      (e.trans Θ).open_source.inter (e.isOpen_inter_preimage hZ.isOpen_compl)
    obtain ⟨τ, hτ, hslab⟩ := exists_slab_subset hU fun p hp => by
      refine ⟨he'.disc_subset hp, he.disc_subset hp, fun hpZ => ?_⟩
      obtain ⟨i, z, hz, hzp⟩ := mem_iUnion.1 hpZ
      have hp1 : ‖p.1‖ = 1 := (he.eq_zero_iff p (he.disc_subset hp)).1
        (hzp ▸ ha0 _ z (hsph hz))
      have hp0 : e p ∈ a 0 '' sphere 0 1 :=
        hrim ▸ ⟨p.1, mem_sphere_zero_iff_norm.2 hp1, congrArg e (Prod.ext rfl hp.2.symm)⟩
      exact disjoint_left.1 (hdisj (Fin.succ_ne_zero i)) ⟨z, hz, hzp⟩ hp0
    specialize hslab τ le_rfl
    obtain ⟨h₁, hc⟩ := he.exists_isHandleCut hh.contMDiff hh.regular hτ fun p hp => (hslab hp).2.1
    obtain ⟨h₁', hc'⟩ :=
      he'.exists_isHandleCut hh'.contMDiff hh'.regular hτ fun p hp => (hslab hp).1
    -- the complements of the cut curve are connected
    have hconn₁ : IsConnected ({x | h x = 0} \ (fun z => e (z, 0)) '' sphere 0 1) := by
      rw [hrim]
      exact isConnected_diff_circle (S := {x | h x = 0}) hr1 hR (fun i => (ha i).continuousOn) hinj
        ha0 hdisj hconn 0
    have hconn₁' : IsConnected
        ({y | h' y = 0} \ (fun z => (e.trans Θ) (z, 0)) '' sphere 0 1) := by
      have hrimS : (fun z => e (z, (0 : ℝ))) '' sphere 0 1 ⊆ {x | h x = 0} := by
        rw [hrim]
        exact image_subset_iff.2 fun z hz => ha0 0 z (hsph hz)
      have himg : Θ '' ({x | h x = 0} \ (fun z => e (z, 0)) '' sphere 0 1) =
          {y | h' y = 0} \ (fun z => (e.trans Θ) (z, 0)) '' sphere 0 1 := by
        rw [(Θ.injOn.mono hΘ.subset_source).image_sdiff_subset hrimS, hΘ.image_eq, image_image]
        rfl
      rw [← himg]
      exact hconn₁.image _ (Θ.continuousOn.mono (sdiff_subset.trans hΘ.subset_source))
    -- narrower bands missing the slab
    obtain ⟨η, hη, hηZ⟩ : ∃ η > 0, ∀ i : Fin n, ∀ z : ℂ, |‖z‖ - 1| < η →
        z ∈ A ∧ a i.succ z ∉ e '' slab τ := by
      have hsc : IsClosed (e '' slab τ) := ((isCompact_slab τ).image_of_continuousOn
        (e.continuousOn.mono hc.slab_subset)).isClosed
      have hopen : ∀ i : Fin n, IsOpen (A ∩ a i.succ ⁻¹' (e '' slab τ)ᶜ) := fun i =>
        (ha _).continuousOn.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_norm)
          hsc.isOpen_compl
      obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
        (isOpen_iInter_of_finite hopen) fun z hz => mem_iInter.2 fun i => ⟨hsph hz, by
          rintro ⟨p, hp, hpz⟩
          exact (hslab hp).2.2 (mem_iUnion.2 ⟨i, z, hz, hpz.symm⟩)⟩
      refine ⟨min δ 1, lt_min hδ one_pos, fun i z hz => mem_iInter.1 (hsub ?_) i⟩
      have hz0 : ‖z‖ ≠ 0 := fun h0 => by
        rw [h0] at hz
        simp at hz
      refine mem_thickening_iff.2 ⟨‖z‖⁻¹ • z, by simp [hz0], ?_⟩
      rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, ← abs_norm z, ← abs_mul, abs_norm, sub_mul, one_mul,
        inv_mul_cancel₀ hz0]
      exact hz.trans_le (min_le_left _ _)
    set η' := min η (1 / 2)
    have hη' : 0 < η' := lt_min hη (by norm_num)
    have hnarrow : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 - η') (1 + η') → |‖z‖ - 1| < η := fun z hz => by
      have := min_le_left η (1 / 2)
      exact abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hZs : Disjoint Z (e '' slab τ) := disjoint_left.2 fun x hxZ ⟨p, hp, hpx⟩ =>
      (hslab hp).2.2 (show e p ∈ Z from hpx.symm ▸ hxZ)
    have hZeq : (fun z => e (z, (0 : ℝ))) '' sphere 0 1 ∪ Z = ⋃ i, a i '' sphere 0 1 := by
      rw [hrim]
      ext x
      simp only [mem_union, mem_iUnion, Z, Fin.exists_fin_succ]
    -- the cut sides
    have hh₁ := hc.isRegularSide he hh hconn₁
    have hh₁' := hc'.isRegularSide he' hh' hconn₁'
    have hcard₁ : homTwoCard {x // h₁ x = 0} ≤ 2 ^ (2 * n) := by
      have h4 := (hc.four_mul_homTwoCard_le he hh hconn₁).trans hcard
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add] at h4
      linarith
    obtain ⟨Ψ₁, hΨ, hΨ', hΨsrc, hΨimg, hΨnear⟩ := ih hh₁ hh₁' (hc.spheresBoundBalls he hb)
      (hc'.spheresBoundBalls he' hb') (hc.isSideGerm hc' hΘ)
      (r := 1 - η') (R := 1 + η') (by linarith [min_le_right η (1 / 2)]) (by linarith)
      (by linarith) (fun i => a i.succ)
      (fun i => (ha _).mono fun z hz => (hηZ i z (hnarrow z hz)).1)
      (fun i => (hinj _).mono fun z hz => (hηZ i z (hnarrow z hz)).1)
      (fun i z hz => hleft _ z (hηZ i z (hnarrow z hz)).1)
      (fun i z hz => (hc.eq_zero_iff _ (hηZ i z (hnarrow z hz)).2).2
        (ha0 _ z (hηZ i z (hnarrow z hz)).1))
      (fun i j hij => hdisj fun h => hij (Fin.succ_injective _ h))
      (hc.isConnected_zeros_diff he hZ hZs (hZeq ▸ hconn)) hcard₁
      (fun i => by
        obtain ⟨G, hG, hG0, hG1⟩ := hnull i.succ
        obtain ⟨G', h1, h2, h3⟩ := hc.exists_disc he hG hG0 fun z hz => by
          rw [hG1 z hz]
          exact ⟨ha0 _ z (hband z hz), (hηZ i z (by simp [hz, hη])).2⟩
        exact ⟨G', h1, h2, fun z hz => (h3 z hz).trans (hG1 z hz)⟩)
      (fun i => by
        obtain ⟨G, hG, hG0, hG1⟩ := hnull' i.succ
        obtain ⟨G', h1, h2, h3⟩ := hc'.exists_disc he' hG hG0 fun z hz => by
          rw [hG1 z hz]
          refine ⟨(hφ.eq_zero_iff (hsrc _ z (hband z hz))).2 (ha0 _ z (hband z hz)), ?_⟩
          rintro ⟨p, hp, hpz⟩
          have h0 := ha0 i.succ z (hband z hz)
          rw [← hΘeq _ h0] at hpz
          exact (hηZ i z (by simp [hz, hη])).2
            ⟨p, hp, Θ.injOn (hc'.slab_subset hp).2 (hΘ.subset_source h0) hpz⟩
        exact ⟨G', h1, h2, fun z hz => ((h3 z hz).trans (hG1 z hz)).trans
          (hΘeq _ (ha0 _ z (hband z hz))).symm⟩)
    obtain ⟨Ψ, hs, hs', hK, hKimg, hnear⟩ :=
      hc.exists_extension he hh hc' he' hΘ hΨ hΨ' hΨsrc hΨimg hΨnear
    exact ⟨Ψ, hs, hs', hK, hKimg,
      (hnear.and hΘφ).mono fun x hx => hx.1.trans hx.2⟩

end Canon.Chartwise
