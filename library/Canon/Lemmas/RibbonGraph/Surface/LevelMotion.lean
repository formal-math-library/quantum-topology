/-
Level-preserving images of a diagram that agree near the bottom and the top are isotopic.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelMap

/-!
# Level-preserving images are isotopic

Two maps `(p, h) ↦ (f (c h) p, φ h)` of a diagram, whose times and heights agree near the bottom
and near the top, give isomorphic images: the times and the heights are interpolated linearly,
and the resulting motion is cut into motions inside balls.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_mapLevel`: the images are isotopic.
* `RibbonGraphB.SurfaceRibbonCat.toHom_mapLevel_eq`: they give the same morphism of the category
  of ribbon diagrams.
* `RibbonGraphB.SkeinCat.homMk_mapLevel_eq`: they give the same morphism of the skein category.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- A convex combination of two changes of the levels, with times from `t₀` to `t₁`, is one. -/
theorem IsLevelChange.interpolate {c c' φ φ' : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hL : IsLevelChange c φ t₀ t₁) (hL' : IsLevelChange c' φ' t₀ t₁) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsLevelChange (fun h => (1 - σ) * c h + σ * c' h) (fun h => (1 - σ) * φ h + σ * φ' h)
      t₀ t₁ where
  contDiff_time :=
    (contDiff_const.mul hL.contDiff_time).add (contDiff_const.mul hL'.contDiff_time)
  contDiff_height :=
    (contDiff_const.mul hL.contDiff_height).add (contDiff_const.mul hL'.contDiff_height)
  time_mem h := by
    have := hL.time_mem h
    have := hL'.time_mem h
    exact convex_Icc (0 : ℝ) 1 (hL.time_mem h) (hL'.time_mem h) (by linarith [hσ.2]) hσ.1
      (by ring)
  deriv_height_pos h := by
    have d := hL.contDiff_height.differentiable (by simp) h
    have d' := hL'.contDiff_height.differentiable (by simp) h
    rw [deriv_fun_add (d.const_mul _) (d'.const_mul _), deriv_const_mul _ d,
      deriv_const_mul _ d']
    rcases hσ.2.eq_or_lt with rfl | hlt
    · simpa using hL'.deriv_height_pos h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hL.deriv_height_pos h))
        (mul_nonneg hσ.1 (hL'.deriv_height_pos h).le)
  height_zero := by rw [hL.height_zero, hL'.height_zero]; ring
  height_one := by rw [hL.height_one, hL'.height_one]; ring
  time_bottom := by
    filter_upwards [hL.time_bottom, hL'.time_bottom] with h e e'
    rw [e, e']
    ring
  time_top := by
    filter_upwards [hL.time_top, hL'.time_top] with h e e'
    rw [e, e']
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [T2Space N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {U : Opens M} {V : Opens N} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {f : ℝ → M → N} {c c' φ φ' : ℝ → ℝ} {t₀ t₁ : ℝ}

/-- **Level-preserving images are isotopic.** Two images of a diagram by maps
`(p, h) ↦ (f (c h) p, φ h)` with the same times and heights near the bottom and near the top:
the first is isomorphic to a diagram with the figure of the second. -/
theorem SurfaceDiagram.exists_isomorphic_mapLevel (S : SurfaceDiagram U A B)
    (hf : IsEmbeddingIsotopy f U V) (hL : IsLevelChange c φ t₀ t₁)
    (hL' : IsLevelChange c' φ' t₀ t₁) (h0 : φ =ᶠ[𝓝 0] φ') (h1 : φ =ᶠ[𝓝 1] φ') :
    ∃ E : SurfaceDiagram V (hf.image hL.bottom_mem A) (hf.image hL.top_mem B),
      (S.mapLevel hf hL).SpaceIsotopic E ∧ E.figure = (S.mapLevel hf hL').figure := by
  -- the interpolating maps and the motion
  set K : ℝ → M × ℝ → N × ℝ := fun σ => levelMap f (fun h => (1 - σ) * c h + σ * c' h)
    (fun h => (1 - σ) * φ h + σ * φ' h) with hK
  have hK0 : K 0 = levelMap f c φ := by simp [hK]
  have hK1 : K 1 = levelMap f c' φ' := by simp [hK]
  set Θ : M × ℝ → N × ℝ := levelMap f c φ with hΘ
  set V₀ : Set (M × ℝ) := (U : Set M) ×ˢ univ with hV₀
  have hV₀o : IsOpen V₀ := U.isOpen.prod isOpen_univ
  have hΘsm := contMDiff_levelMap hf.contMDiff hL.contDiff_time hL.contDiff_height
  have hKsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => K z.1 z.2) := by
    have hc : ∀ g g' : ℝ → ℝ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ g' →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun z : ℝ × M × ℝ => (1 - z.1) * g z.2.2 + z.1 * g' z.2.2) := fun g g' hg hg' =>
      ((contMDiff_const.sub contMDiff_fst).mul
        (hg.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))).add
        (contMDiff_fst.mul (hg'.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
    exact (hf.contMDiff.comp ((hc c c' hL.contDiff_time hL'.contDiff_time).prodMk
      (contMDiff_fst.comp contMDiff_snd))).prodMk
        (hc φ φ' hL.contDiff_height hL'.contDiff_height)
  have hinjΘ : InjOn Θ V₀ := SurfaceDiagram.injOn_levelMap hf hL
  have hlocΘ : ∀ x ∈ V₀, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Θ x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hΘsm y)
      (bijective_mfderiv_of_det3_pos (hΘsm.mdifferentiableAt (by simp))
        (SurfaceDiagram.det3_levelMap_pos hf hL hx.1))
  obtain ⟨hWo, hFsm⟩ :=
    isOpen_image_and_contMDiffOn_relativeMap hV₀o hKsm.contMDiffOn hinjΘ hlocΘ
  set F : ℝ → N × ℝ → N × ℝ := fun σ => relativeMap Θ (K σ) V₀ with hF
  have hFapp : ∀ σ, ∀ x ∈ V₀, F σ (Θ x) = K σ x := fun σ x hx => relativeMap_apply hinjΘ hx
  have hFat : ∀ σ, ∀ x ∈ V₀, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (F σ) (Θ x) := fun σ x hx =>
    ((hFsm.contMDiffAt ((isOpen_univ.prod hWo).mem_nhds
      (show (σ, Θ x) ∈ (univ : Set ℝ) ×ˢ (Θ '' V₀) from
        ⟨mem_univ _, mem_image_of_mem _ hx⟩))).comp (Θ x)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hderiv : ∀ σ, ∀ x ∈ V₀, ∀ w,
      spaceMapCLM (F σ) (Θ x) (spaceMapCLM Θ x w) = spaceMapCLM (K σ) x w := by
    intro σ x hx w
    rw [← spaceMapCLM_comp (hFat σ x hx) (hΘsm.mdifferentiableAt (by simp))]
    exact spaceMapCLM_congr ((hV₀o.eventually_mem hx).mono fun y hy => hFapp σ y hy) w
  have hsupp : (S.mapLevel hf hL).support = Θ '' S.support := by
    simp only [SurfaceDiagram.support, image_union, image_iUnion, image_image]
    rfl
  have hSV : ∀ x ∈ S.support, x ∈ V₀ := fun x hx => ⟨S.fst_mem_of_mem_support hx, mem_univ _⟩
  -- the motion ends in the second image
  obtain ⟨E, hE, hEfig⟩ := (S.mapLevel hf hL).exists_isomorphic_of_motion (F := F)
    (W := Θ '' V₀) hWo (hsupp ▸ image_mono hSV) hFsm
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hFapp 0 x hx, hK0])
    (fun σ hσ => by
      rw [hsupp]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
      rw [hFapp σ x (hSV x hx), hFapp σ x' (hSV x' hx')] at h
      rw [SurfaceDiagram.injOn_levelMap hf (hL.interpolate hL' hσ) (hSV x hx) (hSV x' hx') h])
    (fun σ hσ => by
      rw [hsupp]
      rintro _ ⟨x, hx, rfl⟩
      have h2 := SurfaceDiagram.det3_levelMap_pos hf (hL.interpolate hL' hσ) (hSV x hx).1
      change 0 < det3 (spaceMapCLM (K σ) x (1, 0, 0)) (spaceMapCLM (K σ) x (0, 1, 0))
        (spaceMapCLM (K σ) x (0, 0, 1)) at h2
      rw [← hderiv σ x (hSV x hx), ← hderiv σ x (hSV x hx), ← hderiv σ x (hSV x hx),
        det3_map] at h2
      exact pos_of_mul_pos_left h2 (SurfaceDiagram.det3_levelMap_pos hf hL (hSV x hx).1).le)
    (fun σ hσ c₀ q hq => by
      have hq' : S.plaque c₀ q ∈ V₀ := ⟨(S.plaque_mem c₀ q hq).1, mem_univ _⟩
      show 0 < (spaceMapCLM (F σ) (Θ (S.plaque c₀ q))
        (spaceDeriv (fun y => Θ (S.plaque c₀ y)) q (0, 1))).2.2
      rw [spaceDeriv_comp_space (hΘsm.mdifferentiableAt (by simp))
        ((S.contMDiff_plaque c₀).mdifferentiableAt (by simp)), hderiv σ _ hq']
      have hL'' := hL.interpolate hL' hσ
      rw [hK, spaceMapCLM_levelMap_height (hL''.contDiff_height.differentiable (by simp) _)]
      exact mul_pos (hL''.deriv_height_pos _) (S.plaque_upward c₀ q hq))
    (fun σ hσ => by
      rw [hsupp]
      rintro _ ⟨x, hx, rfl⟩ - h2
      rw [hFapp σ x (hSV x hx)]
      rcases S.mem_inside_or_mem_face hx with h | ⟨top, a, -, rfl⟩
      · exact ⟨hf.mapsTo _ ((hL.interpolate hL' hσ).time_mem _) _ h.1,
          (hL.interpolate hL' hσ).height_mem_Ioo h.2⟩
      · exfalso
        have e : φ (level top) = level top := hL.height_level top
        have h2' : φ (level top) ∈ Ioo (0 : ℝ) 1 := h2
        rw [e] at h2'
        cases top
        · exact lt_irrefl (0 : ℝ) h2'.1
        · exact lt_irrefl (1 : ℝ) h2'.2)
    (fun top a' ha' => by
      obtain ⟨a, t, hat, hφt, ha, ht, e⟩ : ∃ (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool) (t : ℝ),
          (∀ᶠ h in 𝓝 (level top), c h = t ∧ c' h = t) ∧ φ =ᶠ[𝓝 (level top)] φ' ∧
            a.1.proj ∈ U ∧ t ∈ Icc (0 : ℝ) 1 ∧ a'.1.proj = f t a.1.proj := by
        cases top
        · obtain ⟨a, ha, rfl⟩ := ha'
          exact ⟨a, t₀, hL.time_bottom.and hL'.time_bottom, h0, A.mem_surface a ha,
            hL.bottom_mem, rfl⟩
        · obtain ⟨a, ha, rfl⟩ := ha'
          exact ⟨a, t₁, hL.time_top.and hL'.time_top, h1, B.mem_surface a ha, hL.top_mem, rfl⟩
      have hmem : ((a.1.proj, level top) : M × ℝ) ∈ V₀ := ⟨ha, mem_univ _⟩
      have hpt : Θ (a.1.proj, level top) = (a'.1.proj, level top) := by
        refine Prod.ext ?_ (hL.height_level top)
        show f (c (level top)) a.1.proj = a'.1.proj
        rw [hat.self_of_nhds.1, e]
      have hev : ∀ᶠ x in 𝓝 ((a.1.proj, level top) : M × ℝ), x ∈ V₀ ∧ ∀ σ, K σ x = Θ x := by
        refine (hV₀o.eventually_mem hmem).and ?_
        filter_upwards [(continuousAt_snd.tendsto (x := ((a.1.proj, level top) : M × ℝ))).eventually
          (hat.and hφt)] with x hx σ
        obtain ⟨⟨hc, hc'⟩, hp⟩ := hx
        simp only [hK, hΘ, levelMap, hc, hc', hp]
        refine Prod.ext (congrArg (fun z => f z x.1) (by ring)) (by show _ = φ' x.2; ring)
      rw [← hpt, ← (IsLocalDiffeomorphOn.isLocalHomeomorphOn (s := V₀)
        fun x => hlocΘ x.1 x.2).map_nhds_eq hmem, Filter.eventually_map]
      exact hev.mono fun x hx σ => (hFapp σ x hx.1).trans (hx.2 σ))
  refine ⟨E, hE, hEfig.trans ?_⟩
  rw [figure_mapLevel, figure_mapLevel, ← SurfaceFigure.across_eq_mapSpace,
    SurfaceFigure.across_comp _ (fun z hz => hFat 1 _ (hSV _ (S.fst_mem_support_of_mem_figure hz)))
      (fun z _ => hΘsm.mdifferentiableAt (by simp))]
  refine SurfaceFigure.across_congr _ (fun z hz => ?_) fun w hw q => ?_
  · refine (hV₀o.eventually_mem (hSV _ (S.fst_mem_support_of_mem_figure hz))).mono fun y hy => ?_
    show F 1 (Θ y) = levelMap f c' φ' y
    rw [hFapp 1 y hy, hK1]
  · show F 1 (Θ (w.1 q)) = levelMap f c' φ' (w.1 q)
    rw [hFapp 1 _ (hSV _ (S.apply_mem_support_of_mem_figure hw q)), hK1]

/-- Level-preserving images with the same times and heights near the bottom and near the top
give the same morphism of the category of ribbon diagrams. -/
theorem SurfaceRibbonCat.toHom_mapLevel_eq (k : Type w) [CommRing k] (S : SurfaceDiagram U A B)
    (hf : IsEmbeddingIsotopy f U V) (hL : IsLevelChange c φ t₀ t₁)
    (hL' : IsLevelChange c' φ' t₀ t₁) (h0 : φ =ᶠ[𝓝 0] φ') (h1 : φ =ᶠ[𝓝 1] φ') :
    (S.mapLevel hf hL).toHom k = (S.mapLevel hf hL').toHom k := by
  obtain ⟨E, hE, hEfig⟩ := S.exists_isomorphic_mapLevel hf hL hL' h0 h1
  exact (toHom_eq_of_isomorphic k hE.isomorphic).trans (toHom_eq_of_figure_eq k hEfig.symm)

namespace SkeinCat

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Level-preserving images with the same times and heights near the bottom and near the top
give the same morphism of the skein category. -/
theorem homMk_mapLevel_eq (S : SurfaceDiagram U A B) (hf : IsEmbeddingIsotopy f U V)
    (hL : IsLevelChange c φ t₀ t₁) (hL' : IsLevelChange c' φ' t₀ t₁) (h0 : φ =ᶠ[𝓝 0] φ')
    (h1 : φ =ᶠ[𝓝 1] φ') :
    homMk k θ (S.mapLevel hf hL) = homMk k θ (S.mapLevel hf hL') :=
  congrArg (proj k θ V).map (SurfaceRibbonCat.toHom_mapLevel_eq k S hf hL hL' h0 h1)

end SkeinCat

end RibbonGraphB

end
