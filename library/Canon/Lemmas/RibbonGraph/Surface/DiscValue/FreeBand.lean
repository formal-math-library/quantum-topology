/-
A band of heights free of the coupons outside the cube of a picture, for the soundness of the
value of the disc.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubeFactor

/-!
# A band free of outside coupons

The coupons of pictured diagrams that miss the cube are contracted almost to points without
crossing the cube. An interval of heights free of these points is then free of the coupons
outside the cube, and the diagrams are still pictured in the same cube by the same figures.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_free_band`
-/

open CategoryTheory MonoidalCategory Set Function Filter TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {n : ℕ} {ε : ℝ × ℝ × ℝ → M × ℝ} {F : Fin n → Figure C}
  {T : Fin n → SurfaceDiagram U X Y}

/-- **A free band.** Pictured diagrams are isomorphic to diagrams pictured in the same cube whose
coupons outside the cube avoid an interval of heights inside any given one. -/
theorem IsCubePicture.exists_free_band (h : IsCubePicture ε F T)
    (hF : ∀ i, ∀ w ∈ (F i).2, ∀ q, w.1 q ∈ openCube) (i₀ : Fin n) {a b : ℝ} (hab : a < b) :
    ∃ (l u : ℝ) (T' : Fin n → SurfaceDiagram U X Y), a ≤ l ∧ l < u ∧ u ≤ b ∧
      (∀ i, (T i).Isomorphic (T' i)) ∧ IsCubePicture ε F T' ∧
      ∀ i, ∀ w ∈ ((T' i).figure.outside (ε '' Icc 0 1)).2, ∀ q, (w.1 q).2 ∉ Ioo l u := by
  classical
  set I := ε '' openCube with hIdef
  set K := ε '' Icc (0 : ℝ × ℝ × ℝ) 1 with hKdef
  have hI : IsOpen I := h.cube.isOpen_image
  have hIK : I ⊆ K := image_mono openCube_subset_Icc
  have hKc : IsCompact K := isCompact_Icc.image h.cube.contMDiff.continuous
  obtain ⟨Z, p, hZc, hZU, hZK, hcontract⟩ := (T i₀).exists_contraction_away hKc.isClosed hI hIK
    fun c => (h.plaque_cases hF i₀ c).imp id And.right
  -- an interval free of the heights of the points
  have hfin : (range fun c => (p c).2).Finite := finite_range _
  obtain ⟨x, hx⟩ := ((Ioo_infinite hab).sdiff hfin).nonempty
  obtain ⟨l, u, ⟨hlx, hxu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((isOpen_Ioo.sdiff hfin.isClosed).mem_nhds hx)
  have hsub' : ∀ y ∈ Icc ((l + x) / 2) ((x + u) / 2), y ∈ Ioo a b \ range fun c => (p c).2 :=
    fun y hy => hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨G, hG, hG0, hGid, hGinj, hGdet, hGout⟩ :=
    hcontract (univ ×ˢ Icc ((l + x) / 2) ((x + u) / 2)) (isClosed_univ.prod isClosed_Icc)
      fun c hc => (hsub' _ hc.2).2 ⟨c, rfl⟩
  have hGK : ∀ s, ∀ y ∈ K, ∀ᶠ z in 𝓝 y, G s z = z := fun s y hy =>
    eventually_of_mem (hZc.isClosed.isOpen_compl.mem_nhds fun hyZ =>
      disjoint_left.1 hZK hyZ hy) fun z hz => hGid s z hz
  have hslice : ∀ s, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (G s) :=
    fun s => hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hout : ∀ i, ∀ w ∈ ((T i).figure.outside K).2, ∃ c₀,
      (∀ q ∈ unitSquare, (T i₀).plaque c₀ q ∉ K) ∧
        ∀ q : unitSquare, w.1 q = (T i₀).plaque c₀ q := by
    intro i w hw
    rw [h.outside_eq i i₀] at hw
    obtain ⟨⟨c₀, hc₀⟩, hdisj⟩ := hw
    refine ⟨c₀, fun q hq hqK => ?_, fun q => by rw [← hc₀]; rfl⟩
    refine disjoint_left.1 hdisj ⟨⟨q, hq⟩, ?_⟩ hqK
    rw [← hc₀]
    rfl
  choose T' hiso hT' using fun i => (T i).exists_isomorphic_of_compactMotion hG hZc hZU hG0 hGid
    hGinj hGdet fun t _ c q hq => by
      rcases h.plaque_cases hF i c with h1 | ⟨h1, -⟩
      · rw [spaceMapDeriv_of_eventually_eq_id (hGK t _ (hIK (h1 q hq)))]
        exact (T i).plaque_upward c q hq
      · obtain ⟨c₀, hc₀, he⟩ := hout i _ h1
        exact upward_congr_plaque (hslice t) ((T i).contMDiff_plaque c)
          ((T i₀).contMDiff_plaque c₀) (fun q hq => he ⟨q, hq⟩) hq ((hGout c₀ hc₀ q hq).1 t)
  have hK1 : G 1 '' K = K := by
    refine (image_congr fun y hy => (hGK 1 y hy).self_of_nhds).trans (image_id' K)
  refine ⟨(l + x) / 2, (x + u) / 2, T', (hsub' _ ⟨le_rfl, by linarith⟩).1.1.le, by linarith,
    (hsub' _ ⟨by linarith, le_rfl⟩).1.2.le, fun i => (hiso i).isomorphic,
    ⟨h.cube, fun i => ?_, fun i j => ?_⟩, fun i w hw q => ?_⟩
  · rw [hT' i, show ε '' Icc (0 : ℝ × ℝ × ℝ) 1 = G 1 '' K from hK1.symm,
      SurfaceFigure.inside_mapSpace (hGinj 1),
      SurfaceFigure.mapSpace_congr (Θ' := fun y => y) ((T i).figure.inside K)
        (fun z hz => hGK 1 z.1 hz.2) (fun w hw q => ?_),
      SurfaceFigure.mapSpace_id, h.inside_eq i]
    have hw' : w ∈ ((F i).push ε).2 := h.inside_eq i ▸ hw
    obtain ⟨v, hv, rfl⟩ := hw'
    exact (hGK 1 _ (mem_image_of_mem ε (openCube_subset_Icc (hF i v hv q)))).self_of_nhds
  · rw [hT' i, hT' j, show ε '' Icc (0 : ℝ × ℝ × ℝ) 1 = G 1 '' K from hK1.symm,
      SurfaceFigure.outside_mapSpace (hGinj 1),
      SurfaceFigure.outside_mapSpace (hGinj 1), h.outside_eq i j]
  · rw [hT' i, ← hK1, SurfaceFigure.outside_mapSpace (hGinj 1)] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    obtain ⟨c₀, hc₀, he⟩ := hout i w₀ hw₀
    intro hq
    refine (hGout c₀ hc₀ q q.2).2 ⟨trivial, ?_⟩
    have e : (G 1 ∘ w₀.1) q = G 1 ((T i₀).plaque c₀ q) := congrArg (G 1) (he q)
    rw [← e]
    exact Ioo_subset_Icc_self hq

end RibbonGraphB.SurfaceDiagram

end
