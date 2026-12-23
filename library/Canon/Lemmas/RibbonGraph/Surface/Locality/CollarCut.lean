/-
Cutting off a cube near the bottom of a thickened surface, for the locality of skein categories in
Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.CollarPush
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubePicture
import Canon.Lemmas.RibbonGraph.Surface.Locality.Pieces
import Canon.Lemmas.RibbonGraph.Surface.Locality.RegularStable

/-!
# Cutting off a cube in the collar

Let diagrams be pictured in a cube over `W` below the height `l`, let no coupon of them reach the
heights between `l` and `u`, and let them lie over `W` below `u`. Then a common regular height
between `l` and `u` can be straightened, and the diagrams become composites of the pictured
diagrams over `W` below this height with one diagram above it.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_factor_of_low`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U W : Opens M} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {n : ℕ} {ε : ℝ × ℝ × ℝ → M × ℝ} {F : Fin n → Figure C}
  {T : Fin n → SurfaceDiagram U X Y}

omit [T2Space M] in
/-- The diagrams of a picture below the height `l` have the same figures above it. -/
theorem IsCubePicture.mem_figure_of_high (h : IsCubePicture ε F T)
    (hF : ∀ i, ∀ w ∈ (F i).2, ∀ q, w.1 q ∈ openCube) {l : ℝ}
    (hlow : ∀ y ∈ ε '' Icc (0 : ℝ × ℝ × ℝ) 1, y.2 ≤ l) :
    (∀ i j, ∀ z ∈ (T i).figure.1, l < z.1.2 → z ∈ (T j).figure.1) ∧
      ∀ i, ∀ w ∈ (T i).figure.2, (∀ q, (w.1 q).2 ≤ l) ∨ ∀ j, w ∈ (T j).figure.2 := by
  refine ⟨fun i j z hz hl => ?_, fun i w hw => ?_⟩
  · have hz' : z ∈ ((T i).figure.outside (ε '' Icc 0 1)).1 :=
      ⟨hz, fun hK => not_lt.2 (hlow _ hK) hl⟩
    rw [h.outside_eq i j] at hz'
    exact hz'.1
  · by_cases hm : (range w.1 ∩ ε '' Icc 0 1).Nonempty
    · have hin : w ∈ ((T i).figure.inside (ε '' Icc 0 1)).2 := ⟨hw, hm⟩
      rw [h.inside_eq i] at hin
      obtain ⟨v, hv, rfl⟩ := hin
      exact Or.inl fun q =>
        hlow _ (mem_image_of_mem ε (openCube_subset_Icc (hF i v hv q)))
    · refine Or.inr fun j => ?_
      have hw' : w ∈ ((T i).figure.outside (ε '' Icc 0 1)).2 :=
        ⟨hw, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hm)⟩
      rw [h.outside_eq i j] at hw'
      exact hw'.1

/-- **Cutting off a cube.** Diagrams pictured in a cube over `W` below `l`, with no coupon between
`l` and `u` and over `W` below `u`, can be moved to stacks of diagrams over `W` pictured by the same
figures and one common diagram above them. -/
theorem IsCubePicture.exists_factor_of_low (h : IsCubePicture ε F T)
    (hF : ∀ i, ∀ w ∈ (F i).2, ∀ q, w.1 q ∈ openCube) (i₀ : Fin n) (hWU : W ≤ U) {l u : ℝ}
    (hl : 0 ≤ l) (hlu : l < u) (hu : u < 1)
    (hlow : ∀ y ∈ ε '' Icc (0 : ℝ × ℝ × ℝ) 1, y.1 ∈ W ∧ y.2 ≤ l)
    (hband : ∀ i c, ∀ q ∈ unitSquare, ((T i).plaque c q).2 ∉ Ioo l u)
    (hover : ∀ i, ∀ x ∈ (T i).support, x.2 < u → x.1 ∈ W) :
    ∃ (hX : ∀ a ∈ X.pts, a.1.proj ∈ W) (Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C)
      (T' : Fin n → SurfaceDiagram W (X.restrict W hX) Z) (ε' : ℝ × ℝ × ℝ → M × ℝ)
      (R : SurfaceDiagram U (Z.inclusion hWU) Y),
      IsCubePicture ε' F T' ∧ ∀ i, ∃ H : SurfaceDiagram U X Y,
        ((T' i).inclusion hWU).IsStack R H ∧ (T i).SpaceIsotopic H := by
  obtain ⟨hfig1, hfig2⟩ := h.mem_figure_of_high hF fun y hy => (hlow y hy).2
  -- a regular height
  obtain ⟨c, hc, hcs⟩ := exists_mem_Ioo_deriv_ne_zero
    (f := fun r s => ((T i₀).strand r s).2)
    (fun r => ((T i₀).strand_contMDiff r).2.differentiable (by simp)) hlu
  have hc01 : c ∈ Ioo (0 : ℝ) 1 := ⟨hl.trans_lt hc.1, hc.2.trans hu⟩
  have hreg : (T i₀).IsRegularLevel c :=
    ⟨fun d q hq e => hband i₀ d q hq (e ▸ hc), fun r s _ e => hcs r s e⟩
  obtain ⟨e, he, he1, he2⟩ : ∃ e > (0 : ℝ), l ≤ c - e ∧ c + e ≤ u :=
    ⟨min (c - l) (u - c), lt_min (sub_pos.2 hc.1) (sub_pos.2 hc.2),
      by linarith [min_le_left (c - l) (u - c)], by linarith [min_le_right (c - l) (u - c)]⟩
  -- straightening it
  obtain ⟨G, K, hG, hK, hKU, -, E, hE, hEcut⟩ := (T i₀).exists_straightening_finset {c}
    (fun x hx => by rwa [Finset.mem_singleton.1 hx])
    (fun x hx => by rwa [Finset.mem_singleton.1 hx]) he
    (fun x hx y hy hne => absurd ((Finset.mem_singleton.1 hx).trans
      (Finset.mem_singleton.1 hy).symm) hne) (fun _ => W)
    fun x hx y hy hyx => hover i₀ y hy (by rw [hyx, Finset.mem_singleton.1 hx]; exact hc.2)
  simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, forall_eq] at hK hEcut
  have hKW : ∀ x ∈ K, x.1 ∈ W ∧ x.2 ∈ Ioo (c - e) (c + e) := fun x hx =>
    ⟨(hK hx).1.1, (hK hx).2⟩
  choose S hiso hS using fun i => (T i).exists_isomorphic_of_compactMotion hG.contMDiff
    hG.isCompact hKU hG.zero hG.eq_self hG.injective hG.det3_pos fun t _ d q hq => by
      rw [hG.spaceMapDeriv_height]
      exact (T i).plaque_upward d q hq
  have hfix : ∀ y ∈ ε '' Icc (0 : ℝ × ℝ × ℝ) 1, G 1 y = y := fun y hy =>
    hG.eq_self 1 y fun hK' => by linarith [(hKW y hK').2.1, (hlow y hy).2]
  have hKim : (G 1 ∘ ε) '' Icc 0 1 = ε '' Icc 0 1 := by
    rw [image_comp]
    exact (image_congr hfix).trans (image_id _)
  have hcube : IsSurfaceCube U (G 1 ∘ ε) := h.cube.comp_space (hG.contMDiff_apply 1)
    (hG.injective 1).injOn (fun y _ => hG.det3_pos 1 y) fun y hy => by
      rw [hfix y hy]
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨(h.cube.2.2.2 x hx).1, (h.cube.2.2.2 x hx).2.1⟩
  have h' : IsCubePicture (G 1 ∘ ε) F S := h.of_figure
    ((hG.contMDiff_apply 1).mdifferentiable (by simp)) (hG.injective 1) (subset_univ _) hcube
    fun i => by rw [SurfaceFigure.inside_univ, hS i]
  obtain ⟨hS1, hS2⟩ := h'.mem_figure_of_high hF (l := l) fun y hy => by
    rw [hKim] at hy
    exact (hlow y hy).2
  have hSW : ∀ i, ∀ x ∈ (S i).support, x.2 ∈ Icc 0 c → x.1 ∈ W := by
    intro i x hx hxc
    rw [(S i).support_eq_figure, hS i, SurfaceFigure.points_mapSpace,
      ← (T i).support_eq_figure] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    by_cases hyK : y ∈ K
    · exact (hKW _ ((hG.apply_mem_iff 1).2 hyK)).1
    · rw [hG.eq_self 1 y hyK] at hxc ⊢
      exact hover i y hy (lt_of_le_of_lt hxc.2 hc.2)
  -- the cut and its section
  have hcut₀ : (S i₀).IsCut c := hEcut.congr ((hS i₀).trans hE.symm)
  obtain ⟨Z, hZ⟩ := hcut₀.exists_isSection (Ioo_subset_Icc_self hc01)
  have hsec : ∀ i, Z.IsSection (S i).figure c := fun i => by
    refine Eq.trans (Set.ext fun z => ?_) hZ
    exact and_congr_left fun hz => ⟨fun hzi => hS1 i i₀ z hzi (hz ▸ hc.1),
      fun hzi => hS1 i₀ i z hzi (hz ▸ hc.1)⟩
  have hcut : ∀ i, (S i).IsCut c := fun i => by
    obtain ⟨Z', δ, hδ, h1, h2⟩ := hcut₀
    have hd : 0 < min δ ((c - l) / 2) := lt_min hδ (by linarith [hc.1])
    refine ⟨Z', _, hd, fun z hz => ?_, fun x hx q => ?_⟩
    · have hzl : l < z.1.2 := by
        have := abs_le.1 (hz.trans (min_le_right _ _))
        linarith [this.1, hc.1]
      exact Iff.trans ⟨fun hzi => hS1 i i₀ z hzi hzl, fun hzi => hS1 i₀ i z hzi hzl⟩
        (h1 z (hz.trans (min_le_left _ _)))
    · rcases hS2 i x hx with hx' | hx'
      · refine lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le ?_ (neg_le_abs _))
        linarith [hx' q, hc.1]
      · exact lt_of_le_of_lt (min_le_left _ _) (h2 x (hx' i₀) q)
  have hXW : ∀ a ∈ X.pts, a.1.proj ∈ W := fun a ha =>
    hover i₀ _ ((T i₀).boundary_mem_support false a ha) (by simp [level]; linarith)
  have hZW : ∀ a ∈ Z.pts, a.1.proj ∈ W := fun a ha => by
    have hz := hZ.symm.subset ⟨a, ha, c, rfl, 1, one_pos, 1, one_pos, 0, rfl⟩
    exact hSW i₀ _ ((S i₀).fst_mem_support_of_mem_figure hz.1) ⟨hc01.1.le, le_rfl⟩
  -- the diagrams below and above
  choose T' hT' using fun i => (S i).exists_figure_eq_slabPart ((S i).isCut_level false) (hcut i)
    le_rfl hc01.1 hc01.2.le (W := W) (fun x hx hxI => hSW i x hx hxI)
    (X := X.restrict W hXW) (Y := Z.restrict W hZW) ((S i).isSection_level false) (hsec i)
  obtain ⟨R, hR⟩ := (S i₀).exists_figure_eq_slabPart (hcut i₀) ((S i₀).isCut_level true)
    hc01.1.le hc01.2 le_rfl (W := U) (fun x hx _ => (S i₀).fst_mem_of_mem_support hx)
    (X := Z) (Y := Y) (hsec i₀) ((S i₀).isSection_level true)
  have hR' : ∀ i, R.figure = (S i).figure.slabPart c 1 := fun i => by
    rw [hR]
    refine congrArg (SurfaceFigure.mapSpace _) (Prod.ext (Set.ext fun z => ?_) (Set.ext fun x => ?_))
    · exact and_congr_left fun hz => ⟨fun hzi => hS1 i₀ i z hzi (hc.1.trans_le hz.2.1),
        fun hzi => hS1 i i₀ z hzi (hc.1.trans_le hz.2.1)⟩
    · refine and_congr_left fun hx => ?_
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hx
      have hne : ¬ ∀ q, (x.1 q).2 ≤ l := fun hall =>
        not_lt.2 (hall q) (hc.1.trans_le hq.2.1)
      exact ⟨fun hxi => ((hS2 i₀ x hxi).resolve_left hne) i,
        fun hxi => ((hS2 i x hxi).resolve_left hne) i₀⟩
  have hT'' : ∀ i, (T' i).figure =
      ((S i).figure.inside ((univ : Set M) ×ˢ Icc 0 c)).mapSpace (slabMap 0 c) := hT'
  have hcube' : IsSurfaceCube W (slabMap 0 c ∘ G 1 ∘ ε) := by
    refine h'.cube.comp_space ?_ (slabMap_injective hc01.1).injOn (fun y _ => ?_) fun y hy => ?_
    · rw [slabMap_eq_surfaceHeightMap]
      exact contMDiff_surfaceHeightMap (by fun_prop)
    · simp only [spaceMapDeriv_slabMap, det3_slabDeriv]
      exact mul_pos (inv_pos.2 (sub_pos.2 hc01.1)) (by norm_num [det3])
    · rw [hKim] at hy
      obtain ⟨h1, h2⟩ := hlow y hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨h1, div_nonneg (by linarith [(h.cube.2.2.2 x hx).2.1.1]) (by linarith [hc01.1]),
        (div_le_one (sub_pos.2 hc01.1)).2 (by linarith [hc.1])⟩
  refine ⟨hXW, Z.restrict W hZW, T', slabMap 0 c ∘ G 1 ∘ ε, R,
    h'.of_figure (ε := G 1 ∘ ε) ?_ (slabMap_injective hc01.1) ?_ hcube' hT'', fun i => ?_⟩
  · rw [slabMap_eq_surfaceHeightMap]
    exact (contMDiff_surfaceHeightMap (by fun_prop)).mdifferentiable (n := ∞) (by simp)
  · intro y hy
    rw [hKim] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨mem_univ _, (h.cube.2.2.2 x hx).2.1.1,
      (hlow _ (mem_image_of_mem ε hx)).2.trans hc.1.le⟩
  · obtain ⟨H, hH, hSH⟩ := exists_isStack_of_slabPart (S := S i) hc01.1 hc01.2
      (T₀ := (T' i).inclusion hWU) (T₁ := R) (T := S i) (hT' i) (hR' i)
      (S i).slabPart_figure.symm
    exact ⟨H, hH, Relation.EqvGen.trans _ _ _ (hiso i) hSH⟩

end RibbonGraphB.SurfaceDiagram

end
