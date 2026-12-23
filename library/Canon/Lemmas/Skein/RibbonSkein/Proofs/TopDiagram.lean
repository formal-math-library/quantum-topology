/-
The piece of a ribbon graph below the top of a cube as a diagram.
-/
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.Skein.RibbonSkein.Proofs.CubeIsotopy
import Canon.Lemmas.Skein.RibbonSkein.Proofs.GraphCubeChart
import Canon.Lemmas.Skein.RibbonSkein.Proofs.TopContent

/-!
# Ribbon graphs that enter a cube through its top

Let a ribbon graph meet an oriented coordinate cube, near the top, in the vertical ribbons over a
boundary, and let it miss the sides and the bottom. An isotopy in the cube makes its piece below a
height near the top a diagram from nothing to this boundary.

## Main results

* `RibbonSkein.exists_topDiagram`: the isotopic graph and its diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Removal LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonSkein

variable {s : ℝ}

/-- The slab at the top of a lowered cube is the part of the cube above the height `s`. -/
theorem image_lowerTop_topSlab (h0 : 0 < s) :
    lowerTop ((1 + s) / 2) '' topSlab ((1 - s) / (1 + s)) =
      {x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 | s ≤ x.2.2} := by
  have h2 : 0 < 1 + s := by linarith
  have e : {t | (1 + s) / 2 * t ∈ Icc s 1} =
      Icc (1 - (1 - s) / (1 + s)) (1 + (1 - s) / (1 + s)) := by
    ext t
    have e1 : 1 - (1 - s) / (1 + s) = 2 * s / (1 + s) := by field_simp; ring
    have e2 : 1 + (1 - s) / (1 + s) = 2 / (1 + s) := by field_simp; ring
    rw [e1, e2, mem_Icc, div_le_iff₀ h2, le_div_iff₀ h2]
    change s ≤ (1 + s) / 2 * t ∧ (1 + s) / 2 * t ≤ 1 ↔ _
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  rw [topSlab, ← e, image_lowerTop (by linarith)]
  ext x
  rw [mem_sep_iff, mem_Icc_space_iff]
  exact ⟨fun ⟨h3, h4, h5⟩ => ⟨⟨h3, h4, h0.le.trans h5.1, h5.2⟩, h5.1⟩,
    fun ⟨⟨h3, h4, h5⟩, h6⟩ => ⟨h3, h4, h6, h5.2⟩⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Shape C}
  {A : Boundary C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ β : ℝ × ℝ × ℝ → M}
  {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N O : Set (ℝ × ℝ × ℝ)}

/-- **A graph in a chart, moved by a supported family.** An ambient isotopy supported in the image
of `O` carries it to the graph of the moved data. -/
theorem exists_isAmbientIsotopy_movedFamily [T2Space M] [FiniteDimensional ℝ E]
    (hψ : IsSpaceChart o ψ N) (hS : S.IsLoose) (hN : shapePoints S ⊆ N) {T : InManifold C o}
    (hT : T.figure = Figure.image I ψ (shapeFigure S)) {R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hR : Manifold.IsSupportedFamily O R) (hOo : IsOpen O) (hO : O ⊆ N) :
    ∃ (Φ : ℝ → M → M) (T' : InManifold C o), EmbeddedRibbonGraph.IsAmbientIsotopy Φ T T' ∧
      (∀ t, ∀ x ∉ ψ '' O, Φ t x = x) ∧
      T'.figure = Figure.image I ψ (shapeFigure (S.move (R 1))) := by
  obtain ⟨Φ, ⟨φ, h1, -, hor, h0, hone, K, -, hKO, hfix⟩, hΦ⟩ := hR.exists_isPush spaceOrientation
    hOo (hψ.contMDiffOn.mono hO) (fun z hz => hψ.preservesAt z (hO hz)) (hψ.injOn.mono hO)
  have hfix' : ∀ t, ∀ x ∉ ψ '' O, φ t x = x := fun t x hx => hfix t x fun h => hx (hKO h)
  refine ⟨fun t => φ t, _, EmbeddedRibbonGraph.isAmbientIsotopy_mapDiffeomorph h1 h0
    (fun t => ⟨φ t, rfl⟩) (φ 1) (hor 1) rfl T, hfix', ?_⟩
  rw [InManifold.mapDiffeomorph_figure_eq_image hT]
  refine (image_shapeFigure_move_eq hS
    (fun p hp => hψ.mdifferentiableAt ((hR.mono hO).mapsTo 1 (hN hp)))
    (fun p _ => (hR.contDiff 1).differentiable (by simp) p) fun p hp => ?_).symm
  filter_upwards [hψ.isOpen.mem_nhds (hN hp)] with x hx
  by_cases hxO : x ∈ O
  · exact ((hone _).trans (hΦ x hxO)).symm
  · rw [comp_apply, comp_apply, hR.eq_of_notMem 1 hxO, hfix' 1 _ fun ⟨y, hy, e⟩ =>
      hxO (hψ.injOn (hO hy) hx e ▸ hy)]

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M] in
/-- The part in a set of the image of a figure is the image of a part of the figure. -/
theorem part_image (F : Figure C) (K : Set M) :
    ManifoldFigure.part (Figure.image I ψ F) K =
      Figure.image I ψ ({z ∈ F.1 | ψ z.1 ∈ K}, {w ∈ F.2 | ∃ q, ψ (w.1 q) ∈ K}) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨z, hz, rfl⟩, hK⟩
    exact ⟨z, ⟨hz, hK⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hK⟩
  · rintro ⟨⟨w₀, hw₀, hc, hs⟩, x, hx, hxK⟩
    obtain ⟨q, rfl⟩ := hs.range_eq.subset hx
    exact ⟨w₀, ⟨hw₀, q, hxK⟩, hc, hs⟩
  · rintro ⟨w₀, ⟨hw₀, q, hq⟩, hc, hs⟩
    exact ⟨⟨w₀, hw₀, hc, hs⟩, _, hs.range_eq.superset (mem_range_self q), hq⟩

/-- **Data that are a column above a height** of an embedded cube enter the lowered cube along
vertical lines. -/
theorem isTopStraight_of_part_eq (hψ : IsSpaceChart o ψ N) (hτ : IsPositiveMap τ univ)
    (hτN : ∀ x, τ x ∈ N) (hτβ : ∀ᶠ x in 𝓝ˢ (Icc 0 1), ψ (τ x) = β x) (hS : S.IsLoose)
    (hSN : shapePoints S ⊆ N) (h0 : 0 < s) (h1 : s < 1)
    (hcol : ManifoldFigure.part (Figure.image I ψ (shapeFigure S))
      (β '' {x ∈ Icc 0 1 | s ≤ x.2.2}) =
        Figure.image I β ({z ∈ A.column | z.1 ∈ Icc 0 1 ∧ s ≤ z.1.2.2}, ∅))
    (hside : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, τ x ∈ shapePoints S →
      x.1 ∈ Ioo (0 : ℝ) 1 ∧ x.2.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x.2.2) :
    IsTopStraight (fun x => τ (lowerTop ((1 + s) / 2) x)) A ((1 - s) / (1 + s)) S := by
  have hs : 0 < 1 + s := by linarith
  have hs2 : 0 < (1 + s) / 2 := half_pos hs
  have hτs : ContDiff ℝ ∞ τ := contDiffOn_univ.1 hτ.contDiffOn
  have hτi : Function.Injective τ := injOn_univ.1 hτ.injOn
  have htop : ∀ {p}, p ∈ (fun x => τ (lowerTop ((1 + s) / 2) x)) '' topSlab ((1 - s) / (1 + s)) →
      ∃ y ∈ {x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 | s ≤ x.2.2}, τ y = p := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, image_lowerTop_topSlab h0 ▸ mem_image_of_mem _ hx, rfl⟩
  have hβ : ∀ y ∈ {x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 | s ≤ x.2.2},
      ψ (τ y) ∈ β '' {x ∈ Icc 0 1 | s ≤ x.2.2} := fun y hy =>
    ⟨y, hy, (hτβ.self_of_nhdsSet y hy.1).symm⟩
  have hG := image_eq_image_map_of_mem hψ hτs hτN hτβ
    (F := (({z ∈ A.column | z.1 ∈ Icc 0 1 ∧ s ≤ z.1.2.2}, ∅) : Figure C)) (fun z hz => hz.2.1)
    fun w hw => absurd hw (notMem_empty w)
  refine ⟨hτ.comp_univ (isPositiveMap_lowerTop hs2), hS, div_pos (by linarith) hs,
    (div_lt_one hs).2 (by linarith), fun c q hq hm => ?_, fun z hz => ?_, fun x hx hm => ?_⟩
  · obtain ⟨y, hy, hyq⟩ := htop hm
    obtain ⟨_, h, -⟩ := (Set.ext_iff.1 (congrArg Prod.snd hcol)
      (ψ ∘ unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c))).1
      ⟨⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩, ψ (S.plaque c q), ⟨⟨q, hq⟩, rfl⟩, hyq ▸ hβ y hy⟩
    exact h
  · obtain ⟨y, hy, hyz⟩ := htop hz
    have h2 := congrArg Prod.fst (map_column_heightMap A (hτs.differentiable (by simp))
      (by fun_prop) (deriv_lowerTop_pos hs2) univ)
    simp only [mem_univ, and_true] at h2
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (Set.ext_iff.1 h2 z).symm
    · obtain ⟨w, ⟨hw, hw'⟩, rfl⟩ := mem_of_image_mem hψ (by rintro _ ⟨w, -, rfl⟩; exact hτN _)
        (hSN (fst_mem_shapePoints h)) (hG ▸ (congrArg Prod.fst hcol).subset
          ⟨mem_image_of_mem _ h, mem_of_eq_of_mem (congrArg ψ hyz.symm) (hβ y hy)⟩)
      obtain ⟨x, -, hx⟩ := (image_lowerTop_topSlab h0).superset hw'
      exact ⟨w, ⟨hw, x, mem_univ _, hx⟩, rfl⟩
    · obtain ⟨w, ⟨hw, -⟩, rfl⟩ := h
      have hwG : w ∈ (({z ∈ A.column | z.1 ∈ Icc 0 1 ∧ s ≤ z.1.2.2}, ∅) : Figure C).1 :=
        ⟨hw, hτi hyz ▸ hy⟩
      exact mem_of_image_mem hψ (fun z hz => hSN (fst_mem_shapePoints hz)) (hτN _)
        ((congrArg Prod.fst hcol).superset (hG ▸ mem_image_of_mem _ ⟨w, hwG, rfl⟩)).1
  · obtain ⟨h2, h3, h4⟩ := hside _ (mapsTo_lowerTop hs2 (by linarith) hx) hm
    exact ⟨h2, h3, (mul_pos_iff_of_pos_left (by linarith)).1 h4⟩

/-- A coupon of a ribbon graph is connected. -/
theorem isPreconnected_range_of_mem_figure {T : InManifold C o} {w : (unitSquare → M) × Arrow C}
    (hw : w ∈ T.figure.2) : IsPreconnected (range w.1) := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · rw [InManifold.void_figure] at hw
    exact absurd hw (notMem_empty w)
  rw [figure_graph_drawing] at hw
  obtain ⟨_, ⟨c, rfl⟩, -, hs⟩ := hw
  rw [hs.range_eq, range_comp, range_domRestrict]
  refine (isPreconnected_unitSquare.image _
    (P.diagram.isLoose_shape.plaque_contDiff c).continuous.continuousOn).image _
      (P.contMDiffOn_chart.continuousOn.mono ?_)
  rintro _ ⟨q, hq, rfl⟩
  exact P.support_subset_nhd (shapePoints_shape P.diagram ▸ plaque_mem_shapePoints c hq)

/-- **The piece below the top as a diagram.** Let the ribbon graph `T` consist, in an oriented cube
above the height `s`, of the vertical ribbons over the boundary `A`, and let it miss the sides and
the bottom of the cube. An ambient isotopy that is constant outside the lowered cube makes its piece
there a diagram from nothing to `A`. -/
theorem exists_topDiagram [T2Space M] (hβ : IsOrientedCube o β) {T : InManifold C o} (h0 : 0 < s)
    (h1 : s < 1) (hcol : ManifoldFigure.part T.figure (β '' {x ∈ Icc 0 1 | s ≤ x.2.2}) =
      Figure.image I β ({z ∈ A.column | z.1 ∈ Icc 0 1 ∧ s ≤ z.1.2.2}, ∅))
    (hside : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β x ∈ T.support →
      x.1 ∈ Ioo (0 : ℝ) 1 ∧ x.2.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x.2.2) :
    ∃ (Φ : ℝ → M → M) (T' : InManifold C o) (P : Diagram (Boundary.empty : Boundary C) A),
      EmbeddedRibbonGraph.IsAmbientIsotopy Φ T T' ∧
      (∀ t, ∀ x ∉ (β ∘ lowerTop ((1 + s) / 2)) '' Icc 0 1, Φ t x = x) ∧
      ManifoldFigure.part T'.figure ((β ∘ lowerTop ((1 + s) / 2)) '' Icc 0 1) =
        Figure.image I (β ∘ lowerTop ((1 + s) / 2)) P.figure ∧
      ManifoldFigure.part T'.figure ((β ∘ lowerTop ((1 + s) / 2)) '' Icc 0 1)ᶜ =
        ManifoldFigure.part T.figure ((β ∘ lowerTop ((1 + s) / 2)) '' Icc 0 1)ᶜ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by
    rw [IsOrientedCube.finrank_eq hβ]
    norm_num)
  have := FiniteDimensional.complete ℝ E
  have hsq : ∀ w ∈ T.figure.2, ∀ q, w.1 q ∉ β '' {x ∈ Icc 0 1 | s ≤ x.2.2} := fun w hw q hq => by
    obtain ⟨_, h, -⟩ := (Set.ext_iff.1 (congrArg Prod.snd hcol) w).1
      ⟨hw, _, mem_range_self q, hq⟩
    exact h
  obtain ⟨ψ, N, hψ, hN⟩ := exists_isSpaceChart_cube T hβ fun w hw => by
    obtain ⟨O, hO, hcO⟩ := LatticeConjectures.Removal.exists_isSpaceChart_of_isOrientedCube hβ
    set W : Set (ℝ × ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 s)
    have hW : W ⊆ Icc 0 1 := fun p ⟨h2, h3, h4⟩ => mem_Icc_space_iff.2
      ⟨Ioo_subset_Icc_self h2, Ioo_subset_Icc_self h3, h4.1.le, h4.2.le.trans h1.le⟩
    have key : ∀ x ∈ range w.1, x ∈ β '' W ↔ x ∈ β '' Icc 0 1 := by
      rintro _ ⟨q, rfl⟩
      refine ⟨fun hq => image_mono hW hq, ?_⟩
      rintro ⟨p, hp, hpq⟩
      obtain ⟨h2, h3, h4⟩ := hside p hp (by
        rw [InManifold.support_eq_figure, hpq]
        exact .inr (mem_biUnion hw (mem_range_self q)))
      exact ⟨p, ⟨h2, h3, h4, not_le.1 fun h5 => hsq w hw q ⟨p, ⟨hp, h5⟩, hpq⟩⟩, hpq⟩
    refine or_iff_not_imp_right.2 fun hd x hx => ?_
    obtain ⟨y, hy, hyβ⟩ := not_disjoint_iff.1 hd
    exact (key x hx).1 ((mem_iff_mem_of_isPreconnected (isPreconnected_range_of_mem_figure hw)
      (hO.mono (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)) (hW.trans hcO)).inverse.1
      (isCompact_Icc.image hβ.1.continuous).isClosed key hy hx).1 ((key y hy).2 hyβ))
  obtain ⟨τ, hτ, hinj, hdet, hτN, hτβ⟩ := exists_chartCube hψ hβ (subset_union_right.trans hN)
  obtain ⟨S, hS, hSN, hTS⟩ := exists_shape_of_support_subset hψ (subset_union_left.trans hN)
  have hτp : IsPositiveMap τ univ := ⟨hτ.contDiffOn, hinj.injOn, fun x _ => hdet x⟩
  set g := lowerTop ((1 + s) / 2) with hg
  have hgI : MapsTo g (Icc 0 1) (Icc 0 1) := mapsTo_lowerTop (by linarith) (by linarith)
  have hgc : Continuous g :=
    (contDiffOn_univ.1 (isPositiveMap_lowerTop (by linarith)).contDiffOn).continuous
  set φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => τ (g x) with hφ
  have htop : IsTopStraight φ A ((1 - s) / (1 + s)) S :=
    isTopStraight_of_part_eq hψ hτp hτN hτβ hS hSN h0 h1 (hTS ▸ hcol) fun x hx hxS =>
      hside x hx (by
        rw [support_of_figure_eq hTS, ← hτβ.self_of_nhdsSet x hx]
        exact mem_image_of_mem ψ hxS)
  obtain ⟨R, hR, htop', P, hP⟩ := htop.exists_movedDiagram
  have hO : φ '' belowTop ((1 - s) / (1 + s)) ⊆ N := by
    rintro _ ⟨x, -, rfl⟩
    exact hτN _
  obtain ⟨Φ, T', hT', hfix, hTR⟩ := exists_isAmbientIsotopy_movedFamily hψ hS hSN hTS hR
    (htop.box.isOpen_image isOpen_univ (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
      (subset_univ _)) hO
  have hev : ∀ᶠ x in 𝓝ˢ (Icc 0 1), ψ (φ x) = (β ∘ g) x :=
    (hgc.tendsto_nhdsSet hgI).eventually hτβ
  have hK : ∀ p ∈ N, ψ p ∈ (β ∘ g) '' Icc 0 1 ↔ p ∈ φ '' Icc 0 1 := fun p hp =>
    ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, hψ.injOn (hτN _) hp ((hev.self_of_nhdsSet x hx).trans e)⟩,
      fun ⟨x, hx, e⟩ => ⟨x, hx, (hev.self_of_nhdsSet x hx).symm.trans (congrArg ψ e)⟩⟩
  have hSN' : shapePoints (S.move (R 1)) ⊆ N := by
    rw [shapePoints_move]
    rintro _ ⟨x, hx, rfl⟩
    exact (hR.mono hO).mapsTo 1 (hSN hx)
  have hpart : ∀ {S' : Shape C}, shapePoints S' ⊆ N →
      ManifoldFigure.part (Figure.image I ψ (shapeFigure S')) ((β ∘ g) '' Icc 0 1)ᶜ =
        Figure.image I ψ ({z ∈ (shapeFigure S').1 | z.1 ∉ φ '' Icc 0 1},
          {w ∈ (shapeFigure S').2 | ∃ q, w.1 q ∉ φ '' Icc 0 1}) := by
    intro S' hS'
    rw [part_image]
    refine congrArg _ (Prod.ext (Set.ext fun z => and_congr_right fun hz =>
      not_congr (hK _ (hS' (fst_mem_shapePoints hz)))) (Set.ext fun w => and_congr_right ?_))
    rintro ⟨c, rfl⟩
    exact exists_congr fun q => not_congr (hK _ (hS' (plaque_mem_shapePoints c q.2)))
  refine ⟨Φ, T', P, hT', fun t x hx => hfix t x ?_, ?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact hx ((hK p (hO hp)).2 (htop.image_belowTop_subset hp))
  · rw [image_eq_image_map hψ (contDiffOn_univ.1 htop.box.contDiffOn) (fun x => hτN _) hev P, hP,
      hTR, part_image]
    refine congrArg _ (Prod.ext (Set.ext fun z => and_congr_right fun hz =>
      hK _ (hSN' (fst_mem_shapePoints hz))) (Set.ext fun w => and_congr_right ?_))
    rintro ⟨c, rfl⟩
    have h2 := fun q : unitSquare => hK _ (hSN' (plaque_mem_shapePoints c q.2))
    exact ⟨fun ⟨q, hq⟩ q' => htop'.image_belowTop_subset (htop'.plaque_mem q.2 q'.2 ((h2 q).1 hq)),
      fun h => ⟨⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩,
        (h2 _).2 (h _)⟩⟩
  · rw [hTR, hTS, hpart hSN', hpart hSN, htop.part_move hR]

end RibbonSkein
