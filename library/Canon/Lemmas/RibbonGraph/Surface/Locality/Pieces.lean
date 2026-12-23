/-
The morphisms of slabs of diagrams compose, and reframed boundaries are joined by vertical
ribbons, for the locality of skein categories in Cooke, Excision of skein categories and
factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.FigureEq
import Canon.Lemmas.RibbonGraph.Surface.Locality.Cut
import Canon.Lemmas.RibbonGraph.Surface.Skein
import Canon.Lemmas.RibbonGraph.Surface.Verticals

/-!
# Morphisms of slabs

In the category of ribbon diagrams the morphisms of two consecutive slabs compose to the
morphism of their union. Two boundaries that differ by positive factors of the framings are
joined by a diagram of vertical ribbons, and the morphisms of two diagrams with one figure
commute with these.

## Main statements

* `RibbonGraphB.SurfaceRibbonCat.toHom_comp_of_slabPart`
* `RibbonGraphB.SurfaceRibbonCat.toHom_comp_eq_of_figure_eq`
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U W : Opens M}

/-- Boundaries with one cylinder are joined by a diagram with that figure. -/
theorem SurfaceBoundary.exists_figure_eq_cylinder (X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C)
    (h : X.cylinder = Y.cylinder) :
    ∃ R : SurfaceDiagram W X Y, R.figure = X.cylinder := by
  obtain ⟨R, hR⟩ := (SurfaceDiagram.verticals X).exists_reframe rfl h
  exact ⟨R, hR.trans (SurfaceDiagram.isVertical_verticals X)⟩

/-- The slab of a diagram below a cut close to the bottom is the cylinder of the bottom, and the
slab above a cut close to the top that of the top. -/
theorem SurfaceDiagram.exists_collar_slabPart {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (S : SurfaceDiagram U A B) :
    ∃ c ∈ Ioo (0 : ℝ) (1 / 2), S.IsCut c ∧ S.IsCut (1 - c) ∧
      A.IsSection S.figure c ∧ B.IsSection S.figure (1 - c) ∧
      S.figure.slabPart 0 c = A.cylinder ∧ S.figure.slabPart (1 - c) 1 = B.cylinder := by
  obtain ⟨δ, hδ, hδ2, hcol, hpl⟩ := S.exists_end_collar
  have h0 := (S.isCut_level false).eventually
  have h1 := (S.isCut_level true).eventually
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), (c < δ ∧ S.IsCut c) ∧ S.IsCut (1 - c) :=
    ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hδ)).and
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds (by simpa [level] using h0))).and
        (Filter.Eventually.filter_mono nhdsWithin_le_nhds
          ((continuous_const.sub continuous_id).tendsto' (0 : ℝ) (level true)
            (by simp [level]) |>.eventually h1))
  obtain ⟨c, ⟨⟨hcδ, hc0⟩, hc1⟩, hc⟩ := (hev.and self_mem_nhdsWithin).exists
  have hc' : (0 : ℝ) < c := hc
  have hsec : ∀ (top : Bool) (t : ℝ), |t - level top| ≤ δ → t ∈ Icc (0 : ℝ) 1 →
      (if top then B else A).IsSection S.figure t := by
    intro top t ht htI
    ext z
    rw [mem_ofPred_eq, SurfaceBoundary.mem_segments_iff _ (singleton_subset_iff.2 htI),
      mem_singleton_iff]
    exact and_congr_left fun hz => hcol top z (hz ▸ ht)
  have key : ∀ (top : Bool) (a b : ℝ), a < b → Icc a b ⊆ Icc (0 : ℝ) 1 →
      (∀ t ∈ Icc a b, |t - level top| ≤ δ) →
      S.figure.slabPart a b = (if top then B else A).cylinder := by
    intro top a b hab hI ht
    have hin : S.figure.inside ((univ : Set M) ×ˢ Icc a b) =
        (if top then B else A).segments (Icc a b) := by
      refine Prod.ext (Set.ext fun z => ?_) (Set.eq_empty_iff_forall_notMem.2 ?_)
      · rw [SurfaceBoundary.mem_segments_iff _ hI]
        exact ⟨fun h => ⟨(hcol top z (ht _ h.2.2)).1 h.1, h.2.2⟩,
          fun h => ⟨(hcol top z (ht _ h.2)).2 h.1, mem_univ _, h.2⟩⟩
      · rintro w ⟨hw, _, ⟨q, rfl⟩, -, hq⟩
        obtain ⟨h2, h3⟩ := hpl w hw q
        have := abs_le.1 (ht _ hq)
        cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] at this <;>
          linarith [this.1, this.2]
    have hpos : 0 < b - a := sub_pos.2 hab
    rw [SurfaceFigure.slabPart, hin]
    refine ((if top then B else A).segments_across_height (φ := fun t : ℝ => (t - a) / (b - a))
      (by fun_prop) fun t _ => by simp [div_eq_mul_inv, hab]).trans ?_
    rw [SurfaceBoundary.cylinder_eq_segments, ContinuousOn.image_Icc_of_monotoneOn hab.le
      (by fun_prop) (fun x _ y _ hxy => by gcongr)]
    simp [hpos.ne']
  refine ⟨c, ⟨hc', by linarith⟩, hc0, hc1, hsec false c ?_ ⟨hc'.le, by linarith⟩,
    hsec true (1 - c) ?_ ⟨by linarith, by linarith⟩, key false 0 c hc' ?_ ?_,
    key true (1 - c) 1 (by linarith) ?_ ?_⟩
  · simpa [level, abs_of_pos hc'] using hcδ.le
  · simpa [level, abs_of_pos hc'] using hcδ.le
  · exact Icc_subset_Icc le_rfl (by linarith)
  · intro t ht
    simpa [level, abs_of_nonneg ht.1] using ht.2.trans hcδ.le
  · exact Icc_subset_Icc (by linarith) le_rfl
  · intro t ht
    simp only [level, if_true]
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]

namespace SurfaceRibbonCat

variable (k : Type w) [CommRing k] [T2Space M]
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S : SurfaceDiagram U A B}
  {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C}

/-- **Consecutive slabs compose.** -/
theorem toHom_comp_of_slabPart {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {T₀ : SurfaceDiagram W X Y} {T₁ : SurfaceDiagram W Y Z} {T : SurfaceDiagram W X Z}
    (h₀ : T₀.figure = S.figure.slabPart a b) (h₁ : T₁.figure = S.figure.slabPart b c)
    (h : T.figure = S.figure.slabPart a c) : T₀.toHom k ≫ T₁.toHom k = T.toHom k := by
  obtain ⟨E, hE, hTE⟩ := SurfaceDiagram.exists_isStack_of_slabPart hab hbc h₀ h₁ h
  rw [toHom_comp_toHom k hE, toHom_eq_of_isomorphic k hTE.isomorphic]

/-- Vertical ribbons between reframed bottoms may be absorbed. -/
theorem toHom_cylinder_comp {X' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C}
    (R : SurfaceDiagram W X X') (hR : R.figure = X.cylinder) (T : SurfaceDiagram W X' Y)
    (T' : SurfaceDiagram W X Y) (h : T'.figure = T.figure) :
    R.toHom k ≫ T.toHom k = T'.toHom k := by
  obtain ⟨c, hc, hcut, -, hsec, -, hcyl, -⟩ := T.exists_collar_slabPart
  have hXX' : X'.cylinder = X.cylinder :=
    SurfaceBoundary.IsSection.cylinder_eq (T.isSection_level false)
      (h ▸ T'.isSection_level false)
  obtain ⟨Tc, hTc⟩ := T.exists_figure_eq_slabPart hcut (T.isCut_level true) hc.1.le
    (show c < level true by simp [level]; linarith [hc.2]) le_rfl
    (fun x hx _ => T.fst_mem_of_mem_support hx) hsec (T.isSection_level true)
  have hTc' : Tc.figure = T.figure.slabPart c 1 := hTc
  have e1 : R.toHom k ≫ Tc.toHom k = T'.toHom k :=
    toHom_comp_of_slabPart (S := T) k hc.1 (by linarith [hc.2]) (hR.trans (hXX'.symm.trans hcyl.symm))
      hTc' (h.trans T.slabPart_figure.symm)
  have e2 : Tc.toHom k = T.toHom k := by
    have := toHom_comp_of_slabPart (S := T) k hc.1 (by linarith [hc.2])
      (T₀ := SurfaceDiagram.verticals X')
      ((SurfaceDiagram.isVertical_verticals X').trans hcyl.symm) hTc' T.slabPart_figure.symm
    rwa [toHom_eq_id k (SurfaceDiagram.isVertical_verticals X'), Category.id_comp] at this
  rw [← e1, e2]

/-- Vertical ribbons between reframed tops may be absorbed. -/
theorem toHom_comp_cylinder {Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C}
    (T : SurfaceDiagram W X Y) (R : SurfaceDiagram W Y Y') (hR : R.figure = Y.cylinder)
    (T' : SurfaceDiagram W X Y') (h : T'.figure = T.figure) :
    T.toHom k ≫ R.toHom k = T'.toHom k := by
  obtain ⟨c, hc, -, hcut, -, hsec, -, hcyl⟩ := T.exists_collar_slabPart
  obtain ⟨Tc, hTc⟩ := T.exists_figure_eq_slabPart (T.isCut_level false) hcut le_rfl
    (show level false < 1 - c by simp [level]; linarith [hc.2]) (by linarith [hc.1])
    (fun x hx _ => T.fst_mem_of_mem_support hx) (T.isSection_level false) hsec
  have hTc' : Tc.figure = T.figure.slabPart 0 (1 - c) := hTc
  have e1 : Tc.toHom k ≫ R.toHom k = T'.toHom k :=
    toHom_comp_of_slabPart (S := T) k (by linarith [hc.2]) (by linarith [hc.1]) hTc'
      (hR.trans hcyl.symm) (h.trans T.slabPart_figure.symm)
  have e2 : Tc.toHom k = T.toHom k := by
    have := toHom_comp_of_slabPart (S := T) k (by linarith [hc.2]) (by linarith [hc.1]) hTc'
      (T₁ := SurfaceDiagram.verticals Y)
      ((SurfaceDiagram.isVertical_verticals Y).trans hcyl.symm) T.slabPart_figure.symm
    rwa [toHom_eq_id k (SurfaceDiagram.isVertical_verticals Y), Category.comp_id] at this
  rw [← e1, e2]

/-- **Diagrams with one figure commute with vertical ribbons** between their boundaries. -/
theorem toHom_comp_eq_of_figure_eq {X' Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C}
    (T : SurfaceDiagram W X Y) (T' : SurfaceDiagram W X' Y') (h : T'.figure = T.figure)
    (R : SurfaceDiagram W X X') (hR : R.figure = X.cylinder)
    (R' : SurfaceDiagram W Y Y') (hR' : R'.figure = Y.cylinder) :
    R.toHom k ≫ T'.toHom k = T.toHom k ≫ R'.toHom k := by
  have hY : Y.cylinder = Y'.cylinder :=
    SurfaceBoundary.IsSection.cylinder_eq (T.isSection_level true) (h ▸ T'.isSection_level true)
  obtain ⟨T'', hT''⟩ := T.exists_reframe rfl hY
  rw [toHom_cylinder_comp k R hR T' T'' (hT''.trans h.symm),
    toHom_comp_cylinder k T R' hR' T'' hT'']

end SurfaceRibbonCat

end RibbonGraphB

end
