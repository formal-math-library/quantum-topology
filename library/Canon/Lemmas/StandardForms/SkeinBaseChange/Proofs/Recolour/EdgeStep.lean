/-
The colours of the middles of all tubes changed by one relation in each tube.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.RecolourGraph
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Letters
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Positions

/-!
# The step along the ribbons

Data coloured by pairs are cut along their tubes. In the first colours a straight ribbon times the
scalar of its pair is a ribbon in the second colour between two little coupons.

## Main definitions

* `StandardForms.SkeinBaseChange.IsMiddleFigure`: the figure after the step.

## Main results

* `StandardForms.SkeinBaseChange.exists_middleGraph`: the step along the ribbons.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein RibbonSkein
open scoped ContDiff Manifold

universe v u w v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

section Mapped

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] {F : C ⥤ V}
  (hF : IsStrictOnObjects F) {ι : Type} {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {A B : ι → Boundary C} {A' B' : ι → Boundary V}

/-- Data outside boxes in carried colours are data outside the boxes. -/
theorem isOuter_mapShape {S : Shape C} (h : IsOuter σ A B S)
    (hA : ∀ j, (A' j).pts = mapPt F '' (A j).pts) (hB : ∀ j, (B' j).pts = mapPt F '' (B j).pts) :
    IsOuter σ A' B' (mapShape hF S) where
  strand_contDiff := h.strand_contDiff
  framing_contDiff := h.framing_contDiff
  plaque_contDiff := h.plaque_contDiff
  framing_independent := h.framing_independent
  plaque_immersion := h.plaque_immersion
  annular_periodic := h.annular_periodic
  strand_injective := h.strand_injective
  plaque_injective := h.plaque_injective
  strand_plaque := h.strand_plaque
  legs_attached := h.legs_attached
  free_end b hb := by
    obtain ⟨j, top, a, ha, h1, h2, h3⟩ := h.free_end b hb
    refine ⟨j, top, mapPt F a, ?_, congrArg F.obj h1, h2, h3⟩
    cases top
    exacts [(hA j).symm.subset (mem_image_of_mem _ ha), (hB j).symm.subset (mem_image_of_mem _ ha)]
  boundary_covered j top a ha := by
    have hpts : (if top then B' j else A' j).pts = mapPt F '' (if top then B j else A j).pts := by
      cases top
      exacts [hA j, hB j]
    rw [hpts] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    exact h.boundary_covered j top a ha
  strand_box := h.strand_box
  plaque_box := h.plaque_box

end Mapped

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] {k : Type w} [CommRing k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {S : Shape (ColourPair C k)} {N : Set (ℝ × ℝ × ℝ)}

/-- The figure after the step along the ribbons: the first colours outside the middles of the
tubes, the second inside, the squares of the data and two little squares in each tube. -/
def IsMiddleFigure (hS : IsCoherent S) (Q : TubeSystem S N) (G : RibbonGraphB.Figure C) : Prop :=
  G.1 = mapPoint (ColourPair.fst C k) '' {z ∈ (shapeFigure S).1 |
      ∀ r, z ∉ tubePart Q r (Ioo (1 / 12) (11 / 12))} ∪
    mapPoint (ColourPair.snd C k) '' ⋃ r, tubePart Q r (Icc (1 / 6) (5 / 6)) ∧
  G.2 = (range fun c => (unitSquare.domRestrict (S.plaque c),
      (ColourPair.fst C k).mapArrow.obj (Arrow.mk (S.colouring.coupon c)))) ∪
    ⋃ r, {(fun q : unitSquare => Q.tube r (squeeze false (squeeze false (square q))),
        Arrow.mk (letterFwd (axisLetter hS r))),
      (fun q : unitSquare => Q.tube r (squeeze true (squeeze true (square q))),
        Arrow.mk (letterBwd (axisLetter hS r)))}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M} [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {W : Type*} [AddCommGroup W] [Module k W] {f : InManifold C o → W}

/-- **The step along the ribbons.** The product of the scalars of the ribbons times the value of
the graph in the first colours is the value of the graph after the step. -/
theorem exists_middleGraph (hθ : TensorCat.IsRibbon θ) (hf : IsRegionInvariant k θ univ f)
    (hψ : IsSpaceChart o ψ N) (hloose : S.IsLoose) (hN : shapePoints S ⊆ N) (hS : IsCoherent S)
    (Q : TubeSystem S N) {T : InManifold (ColourPair C k) o}
    (hT : T.figure = RibbonGraphB.Figure.image I ψ (shapeFigure S)) :
    ∃ (T' : InManifold C o) (G : RibbonGraphB.Figure C), IsMiddleFigure hS Q G ∧
      T'.figure = RibbonGraphB.Figure.image I ψ G ∧
      (∏ r, (S.colouring.ribbon r).scalar) • f (mapGraph ColourPair.isStrictOnObjects_fst T) =
        f T' := by
  classical
  have hη := Q.collar_pos
  have hstr := straight_axisLetter hS Q
  obtain ⟨P, hP, hPfig⟩ := exists_cut (A := fun r => boundary (.of (axisLetter hS r)))
    Q.isBoxes_tube hη Q.injOn_tube Q.disjoint_tube hloose hstr
  have hsplit := shapeFigure_eq_sup_cylinders hη.le Q.injOn_tube hstr hPfig
  set X : Fin S.graph.ribbons → FreeMonoidalCategory (C × Bool) :=
    fun r => .of (leftLetter (axisLetter hS r)) with hX
  set P₁ : Shape C := mapShape ColourPair.isStrictOnObjects_fst P with hP₁def
  have hpts : ∀ r, (boundary (X r)).pts =
      mapPt (ColourPair.fst C k) '' (boundary (.of (axisLetter hS r))).pts := fun r =>
    pts_boundary_mapRow (ColourPair.fst C k) (.of (axisLetter hS r))
  have hP₁ : IsOuter Q.tube (fun r => boundary (X r)) (fun r => boundary (X r)) P₁ :=
    isOuter_mapShape _ hP hpts hpts
  have hPN : shapePoints P₁ ⊆ N := by
    rw [shapePoints_mapShape, shapePoints_eq_figure, hPfig]
    refine Subset.trans ?_ ((shapePoints_eq_figure S).symm.subset.trans hN)
    exact union_subset_union_left _ (image_mono (sep_subset _ _))
  set D₀ : ∀ r, RibbonDiagramB C (X r) (X r) := fun r => RibbonDiagramB.id (X r)
  set D₁ : ∀ r, RibbonDiagramB C (X r) (X r) := fun r =>
    changePair (letterFwd (axisLetter hS r)) (letterBwd (axisLetter hS r))
  obtain ⟨Φ, hΦ⟩ := hf.exists_multilinearMap (hψ := hψ) (hσ := Q.isBoxes_tube)
    (hσN := Q.range_tube) (hS := hP₁) (hN := hPN) hθ (subset_univ _) fun _ => subset_univ _
  refine ⟨boxGraph hψ Q.isBoxes_tube Q.range_tube hP₁ hPN D₁, _, ⟨?_, ?_⟩,
    figure_boxGraph D₁, ?_⟩
  · simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, RibbonGraphB.Figure.map]
    have hmid : ∀ r, (fun z => (Q.tube r z.1, fderiv ℝ (Q.tube r) z.1 z.2.1,
        fderiv ℝ (Q.tube r) z.1 z.2.2.1, z.2.2.2)) '' (D₁ r).figure.1 =
        mapPoint (ColourPair.fst C k) '' tubePart Q r (Icc 0 (1 / 12) ∪ Icc (11 / 12) 1) ∪
          mapPoint (ColourPair.snd C k) '' tubePart Q r (Icc (1 / 6) (5 / 6)) := fun r => by
      rw [← image_column_eq hS r (union_subset (Icc_subset_Icc_right (by norm_num))
          (Icc_subset_Icc_left (by norm_num))),
        ← image_column_eq hS r (Icc_subset_Icc (by norm_num) (by norm_num))]
      ext z
      have hcol : ∀ {F : ColourPair C k ⥤ C}, (boundary
          (FreeMonoidalCategory.of (mapSigned F (axisLetter hS r)))).column =
            mapPoint F '' (boundary (.of (axisLetter hS r))).column := fun {F} =>
        column_mapSigned F [axisLetter hS r]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases (mem_figure_changePair_iff _ _ w).1 hw with ⟨h, ht⟩ | ⟨h, ht⟩ <;>
          rw [hcol] at h <;> obtain ⟨v, hv, rfl⟩ := h
        exacts [Or.inl ⟨_, ⟨v, ⟨hv, ht⟩, rfl⟩, rfl⟩, Or.inr ⟨_, ⟨v, ⟨hv, ht⟩, rfl⟩, rfl⟩]
      · rintro (⟨_, ⟨v, ⟨hv, ht⟩, rfl⟩, rfl⟩ | ⟨_, ⟨v, ⟨hv, ht⟩, rfl⟩, rfl⟩)
        · exact ⟨mapPoint (ColourPair.fst C k) v, (mem_figure_changePair_iff _ _ _).2
            (Or.inl ⟨hcol.symm.subset ⟨v, hv, rfl⟩, ht⟩), rfl⟩
        · exact ⟨mapPoint (ColourPair.snd C k) v, (mem_figure_changePair_iff _ _ _).2
            (Or.inr ⟨hcol.symm.subset ⟨v, hv, rfl⟩, ht⟩), rfl⟩
    rw [iUnion_congr hmid, iUnion_union_distrib, ← union_assoc, ← image_iUnion, ← image_iUnion]
    refine congrArg (· ∪ _) ?_
    rw [show (shapeFigure P₁).1 = mapPoint (ColourPair.fst C k) '' (shapeFigure P).1 by
      rw [hP₁def, shapeFigure_mapShape]; rfl, ← image_union, hPfig]
    refine congrArg _ (Set.ext fun z => ?_)
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨hz, hout⟩ | ⟨r, hz, p, ⟨hp, hp3⟩, he⟩)
      · exact ⟨hz, fun r ⟨_, p, ⟨hp, hp3, hp4⟩, he⟩ => hout r ⟨p, ⟨hp.1, hp.2.1,
          by linarith, by linarith⟩, he⟩⟩
      · refine ⟨hz, fun r' ⟨_, p', ⟨hp', g0, g1⟩, he'⟩ => ?_⟩
        obtain rfl : r' = r := by
          by_contra hne
          exact Set.disjoint_left.1 (Q.disjoint_tube hne) ⟨p', hp', he'⟩ ⟨p, hp, he⟩
        obtain rfl := Q.injOn_tube r' hp hp' (he.trans he'.symm)
        rcases hp3 with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith
    · rintro ⟨hz, hout⟩
      by_cases h : ∀ r, z.1 ∉ Q.tube r '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
      · exact Or.inl ⟨hz, h⟩
      push Not at h
      obtain ⟨r, p, ⟨hp1, hp2, hp3, hp4⟩, he⟩ := h
      have hp : p ∈ collaredCube Q.collar := ⟨hp1, hp2, by linarith, by linarith⟩
      refine Or.inr ⟨r, hz, p, ⟨hp, ?_⟩, he⟩
      rcases le_or_gt p.2.2 (1 / 12) with h | h
      · exact Or.inl ⟨hp3.le, h⟩
      · exact Or.inr ⟨le_of_not_gt fun h' => hout r ⟨hz, p, ⟨hp, h, h'⟩, he⟩, hp4.le⟩
  · simp only [Prod.snd_sup, Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union, RibbonGraphB.Figure.map]
    refine congrArg₂ (· ∪ ·) ?_ (iUnion_congr fun r => ?_)
    · rw [hP₁def, shapeFigure_mapShape, mapSpaceFigure, hPfig]
      change _ '' (range _) = _
      rw [← range_comp]
      rfl
    · rw [figure_changePair_snd, image_pair]
      rfl
  · have h₀ : mapGraph ColourPair.isStrictOnObjects_fst T =
        boxGraph hψ Q.isBoxes_tube Q.range_tube hP₁ hPN D₀ := by
      refine InManifold.ext_figure ?_
      rw [figure_mapGraph, hT, figure_boxGraph, mapFigure_image, hsplit, mapSpaceFigure_sup,
        mapSpaceFigure_iSup, hP₁def, shapeFigure_mapShape]
      refine congrArg _ (congrArg₂ (· ⊔ ·) rfl (iSup_congr fun r => ?_))
      rw [mapSpaceFigure_map]
      exact congrArg _ (cylinder_of_pts _ (hpts r)).symm
    rw [h₀, hΦ, hΦ, ← MultilinearMap.map_smul_univ]
    refine congrArg Φ (funext fun r => ?_)
    simp only [D₀, D₁, eval_changePair, eval_id, letterFwd_comp_letterBwd]
    rfl

end StandardForms.SkeinBaseChange

end
