/-
The coupons between little coupons read as coupons in the second colours.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.EdgeStep

/-!
# The step at the coupons

In the box of a coupon the graph after the step along the ribbons is a coupon between two rows of
little coupons, with the value of the coupon in the second colours times its scalar.

## Main results

* `StandardForms.SkeinBaseChange.map_middleGraph_eq`: the step at the coupons.
* `StandardForms.SkeinBaseChange.prod_smul_eq_of_tubeSystem`: the change of colours of coherent
  data with a system of tubes.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein RibbonSkein
open scoped ContDiff Manifold

universe v u w

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] {k : Type w} [CommRing k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {S : Shape (ColourPair C k)} {N : Set (ℝ × ℝ × ℝ)} {hS : IsCoherent S}
  {Q : TubeSystem S N}

variable (S) in
/-- The letters of the legs of a base. -/
abbrev letters (c : Fin S.graph.coupons) (top : Bool) : List (ColourPair C k × Bool) :=
  (S.graph.legs c top).map (legLetter S top)

/-- The little squares of a tube near its lower face are those of the box below it. -/
theorem tube_square_low (c : Fin S.graph.coupons) (i : Fin (S.graph.legs c true).length)
    (q : unitSquare) :
    Q.tube ((S.graph.legs c true).get i).1 (squeeze false (squeeze false (square q))) =
      Q.box c (quarterSquare true (S.graph.legs c true).length i q) := by
  obtain ⟨⟨q1, q2⟩, ⟨h1, h1'⟩, h2, h2'⟩ := q
  dsimp only at h1 h1' h2 h2' ⊢
  have hη := Q.collar_pos
  rw [Q.lower c i]
  · refine congrArg _ ?_
    simp only [stripMap, quarterSquare, squeeze, square, level, Bool.false_eq_true, if_false,
      if_true]
    refine Prod.ext rfl (Prod.ext ?_ (by ring))
    rw [Q.prof_eq _ ⟨by linarith, by linarith⟩]
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [squeeze, square, level, Bool.false_eq_true, if_false] <;> linarith
  · simp only [squeeze, square, level, Bool.false_eq_true, if_false]
    linarith

/-- The little squares of a tube near its upper face are those of the box above it. -/
theorem tube_square_high (c : Fin S.graph.coupons) (i : Fin (S.graph.legs c false).length)
    (q : unitSquare) :
    Q.tube ((S.graph.legs c false).get i).1 (squeeze true (squeeze true (square q))) =
      Q.box c (quarterSquare false (S.graph.legs c false).length i q) := by
  obtain ⟨⟨q1, q2⟩, ⟨h1, h1'⟩, h2, h2'⟩ := q
  dsimp only at h1 h1' h2 h2' ⊢
  have hη := Q.collar_pos
  rw [Q.upper c i]
  · refine congrArg _ ?_
    simp only [stripMap, quarterSquare, squeeze, square, level, Bool.false_eq_true, if_false,
      if_true]
    refine Prod.ext rfl (Prod.ext ?_ (by ring))
    rw [Q.prof_eq _ ⟨by linarith, by linarith⟩]
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [squeeze, square, level, if_true] <;> linarith
  · simp only [squeeze, square, level, if_true]
    linarith

/-- The colour of a coupon of the data in the second colours, between the rows of the changes. -/
theorem exists_rowMorphisms (c : Fin S.graph.coupons) :
    ∃ (f : RibbonDiagramB.obj (tgtRow ((letters S c false).map bwdChange)) ⟶
        RibbonDiagramB.obj (srcRow ((letters S c true).map fwdChange)))
      (g : RibbonDiagramB.obj (srcRow ((letters S c false).map bwdChange)) ⟶
        RibbonDiagramB.obj (tgtRow ((letters S c true).map fwdChange))),
      Arrow.mk f = (ColourPair.fst C k).mapArrow.obj (Arrow.mk (S.colouring.coupon c)) ∧
      Arrow.mk g = (ColourPair.snd C k).mapArrow.obj (Arrow.mk (S.colouring.coupon c)) ∧
      Arrow.mk f = Arrow.mk (legsMorphism S c).left ∧
      Arrow.mk g = Arrow.mk (legsMorphism S c).right := by
  have hA : Arrow.mk (legsMorphism S c) = Arrow.mk (S.colouring.coupon c) :=
    Assembly.arrow_mk_eqToHom _ _ _
  have hobj : ∀ (F : ColourPair C k ⥤ C), IsStrictOnObjects F → ∀ l : List (ColourPair C k × Bool),
      F.obj (RibbonDiagramB.obj (listRow l)) = RibbonDiagramB.obj (listRow (l.map (mapSigned F))) :=
    fun F hF l => by
      rw [obj_listRow, obj_listRow, hF.obj_tensorList, List.map_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun a _ => ?_)
      obtain ⟨P, s⟩ := a
      cases s
      exacts [hF.obj_dual P, rfl]
  have h₁ := fun l => (hobj _ ColourPair.isStrictOnObjects_fst l).symm
  have h₂ := fun l => (hobj _ ColourPair.isStrictOnObjects_snd l).symm
  refine ⟨eqToHom ((congrArg _ (rows_bwdChange (letters S c false)).2).trans (h₁ _)) ≫
      (legsMorphism S c).left ≫
      eqToHom ((congrArg _ (rows_fwdChange (letters S c true)).1).trans (h₁ _)).symm,
    eqToHom ((congrArg _ (rows_bwdChange (letters S c false)).1).trans (h₂ _)) ≫
      (legsMorphism S c).right ≫
      eqToHom ((congrArg _ (rows_fwdChange (letters S c true)).2).trans (h₂ _)).symm,
    ?_, ?_, Assembly.arrow_mk_eqToHom _ _ _, Assembly.arrow_mk_eqToHom _ _ _⟩
  all_goals
    rw [← hA]
    exact Assembly.arrow_mk_eqToHom _ _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M} [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {W : Type*} [AddCommGroup W] [Module k W] {f : InManifold C o → W}

/-- **The step at the coupons.** The graph after the step along the ribbons has the value of the
graph in the second colours times the product of the scalars of the coupons. -/
theorem map_middleGraph_eq (hθ : TensorCat.IsRibbon θ) (hf : IsRegionInvariant k θ univ f)
    (hψ : IsSpaceChart o ψ N) (hS : IsCoherent S) (Q : TubeSystem S N)
    (hsc : ∀ c, ColourPair.IsScaled (Arrow.mk (S.colouring.coupon c)))
    {T : InManifold (ColourPair C k) o}
    (hT : T.figure = RibbonGraphB.Figure.image I ψ (shapeFigure S)) {T' : InManifold C o}
    {G : RibbonGraphB.Figure C} (hG : IsMiddleFigure hS Q G)
    (hT' : T'.figure = RibbonGraphB.Figure.image I ψ G) :
    f T' = (∏ c, (Arrow.mk (S.colouring.coupon c)).hom.weight) •
      f (mapGraph ColourPair.isStrictOnObjects_snd T) := by
  classical
  choose φ φ' hφ hφ' hφl hφr using exists_rowMorphisms (S := S)
  set b := fun c => (letters S c false).map bwdChange with hb
  set t := fun c => (letters S c true).map fwdChange with ht
  have hP' : IsOuter Q.box (fun c => boundary (srcRow (b c)))
      (fun c => boundary (tgtRow (t c))) (axesShape (ColourPair.snd C k) hS Q) := by
    simp only [hb, ht, (rows_bwdChange _).1, (rows_fwdChange _).2]
    exact isOuter_axesShape
  have hPN : shapePoints (axesShape (ColourPair.snd C k) hS Q) ⊆ N := by
    rintro x (hx | hx)
    · obtain ⟨r, s, -, rfl⟩ := mem_iUnion.1 hx
      exact Q.range_tube r (mem_range_self _)
    · obtain ⟨c, -⟩ := mem_iUnion.1 hx
      exact c.elim0
  set D₁ : ∀ c, RibbonDiagramB C (srcRow (b c)) (tgtRow (t c)) := fun c =>
    stepExpr (b c) (t c) (φ c)
  set D₂ : ∀ c, RibbonDiagramB C (srcRow (b c)) (tgtRow (t c)) := fun c => standardCoupon (φ' c)
  obtain ⟨Φ, hΦ⟩ := hf.exists_multilinearMap (hψ := hψ) (hσ := Q.isBoxes_box)
    (hσN := Q.range_box) (hS := hP') (hN := hPN) hθ (subset_univ _) fun _ => subset_univ _
  have haxes := fst_figure_axesShape (F := ColourPair.snd C k) (straight_axisLetter hS Q)
  have haxes' : (shapeFigure (axesShape (ColourPair.snd C k) hS Q)).1 =
      mapPoint (ColourPair.snd C k) '' ⋃ r, tubePart Q r (Icc (1 / 4) (3 / 4)) := by
    rw [haxes]
    refine congrArg _ (Set.ext fun z => ?_)
    simp only [mem_iUnion, tubePart, mem_ofPred_eq, exists_and_left]
  have haxes₂ : (shapeFigure (axesShape (ColourPair.snd C k) hS Q)).2 = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨c, _⟩ => c.elim0
  have hcolumn : ∀ (F : ColourPair C k ⥤ C) c top,
      (boundary (listRow ((letters S c top).map (mapSigned F)))).column =
        mapPoint F '' (boundary (legsRow S c top)).column := fun F c top =>
    column_mapSigned F _
  have hD₁ : ∀ c, moveBy (Q.box c) '' (D₁ c).figure.1 =
      mapPoint (ColourPair.fst C k) '' boxPart Q c (Icc (1 / 6) (5 / 6)) ∪
        mapPoint (ColourPair.snd C k) '' boxPart Q c (Icc 0 (1 / 12) ∪ Icc (11 / 12) 1) :=
      fun c => by
    rw [← image_standard_eq c (Icc_subset_Icc (by norm_num) (by norm_num)),
      ← image_standard_eq c (union_subset (Icc_subset_Icc_right (by norm_num))
        (Icc_subset_Icc_left (by norm_num)))]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_figure_stepExpr_iff, (rows_bwdChange _).1, (rows_bwdChange _).2,
        (rows_fwdChange _).1, (rows_fwdChange _).2, couponMiddlePoints_mapSigned, hcolumn, hcolumn,
        hcolumn, hcolumn] at hw
      have key := mem_figure_standardCoupon_iff (legsMorphism S c)
      rcases hw with ⟨⟨v, hv, rfl⟩, h0, h1⟩ | ⟨⟨v, hv, rfl⟩, h0, h1⟩ | ⟨v, hv, rfl⟩ |
        ⟨⟨v, hv, rfl⟩, h0, h1⟩ | ⟨⟨v, hv, rfl⟩, h0, h1⟩
      · exact Or.inr ⟨_, ⟨v, ⟨(key v).2 (Or.inl ⟨hv, h0, h1.trans (by norm_num)⟩),
          Or.inl ⟨h0, h1⟩⟩, rfl⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨v, ⟨(key v).2 (Or.inl ⟨hv, le_trans (by norm_num) h0, h1⟩),
          h0, h1.trans (by norm_num)⟩, rfl⟩, rfl⟩
      · obtain ⟨h0, h1⟩ := height_of_mem_couponMiddlePoints hv
        exact Or.inl ⟨_, ⟨v, ⟨(key v).2 (Or.inr (Or.inl hv)),
          le_trans (by norm_num) h0, h1.trans (by norm_num)⟩, rfl⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨v, ⟨(key v).2 (Or.inr (Or.inr ⟨hv, h0, h1.trans (by norm_num)⟩)),
          le_trans (by norm_num) h0, h1⟩, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨v, ⟨(key v).2 (Or.inr (Or.inr ⟨hv, le_trans (by norm_num) h0, h1⟩)),
          Or.inr ⟨h0, h1⟩⟩, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨v, ⟨hv, h0, h1⟩, rfl⟩, rfl⟩ | ⟨_, ⟨v, ⟨hv, hJ⟩, rfl⟩, rfl⟩)
      · refine ⟨mapPoint (ColourPair.fst C k) v, ?_, rfl⟩
        rw [mem_figure_stepExpr_iff, (rows_bwdChange _).1, (rows_bwdChange _).2,
          (rows_fwdChange _).1, (rows_fwdChange _).2, couponMiddlePoints_mapSigned, hcolumn,
          hcolumn, hcolumn, hcolumn]
        rcases (mem_figure_standardCoupon_iff _ v).1 hv with ⟨h, -, g1⟩ | h | ⟨h, g0, -⟩
        exacts [Or.inr (Or.inl ⟨⟨v, h, rfl⟩, h0, g1⟩), Or.inr (Or.inr (Or.inl ⟨v, h, rfl⟩)),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨v, h, rfl⟩, g0, h1⟩)))]
      · refine ⟨mapPoint (ColourPair.snd C k) v, ?_, rfl⟩
        rw [mem_figure_stepExpr_iff, (rows_bwdChange _).1, (rows_bwdChange _).2,
          (rows_fwdChange _).1, (rows_fwdChange _).2, couponMiddlePoints_mapSigned, hcolumn,
          hcolumn, hcolumn, hcolumn]
        rcases (mem_figure_standardCoupon_iff _ v).1 hv with ⟨h, g0, g1⟩ | h | ⟨h, g0, g1⟩
        · rcases hJ with hJ | ⟨hJ, -⟩
          exacts [Or.inl ⟨⟨v, h, rfl⟩, hJ⟩, absurd g1 (by linarith)]
        · obtain ⟨g0, g1⟩ := height_of_mem_couponMiddlePoints h
          rcases hJ with ⟨-, hJ⟩ | ⟨hJ, -⟩ <;> exfalso <;> linarith
        · rcases hJ with ⟨-, hJ⟩ | hJ
          exacts [absurd g0 (by linarith), Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨v, h, rfl⟩, hJ⟩)))]
  have hT₁ : T' = boxGraph hψ Q.isBoxes_box Q.range_box hP' hPN D₁ := by
    refine InManifold.ext_figure ?_
    rw [hT', figure_boxGraph]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union,
        RibbonGraphB.Figure.map]
      rw [hG.1]
      erw [iUnion_congr hD₁]
      rw [iUnion_union_distrib,
        ← image_iUnion, ← image_iUnion, haxes', left_parts_eq hS, right_parts_eq hS,
        image_union, union_left_comm]
    · simp only [Prod.snd_sup, Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union,
        RibbonGraphB.Figure.map]
      rw [hG.2, haxes₂, empty_union]
      simp only [D₁, figure_stepExpr_snd, image_union, image_singleton, ← range_comp,
        iUnion_union_distrib]
      refine Set.ext fun w => ?_
      simp only [mem_union, mem_range, mem_iUnion, mem_singleton_iff, mem_insert_iff,
        Function.comp_def]
      constructor
      · rintro (⟨c, rfl⟩ | ⟨r, rfl | rfl⟩)
        · refine Or.inl (Or.inr ⟨c, Prod.ext (funext fun q => Q.plaque_eq c q q.2) (hφ c).symm⟩)
        · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (topEnd_spec hS r).1
          refine Or.inr ⟨topCoupon hS r, ⟨i, by simp [t]⟩, Prod.ext (funext fun q => ?_) ?_⟩
          · have := tube_square_low (Q := Q) (topCoupon hS r) i q
            rw [hi] at this
            simpa [t] using this.symm
          · simp only [t, List.get_eq_getElem]
            erw [List.getElem_map, List.getElem_map]
            change Arrow.mk (letterFwd (legLetter S true ((S.graph.legs _ true)[i.1]))) = _
            rw [show (S.graph.legs _ true)[i.1] = _ from hi]
            rfl
        · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (topEnd_spec hS r).2
          refine Or.inl (Or.inl ⟨bottomCoupon hS r, ⟨i, by simp [b]⟩,
            Prod.ext (funext fun q => ?_) ?_⟩)
          · have := tube_square_high (Q := Q) (bottomCoupon hS r) i q
            rw [hi] at this
            simpa [b] using this.symm
          · simp only [b, List.get_eq_getElem]
            erw [List.getElem_map, List.getElem_map]
            change Arrow.mk (letterBwd (legLetter S false ((S.graph.legs _ false)[i.1]))) = _
            rw [show (S.graph.legs _ false)[i.1] = _ from hi,
              legLetter_eq hS (topEnd_spec hS r).2]
      · rintro ((⟨c, i, rfl⟩ | ⟨c, rfl⟩) | ⟨c, i, rfl⟩)
        · have hi : i.1 < (S.graph.legs c false).length := by simpa [b] using i.2
          refine Or.inr ⟨((S.graph.legs c false).get ⟨i, hi⟩).1, Or.inr (Prod.ext
            (funext fun q => ?_) ?_)⟩
          · simpa [b] using (tube_square_high (Q := Q) c ⟨i, hi⟩ q).symm
          · simp only [b, List.get_eq_getElem]
            erw [List.getElem_map, List.getElem_map]
            change Arrow.mk (letterBwd (legLetter S false ((S.graph.legs c false)[i.1]))) = _
            rw [legLetter_eq hS (r := ((S.graph.legs c false)[i.1]).1)
              (e := ((S.graph.legs c false)[i.1]).2) (List.getElem_mem hi)]
        · exact Or.inl ⟨c, Prod.ext (funext fun q => (Q.plaque_eq c q q.2)) (hφ c).symm⟩
        · have hi : i.1 < (S.graph.legs c true).length := by simpa [t] using i.2
          refine Or.inr ⟨((S.graph.legs c true).get ⟨i, hi⟩).1, Or.inl (Prod.ext
            (funext fun q => ?_) ?_)⟩
          · simpa [t] using (tube_square_low (Q := Q) c ⟨i, hi⟩ q).symm
          · simp only [t, List.get_eq_getElem]
            erw [List.getElem_map, List.getElem_map]
            change Arrow.mk (letterFwd (legLetter S true ((S.graph.legs c true)[i.1]))) = _
            rw [legLetter_eq hS (r := ((S.graph.legs c true)[i.1]).1)
              (e := ((S.graph.legs c true)[i.1]).2) (List.getElem_mem hi)]
  have hT₂ : mapGraph ColourPair.isStrictOnObjects_snd T =
      boxGraph hψ Q.isBoxes_box Q.range_box hP' hPN D₂ := by
    refine InManifold.ext_figure ?_
    rw [figure_mapGraph, hT, figure_boxGraph, mapFigure_image]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union,
        RibbonGraphB.Figure.map, mapSpaceFigure]
      have hD₂ : ∀ c, moveBy (Q.box c) '' (D₂ c).figure.1 =
          mapPoint (ColourPair.snd C k) '' boxPart Q c (Icc 0 1) := fun c => by
        rw [← image_standard_eq c Subset.rfl, image_image]
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [mem_figure_standardCoupon_iff, (rows_bwdChange _).1, (rows_fwdChange _).2,
            couponMiddlePoints_mapSigned, hcolumn, hcolumn] at hw
          have key := mem_figure_standardCoupon_iff (legsMorphism S c)
          rcases hw with ⟨⟨v, hv, rfl⟩, h0, h1⟩ | ⟨v, hv, rfl⟩ | ⟨⟨v, hv, rfl⟩, h0, h1⟩
          · exact ⟨v, ⟨(key v).2 (Or.inl ⟨hv, h0, h1⟩), h0, h1.trans (by norm_num)⟩, rfl⟩
          · obtain ⟨h0, h1⟩ := height_of_mem_couponMiddlePoints hv
            exact ⟨v, ⟨(key v).2 (Or.inr (Or.inl hv)), le_trans (by norm_num) h0,
              h1.trans (by norm_num)⟩, rfl⟩
          · exact ⟨v, ⟨(key v).2 (Or.inr (Or.inr ⟨hv, h0, h1⟩)), le_trans (by norm_num) h0, h1⟩,
              rfl⟩
        · rintro ⟨v, ⟨hv, -⟩, rfl⟩
          refine ⟨mapPoint (ColourPair.snd C k) v, ?_, rfl⟩
          rw [mem_figure_standardCoupon_iff, (rows_bwdChange _).1, (rows_fwdChange _).2,
            couponMiddlePoints_mapSigned, hcolumn, hcolumn]
          rcases (mem_figure_standardCoupon_iff _ v).1 hv with ⟨h, g⟩ | h | ⟨h, g⟩
          exacts [Or.inl ⟨⟨v, h, rfl⟩, g⟩, Or.inr (Or.inl ⟨v, h, rfl⟩),
            Or.inr (Or.inr ⟨⟨v, h, rfl⟩, g⟩)]
      erw [iUnion_congr hD₂]
      rw [← image_iUnion, haxes',
        ← image_union, ← parts_eq_univ hS]
      rfl
    · simp only [Prod.snd_sup, Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union,
        RibbonGraphB.Figure.map, mapSpaceFigure]
      rw [haxes₂, empty_union]
      simp only [D₂, srcRow, tgtRow, figure_standardCoupon_snd, image_singleton,
        iUnion_singleton_eq_range]
      change _ '' (range _) = _
      rw [← range_comp]
      exact congrArg range (funext fun c => Prod.ext (funext fun q => Q.plaque_eq c q q.2)
        (hφ' c).symm)
  rw [hT₁, hT₂, hΦ, hΦ, ← MultilinearMap.map_smul_univ]
  refine congrArg Φ (funext fun c => ?_)
  simp only [D₁, D₂, eval_stepExpr, eval_standardCoupon]
  have hA : Arrow.mk (legsMorphism S c) = Arrow.mk (S.colouring.coupon c) :=
    Assembly.arrow_mk_eqToHom _ _ _
  rw [← hA]
  exact changeMorphism_comp (hA ▸ hsc c) (hφl c) (hφr c)

/-- **Change of colours of coherent data with a system of tubes.** -/
theorem prod_smul_eq_of_tubeSystem (hθ : TensorCat.IsRibbon θ) (hf : IsRegionInvariant k θ univ f)
    (hψ : IsSpaceChart o ψ N) (hloose : S.IsLoose) (hN : shapePoints S ⊆ N) (hS : IsCoherent S)
    (Q : TubeSystem S N) (hsc : ∀ c, ColourPair.IsScaled (Arrow.mk (S.colouring.coupon c)))
    {T : InManifold (ColourPair C k) o}
    (hT : T.figure = RibbonGraphB.Figure.image I ψ (shapeFigure S)) :
    (∏ c, (Arrow.mk (S.colouring.coupon c)).right.scalar) •
        f (mapGraph ColourPair.isStrictOnObjects_fst T) =
      (∏ c, (Arrow.mk (S.colouring.coupon c)).hom.weight) •
        f (mapGraph ColourPair.isStrictOnObjects_snd T) := by
  obtain ⟨T', G, hG, hT', h⟩ := exists_middleGraph hθ hf hψ hloose hN hS Q hT
  rw [prod_scalar_eq hS, h, map_middleGraph_eq hθ hf hψ hS Q hsc hT hG hT']

end StandardForms.SkeinBaseChange

end
