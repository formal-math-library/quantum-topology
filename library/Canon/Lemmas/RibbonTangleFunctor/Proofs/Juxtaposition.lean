/-
Pictures of two ribbon tangles side by side.
-/
import Canon.Lemmas.Export.Skein.DeformedTensor
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonTangleFunctor.PictureMap
import Canon.Lemmas.RibbonTangleFunctor.ReadAs
import Canon.Lemmas.RibbonTangleFunctor.RowChart
import Canon.Models.TangleStacking.JuxtapositionTangle

/-!
# Ribbon tangles side by side

The juxtaposition `TangleStacking.juxt K K'` of two ribbon tangles consists of `K` and of `K'`,
shifted to the right of a wall. Charts of the slab for the two tangles are glued along the wall to a
chart for the juxtaposition, in which it has the picture of `K` next to that of `K'`.

## Main results

* `RibbonTangle.edgeFigure_juxt`: the edges of two tangles side by side.
* `RibbonTangle.exists_isChart_juxt`: charts for two tangles side by side.
* `IsReadAs.juxt`: two tangles side by side are read as a tensor product.
-/

open Set Topology RibbonGraphB TangleStacking CategoryTheory MonoidalCategory RibbonDiagramB
open scoped ContDiff

noncomputable section

universe v u

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor

namespace RibbonTangle

variable {V : Type u}

/-- A chart of a level for two rows side by side. -/
theorem IsLevelChart.tensor {l l' : List (V × Bool)} {A A' : Boundary V} {top : Bool}
    {u u' w : ℝ × ℝ → ℝ} (h : IsLevelChart l A top u) (h' : IsLevelChart l' A' top u')
    (hw : ∀ k : Fin l.length, ∀ᶠ z in 𝓝 (level top),
      w (edgeEnd k l[k].2, z) = u (edgeEnd k l[k].2, z) / 2)
    (hw' : ∀ k : Fin l'.length, ∀ᶠ z in 𝓝 (level top),
      w (edgeEnd k l'[k].2 + l.length, z) = (1 + u' (edgeEnd k l'[k].2, z)) / 2) :
    IsLevelChart (l ++ l') (A.tensor A') top w := by
  obtain ⟨y, hy, hu⟩ := h
  obtain ⟨y', hy', hu'⟩ := h'
  let e : Fin l.length ⊕ Fin l'.length ≃ Fin (l ++ l').length :=
    finSumFinEquiv.trans (finCongr List.length_append.symm)
  refine ⟨Sum.elim (fun k => y k / 2) (fun k => (1 + y' k) / 2) ∘ e.symm, ?_, fun k => ?_⟩
  · unfold IsReading at hy hy' ⊢
    show _ '' A.pts ∪ _ '' A'.pts = _
    rw [← e.surjective.range_comp, hy, hy', ← range_comp, ← range_comp, ← Sum.elim_range]
    congr 1
    ext1 (k | k) <;>
      simp [e, Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect] <;> ring
  · obtain ⟨k | k, rfl⟩ := e.surjective k
    · filter_upwards [hw k, hu k] with z h1 h2
      rw [h2] at h1
      simpa [e] using h1
    · filter_upwards [hw' k, hu' k] with z h1 h2
      have h3 : edgeEnd (l.length + k) l'[k].2 = edgeEnd k l'[k].2 + l.length := by
        simp only [edgeEnd, Nat.cast_add]
        ring
      rw [h2, ← h3] at h1
      simpa [e] using h1

/-- The ends of the edges at the bottom are points of the tangle. -/
theorem exists_toFun_bottom (T : RibbonTangle V) (k : Fin T.source.length) :
    ∃ x, ((T.toFun x).1, (T.toFun x).2.2) = (edgeEnd k T.source[k].2, level false) := by
  obtain ⟨⟨b, e⟩, hs⟩ := T.slot.surjective (.inl k)
  have h := T.slot_spec b e
  rw [hs] at h
  refine ⟨_, (congrArg (fun p : ℝ × ℝ × ℝ => (p.1, p.2.2)) (h.2 0)).trans ?_⟩
  simp only [h.1]
  cases e <;> simp [ribbonEnd, edgeEnd, outward, level] <;> ring

/-- The ends of the edges at the top are points of the tangle. -/
theorem exists_toFun_top (T : RibbonTangle V) (k : Fin T.target.length) :
    ∃ x, ((T.toFun x).1, (T.toFun x).2.2) = (edgeEnd k T.target[k].2, level true) := by
  obtain ⟨⟨b, e⟩, hs⟩ := T.slot.surjective (.inr k)
  have h := T.slot_spec b e
  rw [hs] at h
  refine ⟨_, (congrArg (fun p : ℝ × ℝ × ℝ => (p.1, p.2.2)) (h.2 0)).trans ?_⟩
  simp only [h.1]
  cases e <;> simp [ribbonEnd, edgeEnd, outward, level] <;> ring

variable (K K' : RibbonTangle V)

/-- The edges of two tangles side by side are those of the first and the shifted ones of the
second. -/
theorem edgeFigure_juxt : (juxt K K').edgeFigure =
    mapPoint (fun p => p) '' K.edgeFigure ∪ mapPoint (shiftPt K K') '' K'.edgeFigure := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [edgeFigure_eq_of_param (T' := juxt K K') (S := fun b => cond b K K')
    (G := fun b => cond b (fun p => p) (shiftPt K K')), ← iSup_eq_iUnion, iSup_bool_eq]
  · rfl
  · rintro (_ | _)
    exacts [(contDiff_shiftPt K K').differentiable (by simp), differentiable_fun_id]
  · rintro (_ | _) p
    · exact injective_fderiv_of_leftInverse ((contDiff_shiftPt K K').differentiable (by simp) _)
        ((contDiff_unshiftPt K K').differentiable (by simp) _) (unshiftPt_shiftPt K K')
    · simp [Function.Injective]
  · rintro (_ | _) (b | j)
    · exact ⟨.inl (Fin.natAdd _ b), fun t => t, by simp [juxt, juxtLabel], continuousOn_id,
        monotone_id.monotoneOn _, fun t ht s hs => ⟨⟨ht, hs⟩, (juxtFun_side₂ K K' (.inl _)).symm⟩⟩
    · exact ⟨.inr (Fin.natAdd _ j), fun t => t, by simp [juxt, juxtLabel], continuousOn_id,
        monotone_id.monotoneOn _, fun t ht s hs => ⟨⟨trivial, hs⟩,
          (juxtFun_side₂ K K' (.inr _)).symm⟩⟩
    · exact ⟨.inl (Fin.castAdd _ b), fun t => t, by simp [juxt, juxtLabel], continuousOn_id,
        monotone_id.monotoneOn _, fun t ht s hs => ⟨⟨ht, hs⟩, (juxtFun_side₁ K K' (.inl _)).symm⟩⟩
    · exact ⟨.inr (Fin.castAdd _ j), fun t => t, by simp [juxt, juxtLabel], continuousOn_id,
        monotone_id.monotoneOn _, fun t ht s hs => ⟨⟨trivial, hs⟩,
          (juxtFun_side₁ K K' (.inr _)).symm⟩⟩
  · rintro (b | j) t ht
    · induction b using Fin.addCases with
      | left b => exact ⟨true, .inl b, t, ht, 0, h0, (juxtFun_side₁ K K' (.inl _)).symm⟩
      | right b => exact ⟨false, .inl b, t, ht, 0, h0, (juxtFun_side₂ K K' (.inl _)).symm⟩
    · induction j using Fin.addCases with
      | left j => exact ⟨true, .inr j, t, ht, 0, h0, (juxtFun_side₁ K K' (.inr _)).symm⟩
      | right j => exact ⟨false, .inr j, t, ht, 0, h0, (juxtFun_side₂ K K' (.inr _)).symm⟩

/-- The wall between two tangles side by side is smooth. -/
theorem contDiff_juxtSep : ContDiff ℝ ∞ (juxtSep K K') := by
  have h := contDiff_cutoff (juxtWidth K K' / 2)
  exact (contDiff_const.sub (contDiff_const.mul h)).sub
    (contDiff_const.mul (h.comp (contDiff_const.sub contDiff_id)))

/-- Two tangles side by side keep a distance from the wall between them. -/
theorem exists_margin : ∃ η > (0 : ℝ),
    (∀ x, (K.toFun x).1 - juxtSep K K' (K.toFun x).2.2 < -η) ∧
    ∀ x, η < (K'.toFun x).1 + juxtShift K K' (K'.toFun x).2.2 - juxtSep K K' (K'.toFun x).2.2 := by
  have hs := (contDiff_juxtSep K K').continuous
  have hc := (contDiff_juxtShift K K').continuous
  obtain ⟨a, ha, h⟩ := isCompact_univ.exists_forall_le' (a := 0)
    (f := fun x => juxtSep K K' (K.toFun x).2.2 - (K.toFun x).1) (by fun_prop)
    fun x _ => sub_pos.2 (fst_lt_juxtSep K K' x)
  obtain ⟨b, hb, h'⟩ := isCompact_univ.exists_forall_le' (a := 0)
    (f := fun x => (K'.toFun x).1 + juxtShift K K' (K'.toFun x).2.2 -
      juxtSep K K' (K'.toFun x).2.2) (by fun_prop) fun x _ => sub_pos.2 (juxtSep_lt_shift K K' x)
  have hab := lt_min ha hb
  exact ⟨min a b / 2, half_pos hab, fun x => by linarith [h x trivial, min_le_left a b],
    fun x => by linarith [h' x trivial, min_le_right a b]⟩

variable {K K'} {A B A' B' : Boundary V} {u u' : ℝ × ℝ → ℝ}

/-- **Charts for two tangles side by side.** -/
theorem exists_isChart_juxt (hu : IsChart K.source K.target A B u)
    (hu' : IsChart K'.source K'.target A' B' u') :
    ∃ w, IsChart (juxt K K').source (juxt K K').target (A.tensor A') (B.tensor B') w ∧
      (∀ x, ∀ᶠ q in 𝓝 ((K.toFun x).1, (K.toFun x).2.2), w q = u q / 2) ∧
      ∀ x, ∀ᶠ q in 𝓝 ((K'.toFun x).1, (K'.toFun x).2.2),
        w (q.1 + juxtShift K K' q.2, q.2) = (1 + u' q) / 2 := by
  obtain ⟨η, hη, h1, h2⟩ := exists_margin K K'
  have hη' : -η < η := by linarith
  have hs := contDiff_juxtSep K K'
  have hc := contDiff_juxtShift K K'
  let w : ℝ × ℝ → ℝ := fun q => (1 - wall (juxtSep K K') (-η) η q) * (u q / 2) +
    wall (juxtSep K K') (-η) η q * ((1 + u' (q.1 - juxtShift K K' q.2, q.2)) / 2)
  have hl : ∀ x, ∀ᶠ q in 𝓝 ((K.toFun x).1, (K.toFun x).2.2), w q = u q / 2 := fun x => by
    have h3 : Continuous fun q : ℝ × ℝ => q.1 - juxtSep K K' q.2 := by fun_prop
    filter_upwards [h3.continuousAt.eventually_lt_const (h1 x)] with q hq
    simp [w, wall, smoothStep_of_le hη' hq.le]
  have hr : ∀ x, ∀ᶠ q in 𝓝 ((K'.toFun x).1, (K'.toFun x).2.2),
      w (q.1 + juxtShift K K' q.2, q.2) = (1 + u' q) / 2 := fun x => by
    have h3 : Continuous fun q : ℝ × ℝ => q.1 + juxtShift K K' q.2 - juxtSep K K' q.2 := by fun_prop
    filter_upwards [h3.continuousAt.eventually_const_lt (h2 x)] with q hq
    simp [w, wall, smoothStep_of_ge hη' hq.le]
  refine ⟨w, ⟨hu.beside (hu'.shift hc) (contDiff_wall hs _ _) (wall_mem _ _ _)
    (fderiv_wall_nonneg hs hη'), hu.bottom.tensor hu'.bottom (fun k => ?_) fun k => ?_,
    hu.top.tensor hu'.top (fun k => ?_) fun k => ?_⟩, hl, hr⟩
  · obtain ⟨x, hx⟩ := exists_toFun_bottom K k
    exact (Continuous.prodMk_right _).continuousAt.eventually (hx ▸ hl x)
  · obtain ⟨x, hx⟩ := exists_toFun_bottom K' k
    filter_upwards [(Continuous.prodMk_right _).continuousAt.eventually (hx ▸ hr x),
      gt_mem_nhds (show level false < juxtWidth K K' / 2 from half_pos (juxtWidth_pos K K'))]
      with z hz hz'
    rwa [juxtShift_of_le K K' hz'.le] at hz
  · obtain ⟨x, hx⟩ := exists_toFun_top K k
    exact (Continuous.prodMk_right _).continuousAt.eventually (hx ▸ hl x)
  · obtain ⟨x, hx⟩ := exists_toFun_top K' k
    filter_upwards [(Continuous.prodMk_right _).continuousAt.eventually (hx ▸ hr x),
      lt_mem_nhds (show 1 - juxtWidth K K' / 2 < level true from
        sub_lt_self _ (half_pos (juxtWidth_pos K K')))] with z hz hz'
    rwa [juxtShift_of_ge K K' hz'.le] at hz

variable (K K') in
/-- The differential of the shift of the second tangle. -/
theorem fderiv_shiftPt (p v : ℝ × ℝ × ℝ) : fderiv ℝ (shiftPt K K') p v =
    (v.1 + deriv (juxtShift K K') p.2.2 * v.2.2, v.2) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) _ p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p hasFDerivAt_snd
  have h2 := ((contDiff_juxtShift K K').differentiable (by simp) p.2.2).hasDerivAt.hasFDerivAt.comp
    p h1
  have h3 : HasFDerivAt (shiftPt K K') _ p :=
    HasFDerivAt.prodMk (hasFDerivAt_fst.add h2) hasFDerivAt_snd
  rw [h3.fderiv]
  simp [mul_comm]

variable {N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- A normal field of two tangles side by side is one of the first tangle. -/
theorem IsNormalField.left (h : (juxt K K').IsNormalField N) : K.IsNormalField N where
  contDiff := h.contDiff
  det_neg z hz := h.det_neg z (by
    rw [edgeFigure_juxt]
    exact .inl ⟨z, hz, by simp [mapPoint]⟩)
  levels := h.levels

variable (K K' N) in
/-- The vector field `N` next to the second of two tangles side by side, shifted back. -/
def shiftedField (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((N (shiftPt K K' p)).1 - deriv (juxtShift K K') p.2.2 * (N (shiftPt K K' p)).2.2,
    (N (shiftPt K K' p)).2)

/-- A normal field of two tangles side by side, shifted back, is one of the second tangle. -/
theorem IsNormalField.right (h : (juxt K K').IsNormalField N) :
    K'.IsNormalField (shiftedField K K' N) where
  contDiff := by
    have h1 : ContDiff ℝ ∞ fun p => N (shiftPt K K' p) := h.contDiff.comp (contDiff_shiftPt K K')
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => deriv (juxtShift K K') p.2.2 :=
      ((contDiff_infty_iff_deriv.1 (contDiff_juxtShift K K')).2).comp contDiff_snd.snd
    exact (h1.fst.sub (h2.mul h1.snd.snd)).prodMk h1.snd
  det_neg z hz := by
    have h1 := h.det_neg (mapPoint (shiftPt K K') z) (by
      rw [edgeFigure_juxt]
      exact .inr ⟨z, hz, rfl⟩)
    simp only [mapPoint, fderiv_shiftPt, det3, shiftedField] at h1 ⊢
    linarith
  levels := by
    obtain ⟨ε, hε, h1⟩ := h.levels
    refine ⟨ε, hε, fun p hp => ?_⟩
    simp [shiftedField, h1 (shiftPt K K' p) hp]

/-- The points of the edge figure are points of the tangle. -/
theorem exists_toFun_of_mem_edgeFigure {K : RibbonTangle V}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (hz : z ∈ K.edgeFigure) :
    ∃ x, z.1 = K.toFun x := by
  obtain ⟨c, t, ht, x, -, y, -, r, rfl⟩ := hz
  rw [K.edge_eq (K.mem_strip_of_mem ht ⟨le_rfl, zero_le_one⟩)]
  rcases c with b | j
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

end RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y X' Y' : FreeMonoidalCategory (V × Bool)} {K K' : RibbonTangle V} {E : RibbonDiagramB V X Y}
  {E' : RibbonDiagramB V X' Y'}

/-- **Two ribbon tangles side by side are read as a tensor product.** -/
theorem IsReadAs.juxt (h : IsReadAs K E) (h' : IsReadAs K' E') :
    IsReadAs (juxt K K') (E.tensor E') := by
  obtain ⟨D, F, hD, hF, hDF⟩ := h
  obtain ⟨D', F', hD', hF', hDF'⟩ := h'
  obtain ⟨u, -, hu, -⟩ := id hD
  obtain ⟨u', -, hu', -⟩ := id hD'
  obtain ⟨N, hN⟩ := (TangleStacking.juxt K K').exists_isNormalField
  obtain ⟨w, hw, h1, h2⟩ := exists_isChart_juxt hu hu'
  obtain ⟨G, hG⟩ := isDrawn (E.tensor E')
  refine ⟨(TangleStacking.juxt K K').diagram hw hN.isFramedStrands, G,
    ⟨w, N, hw, hN, figure_diagram hw hN⟩, hG, ?_⟩
  refine Export.isDeformableTo_of_isTensor
    (IsPicture.isDeformableTo ⟨u, _, hu, hN.left, figure_diagram hu hN.left⟩ hD |>.trans hDF)
    (IsPicture.isDeformableTo ⟨u', _, hu', hN.right, figure_diagram hu' hN.right⟩ hD' |>.trans hDF')
    ?_ ?_
  · have hd : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.2) := by fun_prop
    have h3 := slabFigure_map (E := K.edgeFigure) (S := fun p => p) (N := N) (N' := N)
      (Θ := Block.tube fun _ => Block.lHalf) hu.contDiff hw.contDiff differentiable_fun_id
      (fun p => (Block.hasFDerivAt_tube_const _ p).differentiableAt) (fun z hz => ?_)
      fun z _ => by simp
    have h4 := slabFigure_map (E := K'.edgeFigure) (N := shiftedField K K' N) (N' := N)
      (Θ := Block.tube fun _ => Block.rHalf) hu'.contDiff hw.contDiff
      ((contDiff_shiftPt K K').differentiable (by simp))
      (fun p => (Block.hasFDerivAt_tube_const _ p).differentiableAt) (fun z hz => ?_) fun z _ => ?_
    · refine (figure_diagram hw hN).trans ?_
      rw [figure_diagram hu hN.left, figure_diagram hu' hN.right, edgeFigure_juxt, slabFigure_union,
        h3, h4]
      exact Prod.ext rfl (by simp [Figure.map])
    · obtain ⟨x, hx⟩ := exists_toFun_of_mem_edgeFigure hz
      rw [hx]
      filter_upwards [hd.continuousAt.eventually (h2 x)] with p hp
      simp [shiftPt, slabMap, hp, Block.tube, Block.rHalf, Block.app_rect]
      ring
    · simp [fderiv_shiftPt, shiftedField]
    · obtain ⟨x, hx⟩ := exists_toFun_of_mem_edgeFigure hz
      rw [hx]
      filter_upwards [hd.continuousAt.eventually (h1 x)] with p hp
      simp [slabMap, hp, Block.tube, Block.lHalf, Block.app_rect]
      ring
  · show G.figure = _
    rw [hG, hF, hF']
    rfl

end ComparisonTheorems.RibbonTangleFunctor
