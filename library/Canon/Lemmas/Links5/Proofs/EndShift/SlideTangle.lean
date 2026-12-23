/-
The slide of a link as a smooth family of tangles.
-/
import Canon.Bridge.Proofs.Export.Skein.SlideLift
import Canon.Lemmas.Links5.Proofs.EndShift.Unique

/-!
# The slide of a link as a family of tangles

In the boxes at the marked points the curves of a link are joined to their slid curves.  At
constant heights this is a smooth family of tangles whose ends leave the marked points against the
boundary orientation, so the vertical bands over the slid curves are the tangle of the link with its
ends moved off the marked points.

## Main definitions

* `Links5.slideStage`: a curve of a link at a time of the slide.
* `Links5.stageLoop`, `Links5.stageArc`: the vertical bands over these curves.

## Main results

* `Links5.isTangleParam_stage`: after the start they are a tangle over the boundary edges.
* `Links5.isotopicB_slide`: the tangle over the slid curves and the tangle of the link, moved by an
  isotopy of the surface against the boundary orientation, are isotopic.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Canon Canon.MarkedSurface Canon.MarkedSurface.ShiftBoxes
open Published5.EndShift

noncomputable section

namespace Links5

variable {S : Canon.MarkedSurface} (B : ShiftBoxes S) {L : Link S} {h : Fin L.numCurves → ℝ → ℝ}
  {r : ℝ}

/-- A curve of a link at the time `u` of the slide: at the time `0` the curve, from the time `1` on
the slid curve. -/
def slideStage (L : Link S) (i : Fin L.numCurves) (u : ℝ) : ℝ → S.carrier :=
  Export.slideMove B (Diffeomorph.refl (𝓡∂ 2) S.carrier ∞) L.toCurveDiagram i u

/-- The closed bands over the loops at the time `u` of the slide. -/
def stageLoop (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r u : ℝ)
    (i : Fin (Fintype.card (LoopIndex L))) : ℝ × ℝ → S.carrier × ℝ :=
  Skein.verticalBand (slideStage B L (loopOf L i) u) (h (loopOf L i)) r

/-- The bands with ends over the arcs at the time `u` of the slide. -/
def stageArc (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r u : ℝ)
    (j : Fin (Fintype.card (ArcIndex L))) : ℝ × ℝ → S.carrier × ℝ :=
  Skein.verticalBand (slideStage B L (arcOf L j) u) (h (arcOf L j)) r

/-- The slide begins at the curves. -/
theorem slideStage_zero (L : Link S) (i : Fin L.numCurves) : slideStage B L i 0 = L.curve i :=
  funext fun t => Export.slideMove_zero B _ L.toCurveDiagram i t

/-- The slide ends at the slid curves. -/
theorem slideStage_one (L : Link S) (i : Fin L.numCurves) {t : ℝ}
    (ht : t ∈ paramDomain (L.isArc i)) :
    slideStage B L i 1 t = B.slidePunctured L.toCurveDiagram i t :=
  Export.slideMove_one B _ L.toCurveDiagram i ht

/-- The ends of the slide run up the landing pieces. -/
theorem slideStage_end {i : Fin L.numCurves} (hi : L.isArc i = true) (b : Bool) (u : ℝ) :
    slideStage B L i u (endParam b) = B.tailPath (Export.endPt L.toCurveDiagram hi b)
      (Real.smoothTransition u * Export.endPlace B L.toCurveDiagram hi b) :=
  Export.slideMove_end B _ L.toCurveDiagram hi b u

/-- Where curves of the slide meet, their heights are more than a width apart. -/
theorem separated_slideStage (H : IsLiftHeight L h r) {i j : Fin L.numCurves} {u s t : ℝ}
    (hs : s ∈ paramDomain (L.isArc i)) (ht : t ∈ paramDomain (L.isArc j))
    (e : slideStage B L i u s = slideStage B L j u t) :
    (i = j ∧ ∃ k : ℤ, t = s + k ∧ (L.isArc i = true → t = s)) ∨ r + r < |h i s - h j t| := by
  rcases B.unslideSegment_meet L.toCurveDiagram (Export.one_sub_smoothTransition_mem u) hs ht e with
    ⟨h1, h2⟩ | ⟨-, -, h3⟩ | ⟨-, hi, hj, a, b, hne, rfl, rfl, h3⟩
  · exact .inl ⟨h1, 0, by simp [h2], fun _ => h2.symm⟩
  · exact H.separated hs ht h3
  · exact .inr (by linarith [H.end_gap i hi a j hj b h3 hne])

/-- The image of the punctured surface under the identity. -/
theorem image_refl_punctured :
    Diffeomorph.refl (𝓡∂ 2) S.carrier ∞ '' (S.punctured : Set S.carrier) = S.punctured :=
  image_id _

/-- After the start the ends of the slide lie in the boundary of the punctured surface. -/
theorem slideStage_end_mem {i : Fin L.numCurves} (hi : L.isArc i = true) (b : Bool) {u : ℝ}
    (hu : 0 < u) : slideStage B L i u (endParam b) ∈
      (S.punctured : Set S.carrier) ∩ (𝓡∂ 2).boundary S.carrier := by
  rw [slideStage_end B hi]
  exact Export.tailPath_mem_opens B _ image_refl_punctured _
    (Export.smoothTransition_mul_endPlace_mem B L.toCurveDiagram hi b hu)

/-- Two ends of the slide on one boundary edge come from one marked point. -/
theorem curve_end_eq {i j : Fin L.numCurves} (hi : L.isArc i = true) (hj : L.isArc j = true)
    {a b : Bool} {u : ℝ} (hu : 0 < u)
    (h : connectedComponentIn ((S.punctured : Set S.carrier) ∩ (𝓡∂ 2).boundary S.carrier)
        (slideStage B L i u (endParam a)) =
      connectedComponentIn ((S.punctured : Set S.carrier) ∩ (𝓡∂ 2).boundary S.carrier)
        (slideStage B L j u (endParam b))) :
    L.curve i (endParam a) = L.curve j (endParam b) := by
  have hx : ∀ {k : Fin L.numCurves} (hk : L.isArc k = true) (c : Bool),
      connectedComponentIn ((𝓡∂ 2).boundary S.punctured) ⟨_, (slideStage_end_mem B hk c hu).1⟩ =
        connectedComponentIn ((𝓡∂ 2).boundary S.punctured)
          (B.slidePunctured L.toCurveDiagram k (endParam c)) := fun {k} hk c =>
    Export.connectedComponentIn_tail_eq B _ image_refl_punctured
      (Export.endPt L.toCurveDiagram hk c)
      (Export.smoothTransition_mul_endPlace_mem B L.toCurveDiagram hk c hu)
      (Export.smoothTransition_mul_endPlace_mem B L.toCurveDiagram hk c zero_lt_one)
      (slideStage_end B hk c u)
      ((slideStage_one B L k (Export.endParam_mem_paramDomain L.toCurveDiagram hk c)).symm.trans
        (slideStage_end B hk c 1))
  have hp : (Subtype.val ⁻¹' ((S.punctured : Set S.carrier) ∩ (𝓡∂ 2).boundary S.carrier) :
      Set S.punctured) = (𝓡∂ 2).boundary S.punctured :=
    Set.ext fun x => (and_iff_right x.2).trans (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.symm
  have hc := Skein.connectedComponentIn_preimage_val_eq inter_subset_left
    (x := ⟨_, (slideStage_end_mem B hi a hu).1⟩) (y := ⟨_, (slideStage_end_mem B hj b hu).1⟩)
    (slideStage_end_mem B hi a hu) h
  rw [hp, hx hi a, hx hj b] at hc
  refine B.end_eq_of_sameBoundaryEdge L hi hj ?_
  rw [Canon.Skein.SameBoundaryEdge, hc, ← arcTime_eq]
  exact mem_connectedComponentIn (B.isBoundaryPoint_slide_end L hj b)

/-- After the start the bands over the curves of the slide are a tangle over the boundary edges. -/
theorem isTangleParam_stage (H : IsLiftHeight L h r) {u : ℝ} (hu : 0 < u) :
    Skein.IsTangleParam (𝓡∂ 2) ((S.punctured : Set S.carrier) ∩ (𝓡∂ 2).boundary S.carrier)
      (stageLoop B L h r u) (stageArc B L h r u) := by
  set Φ := Diffeomorph.refl (𝓡∂ 2) S.carrier ∞
  set D := L.toCurveDiagram
  have hml : ∀ i t, t ∈ paramDomain (L.isArc (loopOf L i)) := IsLiftHeight.mem_univ_param L
  have hma : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ paramDomain (L.isArc (arcOf L i)) :=
    fun i t ht => IsLiftHeight.mem_icc_param L i ht
  have hpa : ∀ i, paramDomain (L.isArc (arcOf L i)) = Icc 0 1 := fun i => by
    rw [arcOf_isArc]; rfl
  have hpl : ∀ i, paramDomain (L.isArc (loopOf L i)) = univ := fun i => by
    rw [loopOf_isArc]; rfl
  have hc := fun i => Export.contMDiffOn_slideMove_curve B Φ D i u
  have hv := fun (i : Fin L.numCurves) (t : ℝ) (ht : t ∈ paramDomain (L.isArc i)) =>
    Export.mfderivWithin_slideMove_ne_zero B Φ D i u ht
  have hbd := fun (i : Fin L.numCurves) (t : ℝ) (ht : t ∈ paramDomain (L.isArc i)) =>
    Export.slideMove_mem_boundary_iff B Φ D i u ht
  have hbool : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → ∃ b, t = endParam b := by
    rintro t (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  refine Skein.isTangleParam_verticalArcs (I := 𝓡∂ 2) ?_ ?_ (fun j => hpa j ▸ hc _)
    (fun j t ht => hpa j ▸ hv _ t (hma j t ht)) (fun j => hpa j ▸ H.contDiffOn _)
    (fun _ => H.width_pos) (fun j j' t ht t' ht' e => ?_) (fun j t ht => ?_)
    (fun j => ⟨slideStage_end_mem B (arcOf_isArc L j) false hu,
      slideStage_end_mem B (arcOf_isArc L j) true hu⟩) fun j j' t ht t' ht' hcc => ?_
  · refine Skein.isBandFamily_verticalBand (fun _ => H.width_pos)
      (fun i => contMDiffOn_univ.1 (hpl i ▸ hc _))
      (fun i => contDiffOn_univ.1 (hpl i ▸ H.contDiffOn _))
      (fun i => Export.periodic_slideMove B Φ D (loopOf_isArc L i) u)
      (fun i => H.periodic _ (loopOf_isArc L i)) (fun i t h0 => ?_) (fun i j s t e => ?_)
      fun i t => ?_
    · refine hv _ t (hml i t) ?_
      rw [hpl, mfderivWithin_univ]
      exact h0
    · rcases separated_slideStage B H (hml i s) (hml j t) e with ⟨hij, k, hk, -⟩ | hg
      · exact .inl ⟨IsLiftHeight.loopOf_injective L hij, k, hk⟩
      · exact .inr hg
    · rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hb => Bool.false_ne_true
        ((loopOf_isArc L i).symm.trans ((hbd _ t (hml i t)).1 hb).1)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨i, s, σ, hσ, rfl⟩ hmem
    obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 hmem
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    rcases separated_slideStage B H (hma j p.1 hp.1) (hml i s) e1 with ⟨hij, -⟩ | hg
    · exact Bool.false_ne_true ((loopOf_isArc L i).symm.trans (hij ▸ arcOf_isArc L j))
    · exact absurd (Skein.abs_sub_le_of_verticalArc_eq H.width_pos.le H.width_pos.le hp.2
        (abs_le.1 hσ) e2) (not_le.2 hg)
  · rcases separated_slideStage B H (hma j t ht) (hma j' t' ht') e with ⟨hij, -, -, htt⟩ | hg
    · exact .inl ⟨IsLiftHeight.arcOf_injective L hij, (htt (arcOf_isArc L j)).symm⟩
    · exact .inr hg
  · refine (hbd _ t (hma j t ht)).trans ⟨?_, ?_⟩
    · rintro ⟨-, b, rfl⟩
      cases b <;> simp [endParam]
    · rintro (rfl | rfl)
      exacts [⟨arcOf_isArc L j, false, rfl⟩, ⟨arcOf_isArc L j, true, rfl⟩]
  · obtain ⟨a, rfl⟩ := hbool ht
    obtain ⟨b, rfl⟩ := hbool ht'
    by_cases hd : arcOf L j = arcOf L j' ∧ a = b
    · exact .inl ⟨IsLiftHeight.arcOf_injective L hd.1, by rw [hd.2]⟩
    · have := H.end_gap _ (arcOf_isArc L j) a _ (arcOf_isArc L j') b
        (curve_end_eq B (arcOf_isArc L j) (arcOf_isArc L j') hu hcc) hd
      exact .inr (by linarith)

/-- The bands over the curves of the slide move smoothly. -/
theorem isSmoothBandDeformation_stage (H : IsLiftHeight L h r) :
    Skein.IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (stageLoop B L h r)
      (stageArc B L h r) := by
  set Φ := Diffeomorph.refl (𝓡∂ 2) S.carrier ∞
  have key : ∀ i (s : Set (ℝ × ℝ × ℝ)), (∀ q ∈ s, q.2.1 ∈ paramDomain (L.isArc i)) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => Skein.verticalBand (slideStage B L i q.1) (h i) r q.2) s :=
    fun i s hs => ((Export.contMDiffOn_slideMove B Φ L.toCurveDiagram i).comp
      (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, hs q hq⟩).prodMk (contMDiffOn_iff_contDiffOn.2
        (((H.contDiffOn i).comp (contDiff_fst.comp contDiff_snd).contDiffOn hs).add
          (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffOn))
  exact ⟨fun i => contMDiffOn_univ.1 (key _ univ fun q _ => IsLiftHeight.mem_univ_param L i _),
    fun j => key _ _ fun q hq => IsLiftHeight.mem_icc_param L j hq.2.1⟩

/-- The lemmas on moved ends apply to the surface without its marked points. -/
theorem isPunctured_punctured (hS : S.BoundaryMarked) :
    IsPunctured (S.marked : Set S.carrier) S.punctured :=
  ⟨S.marked.finite_toSet, fun _ hx h => h hx, fun _ hx => hS (not_not.1 hx), fun _ hx hP =>
    (hx hP).elim⟩

/-- **The slide moves the ends off the marked points.**  The vertical bands over the slid curves of
a link are isotopic to the tangle of the link, moved by an isotopy of the surface that carries the
marked points against the boundary orientation. -/
theorem isotopicB_slide (hS : S.BoundaryMarked) (H : IsLiftHeight L h r)
    {Ψ : (ℝ × S.carrier) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S.carrier)}
    (hΨ : MovesForward (-Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier) Ψ)
    {T T' : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : Export.IsPlusStated T)
    (hT' : Export.IsPlusStated T')
    (e : (fun p : S.punctured × ℝ => ((p.1 : S.carrier), p.2)) '' T.1.1 =
      Skein.bandSystemSet (stageLoop B L h r 1) (stageArc B L h r 1))
    (e' : (fun p : S.punctured × ℝ => ((p.1 : S.carrier), p.2)) '' T'.1.1 =
      (fun p : S.carrier × ℝ => ((Ψ (1, p.1)).2, p.2)) '' (liftTangle hS H).1.1) :
    T.IsotopicB T' := by
  have hl : stageLoop B L h r 0 = liftLoop L h r := funext fun i => by
    rw [stageLoop, slideStage_zero]
  have ha : stageArc B L h r 0 = liftArc L h r := funext fun j => by
    rw [stageArc, slideStage_zero]
  refine isotopicB_of_leaving (isPunctured_punctured hS) hΨ (isSmoothBandDeformation_stage B H)
    (by rw [hl, ha]; exact H.isTangleParam hS) (fun u hu => isTangleParam_stage B H hu.1)
    (fun j t ht => ?_) (fun _ _ _ _ _ _ _ => rfl) hT hT' e (by rw [hl, ha]; exact e')
  obtain ⟨b, rfl⟩ : ∃ b, t = endParam b := by
    rcases ht with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  exact Export.leavesPositively_tailPath (Diffeomorph.refl (𝓡∂ 2) S.carrier ∞)
    (fun x => Manifold.Orientation.preservesAt_id _ x) B _
    (Export.endPlace_mem B L.toCurveDiagram (arcOf_isArc L j) b)
    fun u => slideStage_end B (arcOf_isArc L j) b u

end Links5
