/-
The collapsed cylinder over a triangulated surface, triangulated by the staircase.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CircleSimplices
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Smoothing
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.SmoothingCard
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.GluedTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumComplex
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.CollapsedWhisker
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Collapse

/-!
# The staircase on a collapsed cylinder

For a triangulation `T` of a surface without chords, the staircase over `T`, collapsed over the
vertices on the circles, triangulates the collapsed cylinder over the surface: it extends `T` at
both ends and is smooth on the open tetrahedra.

## Main definitions

* `ShortProofs.TuraevViroExtended.circleVertices`: the vertices on the circles.

## Main results

* `ShortProofs.TuraevViroExtended.exists_collapsedCylinder`
-/

open Set Function Topology BordismB TuraevViro Manifold
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Weights

variable {n : ℕ} {c : Finset (Fin n)}

/-- At the height zero the weights are the bottom copy of the point. -/
theorem collapseWeight_zero_eq_map (x : stdSimplex ℝ (Fin n)) :
    collapseWeight c x 0 = stdSimplex.map (bottomCopy c) x := by
  funext v
  rw [collapseWeight_zero (x := ⇑x) x.2.1]
  rcases eq_bottomCopy_or_topCopy v with e | e
  · rw [e, copyLevel_bottomCopy, copyBase_bottomCopy, if_neg Bool.false_ne_true]
    exact (ShortProofs.TuraevViro.map_coordinate strictMono_bottomCopy.injective x _).symm
  · by_cases hc : copyBase c v ∈ c
    · rw [copyLevel_of_mem hc, if_neg Bool.false_ne_true]
      rw [topCopy_of_mem hc] at e
      conv_rhs => rw [e]
      exact (ShortProofs.TuraevViro.map_coordinate strictMono_bottomCopy.injective x _).symm
    · have hv : copyLevel c v = true := by rw [e, copyLevel_topCopy, decide_eq_true hc]
      rw [hv, if_pos rfl]
      refine (ShortProofs.TuraevViro.map_coordinate_eq_zero x ?_).symm
      rintro ⟨b, rfl⟩
      exact Bool.false_ne_true ((copyLevel_bottomCopy b).symm.trans hv)

/-- At the height one the weights are the top copy of the point. -/
theorem collapseWeight_one_eq_map (x : stdSimplex ℝ (Fin n)) :
    collapseWeight c x 1 = stdSimplex.map (topCopy c) x := by
  funext v
  rw [collapseWeight_one (x := ⇑x) x.2.1]
  by_cases hc : copyBase c v ∈ c
  · rw [copyLevel_of_mem hc, if_neg Bool.false_ne_true, if_pos hc]
    have e : v = topCopy c (copyBase c v) := copy_ext (copyBase_topCopy _).symm
      (by rw [copyLevel_of_mem hc, copyLevel_topCopy, decide_eq_false (not_not.2 hc)])
    conv_rhs => rw [e]
    exact (ShortProofs.TuraevViro.map_coordinate strictMono_topCopy.injective x _).symm
  · rcases eq_bottomCopy_or_topCopy v with e | e
    · have hv : copyLevel c v = false := by rw [e, copyLevel_bottomCopy]
      rw [hv, if_neg Bool.false_ne_true, if_neg hc]
      refine (ShortProofs.TuraevViro.map_coordinate_eq_zero x ?_).symm
      rintro ⟨b, rfl⟩
      rw [copyBase_topCopy] at hc
      simp [copyLevel_topCopy, hc] at hv
    · rw [e, copyLevel_topCopy, decide_eq_true hc, if_pos rfl, copyBase_topCopy]
      exact (ShortProofs.TuraevViro.map_coordinate strictMono_topCopy.injective x _).symm

/-- A point without weight outside `c` has the same weights at all heights. -/
theorem collapseWeight_eq_of_vanish {x : Fin n → ℝ} (hx : ∀ a, 0 ≤ x a)
    (h : ∀ a, a ∉ c → x a = 0) (t t' : ℝ) : collapseWeight c x t = collapseWeight c x t' := by
  have h0 : ∀ u a, topPart c x u a = 0 := fun u a => by
    obtain ⟨h₁, h₂⟩ := topPart_mem (c := c) (t := u) hx a
    refine le_antisymm (h₂.trans_eq ?_) h₁
    unfold outerWeight
    split_ifs with ha
    exacts [rfl, h a ha]
  funext v
  simp [collapseWeight, h0]

end Weights

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N} (T : SurfaceTriangulation reversed S p)

open Classical in
/-- The vertices on the circles. -/
def circleVertices : Finset (Fin T.triangulation.numVertices) :=
  Finset.univ.filter fun v => T.OnCircles {v}

/-- A vertex is one of the circles when it lies on them. -/
theorem mem_circleVertices {v : Fin T.triangulation.numVertices} :
    v ∈ circleVertices T ↔ T.OnCircles {v} := by
  simp [circleVertices]

/-- **The staircase triangulates the collapsed cylinder.** -/
theorem exists_collapsedCylinder (hT : T.IsChordFree) :
    ∃ h : (collapseComplex (circleVertices T) T.triangulation.complex).stdRealization ≃ₜ
        (TwoBordism.cylinder S).Collapsed,
      (TriangulationB.ofHomeomorph _ h).IsSmoothlyOrientable
        (orientBy reversed (TwoBordism.cylinder S).orientation) (Quot.mk _) 3 ∧
      (∀ t ∈ T.triangulation.faces, ∀ t' ∈ T.triangulation.faces,
        t.image (bottomCopy (circleVertices T)) = t'.image (topCopy (circleVertices T)) →
          T.OnCircles t) ∧
      (∀ (s : Finset (Fin (collapseCount (circleVertices T))))
          (z : (collapseComplex (circleVertices T) T.triangulation.complex).stdRealization),
        (∀ v, 0 < (z : Fin (collapseCount (circleVertices T)) → ℝ) v ↔ v ∈ s) →
          (h z ∈ TopManifold.boundary 3 (TwoBordism.cylinder S).Collapsed ↔
            (∃ t ∈ T.triangulation.faces, t.image (bottomCopy (circleVertices T)) = s) ∨
              ∃ t ∈ T.triangulation.faces, t.image (topCopy (circleVertices T)) = s)) ∧
      (∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
        (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map (bottomCopy (circleVertices T)) x :
            Fin (collapseCount (circleVertices T)) → ℝ) ∈
          (collapseComplex (circleVertices T) T.triangulation.complex).stdRealization),
        h ⟨_, hy⟩ = Quot.mk _ ((TwoBordism.cylinder S).sourceCollar
          (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩))) ∧
      ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
        (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map (topCopy (circleVertices T)) x :
            Fin (collapseCount (circleVertices T)) → ℝ) ∈
          (collapseComplex (circleVertices T) T.triangulation.complex).stdRealization),
        h ⟨_, hy⟩ = Quot.mk _ ((TwoBordism.cylinder S).targetCollar
          (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩)) := by
  classical
  set c := circleVertices T
  set F := T.triangulation.complex
  set K := collapseComplex c F
  set W := TwoBordism.cylinder S
  -- the barycentric coordinates of a point of the surface
  let co : S.carrier → stdSimplex ℝ (Fin T.triangulation.numVertices) := fun q =>
    ⟨(T.triangulation.toHomeomorph.symm q).1, by
      obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (T.triangulation.toHomeomorph.symm q).2
      exact hs.1⟩
  have hco : ∀ q, (co q : Fin T.triangulation.numVertices → ℝ) ∈ F.stdRealization := fun q =>
    (T.triangulation.toHomeomorph.symm q).2
  have hcoe : ∀ q (hq : (co q : Fin T.triangulation.numVertices → ℝ) ∈ F.stdRealization),
      T.triangulation.toHomeomorph ⟨_, hq⟩ = q := fun q _ =>
    T.triangulation.toHomeomorph.apply_symm_apply q
  have hcocont : Continuous fun q => (co q : Fin T.triangulation.numVertices → ℝ) :=
    (continuous_subtype_val.comp T.triangulation.toHomeomorph.symm.continuous :
      Continuous (Subtype.val ∘ T.triangulation.toHomeomorph.symm))
  have hcir : ∀ y v, 0 < (co (S.outCollar (⟨0, le_rfl⟩, y)) :
      Fin T.triangulation.numVertices → ℝ) v → v ∈ c := fun y v hv =>
    (mem_circleVertices T).2 (SurfaceTriangulation.IsCirclePoint.onCircles_singleton
      ⟨hco _, hcoe _ _⟩ hv)
  have hΦmem : ∀ a : Icc (0 : ℝ) 1 × S.carrier,
      collapseWeight c (co a.2) a.1 ∈ K.stdRealization := fun a => by
    refine (mem_stdRealization_iff K ⟨_, collapseWeight_mem_stdSimplex (co a.2).2⟩).2 ?_
    have hcar : carrier (⟨_, collapseWeight_mem_stdSimplex (c := c) (t := (a.1 : ℝ)) (co a.2).2⟩ :
        stdSimplex ℝ (Fin (collapseCount c))) =
        Finset.univ.filter fun v => collapseWeight c (co a.2) a.1 v ≠ 0 :=
      Finset.ext fun v => by
        rw [mem_carrier, Finset.mem_filter]
        exact (and_iff_right (Finset.mem_univ v)).symm
    rw [hcar]
    exact collapseWeight_mem (t := a.1) (fun s hs r hr hne => (F.isRelLowerSet_faces hs).2 hr hne)
      ((mem_stdRealization_iff F _).1 (hco a.2)) (co a.2).2
      fun b hb => by_contra fun h => hb (mem_carrier.2 h)
  let Φ : Icc (0 : ℝ) 1 × S.carrier → K.stdRealization := fun a => ⟨_, hΦmem a⟩
  have hΦeq : ∀ u u' : Icc (0 : ℝ) 1, ∀ y,
      Φ (u, S.outCollar (⟨0, le_rfl⟩, y)) = Φ (u', S.outCollar (⟨0, le_rfl⟩, y)) := fun u u' y =>
    Subtype.ext (collapseWeight_eq_of_vanish (co _).2.1 (fun a ha => le_antisymm
      (not_lt.1 fun h => ha (hcir y a h)) ((co _).2.1 a)) u u')
  have hΦrel : ∀ a b : W.carrier, W.SameSegment a b → Φ a = Φ b := by
    rintro _ _ ⟨u, u', y, rfl, rfl⟩
    exact (congrArg Φ (cylinder_outCollar_apply S _ u y)).trans
      ((hΦeq u u' y).trans (congrArg Φ (cylinder_outCollar_apply S _ u' y)).symm)
  have hcont : Continuous fun a : Icc (0 : ℝ) 1 × S.carrier => collapseWeight c (co a.2) a.1 := by
    have hq : Continuous fun a : Icc (0 : ℝ) 1 × S.carrier =>
        (co a.2 : Fin T.triangulation.numVertices → ℝ) := hcocont.comp continuous_snd
    have hw : ∀ b, Continuous fun a : Icc (0 : ℝ) 1 × S.carrier =>
        outerWeight c (co a.2) b := fun b => by
      unfold outerWeight
      split_ifs
      exacts [continuous_const, (continuous_apply b).comp hq]
    have hsum : ∀ D : Finset (Fin T.triangulation.numVertices),
        Continuous fun a : Icc (0 : ℝ) 1 × S.carrier => ∑ b ∈ D, outerWeight c (co a.2) b :=
      fun D => continuous_finsetSum _ fun b _ => hw b
    have hθ : Continuous fun a : Icc (0 : ℝ) 1 × S.carrier =>
        (1 - (a.1 : ℝ)) * outerTotal c (co a.2) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (hsum _)
    have hp : ∀ b, Continuous fun a : Icc (0 : ℝ) 1 × S.carrier =>
        topPart c (co a.2) a.1 b := fun b =>
      (continuous_const.max ((hsum _).sub hθ)).sub (continuous_const.max ((hsum _).sub hθ))
    refine continuous_pi fun v => ?_
    unfold collapseWeight
    split_ifs
    exacts [hp _, ((continuous_apply _).comp hq).sub (hp _)]
  let f : W.Collapsed → K.stdRealization := Quot.lift Φ hΦrel
  have hbij : Bijective f := by
    constructor
    · intro a b
      induction a using Quot.ind
      induction b using Quot.ind
      rename_i a b
      obtain ⟨u, q⟩ := a
      obtain ⟨u', q'⟩ := b
      intro he
      obtain ⟨hx, hu⟩ := eq_of_collapseWeight_eq (c := c) (co q).2.1 (co q').2.1 u.2 u'.2
        (congrArg Subtype.val he)
      obtain rfl : q = q' := T.triangulation.toHomeomorph.symm.injective (Subtype.ext hx)
      by_cases h0 : outerTotal c (co q) = 0
      · have hvan : ∀ v ∈ carrier (co q), T.OnCircles {v} := fun v hv => by
          refine (mem_circleVertices T).1 (by_contra fun hvc => mem_carrier.1 hv ?_)
          have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
            outerWeight_nonneg (c := c) (co q).2.1 b).1 h0 v (Finset.mem_univ v)
          rwa [outerWeight, if_neg hvc] at this
        obtain ⟨y, hxy, hy⟩ := exists_isCirclePoint_of_onCircles
          (hT _ ((mem_stdRealization_iff F _).1 (hco q)) hvan) (co q)
          fun v hv => by_contra fun h => hv (mem_carrier.2 h)
        obtain rfl : q = S.outCollar (⟨0, le_rfl⟩, y) := (hcoe q hxy).symm.trans hy
        exact Quot.sound ⟨u, u', y, (cylinder_outCollar_apply S _ u y).symm,
          (cylinder_outCollar_apply S _ u' y).symm⟩
      · rw [Subtype.ext (hu h0) (a1 := u) (a2 := u')]
    · intro z
      obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 z.2
      obtain ⟨y, u, hy, hys, hu, he⟩ := exists_collapseWeight_eq hs hzs.1 hzs.2
      have hyF : y ∈ F.stdRealization := mem_iUnion₂.2 ⟨_, hs.1, hy, hys⟩
      refine ⟨Quot.mk _ (⟨u, hu⟩, T.triangulation.toHomeomorph ⟨y, hyF⟩), Subtype.ext ?_⟩
      show collapseWeight c _ u = z.1
      simp only [co, Homeomorph.symm_apply_apply]
      exact he
  let h₀ : W.Collapsed ≃ₜ K.stdRealization := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hbij) (continuous_quot_lift hΦrel (hcont.subtype_mk hΦmem))
  have hX := isTopologicalManifold_collapsed W
  set U₀ := TriangulationB.ofHomeomorph K h₀.symm
  obtain ⟨h, hkeep, hor⟩ := exists_smoothing_tetrahedra W U₀
    (fun a ha => card_le_four_of_isTopologicalManifold hX U₀ ha)
    (orientBy reversed W.orientation)
  have himb : ∀ t ∈ F.faces, t.image (bottomCopy c) ∈ K.faces := fun t => image_bottomCopy_mem
  have himt : ∀ t ∈ F.faces, t.image (topCopy c) ∈ K.faces := fun t => image_topCopy_mem
  have hkeep' : ∀ (e : Fin T.triangulation.numVertices → Fin (collapseCount c)), Injective e →
      ∀ (u : Icc (0 : ℝ) 1),
      (∀ x : stdSimplex ℝ (Fin T.triangulation.numVertices),
        collapseWeight c x u = stdSimplex.map e x) →
      ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
        (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ F.stdRealization)
        (hy : (stdSimplex.map e x : Fin (collapseCount c) → ℝ) ∈ K.stdRealization),
        h ⟨_, hy⟩ = Quot.mk _ (u, T.triangulation.toHomeomorph ⟨_, hx⟩) := by
    intro e he u hu x hx hy
    rw [hkeep ⟨_, hy⟩ ((carrier x).image e) (Finset.card_image_le.trans
      (T.smooth _ ((mem_stdRealization_iff F x).1 hx)).1) ⟨(stdSimplex.map e x).2, fun v hv =>
        by_contra fun hne => hv (by rw [← carrier_map he]; exact mem_carrier.2 hne)⟩]
    show h₀.symm ⟨_, hy⟩ = _
    refine h₀.symm_apply_eq.2 (Subtype.ext ?_)
    show _ = collapseWeight c _ _
    simp only [co, Homeomorph.symm_apply_apply]
    exact (hu x).symm
  refine ⟨h, hor, fun t ht t' ht' heq => ?_, fun s z hz => ?_, fun x hx hy => ?_,
    fun x hx hy => ?_⟩
  · refine hT t ht fun v hv => (mem_circleVertices T).1 ?_
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (heq ▸ Finset.mem_image_of_mem (bottomCopy c) hv)
    obtain ⟨rfl, hwc⟩ := mem_of_bottomCopy_eq_topCopy hw.symm
    exact hwc
  · obtain ⟨r, hr, hzr⟩ := mem_iUnion₂.1 z.2
    have hzs : z.1 ∈ AbstractSimplicialComplex.closedFace s := ⟨hzr.1, fun v hv =>
      le_antisymm (not_lt.1 fun h => hv ((hz v).1 h)) (hzr.1.1 v)⟩
    have hcar : carrier ⟨z.1, hzr.1⟩ = s := Finset.ext fun v => by
      rw [mem_carrier, ← hz v]
      exact ⟨fun h0 => (hzr.1.1 v).lt_of_ne' h0, fun h0 => h0.ne'⟩
    -- the points of an end
    have key : ∀ (e : Fin T.triangulation.numVertices → Fin (collapseCount c)), Injective e →
        ∀ (u : Icc (0 : ℝ) 1), (∀ t ∈ F.faces, t.image e ∈ K.faces) →
        (∀ x : stdSimplex ℝ (Fin T.triangulation.numVertices),
          collapseWeight c x u = stdSimplex.map e x) →
        ((∃ q, Quot.mk W.SameSegment (u, q) = h z) ↔
          ∃ t ∈ T.triangulation.faces, t.image e = s) := by
      intro e he u him hu
      constructor
      · rintro ⟨q, hq⟩
        have hm := map_mem_stdRealization (L := K) he him (hco q)
        have : (⟨_, hm⟩ : K.stdRealization) = z := h.injective
          ((hkeep' e he u hu _ (hco q) hm).trans
            ((congrArg (fun q => Quot.mk _ (u, q)) (hcoe q _)).trans hq))
        refine ⟨_, (mem_stdRealization_iff F _).1 (hco q), ?_⟩
        rw [← carrier_map he, ← hcar]
        exact congrArg carrier (Subtype.ext (congrArg Subtype.val this :))
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨x, hxt, hxz⟩ := ShortProofs.TuraevViro.exists_map_eq_of_vanishes he hzs
        have hxF : (x : Fin T.triangulation.numVertices → ℝ) ∈ F.stdRealization :=
          mem_iUnion₂.2 ⟨t, ht, hxt⟩
        have hm : (stdSimplex.map e x : Fin (collapseCount c) → ℝ) ∈ K.stdRealization :=
          hxz ▸ z.2
        refine ⟨_, (hkeep' e he u hu x hxF hm).symm.trans (congrArg h (Subtype.ext hxz))⟩
    rw [boundary_collapsed_of_isEmpty, mem_union,
      ← key _ strictMono_bottomCopy.injective 0 himb collapseWeight_zero_eq_map,
      ← key _ strictMono_topCopy.injective 1 himt collapseWeight_one_eq_map]
    simp only [mem_range, W, cylinder_sourceCollar_zero, cylinder_targetCollar_zero]
  all_goals rw [zero_eq_halfLineMk]
  · exact (hkeep' _ strictMono_bottomCopy.injective 0 collapseWeight_zero_eq_map x hx hy).trans
      (congrArg (Quot.mk _) (cylinder_sourceCollar_zero S _).symm)
  · exact (hkeep' _ strictMono_topCopy.injective 1 collapseWeight_one_eq_map x hx hy).trans
      (congrArg (Quot.mk _) (cylinder_targetCollar_zero S _).symm)

end ShortProofs.TuraevViroExtended
