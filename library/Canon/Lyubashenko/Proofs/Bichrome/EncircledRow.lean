import Canon.Bridge.Proofs.SpinModular.Pair.Cylinder
import Canon.Lyubashenko.Proofs.Bichrome.CubeReplace

/-!
# The flat circle round a straight row of a coloured graph

A flat circle of framing number zero round a straight row on the lanes of the cube of drawings
leans over, off the graph, into the circle of the drawing of the encircling.

## Main results

* `Canon.RibbonValue.exists_encircled_row`: the circle round a row as a drawing.
* `Canon.Skein.IsStraightRow.cube`: what the row shows in the cube.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

/-- In the cube a straight row on the lanes has the cores of the lines, is framed to the left and
has no coupon. -/
theorem Canon.Skein.IsStraightRow.cube {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) RibbonExamples.Space} {s : List (TangleEnd κ)}
    (h : IsStraightRow (RibbonPicture.ofGraph T.1) s (Encircled.lane s.length) (-1) 1) :
    (Encircled.linesPicture s : SpacePicture κ Coupon).cores =
        ((RibbonPicture.ofGraph T.1).restrict closedBox).cores ∧
      ((RibbonPicture.ofGraph T.1).restrict closedBox).coupons = ∅ ∧
      (∀ d ∈ ((RibbonPicture.ofGraph T.1).restrict closedBox).ribbons, IsFramedLeft d) ∧
      ((RibbonPicture.ofGraph T.1).restrict closedBox).IsOfArcs := by
  rw [show (closedBox : Set RibbonExamples.Space) = columnBox (-1) 1 from Set.ext fun z =>
    ⟨fun h => ⟨h 0, h 2, abs_le.1 (h 1)⟩, fun h k => by
      fin_cases k
      exacts [h.1, abs_le.2 h.2.2, h.2.1]⟩, h.cores_eq]
  refine ⟨Set.ext fun q => ⟨?_, ?_⟩, h.coupons, fun d hd => ?_, h.isOfArcs (by norm_num)⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨j, y, p, hy, hp, rfl⟩ := Encircled.mem_linesPicture_iff.1 hd
    exact ⟨j, y, abs_le.1 hy, p, hp, rfl⟩
  · rintro ⟨j, y, hy, p, hp, rfl⟩
    exact ⟨_, Encircled.mem_linesPicture_iff.2 ⟨j, y, p, abs_le.2 hy, hp, rfl⟩, rfl⟩
  · obtain ⟨-, -, -, hl, -⟩ := h.straight d hd.1 hd.2
    exact hl

namespace Canon.RibbonValue

open Skein Skein.Encircled Skein.RibbonLevel
open Skein.RibbonExamples (Space framedPoint)

universe v u

/-! ### The leaning circle -/

/-- The circle of the drawing, its heights scaled by `w`. -/
def leaning (w t : ℝ) : Space :=
  !₂[circlePoint true t 0, w * circlePoint true t 1, circlePoint true t 2]

/-- The framing of the leaning circle: radial at first, planar in the drawing at last. -/
def leaningField (w t : ℝ) : Space :=
  !₂[(1 - w) * cos (2 * π * t) - w * circleVel true t 1, w * circleVel true t 0,
    -((1 - w) * sin (2 * π * t))]

lemma leaning_one : leaning 1 = circlePoint true := funext fun t => by
  ext i; fin_cases i <;> simp [leaning]

lemma contDiff_leaning : ContDiff ℝ ∞ fun p : ℝ × ℝ => leaning p.1 p.2 :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [leaning, circlePoint] <;> fun_prop

lemma contDiff_leaningField : ContDiff ℝ ∞ fun p : ℝ × ℝ => leaningField p.1 p.2 :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [leaningField, circleVel] <;> fun_prop

lemma deriv_leaning (w t : ℝ) : deriv (leaning w) t =
    !₂[circleVel true t 0, w * circleVel true t 1, circleVel true t 2] := by
  have h : ∀ i : Fin 3, HasDerivAt (fun u => circlePoint true u i) (circleVel true t i) t :=
    fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_circlePoint true t)
  exact (hasDerivAt_coords (h 0) ((h 1).const_mul w) (h 2)).deriv

/-- The framing is nowhere tangent. -/
lemma leaningField_ne {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (t c : ℝ) :
    leaningField w t ≠ c • deriv (leaning w) t := by
  intro h
  rw [deriv_leaning] at h
  have e0 := congrArg (fun z : Space => z 0) h
  have e1 := congrArg (fun z : Space => z 1) h
  have e2 := congrArg (fun z : Space => z 2) h
  simp [leaningField, circleVel, side] at e0 e1 e2
  set C := cos (2 * π * t)
  set S := sin (2 * π * t)
  have hp : S ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq _
  set q := π / 10 * (3 * C + 4 * S) with hq
  have h1 : 1 - w + w * q * C = 0 := by
    linear_combination C * e0 + S * e2 - (1 - w) * hp
  have h2 : 3 / 2 * π * c = -(w * q * S) := by
    linear_combination S * e0 - C * e2 - 3 / 2 * π * c * hp
  have h3 : w * S = 0 := by
    have h : w * S * (w * q ^ 2 + (3 / 2 * π) ^ 2) = 0 := by
      linear_combination 3 / 2 * π * e1 + w * q * h2
    exact (mul_eq_zero.1 h).resolve_right (by have := hw.1; positivity)
  have h4 : 1 - w + 3 / 10 * π * w = 0 := by
    linear_combination h1 - 3 / 10 * π * w * hp + (3 / 10 * π * S - 4 / 10 * π * C) * h3
  nlinarith [pi_gt_three, hw.1, hw.2]

/-- The leaning circle as a framed knot. -/
def leaningCircle (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : SpatialFramedLink where
  numComponents := 1
  curve _ := leaning w
  smooth _ := contDiff_leaning.comp (f := fun t : ℝ => (w, t)) (by fun_prop)
  periodic _ t := by simp [leaning, circlePoint, mul_add]
  deriv_ne_zero _ t h := by
    rw [deriv_leaning] at h
    have e0 := congrArg (fun z : Space => z 0) h
    have e2 := congrArg (fun z : Space => z 2) h
    simp [circleVel, side, pi_ne_zero] at e0 e2
    simpa [e0, e2] using sin_sq_add_cos_sq (2 * π * t)
  eq_imp i j s t h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have e0 := congrArg (fun z : Space => z 0) h
    have e2 := congrArg (fun z : Space => z 2) h
    simp [leaning, circlePoint, side] at e0 e2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj e0 e2)
    refine ⟨-k, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
    push_cast
    linear_combination -hk
  framing _ := leaningField w
  isFraming _ := ⟨contDiff_leaningField.comp (f := fun t : ℝ => (w, t)) (by fun_prop),
    fun t => by simp [leaningField, circleVel, mul_add], leaningField_ne hw⟩

/-- A curve and its shift in one plane do not link. -/
lemma framingNumber_leaningCircle (i : Fin 1) :
    (leaningCircle 0 ⟨le_rfl, zero_le_one⟩).framingNumber i = 0 := by
  have hd : ∀ {f : ℝ → Space}, (∀ t, f t 1 = 0) → ∀ t, deriv f t 1 = 0 := fun {f} h t => by
    by_cases hf : DifferentiableAt ℝ f t
    · exact (((EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        hf.hasDerivAt).congr_deriv rfl).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (.of_forall h))
    · simp [deriv_zero_of_not_differentiableAt hf]
  refine (leaningCircle 0 _).framingNumber_eq_of_hasPushOffLinking i (.of_forall fun ε => ?_)
  have h0 : ∀ t, leaning 0 t 1 = 0 := fun t => by simp [leaning]
  have h1 : ∀ t, (leaning 0 t + ε • leaningField 0 t) 1 = 0 := fun t => by
    simp [leaning, leaningField]
  have hz : ∀ s t, (Matrix.of ![(deriv (leaning 0) s).ofLp,
      (deriv (fun t => leaning 0 t + ε • leaningField 0 t) t).ofLp,
      (leaning 0 s - (leaning 0 t + ε • leaningField 0 t)).ofLp]).det = 0 := fun s t =>
    Matrix.det_eq_zero_of_column_eq_zero 1 fun k => by
      fin_cases k
      exacts [hd h0 s, hd h1 t, by simpa [h0] using h1 t]
  show gaussLinkingIntegral (leaning 0) (fun t => leaning 0 t + ε • leaningField 0 t) = _
  simp only [gaussLinkingIntegral, hz, zero_div, intervalIntegral.integral_zero, mul_zero,
    Int.cast_zero]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The framing of the leant circle is that of a drawing. -/
lemma isPlanarFraming_leaningField : IsPlanarFraming true (leaningField 1) where
  smooth := contDiff_leaningField.comp (f := fun t : ℝ => (1, t)) (by fun_prop)
  periodic t := by simp [leaningField, circleVel, mul_add]
  planar t := by simp [leaningField]
  left t := by
    have h : circleVel true t 0 ≠ 0 ∨ circleVel true t 1 ≠ 0 := by
      by_contra! h
      obtain ⟨h0, h1⟩ := h
      simp [circleVel, pi_ne_zero] at h0 h1
      simpa [h0, show cos (2 * π * t) = 0 by linarith] using sin_sq_add_cos_sq (2 * π * t)
    simp only [leaningField, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases h with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (circleVel true t 1)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (circleVel true t 0)]

/-- The ribbons of the leant circle are those of the circle of the drawing. -/
lemma ribbons_leaningCircle_one (U : C) :
    (RibbonPicture.ofGraph ((leaningCircle 1 ⟨zero_le_one, le_rfl⟩).toFramedLink.toRibbonGraph
      (Coupon := CouponColour C) fun _ => U).1).ribbons =
      RibbonPicture.strandRibbon (circleBand true (leaningField 1)) (Icc 0 1) U := by
  set T := ((leaningCircle 1 ⟨zero_le_one, le_rfl⟩).toFramedLink.toRibbonGraph
    (Coupon := CouponColour C) fun _ => U).1
  have hb : ∀ i, T.band (.inl i) = circleBand true (leaningField 1) := fun i => funext fun t =>
    congrArg (fun p => framedPoint p (leaningField 1 t)) (congrFun leaning_one t)
  have key : ∀ i, RibbonPicture.strandRibbon (T.band (.inl i)) univ U =
      RibbonPicture.strandRibbon (circleBand true (leaningField 1)) (Icc 0 1) U := fun i => by
    rw [← hb i]
    exact framedPoints_univ (c := U) ⟨T.contMDiffOn_band (Sum.inl i),
      fun t _ => T.linearIndependent_band (Sum.inl i) (mem_univ t)⟩
      (T.isFramedLinkBand.periodic i)
  rw [RibbonPicture.ribbons_ofGraph]
  refine Subset.antisymm (iUnion_subset ?_) ((key ⟨0, Nat.one_pos⟩).symm.subset.trans
    (subset_iUnion (fun e => RibbonPicture.strandRibbon (T.band e) (T.domain e)
      (T.strandColour e)) (.inl ⟨0, Nat.one_pos⟩)))
  rintro (i | i)
  exacts [(key i).subset, i.elim0]

/-- **The circle round a row.** A flat circle of framing number zero round a straight row on the
lanes deforms off the graph into the circle of the drawing of the encircling. -/
theorem exists_encircled_row (R : ClosedGraph C) {s : List (TangleEnd C)}
    (hrow : IsStraightRow (RibbonPicture.ofGraph R.1) s (lane s.length) (-1) 1)
    (K : SpatialFramedLink) (hK : K.numComponents = 1)
    (hcurve : ∀ i u, K.curve i u =
      !₂[3 / 4 * cos (2 * π * u), 0, -(3 / 4 * sin (2 * π * u))])
    (hf : ∀ i, K.framingNumber i = 0) (U : C)
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    ∃ S : ClosedGraph C, (withLoops R K.toFramedLink (fun _ => U) hd).IsIsotopic S ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph R.1).restrict modelBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph S.1).restrict closedBox)
        (SlicedTangle.encircling true s U) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨L, v, hv⟩ := K
  obtain ⟨n, γ, hγs, hγp, hγd, hγe⟩ := L
  obtain rfl : n = 1 := hK
  obtain rfl : γ = fun _ => leaning 0 := funext fun i => funext fun u => (hcurve i u).trans (by
    ext k; fin_cases k <;> simp [leaning, circlePoint, side])
  -- the circle misses the graph while it leans
  have hbox : ∀ w ∈ Icc (0 : ℝ) 1, ∀ t, leaning w t ∈ modelBox := fun w hw t => by
    have h := (circlePoint_eq_arm true t).1
    have hc := abs_cos_le_one (2 * π * t)
    have hs := abs_sin_le_one (2 * π * t)
    intro k
    fin_cases k
    · simp [leaning, circlePoint, abs_mul]; linarith
    · simp only [leaning]
      show |w * circlePoint true t 1| < 1
      rw [abs_mul, abs_of_nonneg hw.1]
      nlinarith [hw.2, abs_nonneg (circlePoint true t 1)]
    · simp [leaning, circlePoint, side, abs_mul]; linarith
  have hoff : ∀ w ∈ Icc (0 : ℝ) 1, ∀ t, leaning w t ∉ R.1.image := fun w hw t hm => by
    have hcol : leaning w t ∈ columnBox (-1) 1 :=
      ⟨(hbox w hw t 0).le, (hbox w hw t 2).le, abs_le.1 (hbox w hw t 1).le⟩
    rw [← RibbonPicture.points_ofGraph] at hm
    rcases hm with hm | hm
    · obtain ⟨j, hj⟩ := hrow.exists_place hm hcol
      have e0 := congrArg (fun z : Space => z 0) hj
      have e2 := congrArg (fun z : Space => z 2) hj
      simp [leaning, circlePoint, side] at e0 e2
      have hp := sin_sq_add_cos_sq (2 * π * t)
      have := abs_lt.1 (abs_lane_lt (n := s.length) j)
      rw [e2] at hp
      nlinarith
    · obtain ⟨c, hc, p, hp⟩ := mem_iUnion₂.1 hm
      exact hrow.coupons.subset ⟨hc, p, hp.symm ▸ hcol⟩
  have hdisj : ∀ w (hw : w ∈ Icc (0 : ℝ) 1),
      Disjoint (leaningCircle w hw).toFramedLink.image R.1.image := fun w hw => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact hoff w hw t
  -- first the framing deforms, then the circle leans
  have i1 := withLoops_isIsotopic_of_framings R ⟨(leaningCircle 0 h0).toLink, v, hv⟩
    (leaningCircle 0 h0).framing (leaningCircle 0 h0).isFraming
    (fun i => SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq
      (L := (leaningCircle 0 h0).toLink) hv (leaningCircle 0 h0).isFraming i
      ((hf i).trans (framingNumber_leaningCircle i).symm))
    (fun _ => U) hd (hdisj 0 h0)
  have hσ : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have i2 := withLoops_isIsotopic_of_family R (L := (leaningCircle 0 h0).toFramedLink)
    (L' := (leaningCircle 1 h1).toFramedLink)
    (fun _ p => framedPoint (leaning (smoothTransition p.1) p.2)
      (leaningField (smoothTransition p.1) p.2)) (Equiv.refl (Fin 1))
    (fun _ => ?_) (fun u => (leaningCircle _ (hσ u)).toFramedLink.isFramedLinkBand)
    (fun i t => by simp; rfl) (fun i t => by simp; rfl)
    (fun u i t => hoff _ (hσ u) t) (fun _ => U) (hdisj 0 h0) (hdisj 1 h1)
  swap
  · have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (smoothTransition p.1, p.2) :=
      (smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have h := (contDiff_leaning.comp hs).contMDiff.prodMk (contDiff_leaningField.comp hs).contMDiff
    rw [chartedSpaceSelf_prod] at h
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp h
  refine ⟨withLoops R (leaningCircle 1 h1).toFramedLink (fun _ => U) (hdisj 1 h1),
    Relation.EqvGen.trans _ _ _ i1 i2, ?_⟩
  -- what the graph with the leant circle shows
  set S := withLoops R (leaningCircle 1 h1).toFramedLink (fun _ => U) (hdisj 1 h1)
  set P := RibbonPicture.ofGraph ((leaningCircle 1 h1).toFramedLink.toRibbonGraph
    (Coupon := CouponColour C) fun _ => U).1
  set A := (RibbonPicture.ofGraph R.1).restrict closedBox with hA
  have hS : RibbonPicture.ofGraph S.1 = P.union (RibbonPicture.ofGraph R.1) :=
    RibbonPicture.ofGraph_union _ R.1
      ((hdisj 1 h1).mono_left (FramedLink.image_toRibbonGraph _ _).le)
  have hPc : P.coupons = ∅ := subset_empty_iff.1 fun _ ⟨c, _⟩ => c.elim0
  have hPr : P.ribbons = RibbonPicture.strandRibbon (circleBand true (leaningField 1))
      (Icc 0 1) U := ribbons_leaningCircle_one U
  have hPm : ∀ d ∈ P.ribbons, d.framed.proj ∈ modelBox := fun d hd => by
    rw [hPr] at hd
    obtain ⟨t, -, q, -, rfl⟩ := hd
    have h := hbox 1 h1 t
    rwa [leaning_one] at h
  have hP : P.restrict closedBox = P := Prod.ext
    (Set.ext fun d => ⟨fun hd => hd.1, fun hd => ⟨hd, fun i => (hPm d hd i).le⟩⟩)
    (Set.ext fun c => ⟨fun hc => hc.1, fun hc => (hPc.subset hc).elim⟩)
  rw [hS, RibbonPicture.restrict_union, RibbonPicture.restrict_union, hP, ← hA]
  refine ⟨Prod.ext (union_eq_right.2 fun d hd => absurd (hPm d hd.1) hd.2)
    (union_eq_right.2 fun c hc => (hPc.subset hc.1).elim), ?_⟩
  obtain ⟨hAc, hAe, hAl, hAa⟩ := hrow.cube
  have hD := Encircled.isDrawing (o := true) (s := s) (f := fun _ => 1) (δ := U)
    (Coupon := CouponColour C) (fun _ => one_pos) isPlanarFraming_leaningField
  refine hD.of_cores_eq ?_ ?_ ?_ ?_
  · show _ '' (_ ∪ _) = _ '' (_ ∪ _)
    rw [image_union, image_union, union_comm, hPr]
    refine congrArg _ ?_
    exact hAc
  · show ∅ = _ ∪ _
    rw [hPc, hAe, union_empty]
  · rintro d (hd | hd)
    · obtain ⟨-, -, -, -, hl, -⟩ := exists_strand_of_mem (s := s) (f := fun _ => 1) (δ := U)
        (Coupon := CouponColour C) (d := d) (fun _ => one_pos) isPlanarFraming_leaningField
        (.inr (hPr ▸ hd))
      exact hl
    · exact hAl d hd
  · obtain ⟨n, b, x, hb, hinj, hr⟩ := hAa
    have hmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (b j t).proj ∈ R.1.image := fun j t ht => by
      rw [← RibbonPicture.points_ofGraph]
      exact .inl ⟨_, (hr.symm.subset (mem_iUnion.2 ⟨j, t, ht, 1, one_pos, rfl⟩)).1, rfl⟩
    have hoff' : ∀ t, circlePoint true t ∉ R.1.image := fun t => by
      have h := hoff 1 h1 t
      rwa [leaning_one] at h
    refine ⟨n + 1, Fin.cons (circleBand true (leaningField 1)) b, Fin.cons U x, fun i => ?_,
      fun i j u hu t ht e => ?_, Set.ext fun d => ?_⟩
    · induction i using Fin.cases with
      | zero => exact (RibbonExamples.contMDiff_framedPoint (contDiff_circlePoint true)
          isPlanarFraming_leaningField.smooth).contMDiffOn
      | succ i => exact hb i
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          have h : (0 : ℕ) < (leaningCircle 1 h1).numComponents := Nat.one_pos
          obtain ⟨-, k, rfl⟩ := (leaningCircle 1 h1).eq_imp ⟨0, h⟩ ⟨0, h⟩ u t
            ((congrFun leaning_one u).trans (e.trans (congrFun leaning_one t).symm))
          have hp := ((leaningCircle 1 h1).toFramedLink.isFramedLinkBand.periodic ⟨0, h⟩)
            |>.int_mul k u
          rw [mul_one] at hp
          show framedPoint (circlePoint true u) _ = framedPoint (circlePoint true (u + k)) _
          rw [← leaning_one]
          exact hp.symm
        | succ j => exact absurd (hmem j t ht) (e ▸ hoff' u)
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd (hmem i u hu) (e ▸ hoff' t)
        | succ j => exact hinj i j u hu t ht e
    · simp only [mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
      show d ∈ P.ribbons ∪ A.ribbons ↔ _
      rw [hPr, hr, mem_union, mem_iUnion]

end Canon.RibbonValue

end
