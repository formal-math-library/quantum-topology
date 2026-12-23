/-
The rim of a disc drawn as a curve on the surface on which it ends.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Push
import Canon.Lemmas.Links5.Proofs.PointTime
import Canon.Lemmas.Links5.Proofs.PolygonArch
import Canon.Lemmas.Links5.Proofs.PushedBorder
import Canon.Lemmas.Links5.Proofs.RimCurve

/-!
# The rim of a disc as a curve

The rim of a disc in the complement of a surface is a closed curve on the surface. It is drawn with
one arch in a polygon for each arc of the rim. The rim of a disc that ends on one side of the
surface is a simple closed curve, and it is null exactly when this curve is contractible.

## Main definitions

* `Links5.rimMap`: the rim, drawn on the surface.

## Main results

* `Links5.isRimCurve_rimMap`: the drawing runs through the same polygons and sides.
* `Links5.rimMap_injective`, `Links5.nonempty_circle_homeomorph_rim`: it is a simple closed curve.
* `Links5.isRimNull_iff_isContractibleCurve_rimMap`: null rims are contractible curves.
-/

open Set Topology Function Equiv
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern
open scoped NNReal

namespace Links5

variable {C : PatternedComplex} {P : C.Pattern} {D : (C.cut P).Pattern}

variable (P) in
/-- A first side for every polygon, from a side of the polygon. -/
noncomputable def firstSide (p : Point P.count) : Point P.count :=
  (Quotient.mk (Perm.SameCycle.setoid (P.arc * P.flipPoint)) p).out

/-- The first side is a side of the polygon. -/
theorem sameCycle_firstSide (p : Point P.count) :
    (P.arc * P.flipPoint).SameCycle (firstSide P p) p :=
  Quotient.mk_out (s := Perm.SameCycle.setoid (P.arc * P.flipPoint)) p

/-- A polygon has one first side. -/
theorem firstSide_eq {p p' : Point P.count} (h : (P.arc * P.flipPoint).SameCycle p p') :
    firstSide P p = firstSide P p' :=
  congrArg Quotient.out (Quotient.sound (s := Perm.SameCycle.setoid (P.arc * P.flipPoint)) h)

/-- The side of the surface at a point of the rim. -/
noncomputable def rimSide (q : {q // IsOnRim D q}) : Point P.count := q.2.choose

/-- The point lies beside its side. -/
theorem fst_eq_rimSide (q : {q // IsOnRim D q}) : q.1.1 = cutEquiv P (.beside (rimSide q)) :=
  q.2.choose_spec

/-- The side at a point is given by its dart. -/
theorem rimSide_eq {q : {q // IsOnRim D q}} {p : Point P.count}
    (h : q.1.1 = cutEquiv P (.beside p)) : rimSide q = p :=
  CutDart.beside.inj ((cutEquiv P).injective ((fst_eq_rimSide q).symm.trans h))

/-- The first dart of the lake of a point of the rim. -/
noncomputable def firstDart (q : {q // IsOnRim D q}) : Fin (C.cut P).size :=
  cutEquiv P (.beside (firstSide P (rimSide q)))

/-- It is a dart of the lake. -/
theorem sameRegion_firstDart (q : {q // IsOnRim D q}) :
    (C.cut P).SameRegion (firstDart q) q.1.1 := by
  obtain ⟨n, hn⟩ := (sameCycle_firstSide (rimSide q)).exists_nat_pow_eq
  refine ⟨n, ?_⟩
  rw [zpow_natCast, Perm.coe_pow, firstDart, iterate_next_beside, hn, fst_eq_rimSide]

/-- The steps from the first side to that of a point. -/
theorem pow_firstSide (q : {q // IsOnRim D q}) :
    ((P.arc * P.flipPoint) ^ dartDist (firstDart q) q.1.1) (firstSide P (rimSide q)) =
      rimSide q := by
  have h := (dartDist_spec (sameRegion_firstDart q)).2
  rw [firstDart, iterate_next_beside] at h
  exact (rimSide_eq h.symm).symm

/-- Both ends of an arc of the rim are in one polygon. -/
theorem firstSide_rimChanges_zero (q : {q // IsOnRim D q}) :
    firstSide P (rimSide (rimChanges D 0 q)) = firstSide P (rimSide q) := by
  obtain ⟨n, hn⟩ := (D.sameRegion_arc q.1).exists_nat_pow_eq
  refine (firstSide_eq ⟨n, ?_⟩).symm
  rw [fst_eq_rimSide q, Perm.coe_pow, iterate_next_beside] at hn
  exact (rimSide_eq (q := rimChanges D 0 q) hn.symm).symm

/-- The time of a point of the rim on the way round its polygon. -/
noncomputable def rimTime (q : {q // IsOnRim D q}) : ℝ := pointTime (firstDart q) q.1

/-- The place over which a point of an arc of the rim is drawn. -/
noncomputable def archPlace (q : {q // IsOnRim D q}) (z : stdSimplex ℝ (Fin 2)) : ℝ :=
  rimTime q + z 1 / 2 * (rimTime (rimChanges D 0 q) - rimTime q)

/-- A point of an arc of the rim, drawn as an arch in a polygon. -/
noncomputable def drawArc (s : Fin 3 → Perm (Point P.count)) (q : {q // IsOnRim D q})
    (z : stdSimplex ℝ (Fin 2)) : FlagSpace s :=
  arch s (firstSide P (rimSide q)) (rimTime q) (rimTime (rimChanges D 0 q)) (archPlace q z)

/-- Both halves of an arc meet in its middle. -/
theorem drawArc_rimChanges_zero (s : Fin 3 → Perm (Point P.count)) (q : {q // IsOnRim D q})
    {z : stdSimplex ℝ (Fin 2)} (hz : z 0 = 0) :
    drawArc s (rimChanges D 0 q) z = drawArc s q z := by
  have h1 : z 1 = 1 := by linarith [stdSimplex.add_eq_one z]
  have e : rimChanges D 0 (rimChanges D 0 q) = q := Subtype.ext (D.arc_arc q)
  rw [drawArc, firstSide_rimChanges_zero, e, arch_comm, drawArc, archPlace, archPlace, e, h1]
  congr 1
  ring

/-- The end of an arc of the rim is on its side. -/
theorem drawArc_of_eq_zero {s : Fin 3 → Perm (Point P.count)} (h0 : s 0 = P.arc)
    (h1 : s 1 = P.flipPoint) (q : {q // IsOnRim D q}) {z : stdSimplex ℝ (Fin 2)} (hz : z 1 = 0) :
    drawArc s q z = .point s (if Int.fract (rimTime q) < 1 / 2 then P.arc (rimSide q) else
      rimSide q) (overRim (rimTime q) 0) := by
  rw [drawArc, archPlace, hz, zero_div, zero_mul, add_zero, arch, sub_self, zero_mul,
    Real.toNNReal_zero, overPolygon, walkFlag_floor, h0, h1, rimTime, floor_pointTime, zpow_natCast,
    pow_firstSide]

/-- The next arc of the rim starts at the same point, seen from the other polygon. -/
theorem fract_rimTime_rimChanges_one {q : {q // IsOnRim D q}}
    (hk : C.kind (rimSide q).1 = .glued) :
    Int.fract (rimTime (rimChanges D 1 q)) = 1 - Int.fract (rimTime q) := by
  have hf : ∀ p, edgeTime (D.flipPoint p) = 1 - edgeTime p := fun p =>
    edgeTime_eq_one_sub (by rw [fst_flipPoint, D.count_flip]) (D.val_flipPoint p)
  have hg : edgeTime (D.gluePoint (D.flipPoint q.1)) = 1 - edgeTime (D.flipPoint q.1) :=
    edgeTime_eq_one_sub (by rw [fst_gluePoint, D.count_glue]) (D.val_gluePoint (by
      rw [fst_flipPoint, fst_eq_rimSide q, cut_flip, cut_kind]
      exact hk))
  rw [rimTime, fract_pointTime, rimTime, fract_pointTime]
  show edgeTime (D.flipPoint (D.gluePoint (D.flipPoint q.1))) = _
  rw [hf, hg, hf]
  ring

/-- Points of an arc are drawn continuously. -/
theorem continuous_drawArc {s : Fin 3 → Perm (Point P.count)} (hs : ∀ p, s 0 (s 0 p) = p)
    (q : {q // IsOnRim D q}) : Continuous (drawArc s q) := by
  have hz : Continuous fun z : stdSimplex ℝ (Fin 2) => z 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have hy : Continuous fun z : stdSimplex ℝ (Fin 2) => archPlace q z :=
    continuous_const.add ((hz.div_const 2).mul continuous_const)
  exact (continuous_overPolygon hs _).comp (hy.prodMk (continuous_real_toNNReal.comp
    ((hy.sub continuous_const).mul (continuous_const.sub hy))))

variable (D) in
/-- The rim, drawn on the surface. -/
noncomputable def rimMap : C(Rim D, PatternSurface P) where
  toFun := FlagSpace.lift (F := drawArc (surfaceChanges P)) fun i q z hz => by
    fin_cases i
    · exact drawArc_rimChanges_zero _ q hz
    · have hz : z 1 = 0 := hz
      by_cases hk : C.kind (rimSide q).1 = .glued
      · have hq : rimSide (rimChanges D 1 q) = P.gluePoint (P.arc (rimSide q)) :=
          rimSide_eq ((fst_rimStep (fst_eq_rimSide q)).trans (by rw [if_pos hk]))
        have ht := fract_rimTime_rimChanges_one hk
        show drawArc _ (rimChanges D 1 q) z = _
        have h0 := Int.fract_nonneg (rimTime q)
        have h1 := Int.fract_lt_one (rimTime q)
        rw [drawArc_of_eq_zero rfl rfl _ hz, drawArc_of_eq_zero rfl rfl _ hz, hq, ht,
          overRim_congr (y' := rimTime q) (by rw [norm_coe_eq_min, norm_coe_eq_min, ht, min_comm,
            sub_sub_cancel])]
        have h2 : (overRim (rimTime q) 0).1 2 = 0 := by simp [overRim]
        rcases lt_trichotomy (Int.fract (rimTime q)) (1 / 2) with h | h | h
        · rw [if_pos h, if_neg (by linarith)]
          exact FlagSpace.point_step h2 _
        · rw [if_neg h.ge.not_gt, if_neg (by linarith)]
          refine (FlagSpace.point_step h2 _).trans (FlagSpace.point_step (i := 0) ?_ _)
          show (1 - 2 * ‖((rimTime q : ℝ) : UnitAddCircle)‖) / (1 + (0 : ℝ≥0)) = 0
          rw [norm_coe_eq_min, h]
          norm_num
        · rw [if_neg h.le.not_gt, if_pos (by linarith), P.arc_gluePoint, P.arc_arc]
          exact FlagSpace.point_step h2 _
      · exact congrArg (drawArc _ · z) (Subtype.ext (rimStep_eq_self (fst_eq_rimSide q) hk))
  continuous_toFun := FlagSpace.continuous_iff.2 (continuous_drawArc P.arc_arc)

/-- The ends of arcs of the rim are no corners of polygons. -/
theorem overRim_rimTime_ne (q : {q // IsOnRim D q}) : (overRim (rimTime q) 0).1 1 ≠ 0 := by
  have h : Int.fract (rimTime q) ∈ Ioo 0 1 :=
    (fract_pointTime (firstDart q) q.1).symm ▸ edgeTime_mem_Ioo q.1
  show 2 * ‖((rimTime q : ℝ) : UnitAddCircle)‖ / (1 + (0 : ℝ≥0)) ≠ 0
  rw [norm_coe_eq_min]
  have := lt_min h.1 (sub_pos.2 h.2)
  simpa using this.ne'

variable (D) in
/-- The map of the rim draws the rim. -/
theorem isRimCurve_rimMap : IsRimCurve (rimMap D) := by
  refine ⟨⟨FlagSpace.lift (F := drawArc (polygonChanges P)) fun i q z hz => ?_,
    FlagSpace.continuous_iff.2 (continuous_drawArc P.arc_arc)⟩, fun q z => rfl, fun q p hp => ?_⟩
  · fin_cases i
    exacts [drawArc_rimChanges_zero _ q hz, rfl]
  · obtain rfl := rimSide_eq hp
    refine ⟨overRim (rimTime q) 0, overRim_rimTime_ne q, by simp [overRim], ?_⟩
    show drawArc _ q _ = _ ∨ drawArc _ q _ = _
    rw [drawArc_of_eq_zero rfl rfl _ (by simp)]
    split_ifs
    exacts [.inr rfl, .inl rfl]

/-- The times of the ends of an arc are told from the first dart of its lake. -/
theorem rimTime_rimChanges_zero (q : {q // IsOnRim D q}) :
    rimTime (rimChanges D 0 q) = pointTime (firstDart q) (D.arc q.1) := by
  rw [rimTime, firstDart, firstSide_rimChanges_zero]
  rfl

variable {s : Point P.count → Bool} {b : Bool}

/-- Places on the first way round a polygon are told by their sides. -/
theorem floor_eq_of_zpow_eq {x : Point P.count} {y y' : ℝ}
    (h : y ∈ Ico 0 (minimalPeriod (C.cut P).next (cutEquiv P (.beside x)) : ℝ))
    (h' : y' ∈ Ico 0 (minimalPeriod (C.cut P).next (cutEquiv P (.beside x)) : ℝ))
    (e : ((P.arc * P.flipPoint) ^ ⌊y⌋) x = ((P.arc * P.flipPoint) ^ ⌊y'⌋) x) : ⌊y⌋ = ⌊y'⌋ := by
  rw [← Int.natCast_floor_eq_floor h.1, ← Int.natCast_floor_eq_floor h'.1] at e ⊢
  rw [zpow_natCast, zpow_natCast] at e
  refine congrArg Nat.cast (iterate_injOn_Iio_minimalPeriod ((Nat.floor_lt h.1).2 h.2)
    ((Nat.floor_lt h'.1).2 h'.2) ?_)
  dsimp only
  rw [iterate_next_beside, iterate_next_beside, e]

/-- A point of an edge is told by its weight at one end. -/
theorem eq_of_apply_one_eq {z z' : stdSimplex ℝ (Fin 2)} (h : z 1 = z' 1) : z = z' := by
  have h1 := stdSimplex.add_eq_one z
  have h2 := stdSimplex.add_eq_one z'
  ext i
  fin_cases i
  exacts [show z 0 = z' 0 by linarith, h]

/-- Points of arcs of the rim inside the polygons are drawn apart. -/
theorem point_eq_of_drawArc_eq (h : IsCompressor D s b) {q q' : {q // IsOnRim D q}}
    {z z' : stdSimplex ℝ (Fin 2)} (hz : z 1 ≠ 0)
    (e : drawArc (surfaceChanges P) q z = drawArc (surfaceChanges P) q' z') :
    FlagSpace.point (rimChanges D) q z = .point _ q' z' := by
  have hs := h.coorientation
  have hcyc := sameRegion_firstDart q
  have hcyc' := sameRegion_firstDart q'
  have hz0 : ∀ z : stdSimplex ℝ (Fin 2), 0 ≤ z 1 := fun z => z.2.1 1
  have hz1 : ∀ z : stdSimplex ℝ (Fin 2), z 1 ≤ 1 := fun z => by
    linarith [stdSimplex.add_eq_one z, show 0 ≤ z 0 from z.2.1 0]
  have hne : ∀ q : {q // IsOnRim D q}, rimTime (rimChanges D 0 q) ≠ rimTime q := fun q e => by
    rw [rimTime_rimChanges_zero] at e
    exact D.arc_ne q.1 (pointTime_injOn ((sameRegion_firstDart q).trans (D.sameRegion_arc q.1))
      (sameRegion_firstDart q) e)
  -- the place of the point is between those of the ends
  have hY : ∀ (q : {q // IsOnRim D q}) z,
      archPlace q z ∈ uIcc (rimTime q) (rimTime (rimChanges D 0 q)) :=
    fun q z => (convex_uIcc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc
      ⟨div_nonneg (hz0 z) zero_le_two, (half_le_self (hz0 z)).trans (hz1 z)⟩
  have hH : ∀ (q : {q // IsOnRim D q}) z,
      (archPlace q z - rimTime q) * (rimTime (rimChanges D 0 q) - archPlace q z) =
        z 1 / 2 * (1 - z 1 / 2) * (rimTime (rimChanges D 0 q) - rimTime q) ^ 2 := fun q z => by
    rw [archPlace]
    ring
  have hH0 : ∀ (q : {q // IsOnRim D q}) z, 0 ≤
      (archPlace q z - rimTime q) * (rimTime (rimChanges D 0 q) - archPlace q z) := fun q z => by
    rw [hH]
    exact mul_nonneg (mul_nonneg (by linarith [hz0 z]) (by linarith [hz1 z])) (sq_nonneg _)
  replace e : overPolygon (surfaceChanges P) (firstSide P (rimSide q)) (archPlace q z) _ =
    overPolygon (surfaceChanges P) (firstSide P (rimSide q')) (archPlace q' z') _ := e
  have eH := (overRim_inj.1 (FlagSpace.point_eq_point_iff.1 e).1).1
  -- both points are over one place of one polygon
  have hside : ∀ q : {q // IsOnRim D q}, s (firstSide P (rimSide q)) = !b := fun q => by
    rw [(sameCycle_firstSide (rimSide q)).apply_eq_of_invariant (u := s) fun p => by
      rw [Perm.mul_apply, hs.arc, hs.flip, Bool.not_not], ← h.side q.1 _ (fst_eq_rimSide q),
      Bool.not_not]
  have hpos : 0 < (archPlace q z - rimTime q) *
      (rimTime (rimChanges D 0 q) - archPlace q z) := by
    rw [hH]
    exact mul_pos (mul_pos (half_pos ((hz0 z).lt_of_ne' hz)) (by linarith [hz1 z]))
      (sq_pos_of_ne_zero (sub_ne_zero.2 (hne q)))
  obtain ⟨hfr, hw⟩ := eq_of_overPolygon_eq P.arc_arc P.flipPoint_flipPoint hs.arc hs.flip
    ((hside q).trans (hside q').symm) (Real.toNNReal_pos.2 hpos).ne' e
  rw [Real.toNNReal_eq_toNNReal_iff (hH0 q z) (hH0 q' z')] at eH
  have hx : firstSide P (rimSide q') = firstSide P (rimSide q) :=
    firstSide_eq ((sameCycle_firstSide (rimSide q')).symm.trans ((Perm.SameCycle.trans ⟨_, hw⟩
      (Perm.SameCycle.symm ⟨_, rfl⟩)).symm.trans (sameCycle_firstSide (rimSide q))))
  have hd : firstDart q' = firstDart q := congrArg (fun x => cutEquiv P (.beside x)) hx
  have hI : ∀ (q : {q // IsOnRim D q}) z,
      archPlace q z ∈ Ico 0 (minimalPeriod (C.cut P).next (firstDart q) : ℝ) := fun q z => by
    have hc := sameRegion_firstDart q
    refine ordConnected_Ico.uIcc_subset (pointTime_mem_Ico hc) ?_ (hY q z)
    rw [rimTime_rimChanges_zero]
    exact pointTime_mem_Ico (hc.trans (D.sameRegion_arc q.1))
  have hYY : archPlace q z = archPlace q' z' := by
    rw [← Int.floor_add_fract (archPlace q z), hfr, floor_eq_of_zpow_eq (hI q z) (hd ▸ hI q' z')
      (hx ▸ hw), Int.floor_add_fract]
  by_cases h₁ : q' = q
  · subst h₁
    rw [archPlace, archPlace, add_right_inj, mul_left_inj' (sub_ne_zero.2 (hne q')),
      div_left_inj' two_ne_zero] at hYY
    rw [eq_of_apply_one_eq hYY]
  by_cases h₂ : q' = rimChanges D 0 q
  · have harc : rimChanges D 0 (rimChanges D 0 q) = q := Subtype.ext (D.arc_arc q.1)
    subst h₂
    rw [archPlace, archPlace, harc] at hYY
    have h3 : (z 1 + z' 1 - 2) * (rimTime (rimChanges D 0 q) - rimTime q) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 (hne q))
    have h5 : z 1 = 1 := by linarith [hz1 z, hz1 z']
    rw [eq_of_apply_one_eq (z := z') (z' := z) (by linarith)]
    exact (FlagSpace.point_step (i := 0)
      (show z 0 = 0 by linarith [stdSimplex.add_eq_one z]) q).symm
  -- different arches do not meet
  have h₃ : q'.1 ≠ q.1 := fun e => h₁ (Subtype.ext e)
  have h₄ : q'.1 ≠ D.arc q.1 := fun e => h₂ (Subtype.ext e)
  have hc : (C.cut P).SameRegion (firstDart q) q'.1.1 := hd ▸ hcyc'
  have ha := hcyc.trans (D.sameRegion_arc q.1)
  have hca := hc.trans (D.sameRegion_arc q'.1)
  have e₁ : rimTime q = pointTime (firstDart q) q.1 := rfl
  have e₂ := rimTime_rimChanges_zero q
  have e₃ : rimTime q' = pointTime (firstDart q) q'.1 := by rw [rimTime, hd]
  have e₄ := hd ▸ rimTime_rimChanges_zero q'
  have hYq := hY q z
  have hYq' := hYY ▸ hY q' z'
  rw [← hYY, e₁, e₂, e₃, e₄] at eH
  rw [e₁, e₂] at hYq
  rw [e₃, e₄] at hYq'
  refine absurd eH (height_ne_of_unlinked hYq hYq' (fun e => h₃ (pointTime_injOn hc hcyc e))
    (fun e => h₄ (pointTime_injOn hc ha e)) (fun e => h₄ ?_) (fun e => h₃ ?_)
    ⟨pointTime_arc_mem_uIoo D hcyc hc, fun h => ?_⟩)
  · rw [← pointTime_injOn hca hcyc e, D.arc_arc]
  · exact D.arc.injective (pointTime_injOn hca ha e)
  · simpa [D.arc_arc] using pointTime_arc_mem_uIoo D hcyc hca h

/-- The rim of a compressor does not end in the boundary. -/
theorem kind_rimSide (h : IsCompressor D s b) (q : {q // IsOnRim D q}) :
    C.kind (rimSide q).1 = .glued := by
  by_contra hk
  have e : (D.flipPoint q.1).1 = cutEquiv P (.along (rimSide q)) := by
    rw [fst_flipPoint, fst_eq_rimSide q, cut_flip]
    rfl
  obtain ⟨p, hp⟩ := h.lake (D.flipPoint q.1) (by rw [e, cut_kind]; exact hk)
  exact nomatch (cutEquiv P).injective (e.symm.trans hp)

/-- A point of the rim is told by its side and its place there. -/
theorem eq_of_rimSide_eq {q q' : {q // IsOnRim D q}} (h : rimSide q' = rimSide q)
    (ht : Int.fract (rimTime q') = Int.fract (rimTime q)) : q' = q := by
  have hd : firstDart q' = firstDart q := congrArg (fun p => cutEquiv P (.beside (firstSide P p))) h
  have h1 : q'.1.1 = q.1.1 := by rw [fst_eq_rimSide, h, ← fst_eq_rimSide]
  have hc : (C.cut P).SameRegion (firstDart q) q'.1.1 := hd ▸ sameRegion_firstDart q'
  refine Subtype.ext (pointTime_injOn hc (sameRegion_firstDart q) ?_)
  rw [rimTime, rimTime, fract_pointTime, fract_pointTime] at ht
  rw [pointTime, pointTime, ht, h1]

/-- The rim of a compressor is a simple curve. -/
theorem rimMap_injective (h : IsCompressor D s b) : Injective (rimMap D) := by
  intro u u' e
  obtain ⟨q, z, rfl⟩ := FlagSpace.exists_point u
  obtain ⟨q', z', rfl⟩ := FlagSpace.exists_point u'
  replace e : drawArc (surfaceChanges P) q z = drawArc (surfaceChanges P) q' z' := e
  by_cases hz : z 1 = 0
  · by_cases hz' : z' 1 = 0
    · rw [drawArc_of_eq_zero rfl rfl _ hz, drawArc_of_eq_zero rfl rfl _ hz'] at e
      obtain rfl := eq_of_apply_one_eq (hz.trans hz'.symm)
      suffices hq : q' = q ∨ q' = rimChanges D 1 q by
        rcases hq with rfl | rfl
        · rfl
        · exact (FlagSpace.point_step hz q).symm
      have hs := h.coorientation
      have hk := kind_rimSide h q
      have hp : ∀ q : {q // IsOnRim D q}, s (rimSide q) = !b := fun q => by
        rw [← h.side q.1 _ (fst_eq_rimSide q), Bool.not_not]
      have hq : rimSide (rimChanges D 1 q) = P.gluePoint (P.arc (rimSide q)) :=
        rimSide_eq ((fst_rimStep (fst_eq_rimSide q)).trans (by rw [if_pos hk]))
      have hf := fract_rimTime_rimChanges_one hk
      obtain ⟨ez, hsh⟩ := FlagSpace.point_eq_point_iff.1 e
      have ht := (overRim_inj.1 ez).2
      rw [norm_coe_eq_min, norm_coe_eq_min] at ht
      have hz0 : (overRim (rimTime q) 0).1 0 = 0 → Int.fract (rimTime q) = 1 / 2 := fun e => by
        have e : (1 - 2 * ‖((rimTime q : ℝ) : UnitAddCircle)‖) / (1 + (0 : ℝ≥0)) = 0 := e
        rw [norm_coe_eq_min] at e
        simp at e
        grind
      have hg : ∀ p : Point P.count, C.kind p.1 = .glued → s (P.gluePoint p) = !s p := hs.glue
      have hka := (P.kind_arc (rimSide q)).trans hk
      have key := eq_of_sharesCells_side (overRim_rimTime_ne q) hsh
      split_ifs at key with h₁ h₂ h₂
      · rcases key with e | e | ⟨e, -⟩
        · exact .inl (eq_of_rimSide_eq (P.arc.injective e) (by grind))
        · have := congrArg s e
          simp [hp, hs.arc, hg _ hka] at this
        · exact absurd (hz0 e) h₂.ne
      · rcases key with e | e | ⟨e, -⟩
        · have := congrArg s e
          simp [hp, hs.arc] at this
        · refine .inr (eq_of_rimSide_eq ?_ (by grind))
          rw [hq, ← P.arc_gluePoint, ← e, P.arc_arc]
        · grind
      · rcases key with e | e | ⟨e, -⟩
        · have := congrArg s e
          simp [hp, hs.arc] at this
        · exact .inr (eq_of_rimSide_eq (e.trans hq.symm) (by grind))
        · exact absurd (hz0 e) h₂.ne
      · rcases key with e | e | ⟨e, e' | e'⟩
        · exact .inl (eq_of_rimSide_eq e (by grind))
        · have := congrArg s e
          simp [hp, hg _ hk] at this
        · have := congrArg s e'
          simp [hp, hs.arc] at this
        · refine .inr (eq_of_rimSide_eq ?_ (by grind))
          rw [hq, ← P.arc_gluePoint, e']
    · exact (point_eq_of_drawArc_eq h hz' e.symm).symm
  · exact point_eq_of_drawArc_eq h hz e

/-- A point of a compressor is on the rim where its region is not glued. -/
theorem isOnRim_iff (h : IsCompressor D s b) {q : Point D.count} :
    IsOnRim D q ↔ D.gluePoint q = q := by
  constructor
  · rintro ⟨p, hp⟩
    exact D.gluePoint_eq_self (by rw [hp, cut_kind]; simp [cutKind])
  · exact fun e => h.lake q fun hk => ((C.cut P).glue_ne_iff q.1).2 hk <| by
      rw [← D.fst_gluePoint, e]

/-- **The rim of a compressor is a circle.** -/
theorem nonempty_circle_homeomorph_rim (h : IsCompressor D s b) (hD : D.IsDisc) :
    Nonempty (Circle ≃ₜ Rim D) := by
  obtain ⟨hconn, hχ, q₀, hq₀⟩ := hD
  have hfix := D.gluePoint_eq_self (p := q₀) (by rw [hq₀]; decide)
  have hne : ∀ q : {q // IsOnRim D q}, D.gluePoint (D.flipPoint q.1) ≠ D.flipPoint q.1 := by
    intro q e
    obtain ⟨p, hp⟩ := (isOnRim_iff h).2 e
    rw [fst_flipPoint, fst_eq_rimSide q, cut_flip] at hp
    exact nomatch (cutEquiv P).injective hp
  have hs : HasSimpleCorners D.flipPoint D.gluePoint :=
    ⟨fun q hq => hne ⟨q, (isOnRim_iff h).2 hq⟩, fun q hq =>
      (isOnRim_iff h).1 ((isOnRim_iff h).2 hq).rimStep⟩
  have : Nonempty {q // IsOnRim D q} := ⟨⟨q₀, (isOnRim_iff h).2 hfix⟩⟩
  refine nonempty_circle_homeomorph (fun q => Subtype.ext (D.arc_arc q.1))
    (fun q e => D.arc_ne q.1 (congrArg Subtype.val e))
    (fun q => Subtype.ext (rimStep_rimStep q.1))
    (fun q e => hne q (D.flipPoint.injective ((congrArg Subtype.val e).trans
      (D.flipPoint_flipPoint q.1).symm))) fun q q' => ?_
  let f : {q // D.gluePoint q = q} → {q // IsOnRim D q} := fun q => ⟨q.1, (isOnRim_iff h).2 q.2⟩
  exact StateCircles.circleSetoid_le (r := Setoid.comap f
    (StateCircles.circleSetoid (rimChanges D 0) (rimChanges D 1)))
    (fun q => StateCircles.circleSetoid_left (rimChanges D 0) (rimChanges D 1) (f q))
    (fun q => by
      have := StateCircles.circleSetoid_right (rimChanges D 0) (rimChanges D 1) (f q)
      rwa [show rimChanges D 1 (f q) = f (otherSide D.isBorderedSurface q) from
        Subtype.ext (hs.otherSide_apply D.isBorderedSurface q).symm] at this)
    (circleSetoid_borderChanges D.isBorderedSurface hconn.flags hχ
      ⟨q.1, (isOnRim_iff h).1 q.2⟩ ⟨q'.1, (isOnRim_iff h).1 q'.2⟩)

/-- **The rim of a disc is a contractible curve exactly when it is null.** The disc ends on one side
of the surface; its rim is drawn there as a simple closed curve. -/
theorem isRimNull_iff_isContractibleCurve_rimMap (h : IsCompressor D s b) (hD : D.IsDisc) :
    IsRimNull D ↔ Surface.IsContractibleCurve (range (rimMap D)) := by
  obtain ⟨e⟩ := nonempty_circle_homeomorph_rim h hD
  have hi := rimMap_injective h
  refine isRimNull_iff_isContractibleCurve (isRimCurve_rimMap D) hi ⟨rimMap D ∘ e, ?_, ?_⟩
  · exact ((rimMap D).continuous.isClosedEmbedding hi).isEmbedding.comp e.isEmbedding
  · exact e.surjective.range_comp _

end Links5
