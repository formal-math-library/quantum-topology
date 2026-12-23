/-
The skein of the crossing and curl relations against the skeins with the relations of the circles.
-/
import Canon.Lemmas.Homfly.CrossingCurlForms
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.RefinedNotions.CrossingCurl.CircleValue

/-!
# The relations of the circles

In the skein of the crossing and curl relations a small circle beside a tangle with a point counts
`(v⁻¹ - v) / z`. So with distinguished points this skein has the relations of the circles, and
without them one relation is missing, the value of one circle alone.

## Main results

* `RefinedNotions.CrossingCurl.exists_equiv_surfaceSkein`: with distinguished points the skein is
  `Homfly.SurfaceSkein`.
* `RefinedNotions.CrossingCurl.ker_toClosedSkein`: without them one relation leads to
  `Homfly.ClosedSkein`.
-/

noncomputable section

namespace RefinedNotions.CrossingCurl

open Homfly Set
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F F' Qin Qout : Set ℂ} {L : FramedCurves}

/-! ### Small circles alone -/

/-- A tangle of a surface is one of every larger surface. -/
theorem isSurfaceTangle_mono (h : F ⊆ F') (hL : IsSurfaceTangle F Qin Qout L) :
    IsSurfaceTangle F' Qin Qout L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hL
  have hU : thickening F ⊆ thickening F' := preimage_mono (interior_mono h)
  exact ⟨h1, h2, h3, h4, h5, fun i t ht => hU (h6 i t ht), fun j t => hU (h7 j t), h8⟩

/-- Isotopic tangles of a surface are isotopic in every larger surface. -/
theorem mk_eq_mk_of_subset (h : F ⊆ F') {L L' : FramedCurves} (hL : IsSurfaceTangle F Qin Qout L)
    (hL' : IsSurfaceTangle F Qin Qout L')
    (e : Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨L, hL⟩ =
      Quot.mk _ ⟨L', hL'⟩) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F' Qin Qout))
      ⟨L, isSurfaceTangle_mono h hL⟩ = Quot.mk _ ⟨L', isSurfaceTangle_mono h hL'⟩ := by
  let ι : {L // IsSurfaceTangle F Qin Qout L} → {L // IsSurfaceTangle F' Qin Qout L} :=
    fun T => ⟨T.1, isSurfaceTangle_mono h T.2⟩
  have hι : ∀ T T', FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout) T T' →
      FramedCurves.Isotopic (IsSurfaceTangle F' Qin Qout) (ι T) (ι T') :=
    fun _ _ ⟨m, n, a, af, c, cf, h1, h2, h3, h4⟩ =>
      ⟨m, n, a, af, c, cf, h1, h2, fun u hu => isSurfaceTangle_mono h (h3 u hu), h4⟩
  exact congrArg (Quot.map ι hι) e

/-- All small circles beside a tangle have one class, also where there is no tangle. -/
theorem mk_addRing_eq_mk_addRing (hL : IsSurfaceTangle F Qin Qout L)
    (hU : IsPreconnected (thickening F \ curveSet L)) {φ φ' : R3 → R3} (hφ : IsBallBeside F L φ)
    (h0 : 0 < (fderiv ℝ φ 0).det) (hφ' : IsBallBeside F L φ') (h0' : 0 < (fderiv ℝ φ' 0).det) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, hφ.isSurfaceTangle hL⟩ =
      Quot.mk _ ⟨_, hφ'.isSurfaceTangle hL⟩ := by
  by_cases hne : (curveSet L ∪ (thickening F)ᶜ).Nonempty
  · exact mk_addRing_eq hL hne hU hφ h0 hφ' h0' _ _
  -- in the whole space both circles lie over a disc
  obtain ⟨ht, hc⟩ := union_empty_iff.1 (not_nonempty_iff_eq_empty.1 hne)
  have hB : Bornology.IsBounded (φ '' Metric.closedBall 0 1 ∪ φ' '' Metric.closedBall 0 1) :=
    (((isCompact_closedBall 0 1).image hφ.contDiff.continuous).union
      ((isCompact_closedBall 0 1).image hφ'.contDiff.continuous)).isBounded
  obtain ⟨r, hr0, hr⟩ := hB.subset_ball_lt 0 0
  have hD : interior (Metric.closedBall (0 : ℂ) r) = Metric.ball 0 r :=
    interior_closedBall _ hr0.ne'
  have hm : ∀ p ∈ Metric.ball (0 : R3) r, p ∈ thickening (Metric.closedBall 0 r) := fun p hp => by
    rw [thickening, hD, mem_preimage, mem_ball_zero_iff]
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg p)).2.trans_lt (mem_ball_zero_iff.1 hp)
    rw [← Complex.normSq_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [shadow, Complex.normSq_apply]
    nlinarith [sq_nonneg (p 2)]
  have hd : ∀ {h : R3 → R3}, IsBallBeside F L h → h '' Metric.closedBall 0 1 ⊆ Metric.ball 0 r →
      IsBallBeside (Metric.closedBall 0 r) L h := fun h hs =>
    ⟨h.1, h.2, h.3, fun x hx => ⟨hm _ (hs (mem_image_of_mem _ hx)), (h.4 x hx).2⟩⟩
  have hL' : IsSurfaceTangle (Metric.closedBall 0 r) Qin Qout L := by
    obtain ⟨h1, h2, h3, h4, h5, -, -, h8⟩ := hL
    exact ⟨h1, h2, h3, h4, h5,
      fun i t hi => absurd (arc_mem_curveSet L i (Ioo_subset_Icc_self hi)) (ht ▸ notMem_empty _),
      fun j t => absurd (circle_mem_curveSet L j t) (ht ▸ notMem_empty _), h8⟩
  have hφr := hd hφ (subset_union_left.trans hr)
  have hφr' := hd hφ' (subset_union_right.trans hr)
  have hs : ∀ w : ℂ, shadow (Knot.BallCurve.vec w.re w.im 0) = w := fun w => by simp [shadow]
  refine mk_eq_mk_of_subset (F := Metric.closedBall 0 r) (fun w _ => ?_) (hφr.isSurfaceTangle hL')
    (hφr'.isSurfaceTangle hL') (mk_addRing_eq hL' ⟨Knot.BallCurve.vec r 0 0, Or.inr fun h => ?_⟩ ?_
      hφr h0 hφr' h0' _ _)
  · have h : Knot.BallCurve.vec w.re w.im 0 ∈ thickening F := compl_empty_iff.1 hc ▸ mem_univ _
    exact hs w ▸ interior_subset h
  · rw [thickening, hD, mem_preimage] at h
    have := hs r
    simp at this
    simp [this, abs_of_pos hr0] at h
  · rw [ht, sdiff_empty]
    exact isPreconnected_thickening (hD ▸ (convex_ball 0 r).isPreconnected)

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-! ### With distinguished points -/

/-- A tangle with a distinguished point has a point. -/
theorem points_ne_empty (hL : IsSurfaceTangle F Qin Qout L) (hQ : (Qin ∪ Qout).Nonempty) :
    L.points ≠ ∅ := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := hL
  have h : ∀ {t : ℝ} {Q : Set ℂ}, t ∈ Icc (0 : ℝ) 1 →
      range (fun i => (L.2.2.1 i).1 t) = onPlane '' Q → Q.Nonempty → L.points ≠ ∅ := by
    rintro t Q ht e ⟨w, hw⟩ h0
    obtain ⟨i, -⟩ := e.symm.subset (mem_image_of_mem _ hw)
    exact notMem_empty _ (h0 ▸ arc_mem_points L i ht)
  rcases union_nonempty.1 hQ with hQ | hQ
  exacts [h ⟨le_rfl, zero_le_one⟩ h8 hQ, h ⟨zero_le_one, le_rfl⟩ h9 hQ]

/-- With distinguished points, over a connected surface, the relations of the circles follow from
those for a crossing and a curl: the skein is `Homfly.SurfaceSkein`, class to class. -/
theorem exists_equiv_surfaceSkein (hF : Knot.IsPlanarSurface F ∨ F = univ)
    (hQ : Qin ∪ Qout ⊆ frontier F) (hd : Disjoint Qin Qout) (hi : IsPreconnected (interior F))
    (hne : (Qin ∪ Qout).Nonempty) :
    ∃ e : CrossingCurlSkein F x v z Qin Qout ≃ₗ[R] SurfaceSkein F Qin Qout hF hQ hd x v z,
      ∀ L, e (CrossingCurlSkein.mk x v z L) = SurfaceSkein.mk hF hQ hd x v z L := by
  have h : Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F Qin Qout) x v z) =
      Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F Qin Qout) x v z ∪
        loopRelators (thickening F) (IsSurfaceTangle F Qin Qout) v z) := by
    refine le_antisymm (Submodule.span_mono subset_union_left)
      (Submodule.span_le.2 (union_subset Submodule.subset_span ?_))
    rintro _ ⟨φ, T, T', hφ, h0, h1, ha, rfl⟩
    have hs : ∀ (T : {L // IsSurfaceTangle F Qin Qout L}) (c : R), Submodule.Quotient.mk
        (Finsupp.single (Quot.mk _ T) c) = c • CrossingCurlSkein.mk x v z T := fun T c => by
      rw [← Finsupp.smul_single_one]
      rfl
    refine (Submodule.Quotient.mk_eq_zero _).1 ((Submodule.Quotient.mk_sub _).trans ?_)
    exact (congrArg₂ (· - ·) (hs T _) (hs T' _)).trans (sub_eq_zero.2 (smul_mk_circle x v z hi
      (disjoint_left.2 fun w hw => (hQ hw).2) hφ h0 h1 ha (points_ne_empty T.2 hne)).symm)
  exact ⟨Submodule.quotEquivOfEq _ _ h, fun L => rfl⟩

/-! ### Without distinguished points -/

/-- A link without points is the empty link. -/
theorem eq_empty {T : ClosedLink F} (h : T.1.points = ∅) : T = ClosedLink.empty F := by
  obtain ⟨⟨a, b, A, B⟩, hA⟩ := T
  obtain ⟨rfl, rfl⟩ := (AxisStrands.points_eq_empty_iff _).1 h
  exact Subtype.ext (by simp [ClosedLink.empty, Subsingleton.elim A Fin.elim0,
    Subsingleton.elim B Fin.elim0])

/-- Without distinguished points, over a connected surface, one relation leads to
`Homfly.ClosedSkein`: the value of one small circle alone. -/
theorem ker_toClosedSkein (hF : IsPreconnected (interior F)) {φ : R3 → R3} {O : ClosedLink F}
    (hφ : IsChartIn (thickening F) φ) (hO : ShowsPicture φ trivialCircle O)
    (ha : AgreeOff φ (ClosedLink.empty F) O) :
    LinearMap.ker (CrossingCurlSkein.toClosedSkein F x v z) = Submodule.span R
      {((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z (ClosedLink.empty F) -
        z • CrossingCurlSkein.mk x v z O} := by
  have hp : (ClosedLink.empty F).1.points = ∅ := (AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩
  have he : ∀ ψ, ShowsPicture ψ ∅ (ClosedLink.empty F) := fun ψ => by
    show _ ∩ _ = _
    rw [hp]
    simp
  rw [CrossingCurlSkein.ker_toClosedSkein]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨ψ, T, T', hψ, h0, h1, h, rfl⟩
    by_cases hT : T.1.points = ∅
    · obtain rfl := eq_empty hT
      have hU : IsPreconnected (thickening F \ curveSet (ClosedLink.empty F).1) := by
        rw [curveSet, hp, image_empty, sdiff_empty]
        exact isPreconnected_thickening hF
      have e := mk_addRing_eq_mk_addRing (ClosedLink.empty F).2 hU
        (isBallBeside_of_showsPicture hψ h0) (det_fderiv_pos hψ 0)
        (isBallBeside_of_showsPicture hφ (he φ)) (det_fderiv_pos hφ 0)
      rw [CrossingCurlSkein.mk_congr ((mk_eq_mk_addRing hψ h0 h1 h).trans
        (e.trans (mk_eq_mk_addRing hφ (he φ) hO ha).symm))]
      exact Submodule.mem_span_singleton_self _
    · rw [SetLike.mem_coe, smul_mk_circle x v z hF (by simp) hψ h0 h1 h hT, sub_self]
      exact Submodule.zero_mem _
  · rintro _ rfl
    exact Submodule.subset_span ⟨φ, _, O, hφ, he φ, hO, ha, rfl⟩

/-- Over a surface with an interior point there is a small circle alone. -/
theorem exists_smallCircle (h : (interior F).Nonempty) : ∃ (φ : R3 → R3) (O : ClosedLink F),
    IsChartIn (thickening F) φ ∧ ShowsPicture φ trivialCircle O ∧
      AgreeOff φ (ClosedLink.empty F) O := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
  set c : R3 := Knot.BallCurve.vec w.re w.im 0
  let φ : R3 → R3 := fun p => c + (ε / 9) • p
  have hφ : IsChartIn (thickening F) φ := by
    refine ⟨⟨(contDiff_const.add (contDiff_id.const_smul _)).contMDiff,
      fun p => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_,
      fun p _ q _ h => smul_right_injective R3 (by positivity : ε / 9 ≠ 0) (add_left_cancel h)⟩, ?_⟩
    · have e : fderiv ℝ φ p = (ε / 9) • ContinuousLinearMap.id ℝ _ :=
        (((hasFDerivAt_id p).const_smul (ε / 9)).const_add _).fderiv
      rw [e, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
      simpa using pow_pos (by positivity : 0 < ε / 9) _
    · rintro _ ⟨p, hp, rfl⟩
      refine hs (mem_ball_iff_norm.2 ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_))
      have h0 : (shadow (φ p) - w).re = ε / 9 * p 0 := by simp [φ, c, shadow]
      have h1 : (shadow (φ p) - w).im = ε / 9 * p 1 := by simp [φ, c, shadow]
      rw [h0, h1, abs_mul, abs_mul, abs_of_pos (by positivity)]
      nlinarith [hp 0, hp 1]
  have hp : (ClosedLink.empty F).1.points = ∅ := (AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩
  have he : ShowsPicture φ ∅ (ClosedLink.empty F) := by
    show _ ∩ _ = _
    rw [hp]
    simp
  exact ⟨φ, ⟨_, (isBallBeside_of_showsPicture hφ he).isSurfaceTangle (ClosedLink.empty F).2⟩, hφ,
    showsPicture_addRing hφ.1.contDiff he, agreeOff_addRing hφ.1.contDiff _⟩

/-- In the plane this circle is the flat unit circle. -/
theorem ker_toClosedSkein_univ : LinearMap.ker (CrossingCurlSkein.toClosedSkein univ x v z) =
    Submodule.span R {((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z (ClosedLink.empty univ) -
      z • CrossingCurlSkein.mk x v z ⟨PlaneCircle.circle, PlaneCircle.isSurfaceTangle_circle⟩} := by
  have hs : PlaneCircle.circle.points ⊆ Prod.fst ⁻¹' (id '' Skein.standardBall) := by
    rw [image_id]
    exact fun q hq => PlaneCircle.mem_standardBall_of_mem_points hq
  refine ker_toClosedSkein x v z (by simpa using isPreconnected_univ) (φ := id)
    ⟨Skein.isOrientedBall_id, fun p _ => by simp [thickening]⟩ ?_ ?_
  · show _ ∩ _ = _
    rw [inter_eq_left.2 hs, PlaneCircle.points_circle, inter_eq_left.2 trivialCircle_subset]
    simp [trivialCircle]
  · show _ \ _ = _ \ _
    rw [sdiff_eq_empty.2 hs, (AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩, empty_sdiff]

end RefinedNotions.CrossingCurl
