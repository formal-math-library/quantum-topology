/-
The half-plane slit along a segment of its boundary line, and an arc joining the two rays of its
boundary.
-/
import Canon.Skein.MarkedSkein
import Canon.Lemmas.Skein.MarkedEnds
import Canon.Lemmas.Skein.HalfPlaneDisc
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.HalfSpaceCurve

/-!
# The slit half-plane

The closed half-plane `EuclideanHalfSpace 2` consists of the points `(x₀, x₁)` with `x₀ ≥ 0`; its
boundary is the line `x₀ = 0`.  Removing the closed segment of the boundary line between the
points `(0, -1/2)` and `(0, 1/2)` leaves a surface whose boundary consists of two rays.  It is
marked by the point `(0, -1)` on one ray and the point `(0, 1)` on the other.

The half-annulus with centre the origin and radii `5/8` and `9/8`, at a constant height, is a
link of this marked surface with one arc, which joins the two marked points around the slit.
The arc is not parallel to the boundary: a disc between it and the boundary wall would join its
two ends inside the wall, whose two components lie over the two rays.  Its class is not in the
submodule spanned by the classes of the links with an arc parallel to the boundary, when
`A + A⁻¹ = 1` and the ground ring is not trivial.

## Main definitions and statements

* `Skein.SlitHalfPlane.surface`, `Skein.SlitHalfPlane.marks`, `Skein.SlitHalfPlane.orientation`:
  the slit half-plane, its two marked points and its orientation.
* `Skein.SlitHalfPlane.spanArc z`, `Skein.SlitHalfPlane.spanLink z`: the half-annulus at the
  height `z`, as a set and as a link.
* `Skein.SlitHalfPlane.mk_mem_spanLink`: the half-annulus ends over the two marked points.
* `Skein.SlitHalfPlane.exists_not_subsingleton_of_hasBoundaryParallelArc`: a link of the slit
  half-plane with an arc parallel to the boundary has two ends over one marked point.
* `Skein.SlitHalfPlane.not_hasBoundaryParallelArc_spanLink`,
  `Skein.SlitHalfPlane.mk_spanLink_notMem`: the half-annulus has no arc parallel to the
  boundary, and its class is not in the submodule.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.SlitHalfPlane

open HalfPlaneBand

/-- The points of the closed half-plane off the closed segment of the boundary line between
`(0, -1/2)` and `(0, 1/2)` form an open set. -/
theorem isOpen_slit_compl :
    IsOpen {x : EuclideanHalfSpace 2 | 0 < x.val 0 ∨ 1 / 2 < |x.val 1|} := by
  have hc : ∀ i : Fin 2, Continuous fun y : EuclideanHalfSpace 2 => y.val i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  exact (isOpen_lt continuous_const (hc 0)).union (isOpen_lt continuous_const (hc 1).abs)

/-- The closed half-plane slit along the segment of its boundary line between the points
`(0, -1/2)` and `(0, 1/2)`: the open subset of the points `(x₀, x₁)` with `x₀ > 0` or
`|x₁| > 1/2`.  It is a surface whose boundary consists of the two rays `x₀ = 0`, `x₁ < -1/2`
and `x₀ = 0`, `x₁ > 1/2`. -/
def surface : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{x | 0 < x.val 0 ∨ 1 / 2 < |x.val 1|}, isOpen_slit_compl⟩

/-- The two marked points `(0, -1)` and `(0, 1)` of the slit half-plane, one on each ray of its
boundary. -/
def marks : Set surface :=
  {b | (b : EuclideanHalfSpace 2).val 0 = 0 ∧
    ((b : EuclideanHalfSpace 2).val 1 = -1 ∨ (b : EuclideanHalfSpace 2).val 1 = 1)}

/-- The orientation of the slit half-plane: the restriction of the standard orientation of the
half-plane. -/
noncomputable def orientation : Manifold.Orientation (𝓡∂ 2) surface :=
  halfPlaneOrientation.restrictOpens surface

/-- The half-annulus around the slit at the height `z`: the points of the thickened slit
half-plane at the height `z` over the points `(r sin (π t), -r cos (π t))` with
`r = 7/8 + s/4`, for `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`.  It is a band from the segment
`x₀ = 0`, `-9/8 ≤ x₁ ≤ -5/8` of one ray of the boundary to the segment `x₀ = 0`,
`5/8 ≤ x₁ ≤ 9/8` of the other. -/
def spanArc (z : ℝ) : Set (surface × ℝ) :=
  {q | q.2 = z ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
    (q.1 : EuclideanHalfSpace 2).val 0 = (7 / 8 + s / 4) * Real.sin (Real.pi * t) ∧
    (q.1 : EuclideanHalfSpace 2).val 1 = -((7 / 8 + s / 4) * Real.cos (Real.pi * t))}

/-! ### The marked points and the boundary -/

/-- A point of the half-plane is the point `(0, c)` of the boundary line exactly when its
coordinates are `0` and `c`. -/
theorem eq_pt_zero_iff (x : EuclideanHalfSpace 2) (c : ℝ) :
    x = pt 0 c ↔ x.val 0 = 0 ∧ x.val 1 = c := by
  constructor
  · rintro rfl
    exact ⟨by rw [pt_val_zero, max_self], pt_val_one 0 c⟩
  · rintro ⟨h0, h1⟩
    apply EuclideanHalfSpace.ext
    rw [pt_val, max_self]
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- The marked points of the slit half-plane are the two marked points `(0, -1)` and `(0, 1)`
of the half-plane. -/
theorem marks_eq : marks = Subtype.val ⁻¹' markedPair := by
  ext b
  show _ ↔ (b : EuclideanHalfSpace 2) = pt 0 (-1) ∨ (b : EuclideanHalfSpace 2) = pt 0 1
  rw [eq_pt_zero_iff, eq_pt_zero_iff, ← and_or_left]
  rfl

/-- The slit half-plane has finitely many marked points. -/
theorem finite_marks : marks.Finite := by
  rw [marks_eq]
  exact Set.Finite.preimage Subtype.val_injective.injOn
    ((Set.finite_singleton (pt 0 1)).insert (pt 0 (-1)))

/-- A point of the slit half-plane lies on its boundary exactly when its first coordinate
vanishes. -/
theorem mem_boundary_iff (x : surface) :
    x ∈ (𝓡∂ 2).boundary surface ↔ (x : EuclideanHalfSpace 2).val 0 = 0 :=
  Manifold.mem_boundary_euclideanHalfSpace_iff (x : EuclideanHalfSpace 2)

/-- The marked points of the slit half-plane lie on its boundary. -/
theorem marks_subset_boundary : marks ⊆ (𝓡∂ 2).boundary surface := fun b hb =>
  (mem_boundary_iff b).2 hb.1

/-! ### The half-annulus is a link -/

/-- The points under the semicircular band of scale `1` lie off the slit. -/
theorem pt_arc_mem_surface {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    pt (arcX 1 p) (arcY 1 p) ∈ surface := by
  have hx : 0 ≤ arcX 1 p := arcX_nonneg_of_mem one_pos hp
  have hr := rho_ge (bandRect_snd hp).1
  have hsq : arcX 1 p ^ 2 + arcY 1 p ^ 2 = rho p.2 ^ 2 := by
    unfold arcX arcY
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * p.1)]
  by_cases h0 : 0 < arcX 1 p
  · exact Or.inl (by rw [pt_val_zero]; exact lt_max_of_lt_left h0)
  · refine Or.inr ?_
    rw [pt_val_one]
    have hx0 : arcX 1 p = 0 := le_antisymm (not_lt.1 h0) hx
    rw [hx0] at hsq
    by_contra hle
    have h1 := abs_le.1 (not_lt.1 hle)
    nlinarith

open Classical in
/-- The semicircular band of scale `1` at the constant height `z`, read in the slit
half-plane: on the rectangle it lies over the same points of the half-plane. -/
noncomputable def spanBand (z : ℝ) (p : ℝ × ℝ) : surface × ℝ :=
  (if h : pt (arcX 1 p) (arcY 1 p) ∈ surface then ⟨pt (arcX 1 p) (arcY 1 p), h⟩
    else ⟨pt 1 0, Or.inl (by rw [pt_val_zero]; norm_num)⟩, z)

/-- On the rectangle the band read in the slit half-plane lies over the points of the
semicircular band of scale `1`. -/
theorem spanBand_val (z : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    ((spanBand z p).1 : EuclideanHalfSpace 2) = pt (arcX 1 p) (arcY 1 p) := by
  rw [spanBand, dif_pos (pt_arc_mem_surface hp)]

/-- The half-annulus around the slit is the image of the rectangle under the semicircular band
of scale `1` read in the slit half-plane. -/
theorem spanArc_eq (z : ℝ) : spanArc z = spanBand z '' bandRect := by
  ext q
  have h1 : q ∈ spanArc z ↔
      ((q.1 : EuclideanHalfSpace 2), q.2) ∈ (arcBand 1 fun _ => z) '' bandRect := by
    rw [image_arcBand_bandRect one_pos z]
    simp only [spanArc, mem_ofPred_eq, one_mul]
  rw [h1]
  constructor
  · rintro ⟨p, hp, e⟩
    refine ⟨p, hp, Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [spanBand_val z hp]
      exact congrArg Prod.fst e
    · exact (congrArg Prod.snd e : z = q.2)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, Prod.ext (spanBand_val z hp).symm rfl⟩

/-- The semicircular band of scale `1` at a constant height parametrises a link of the slit
half-plane with its two marked points. -/
theorem isMarkedLinkParam_spanBand (z : ℝ) :
    IsMarkedLinkParam (𝓡∂ 2) marks (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ)
      (fun _ : Fin 1 => spanBand z) := by
  have hval : ∀ p ∈ bandRect,
      ((spanBand z p).1 : EuclideanHalfSpace 2) = pt (arcX 1 p) (arcY 1 p) :=
    fun p hp => spanBand_val z hp
  have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p => pt (arcX 1 p) (arcY 1 p)) bandRect :=
    contMDiffOn_pt (contDiff_arcX 1).contDiffOn (contDiff_arcY 1).contDiffOn
      fun _ hq => arcX_nonneg_of_mem one_pos hq
  have hsm1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p => (spanBand z p).1) bandRect :=
    contMDiffOn_opens_of_eqOn hg hval
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (spanBand z) bandRect :=
    hsm1.prodMk contMDiffOn_const
  have hflat : ∀ p ∈ bandRect, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (spanBand z q).1) bandRect p) := fun p hp =>
    injective_mfderivWithin_opens_of_eqOn hg hval hp (uniqueMDiffOn_bandRect p hp)
      (injective_mfderivWithin_pt hp (uniqueMDiffOn_bandRect p hp)
        (hasFDerivAt_arcX 1 p).hasFDerivWithinAt (hasFDerivAt_arcY 1 p).hasFDerivWithinAt
        (fun _ hq => arcX_nonneg_of_mem one_pos hq)
        (fun v h1 h2 => arc_deriv_injective one_ne_zero (rho_pos (bandRect_snd hp).1).ne' v h1 h2))
  have hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ)
      (fun _ : Fin 1 => spanBand z) := by
    refine isBandSystem_single hsm (fun p hp => ?_) (fun p hp q hq h => ?_) (fun p hp => ?_)
    · exact injective_mfderivWithin_prodMk_const
        ((hsm1 p hp).mdifferentiableWithinAt (by simp)) (uniqueMDiffOn_bandRect p hp) z
        (hflat p hp)
    · have e : pt (arcX 1 p) (arcY 1 p) = pt (arcX 1 q) (arcY 1 q) := by
        rw [← hval p hp, ← hval q hq, h]
      obtain ⟨h1, h2⟩ := pt_eq_iff.1 e
      rw [max_eq_left (arcX_nonneg_of_mem one_pos hp),
        max_eq_left (arcX_nonneg_of_mem one_pos hq)] at h1
      exact arc_injective one_ne_zero (bandRect_fst hp) (bandRect_snd hp).1 (bandRect_fst hq)
        (bandRect_snd hq).1 h1 h2
    · rw [ModelWithCorners.boundary_of_boundaryless_right]
      show ((spanBand z p).1 ∈ (𝓡∂ 2).boundary surface ∧ (spanBand z p).2 ∈ univ) ↔ _
      rw [and_iff_left (mem_univ _), mem_boundary_iff, hval p hp, pt_val_zero,
        max_eq_left (arcX_nonneg_of_mem one_pos hp),
        arcX_eq_zero_iff one_ne_zero (bandRect_fst hp) (bandRect_snd hp).1]
  refine ⟨hsys, fun _ _ _ _ _ _ _ => rfl, fun _ t ht => ?_, fun _ => ?_⟩
  · rw [marks_eq]
    obtain ⟨p, ⟨hp, hpt, hpB⟩, huniq⟩ := existsUnique_arcBand_end_markedPair (fun _ => z) ht
    refine ⟨p, ⟨hp, hpt, ?_⟩, fun q hq => huniq q ⟨hq.1, hq.2.1, ?_⟩⟩
    · show ((spanBand z p).1 : EuclideanHalfSpace 2) ∈ markedPair
      rw [hval p hp]
      exact hpB
    · have hqB : ((spanBand z q).1 : EuclideanHalfSpace 2) ∈ markedPair := hq.2.2
      rw [hval q hq.1] at hqB
      exact hqB
  · exact ⟨fun _ _ => spanBand z,
      isSmoothBandDeformation_const (fun i => i.elim0) (fun _ => hsm), fun _ _ => hsys,
      fun _ _ _ _ _ => rfl, fun _ _ => rfl, hflat⟩

/-- The half-annulus around the slit is a link of the slit half-plane with its two marked
points. -/
theorem isMarkedLink_spanArc (z : ℝ) : IsMarkedLink (𝓡∂ 2) marks (spanArc z) :=
  ⟨0, 1, Fin.elim0, fun _ => spanBand z, isMarkedLinkParam_spanBand z,
    (spanArc_eq z).trans (bandSystemSet_single _).symm⟩

/-- The arc of the slit half-plane joining its two marked points around the slit, at the
height `z`: the half-annulus `spanArc z` as a link.  Its two ends lie on the two rays of the
boundary. -/
def spanLink (z : ℝ) : MarkedLink (𝓡∂ 2) marks :=
  ⟨spanArc z, isMarkedLink_spanArc z⟩

/-- The arc has an end over each of the two marked points: it contains the points at the height
`z` over `(0, -1)` and over `(0, 1)`. -/
theorem mk_mem_spanLink (z : ℝ) {b : surface} (hb : b ∈ marks) : (b, z) ∈ (spanLink z).1 := by
  obtain ⟨h0, h1 | h1⟩ := hb
  · exact ⟨rfl, 0, ⟨le_rfl, zero_le_one⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, by simp [h0],
      by rw [h1]; norm_num⟩
  · exact ⟨rfl, 1, ⟨zero_le_one, le_rfl⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, by simp [h0],
      by rw [h1]; norm_num⟩

/-! ### The arc is not parallel to the boundary -/

/-- The arc joining the two rays has at most one point over each point of the surface. -/
theorem subsingleton_over_spanLink (z : ℝ) (b : surface) :
    ((spanLink z).1 ∩ Prod.fst ⁻¹' {b}).Subsingleton := by
  rintro q ⟨hq, hqb⟩ q' ⟨hq', hqb'⟩
  have hqb : q.1 = b := hqb
  have hqb' : q'.1 = b := hqb'
  exact Prod.ext (hqb.trans hqb'.symm) (hq.1.trans hq'.1.symm)

/-- A link of the slit half-plane with an arc parallel to the boundary has two ends over one of
the two marked points: the two ends of that arc lie on the same ray of the boundary. -/
theorem exists_not_subsingleton_of_hasBoundaryParallelArc {L : MarkedLink (𝓡∂ 2) marks}
    (h : L.HasBoundaryParallelArc) :
    ∃ b ∈ marks, ¬ (L.1 ∩ Prod.fst ⁻¹' {b}).Subsingleton := by
  obtain ⟨q, hq, q', hq', hne, hqB, hqB', S, hS, hpre, hqS, hqS'⟩ := h.exists_isPreconnected
  -- the coordinate along the boundary line does not take the values of the slit on the wall
  let f : surface × ℝ → ℝ := fun x => (x.1 : EuclideanHalfSpace 2).val 1
  have hf : Continuous f :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).comp
      (continuous_subtype_val.comp continuous_fst)
  have hoff : ∀ x ∈ S, 1 / 2 < |f x| := by
    intro x hx
    have hb := hS hx
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hb
    have h0 : (x.1 : EuclideanHalfSpace 2).val 0 = 0 := (mem_boundary_iff x.1).1 hb.1
    rcases x.1.2 with h | h
    · exact absurd h0 h.ne'
    · exact h
  have hpre' : IsPreconnected (f '' S) := hpre.image f hf.continuousOn
  have hzero : (0 : ℝ) ∉ f '' S := by
    rintro ⟨x, hx, e⟩
    have := hoff x hx
    rw [e] at this
    norm_num at this
  have hsame : q.1 = q'.1 := by
    have e0 : (q.1 : EuclideanHalfSpace 2).val 0 = (q'.1 : EuclideanHalfSpace 2).val 0 :=
      hqB.1.trans hqB'.1.symm
    have e1 : f q = f q' := by
      rcases hqB.2 with h1 | h1 <;> rcases hqB'.2 with h2 | h2
      · exact h1.trans h2.symm
      · exact absurd (hpre'.Icc_subset ⟨q, hqS, rfl⟩ ⟨q', hqS', rfl⟩
          ⟨by rw [show f q = -1 from h1]; norm_num, by rw [show f q' = 1 from h2]; norm_num⟩)
          hzero
      · exact absurd (hpre'.Icc_subset ⟨q', hqS', rfl⟩ ⟨q, hqS, rfl⟩
          ⟨by rw [show f q' = -1 from h2]; norm_num, by rw [show f q = 1 from h1]; norm_num⟩)
          hzero
      · exact h1.trans h2.symm
    apply Subtype.ext
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · exact e0
    · exact e1
  exact ⟨q.1, hqB, fun hsub => hne (hsub ⟨hq, rfl⟩ ⟨hq', hsame.symm⟩)⟩

/-- The arc joining the two rays of the boundary of the slit half-plane is not parallel to the
boundary. -/
theorem not_hasBoundaryParallelArc_spanLink (z : ℝ) : ¬ (spanLink z).HasBoundaryParallelArc := by
  intro h
  obtain ⟨b, -, hb⟩ := exists_not_subsingleton_of_hasBoundaryParallelArc h
  exact hb (subsingleton_over_spanLink z b)

/-- When `A + A⁻¹ = 1` and the ground ring is not trivial, the class of the arc joining the two
rays of the boundary of the slit half-plane is not a combination of classes of links with an arc
parallel to the boundary. -/
theorem mk_spanLink_notMem {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (z : ℝ) :
    MarkedSkeinModule.mk orientation R A (spanLink z) ∉
      boundaryParallelSubmodule orientation marks R A := by
  classical
  have : T2Space (EuclideanHalfSpace 2) := t2Space_euclideanHalfSpace 2
  obtain ⟨ε, hε⟩ := exists_functional_simpleEnds finite_marks marks_subset_boundary orientation hA
  have hle : boundaryParallelSubmodule orientation marks R A ≤ LinearMap.ker ε := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨L, hL, rfl⟩
    obtain ⟨b, hb, hb'⟩ := exists_not_subsingleton_of_hasBoundaryParallelArc hL
    show ε _ = 0
    rw [hε, if_neg fun h => hb' (h b hb)]
  intro h
  have h0 : ε (MarkedSkeinModule.mk orientation R A (spanLink z)) = 0 := hle h
  rw [hε, if_pos fun b _ => subsingleton_over_spanLink z b] at h0
  exact one_ne_zero h0

end Skein.SlitHalfPlane
