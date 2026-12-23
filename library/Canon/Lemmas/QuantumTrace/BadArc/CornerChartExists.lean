/-
Corner charts at the cusps on the boundary of a glued space of ideal triangles.
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerInverse
import Canon.Lemmas.Surface.IdealRealization.CuspPlaneCoordinates
import Canon.Lemmas.Surface.IdealRealization.PuncturedBorderedBoundary

/-!
# Corner charts at the cusps on the boundary of a glued space of ideal triangles

Let `side : F → Fin 3 → E` be a labelling of the sides of finitely many ideal triangles in which
no label is used three times, and let the side `k` of the face `f` lie on a boundary edge of the
glued space `Surface.IdealRealization side`.  The chart around the cusps
(`Surface.IdealRealization.bCuspMapC`) sends a neighbourhood of the cusp at the first vertex of
that side onto a half-disc without its centre, the centre being on the imaginary axis; the side
itself, which leaves the cusp in the direction of the boundary, goes below the centre, and the
boundary side that arrives at the cusp goes above it.

This file squeezes the half-plane without the origin into such a half-disc, by the map
`(x₀, x₁) ↦ (c arctan x₀, c arctan x₁)`, and reads the result through the chart around the
cusps.  The map `ψ` from the half-plane to the glued space obtained in this way is smooth and
preserves the orientation away from the origin, its restriction to the standard half-disc
without the origin is a closed embedding, and away from the origin it sends exactly the boundary
to the boundary.  It sends the boundary point `(0, -s)`, `s > 0`, to the point of the side `k`
of `f` at the parameter `c arctan s`, and the boundary point `(0, s)` to the point of the
arriving boundary side at the parameter `1 - c arctan s`; for the ends `(0, -1)` and `(0, 1)` of
the standard curve these are `c π / 4` and `1 - c π / 4`.

## Main definitions

* `Skein.cuspSqueeze`, `Skein.cuspSqueezeC`: the squeeze of the half-plane, with values in the
  half-plane and in the complex plane.
* `Surface.IdealRealization.IsCuspCorner f k c ψ`: the map `ψ` reads, in the chart around the
  cusps, as the squeeze of scale `c` around the centre of the cusp at the vertex `k` of the
  face `f`.

## Main statements

* `Surface.IdealRealization.exists_isCuspCorner`: existence of the map, for every small scale.
* `Surface.IdealRealization.IsCuspCorner.contMDiffOn`, `IsCuspCorner.preservesAt`,
  `IsCuspCorner.isClosedEmbedding`, `IsCuspCorner.mem_boundary_iff`: the properties of a chart at
  a boundary puncture that do not involve half-discs.
* `Surface.IdealRealization.IsCuspCorner.isSidePoint_neg`,
  `IsCuspCorner.exists_isSidePoint_pos`: the images of the boundary points of the half-plane on
  the two boundary sides at the cusp, with their parameters.
* `Surface.IdealRealization.exists_isCuspCorner_of_isBoundaryEdge`: such maps at the first
  vertex of every boundary side, whose standard curve leaves that side as near to the vertex as
  one wishes.
-/

open Complex Function Topology Set Module Filter
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-! ### The squeeze of the half-plane into a small half-disc -/

/-- The map `(y₀, y₁) ↦ (c arctan y₀, a + c arctan y₁)` of the plane. -/
def cuspSqueezePlane (c a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[c * Real.arctan (y 0), a + c * Real.arctan (y 1)]

/-- The squeeze `(x₀, x₁) ↦ (c arctan x₀, a + c arctan x₁)` of the half-plane, for `c ≥ 0`, into
the part `x₀ < 2 c`, `|x₁ - a| < 2 c` of the half-plane. -/
def cuspSqueeze (c a : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  halfPlanePt (c * Real.arctan (x.1 0)) (a + c * Real.arctan (x.1 1))

/-- The first coordinate of the image of a point under the squeeze of the half-plane. -/
theorem cuspSqueeze_val_zero {c : ℝ} (hc : 0 ≤ c) (a : ℝ) (x : EuclideanHalfSpace 2) :
    (cuspSqueeze c a x).1 0 = c * Real.arctan (x.1 0) := by
  change max (c * Real.arctan (x.1 0)) 0 = _
  exact max_eq_left (mul_nonneg hc (Real.arctan_nonneg.2 x.2))

/-- The squeeze of the half-plane is the restriction of the map of the plane. -/
theorem coe_cuspSqueeze {c : ℝ} (hc : 0 ≤ c) (a : ℝ) (x : EuclideanHalfSpace 2) :
    (cuspSqueeze c a x).1 = cuspSqueezePlane c a x.1 := by
  ext i
  fin_cases i
  · exact cuspSqueeze_val_zero hc a x
  · rfl

/-- The map `(y₀, y₁) ↦ (c arctan y₀, a + c arctan y₁)` of the plane is smooth. -/
theorem contDiff_cuspSqueezePlane (c a : ℝ) : ContDiff ℝ ∞ (cuspSqueezePlane c a) := by
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y i := fun i =>
    ContinuousLinearMap.contDiff (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (Real.contDiff_arctan.comp (hp 0))
  · exact contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp (hp 1)))

/-- The squeeze of the half-plane is continuous. -/
theorem continuous_cuspSqueeze {c : ℝ} (hc : 0 ≤ c) (a : ℝ) : Continuous (cuspSqueeze c a) := by
  refine continuous_induced_rng.2 ?_
  have e : (Subtype.val ∘ cuspSqueeze c a : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) =
      cuspSqueezePlane c a ∘ Subtype.val := funext fun x => coe_cuspSqueeze hc a x
  rw [e]
  exact (contDiff_cuspSqueezePlane c a).continuous.comp continuous_subtype_val

/-- The squeeze of the half-plane is smooth. -/
theorem contMDiff_cuspSqueeze {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (cuspSqueeze c a) := by
  rw [Manifold.contMDiff_modelSpace_iff]
  refine (contDiff_cuspSqueezePlane c a).contDiffOn.congr fun y hy => ?_
  obtain ⟨x, rfl⟩ := hy
  change (𝓡∂ 2) (cuspSqueeze c a ((𝓡∂ 2).symm ((𝓡∂ 2) x))) = _
  rw [(𝓡∂ 2).left_inv]
  exact coe_cuspSqueeze hc a x

/-- The squeeze of the half-plane of positive scale preserves the standard orientation. -/
theorem preservesAt_cuspSqueeze {c : ℝ} (hc : 0 < c) (a : ℝ) (x : EuclideanHalfSpace 2) :
    halfPlaneOrientation.PreservesAt halfPlaneOrientation (cuspSqueeze c a) x := by
  have hp : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x.1 := fun i =>
    ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => cuspSqueezePlane c a y 0)
      (c • (1 / (1 + x.1 0 ^ 2)) •
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x.1 :=
    (HasDerivAt.comp_hasFDerivAt (h₂ := Real.arctan) x.1 (Real.hasDerivAt_arctan (x.1 0))
      (hp 0)).const_mul c
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => cuspSqueezePlane c a y 1)
      (c • (1 / (1 + x.1 1 ^ 2)) •
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x.1 :=
    ((HasDerivAt.comp_hasFDerivAt (h₂ := Real.arctan) x.1 (Real.hasDerivAt_arctan (x.1 1))
      (hp 1)).const_mul c).const_add a
  refine (preservesAt_halfPlane_of_hasFDerivAt (fun y => coe_cuspSqueeze hc.le a y) x h0 h1
    ?_).2
  simp
  positivity

/-- The complex number `c arctan x₀ + i c arctan x₁`: the complex coordinate of the image of the
point `x` under the squeeze of the half-plane around the origin. -/
def cuspSqueezeC (c : ℝ) (x : EuclideanHalfSpace 2) : ℂ :=
  ⟨c * Real.arctan (x.1 0), c * Real.arctan (x.1 1)⟩

/-- The complex coordinate of the squeeze of the half-plane is continuous. -/
theorem continuous_cuspSqueezeC (c : ℝ) : Continuous (cuspSqueezeC c) := by
  have hp : ∀ i : Fin 2, Continuous fun x : EuclideanHalfSpace 2 =>
      c * Real.arctan (x.1 i) := fun i =>
    continuous_const.mul (Real.continuous_arctan.comp
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        continuous_subtype_val))
  exact Complex.equivRealProdCLM.symm.continuous.comp ((hp 0).prodMk (hp 1))

/-- The squeeze of the half-plane around the origin takes its values in the disc of radius
`4 c`. -/
theorem norm_cuspSqueezeC_lt {c : ℝ} (hc : 0 < c) (x : EuclideanHalfSpace 2) :
    ‖cuspSqueezeC c x‖ < 4 * c := by
  have h1 : ‖cuspSqueezeC c x‖ ≤ |c * Real.arctan (x.1 0)| + |c * Real.arctan (x.1 1)| :=
    Complex.norm_le_abs_re_add_abs_im (cuspSqueezeC c x)
  have h2 : ∀ u : ℝ, |c * Real.arctan u| < c * 2 := fun u => by
    rw [abs_mul, abs_of_pos hc]
    refine mul_lt_mul_of_pos_left ?_ hc
    rw [abs_lt]
    constructor <;>
      linarith [Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u, Real.pi_le_four]
  linarith [h2 (x.1 0), h2 (x.1 1)]

/-- The squeeze of the half-plane around the origin sends only the origin to the origin. -/
theorem cuspSqueezeC_eq_zero_iff {c : ℝ} (hc : c ≠ 0) {x : EuclideanHalfSpace 2} :
    cuspSqueezeC c x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 := congrArg Complex.re h
    have h3 := congrArg Complex.im h
    simp only [cuspSqueezeC, Complex.zero_re, Complex.zero_im] at h2 h3
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact Real.arctan_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left hc)
    · exact Real.arctan_eq_zero_iff.1 ((mul_eq_zero.1 h3).resolve_left hc)
  · rintro rfl
    change (⟨c * Real.arctan 0, c * Real.arctan 0⟩ : ℂ) = 0
    rw [Real.arctan_zero, mul_zero]
    rfl

/-- A boundary point `(0, b)` of the half-plane with `b ≠ 0` is not the origin. -/
theorem halfPlanePt_zero_ne_zero {b : ℝ} (hb : b ≠ 0) : halfPlanePt 0 b ≠ 0 := fun h =>
  hb (by rw [← halfPlanePt_val_one 0 b, h]; rfl)

/-- The complex coordinate of the squeeze at a boundary point of the half-plane. -/
theorem cuspSqueezeC_halfPlanePt (c b : ℝ) :
    cuspSqueezeC c (halfPlanePt 0 b) = ((c * Real.arctan b : ℝ) : ℂ) * I := by
  have h0 : (halfPlanePt 0 b).1 0 = 0 := by rw [halfPlanePt_val_zero, max_self]
  apply Complex.ext
  · change c * Real.arctan ((halfPlanePt 0 b).1 0) = _
    rw [h0, Real.arctan_zero, mul_zero, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  · change c * Real.arctan ((halfPlanePt 0 b).1 1) = _
    rw [halfPlanePt_val_one, Complex.im_ofReal_mul, Complex.I_im, mul_one]

/-- The standard half-disc is compact. -/
private theorem isCompact_standardHalfDisc_aux : IsCompact standardHalfDisc := by
  have h : IsCompact ((fun q : ℝ × ℝ => halfPlanePt q.1 q.2) ''
      (Icc (0 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3)) :=
    (isCompact_Icc.prod isCompact_Icc).image continuous_halfPlanePt
  have e : standardHalfDisc = (fun q : ℝ × ℝ => halfPlanePt q.1 q.2) ''
      (Icc (0 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      refine ⟨(x.1 0, x.1 1), ⟨⟨x.2, (abs_le.1 (hx 0)).2⟩, abs_le.1 (hx 1)⟩, ?_⟩
      change halfPlanePt (x.1 0) (x.1 1) = x
      refine Subtype.ext ?_
      ext i
      fin_cases i
      · exact max_eq_left x.2
      · rfl
    · rintro ⟨q, ⟨h0, h1⟩, rfl⟩
      exact halfPlanePt_mem_standardHalfDisc h0.2 (abs_le.2 ⟨h1.1, h1.2⟩)
  rw [e]
  exact h

end Skein

namespace Surface

/-- The model chart of a cusp fixes the non-negative real numbers of its first corner. -/
theorem cuspModel_zero_ofReal (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : cuspModel m 0 (t : ℂ) = t := by
  unfold cuspModel
  rw [Complex.arg_ofReal_of_nonneg ht, Complex.norm_real, Real.norm_of_nonneg ht]
  simp

namespace IdealRealization

open Skein

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)]

/-! ### Maps that read as the squeeze in the chart around a cusp -/

/-- The map `ψ` from the half-plane to the glued space reads, in the chart around the cusps, as
the squeeze of the half-plane around the centre of the cusp at the vertex `k` of the face `f`:
every point `x` other than the origin goes to a point of the domain of the chart around the
cusps, whose image under this chart is the centre of the cusp translated by
`c arctan x₀ + i c arctan x₁`.  The value of `ψ` at the origin plays no role. -/
def IsCuspCorner (f : F) (k : Fin 3) (c : ℝ) (ψ : EuclideanHalfSpace 2 → IdealRealization side) :
    Prop :=
  ∀ x : EuclideanHalfSpace 2, x ≠ 0 → ψ x ∈ cuspDomain side ∧
    bCuspMapC hs.out (ψ x) = bCuspCentre hs.out (Sum.inl f, k) + cuspSqueezeC c x

variable {f : F} {k : Fin 3} {c : ℝ} {ψ : EuclideanHalfSpace 2 → IdealRealization side}

/-- A map that reads as the squeeze in the chart around a cusp on the boundary, composed with
the chart around the cusps with values in the half-plane, is the squeeze of the half-plane. -/
theorem IsCuspCorner.bCuspMap_eq (h : IsCuspCorner f k c ψ) (hb : IsBoundarySide side f k)
    (hc : 0 ≤ c) {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    bCuspMap (ψ x) = cuspSqueeze c (bCuspCentre hs.out (Sum.inl f, k)).im x := by
  obtain ⟨hz, he⟩ := h x hx
  have hre := re_bCuspCentre_of_isMixed hs.out (isMixed_of_isBoundarySide hs.out hb)
  refine Subtype.ext ?_
  rw [coe_bCuspMap hz, he, coe_cuspSqueeze hc]
  ext i
  fin_cases i
  · simp [cuspSqueezePlane, cuspSqueezeC, hre]
  · simp [cuspSqueezePlane, cuspSqueezeC]

/-- For a small positive scale, there is a map that reads as the squeeze in the chart around a
given cusp on the boundary. -/
theorem exists_isCuspCorner (hb : IsBoundarySide side f k) (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    ∃ ψ : EuclideanHalfSpace 2 → IdealRealization side, IsCuspCorner f k c ψ := by
  classical
  have hre := re_bCuspCentre_of_isMixed hs.out (isMixed_of_isBoundarySide hs.out hb)
  have key : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → ∃ z ∈ cuspDomain side,
      bCuspMapC hs.out z = bCuspCentre hs.out (Sum.inl f, k) + cuspSqueezeC c x := by
    intro x hx
    refine exists_bCuspMapC_eq hs.out (f, k)
      (fun h0 => hx ((cuspSqueezeC_eq_zero_iff hc.ne').1 (add_eq_left.1 h0))) ?_ ?_
    · rw [add_sub_cancel_left]
      linarith [norm_cuspSqueezeC_lt hc x]
    · rw [Complex.add_re, hre, zero_add]
      exact mul_nonneg hc.le (Real.arctan_nonneg.2 x.2)
  refine ⟨fun x => if hx : x ≠ 0 then (key x hx).choose else mk side (Classical.arbitrary F)
    centre, fun x hx => ?_⟩
  simp only [dif_pos hx]
  exact (key x hx).choose_spec

/-- A map that reads as the squeeze in the chart around a cusp on the boundary is smooth away
from the origin. -/
theorem IsCuspCorner.contMDiffOn (h : IsCuspCorner f k c ψ) (hb : IsBoundarySide side f k)
    (hc : 0 ≤ c) : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ {0}ᶜ := by
  have : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  intro x hx
  have hz := (h x hx).1
  have hloc := isLocalDiffeomorphAt_bCuspMap hz
  set a := (bCuspCentre hs.out (Sum.inl f, k)).im with ha
  have hsq : cuspSqueeze c a x = bCuspMap (ψ x) := (h.bCuspMap_eq hb hc hx).symm
  have hinv : hloc.localInverse (bCuspMap (ψ x)) = ψ x :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  -- near the image of `x` the local inverse takes its values in the domain of the chart
  have h1 : ∀ᶠ y in 𝓝 (bCuspMap (ψ x)), hloc.localInverse y ∈ cuspDomain side ∧
      bCuspMap (hloc.localInverse y) = y := by
    have hcont : ContinuousAt hloc.localInverse (bCuspMap (ψ x)) :=
      hloc.localInverse_contMDiffAt.continuousAt
    have h2 : ∀ᶠ y in 𝓝 (bCuspMap (ψ x)), hloc.localInverse y ∈ cuspDomain side :=
      hcont.eventually (by rw [hinv]; exact isOpen_cuspDomain.mem_nhds hz)
    filter_upwards [h2, hloc.localInverse_eventuallyEq_right] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have h3 : ∀ᶠ x' in 𝓝 x, ψ x' = hloc.localInverse (cuspSqueeze c a x') := by
    have hcs : ContinuousAt (cuspSqueeze c a) x := (continuous_cuspSqueeze hc a).continuousAt
    rw [← hsq] at h1
    filter_upwards [hcs.eventually h1, isOpen_compl_singleton.mem_nhds hx] with x' hx' hx'0
    refine injOn_bCuspMap (h x' hx'0).1 hx'.1 ?_
    rw [hx'.2, h.bCuspMap_eq hb hc hx'0]
  have h4 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (hloc.localInverse ∘ cuspSqueeze c a) x :=
    ContMDiffAt.comp x (by rw [hsq]; exact hloc.localInverse_contMDiffAt)
      (contMDiff_cuspSqueeze hc a x)
  exact (h4.congr_of_eventuallyEq h3).contMDiffWithinAt

/-- The orientation of the half-plane used for the chart around the cusps is the standard
orientation of the half-plane. -/
theorem ofModel_planeOrientation :
    Manifold.Orientation.ofModel (𝓡∂ 2) planeOrientation = halfPlaneOrientation := by
  unfold halfPlaneOrientation planeOrientation
  rw [Basis.orientation_reindex]

/-- A map that reads as the squeeze in the chart around a cusp on the boundary preserves the
orientation away from the origin. -/
theorem IsCuspCorner.preservesAt (h : IsCuspCorner f k c ψ) (hb : IsBoundarySide side f k)
    (hc : 0 < c) {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    halfPlaneOrientation.PreservesAt (orientation (side := side)) ψ x := by
  have : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hz := (h x hx).1
  have hg := preservesAt_bCuspMap hz
  rw [ofModel_planeOrientation] at hg
  have hev : cuspSqueeze c (bCuspCentre hs.out (Sum.inl f, k)).im =ᶠ[𝓝 x] bCuspMap ∘ ψ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with x' hx'
    exact (h.bCuspMap_eq hb hc.le hx').symm
  exact Manifold.Orientation.PreservesAt.of_comp_left hg
    ((preservesAt_cuspSqueeze hc _ x).congr_of_eventuallyEq hev)
    ((contMDiffAt_bCuspMap hz).mdifferentiableAt (by simp))
    (((h.contMDiffOn hb hc.le).contMDiffAt
      (isOpen_compl_singleton.mem_nhds hx)).mdifferentiableAt (by simp))

/-- The distance to the cusp of the image of a point under a map that reads as the squeeze in
the chart around a cusp. -/
theorem IsCuspCorner.cuspRadius_eq (h : IsCuspCorner f k c ψ) (hc : 0 < c) (hc' : c ≤ 1 / 16)
    {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : cuspRadius side (ψ x) = ‖cuspSqueezeC c x‖ := by
  obtain ⟨hz, he⟩ := h x hx
  have h1 : bCuspMapC hs.out (ψ x) - bCuspCentre hs.out (Sum.inl f, k) = cuspSqueezeC c x := by
    rw [he, add_sub_cancel_left]
  rw [← h1]
  refine (norm_bCuspMapC_sub_eq hs.out hz ?_).symm
  rw [h1]
  linarith [norm_cuspSqueezeC_lt hc x]

/-- A map that reads as the squeeze in the chart around a cusp on the boundary sends, away from
the origin, exactly the boundary of the half-plane to the boundary of the glued space. -/
theorem IsCuspCorner.mem_boundary_iff (h : IsCuspCorner f k c ψ) (hb : IsBoundarySide side f k)
    (hc : 0 < c) {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    ψ x ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ x.1 0 = 0 := by
  have hz := (h x hx).1
  have h1 : ψ x ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔
      bCuspMap (ψ x) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (isLocalDiffeomorphAt_bCuspMap hz).isBoundaryPoint_iff (by simp)
  rw [h1, Manifold.euclideanHalfSpace_mem_boundary_iff, h.bCuspMap_eq hb hc.le hx,
    cuspSqueeze_val_zero hc.le, mul_eq_zero, Real.arctan_eq_zero_iff]
  exact ⟨fun h2 => h2.resolve_left hc.ne', Or.inr⟩

/-- A map that reads as the squeeze in the chart around a cusp on the boundary is injective away
from the origin. -/
theorem IsCuspCorner.injOn (h : IsCuspCorner f k c ψ) (hc : 0 < c) : InjOn ψ {0}ᶜ := by
  intro x hx y hy hxy
  have h1 : cuspSqueezeC c x = cuspSqueezeC c y := by
    have := (h x hx).2
    rw [hxy, (h y hy).2] at this
    exact (add_left_cancel this).symm
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact Real.arctan_injective (mul_left_cancel₀ hc.ne' h2)
  · exact Real.arctan_injective (mul_left_cancel₀ hc.ne' h3)

/-- A map that reads as the squeeze in the chart around a cusp on the boundary, restricted to
the standard half-disc without the origin, is a closed embedding: the origin stands for the
cusp. -/
theorem IsCuspCorner.isClosedEmbedding (h : IsCuspCorner f k c ψ) (hb : IsBoundarySide side f k)
    (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict ψ) := by
  have : T2Space (IdealRealization side) := t2Space hs.out
  have hcont : Continuous ((standardHalfDisc \ {0}).domRestrict ψ) :=
    ((h.contMDiffOn hb hc.le).continuousOn.mono fun x hx => hx.2).domRestrict
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hcont
    (fun x y hxy => Subtype.ext (h.injOn hc x.2.2 y.2.2 hxy)) fun C hC => ?_
  -- the part of the image at distance at least `ε` from the cusp is compact
  have key : ∀ ε : ℝ, 0 < ε → IsClosed ((standardHalfDisc \ {0}).domRestrict ψ '' C ∩
      {z | ε ≤ cuspRadius side z}) := by
    intro ε hε
    have hK : IsCompact (standardHalfDisc ∩ {x | ε ≤ ‖cuspSqueezeC c x‖}) :=
      isCompact_standardHalfDisc_aux.inter_right
        (isClosed_le continuous_const (continuous_cuspSqueezeC c).norm)
    have hsub : standardHalfDisc ∩ {x | ε ≤ ‖cuspSqueezeC c x‖} ⊆
        range (Subtype.val : ↥(standardHalfDisc \ {0}) → EuclideanHalfSpace 2) := by
      rintro x ⟨hx1, hx2⟩
      rw [Subtype.range_coe]
      refine ⟨hx1, fun hx0 => ?_⟩
      have hx3 : ε ≤ ‖cuspSqueezeC c x‖ := hx2
      rw [(cuspSqueezeC_eq_zero_iff hc.ne').2 hx0, norm_zero] at hx3
      exact absurd hx3 (not_le.2 hε)
    have hK' : IsCompact (C ∩ (Subtype.val : ↥(standardHalfDisc \ {0}) → EuclideanHalfSpace 2) ⁻¹'
        (standardHalfDisc ∩ {x | ε ≤ ‖cuspSqueezeC c x‖})) :=
      ((Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff hsub).2 hK).inter_left
        hC
    have e : (standardHalfDisc \ {0}).domRestrict ψ '' C ∩ {z | ε ≤ cuspRadius side z} =
        (standardHalfDisc \ {0}).domRestrict ψ '' (C ∩
          (Subtype.val : ↥(standardHalfDisc \ {0}) → EuclideanHalfSpace 2) ⁻¹'
            (standardHalfDisc ∩ {x | ε ≤ ‖cuspSqueezeC c x‖})) := by
      ext z
      constructor
      · rintro ⟨⟨x, hxC, rfl⟩, hz⟩
        refine ⟨x, ⟨hxC, x.2.1, ?_⟩, rfl⟩
        change ε ≤ ‖cuspSqueezeC c x.1‖
        rw [← h.cuspRadius_eq hc hc' x.2.2]
        exact hz
      · rintro ⟨x, ⟨hxC, -, hx⟩, rfl⟩
        refine ⟨⟨x, hxC, rfl⟩, ?_⟩
        change ε ≤ cuspRadius side (ψ x.1)
        rw [h.cuspRadius_eq hc hc' x.2.2]
        exact hx
    rw [e]
    exact (hK'.image hcont).isClosed
  refine isClosed_of_closure_subset fun z₀ hz₀ => ?_
  have hr := cuspRadius_pos z₀
  have hU : IsOpen {z : IdealRealization side | cuspRadius side z₀ / 2 < cuspRadius side z} :=
    isOpen_lt continuous_const continuous_cuspRadius
  have h1 := hU.inter_closure ⟨(by change cuspRadius side z₀ / 2 < cuspRadius side z₀; linarith),
    hz₀⟩
  have h2 : {z : IdealRealization side | cuspRadius side z₀ / 2 < cuspRadius side z} ∩
      (standardHalfDisc \ {0}).domRestrict ψ '' C ⊆
      (standardHalfDisc \ {0}).domRestrict ψ '' C ∩
        {z | cuspRadius side z₀ / 2 ≤ cuspRadius side z} :=
    fun z hz => ⟨hz.2, le_of_lt (show cuspRadius side z₀ / 2 < cuspRadius side z from hz.1)⟩
  exact ((key _ (by linarith)).closure_subset_iff.2 h2 h1).1

/-! ### The two ends on the boundary sides -/

/-- **The ends on the side that leaves the cusp.**  A map that reads as the squeeze of scale `c`
in the chart around the cusp at the first vertex of the boundary side `k` of the face `f` sends
the boundary point `(0, -s)` of the half-plane, for `s > 0`, to the point of that side at the
parameter `c arctan s`. -/
theorem IsCuspCorner.isSidePoint_neg (h : IsCuspCorner f k c ψ) (hb : IsBoundarySide side f k)
    (hc : 0 < c) (hc' : c ≤ 1 / 16) (hsurj : ∀ e : E, ∃ f k, side f k = e) {s : ℝ}
    (hs0 : 0 < s) :
    (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint f k (c * Real.arctan s)
      (ψ (halfPlanePt 0 (-s))) := by
  have hpi4 := Real.pi_le_four
  have ha := Real.arctan_lt_pi_div_two s
  set t : ℝ := c * Real.arctan s with ht
  have ht0 : 0 < t := mul_pos hc (Real.arctan_pos.2 hs0)
  have ht1 : t < 1 / 4 := by nlinarith
  have hmem : sideAt k t ∈ idealTriangle := sideAt_mem k ht0 (by linarith)
  have hcc : cornerCoord k (sideAt k t) = (t : ℂ) := by
    rw [cornerCoord_of_side (sideAt_add_two k t), sideAt_add_one]
  have hn : ‖cornerCoord k ((⟨sideAt k t, hmem⟩ : idealTriangle) : Fin 3 → ℝ)‖ < 1 / 4 := by
    rw [hcc, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact ht1
  have hzd : mk side f ⟨sideAt k t, hmem⟩ ∈ cuspDomain side := mk_mem_cuspDomain_iff.2 ⟨k, hn⟩
  have hm := isMixed_of_isBoundarySide hs.out hb
  have hpos := (isReflection_doublePerm hs.out).pos_eq_zero (inl_mem_leftCorners f k)
    (doublePerm_mirrorCorner_of_isBoundarySide hs.out hb)
  have hP := halfPlanePt_zero_ne_zero (b := -s) (neg_ne_zero.2 hs0.ne')
  have hval : bCuspMapC hs.out (mk side f ⟨sideAt k t, hmem⟩) =
      bCuspMapC hs.out (ψ (halfPlanePt 0 (-s))) := by
    rw [bCuspMapC_mk_of_isMixed hs.out hn hm, hpos, hcc, cuspModel_zero_ofReal _ ht0.le,
      (h _ hP).2, cuspSqueezeC_halfPlanePt, Real.arctan_neg, mul_neg, ← ht]
    push_cast
    ring
  exact ⟨⟨sideAt k t, hmem⟩, sideAt_add_two k t, sideAt_add_one k t,
    injOn_bCuspMapC hs.out hzd (h _ hP).1 hval⟩

/-- A map that reads as the squeeze of scale `c` in the chart around a cusp on the boundary
sends the boundary point `(0, s)` of the half-plane, for `s > 0`, to the point at the parameter
`1 - c arctan s` of a boundary side. -/
theorem IsCuspCorner.exists_isSidePoint_of_pos (h : IsCuspCorner f k c ψ)
    (hb : IsBoundarySide side f k) (hc : 0 < c) (hc' : c ≤ 1 / 16)
    (hsurj : ∀ e : E, ∃ f k, side f k = e) {s : ℝ} (hs0 : 0 < s) :
    ∃ (f' : F) (k' : Fin 3), IsBoundarySide side f' k' ∧
      (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint f' k' (1 - c * Real.arctan s)
        (ψ (halfPlanePt 0 s)) := by
  have hpi4 := Real.pi_le_four
  have ha := Real.arctan_lt_pi_div_two s
  set t : ℝ := c * Real.arctan s with ht
  have ht0 : 0 < t := mul_pos hc (Real.arctan_pos.2 hs0)
  have ht1 : t < 1 / 4 := by nlinarith
  have hQ := halfPlanePt_zero_ne_zero (b := s) hs0.ne'
  obtain ⟨hz, he⟩ := h _ hQ
  rw [cuspSqueezeC_halfPlanePt, ← ht] at he
  have hbd : ψ (halfPlanePt 0 s) ∈ (𝓡∂ 2).boundary (IdealRealization side) :=
    (h.mem_boundary_iff hb hc hQ).2 (by rw [halfPlanePt_val_zero, max_self])
  have hrad : cuspRadius side (ψ (halfPlanePt 0 s)) = t := by
    rw [h.cuspRadius_eq hc hc' hQ, cuspSqueezeC_halfPlanePt, ← ht, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg ht0.le]
  obtain ⟨f', x, hx⟩ := exists_rep (ψ (halfPlanePt 0 s))
  rw [← hx] at hz he hbd hrad
  obtain ⟨j, hj, hbj⟩ := (mk_mem_boundary_iff f' x).1 hbd
  obtain ⟨i, hi⟩ := mk_mem_cuspDomain_iff.1 hz
  rw [cuspRadius_mk, cuspRadiusFun_eq x.2 hi] at hrad
  rcases eq_or_eq_add_one_or_eq_add_two j i with rfl | rfl | rfl
  · -- near the first vertex of a boundary side: the point would be on the side that leaves
    exfalso
    have hcc : cornerCoord i (x : Fin 3 → ℝ) = ((x : Fin 3 → ℝ) (i + 1) : ℂ) :=
      cornerCoord_of_side hj
    have hxt : (x : Fin 3 → ℝ) (i + 1) = t := by
      rw [hcc, Complex.norm_real, Real.norm_of_nonneg (idealTriangle_nonneg x.2 _)] at hrad
      exact hrad
    have hm := isMixed_of_isBoundarySide hs.out hbj
    have hpos := (isReflection_doublePerm hs.out).pos_eq_zero (inl_mem_leftCorners f' i)
      (doublePerm_mirrorCorner_of_isBoundarySide hs.out hbj)
    rw [bCuspMapC_mk_of_isMixed hs.out hi hm, hpos, hcc, hxt,
      cuspModel_zero_ofReal _ ht0.le] at he
    have him := congrArg Complex.im he
    simp only [Complex.add_im, im_bCuspCentre, Complex.mul_im, Complex.neg_re, Complex.I_re,
      Complex.ofReal_im, Complex.neg_im, Complex.I_im, Complex.ofReal_re] at him
    have hlt : (CuspCycle.label (doublePerm hs.out) (Sum.inl f, k) : ℝ) <
        CuspCycle.label (doublePerm hs.out) (Sum.inl f', i) := by linarith
    have hle : (CuspCycle.label (doublePerm hs.out) (Sum.inl f, k) : ℝ) + 1 ≤
        CuspCycle.label (doublePerm hs.out) (Sum.inl f', i) := by
      exact_mod_cast Nat.cast_lt.1 hlt
    linarith
  · -- near the second vertex of a boundary side
    have hcc : cornerCoord (j + 1) (x : Fin 3 → ℝ) = ((x : Fin 3 → ℝ) j : ℂ) * cornerUnit :=
      cornerCoord_add_one_of_side hj
    have hxt : (x : Fin 3 → ℝ) j = t := by
      rw [hcc, norm_mul, norm_cornerUnit, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (idealTriangle_nonneg x.2 _)] at hrad
      exact hrad
    have hsum := idealTriangle_sum x.2 j
    exact ⟨f', j, hbj, x, hj, by linarith, hx⟩
  · have h1 := lt_of_norm_cornerCoord_lt x.2 (j + 2) hi
    rw [hj] at h1
    norm_num at h1

/-- If one point near the second vertex of a boundary side lies, in the chart around the cusps,
above the centre of a given cusp on the boundary, then so do all of them. -/
private theorem bCuspMapC_arriving (hb : IsBoundarySide side f k) {f' : F} {k' : Fin 3}
    (hb' : IsBoundarySide side f' k') {p : ↥(Ioo (0 : ℝ) (1 / 4)) → idealTriangle}
    (h0 : ∀ u, (p u).1 k' = u.1) (h1 : ∀ u, (p u).1 (k' + 1) = 1 - u.1)
    (h2 : ∀ u, (p u).1 (k' + 2) = 0) {u₀ : ↥(Ioo (0 : ℝ) (1 / 4))}
    (hu₀ : bCuspMapC hs.out (mk side f' (p u₀)) =
      bCuspCentre hs.out (Sum.inl f, k) + ((u₀.1 : ℝ) : ℂ) * I)
    (u : ↥(Ioo (0 : ℝ) (1 / 4))) :
    mk side f' (p u) ∈ cuspDomain side ∧ bCuspMapC hs.out (mk side f' (p u)) =
      bCuspCentre hs.out (Sum.inl f, k) + ((u.1 : ℝ) : ℂ) * I := by
  have hre := re_bCuspCentre_of_isMixed hs.out (isMixed_of_isBoundarySide hs.out hb)
  have hx : ∀ u, ‖cornerCoord (k' + 1) (p u).1‖ = u.1 := fun u => by
    rw [cornerCoord_add_one_of_side (h2 u), h0, norm_mul, norm_cornerUnit, mul_one,
      Complex.norm_real, Real.norm_of_nonneg u.2.1.le]
  have hlt : ∀ u, ‖cornerCoord (k' + 1) (p u).1‖ < 1 / 4 := fun u => by
    rw [hx u]
    exact u.2.2
  have hz : ∀ u, mk side f' (p u) ∈ cuspDomain side := fun u =>
    mk_mem_cuspDomain_iff.2 ⟨k' + 1, hlt u⟩
  have hr : ∀ u, cuspRadius side (mk side f' (p u)) = u.1 := fun u => by
    rw [cuspRadius_mk, cuspRadiusFun_eq (p u).2 (hlt u)]
    exact hx u
  have hcre : ∀ z ∈ cuspDomain side, (bCuspMap z).1 0 = (bCuspMapC hs.out z).re := by
    intro z hz
    rw [coe_bCuspMap hz]
    rfl
  have hcim : ∀ z ∈ cuspDomain side, (bCuspMap z).1 1 = (bCuspMapC hs.out z).im := by
    intro z hz
    rw [coe_bCuspMap hz]
    rfl
  have hre0 : ∀ u, (bCuspMapC hs.out (mk side f' (p u))).re = 0 := by
    intro u
    have e : mk side f' (p u) ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔
        bCuspMap (mk side f' (p u)) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
      (isLocalDiffeomorphAt_bCuspMap (hz u)).isBoundaryPoint_iff (by simp)
    have hb1 := e.1 ((mk_mem_boundary_iff f' (p u)).2 ⟨k', h2 u, hb'⟩)
    rw [Manifold.euclideanHalfSpace_mem_boundary_iff] at hb1
    rw [← hcre _ (hz u)]
    exact hb1
  have hnorm : ∀ w : ℂ, w.re = 0 → ‖w‖ = |w.im| := by
    intro w hw
    have e : w = ((w.im : ℝ) : ℂ) * I := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero, hw]
      · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    calc ‖w‖ = ‖((w.im : ℝ) : ℂ) * I‖ := congrArg norm e
      _ = |w.im| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  -- the side is a continuous path
  have h3 : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ a = b + 2 := by decide
  have hc0 : Continuous fun u : ↥(Ioo (0 : ℝ) (1 / 4)) => u.1 := continuous_subtype_val
  have hc1 : Continuous fun u : ↥(Ioo (0 : ℝ) (1 / 4)) => 1 - u.1 := continuous_const.sub hc0
  have hc2 : Continuous fun _ : ↥(Ioo (0 : ℝ) (1 / 4)) => (0 : ℝ) := continuous_const
  have hp : Continuous p := by
    refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
    rcases h3 i k' with h | h | h
    · exact hc0.congr fun u => by rw [h]; exact (h0 u).symm
    · exact hc1.congr fun u => by rw [h]; exact (h1 u).symm
    · exact hc2.congr fun u => by rw [h]; exact (h2 u).symm
  have hmk : Continuous (mk side f') := by
    exact continuous_mk side f'
  have hbc : Continuous fun u => bCuspMap (mk side f' (p u)) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    have a : ContinuousAt bCuspMap (mk side f' (p u)) :=
      (contMDiffAt_bCuspMap (hz u)).continuousAt
    exact ContinuousAt.comp (f := fun u => mk side f' (p u)) a (hmk.comp hp).continuousAt
  obtain ⟨G, hG, hGc⟩ : ∃ G : ↥(Ioo (0 : ℝ) (1 / 4)) → ℝ,
      (∀ u, G u = (bCuspMapC hs.out (mk side f' (p u))).im -
        (bCuspCentre hs.out (Sum.inl f, k)).im) ∧ Continuous G := by
    refine ⟨fun u => (bCuspMap (mk side f' (p u))).1 1 -
      (bCuspCentre hs.out (Sum.inl f, k)).im, fun u => ?_, ?_⟩
    · change (bCuspMap (mk side f' (p u))).1 1 - _ = _
      rw [hcim _ (hz u)]
    · exact ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        (continuous_subtype_val.comp hbc)).sub continuous_const
  have key : ∀ u, |G u| < 1 / 4 → |G u| = u.1 := by
    intro u hu
    have e : ‖bCuspMapC hs.out (mk side f' (p u)) - bCuspCentre hs.out (Sum.inl f, k)‖ =
        |G u| := by
      rw [hnorm _ (by rw [Complex.sub_re, hre0 u, hre, sub_zero]), Complex.sub_im, hG]
    rw [← e] at hu
    have e2 : ‖bCuspMapC hs.out (mk side f' (p u)) - bCuspCentre hs.out (Sum.inl f, k)‖ =
        cuspRadius side (mk side f' (p u)) :=
      norm_bCuspMapC_sub_eq hs.out (hz u) (by linarith)
    rw [← e, e2, hr u]
  have hS : {u | G u = u.1} = {u | 0 < G u} ∩ {u | G u < 1 / 4} := by
    apply Set.ext
    intro u
    constructor
    · intro h
      have h' : G u = u.1 := h
      refine ⟨?_, ?_⟩
      · change 0 < G u
        rw [h']
        exact u.2.1
      · change G u < 1 / 4
        rw [h']
        exact u.2.2
    · rintro ⟨ha, hb⟩
      have ha' : 0 < G u := ha
      have h := key u (by rw [abs_of_pos ha']; exact hb)
      rw [abs_of_pos ha'] at h
      exact h
  have hopen : IsOpen {u | G u = u.1} := by
    rw [hS]
    exact (isOpen_lt continuous_const hGc).inter (isOpen_lt hGc continuous_const)
  have hclosed : IsClosed {u | G u = u.1} := isClosed_eq hGc hc0
  have hG0 : G u₀ = u₀.1 := by
    rw [hG, hu₀, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      add_sub_cancel_left]
  have : PreconnectedSpace ↥(Ioo (0 : ℝ) (1 / 4)) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have huniv : {u | G u = u.1} = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨u₀, hG0⟩
  have hGu : G u = u.1 := by
    have h : u ∈ {u | G u = u.1} := by
      rw [huniv]
      exact mem_univ u
    exact h
  rw [hG] at hGu
  refine ⟨hz u, Complex.ext ?_ ?_⟩
  · rw [hre0 u, Complex.add_re, hre, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    linarith

/-- **The ends on the side that arrives at the cusp.**  A map that reads as the squeeze of scale
`c` in the chart around a cusp on the boundary sends the boundary points `(0, s)` of the
half-plane, for `s > 0`, to the points at the parameters `1 - c arctan s` of one boundary side:
the side that arrives at the cusp. -/
theorem IsCuspCorner.exists_isSidePoint_pos (h : IsCuspCorner f k c ψ)
    (hb : IsBoundarySide side f k) (hc : 0 < c) (hc' : c ≤ 1 / 16)
    (hsurj : ∀ e : E, ∃ f k, side f k = e) :
    ∃ (f' : F) (k' : Fin 3), IsBoundarySide side f' k' ∧ ∀ s : ℝ, 0 < s →
      (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint f' k' (1 - c * Real.arctan s)
        (ψ (halfPlanePt 0 s)) := by
  obtain ⟨f', k', hbk', x, hx2, hx1, hx⟩ :=
    h.exists_isSidePoint_of_pos hb hc hc' hsurj one_pos
  have hT : ∀ s : ℝ, 0 < s → c * Real.arctan s ∈ Ioo (0 : ℝ) (1 / 4) := by
    intro s hs0
    have h2 : c * Real.arctan s < c * 2 :=
      mul_lt_mul_of_pos_left (by linarith [Real.arctan_lt_pi_div_two s, Real.pi_le_four]) hc
    exact ⟨mul_pos hc (Real.arctan_pos.2 hs0), by linarith⟩
  have hmem : ∀ u : ↥(Ioo (0 : ℝ) (1 / 4)), sideAt k' (1 - u.1) ∈ idealTriangle := fun u =>
    sideAt_mem k' (by linarith [u.2.2]) (by linarith [u.2.1])
  have hm0 : sideAt k' (1 - c * Real.arctan 1) ∈ idealTriangle :=
    hmem ⟨c * Real.arctan 1, hT 1 one_pos⟩
  have h3 : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ a = b + 2 := by decide
  have hx' : x = ⟨sideAt k' (1 - c * Real.arctan 1), hm0⟩ := by
    refine Subtype.ext (funext fun i => ?_)
    change x.1 i = sideAt k' (1 - c * Real.arctan 1) i
    have a1 : x.1 (k' + 1) = 1 - c * Real.arctan 1 := hx1
    have a2 : x.1 (k' + 2) = 0 := hx2
    have b1 := sideAt_add_one k' (1 - c * Real.arctan 1)
    have b2 := sideAt_add_two k' (1 - c * Real.arctan 1)
    have a3 := idealTriangle_sum x.2 k'
    have b3 := idealTriangle_sum hm0 k'
    rcases h3 i k' with hi | hi | hi
    · rw [hi]
      linarith
    · rw [hi, a1, b1]
    · rw [hi, a2, b2]
  have hval0 : bCuspMapC hs.out (mk side f' ⟨sideAt k' (1 - c * Real.arctan 1), hm0⟩) =
      bCuspCentre hs.out (Sum.inl f, k) + ((c * Real.arctan 1 : ℝ) : ℂ) * I := by
    have hx3 : mk side f' x = ψ (halfPlanePt 0 1) := hx
    rw [← hx', hx3, (h _ (halfPlanePt_zero_ne_zero (b := 1) one_ne_zero)).2,
      cuspSqueezeC_halfPlanePt]
  have key := bCuspMapC_arriving hb hbk' (p := fun u => ⟨sideAt k' (1 - u.1), hmem u⟩)
    (fun u => by
      have b1 := sideAt_add_one k' (1 - u.1)
      have b2 := sideAt_add_two k' (1 - u.1)
      have b3 := idealTriangle_sum (hmem u) k'
      change sideAt k' (1 - u.1) k' = u.1
      linarith)
    (fun u => sideAt_add_one k' (1 - u.1)) (fun u => sideAt_add_two k' (1 - u.1))
    (u₀ := ⟨c * Real.arctan 1, hT 1 one_pos⟩) hval0
  refine ⟨f', k', hbk', fun s hs0 => ?_⟩
  obtain ⟨hz, he⟩ := key ⟨c * Real.arctan s, hT s hs0⟩
  have hQ := halfPlanePt_zero_ne_zero (b := s) hs0.ne'
  have e : bCuspMapC hs.out (ψ (halfPlanePt 0 s)) =
      bCuspCentre hs.out (Sum.inl f, k) + ((c * Real.arctan s : ℝ) : ℂ) * I := by
    rw [(h _ hQ).2, cuspSqueezeC_halfPlanePt]
  exact ⟨⟨sideAt k' (1 - c * Real.arctan s), hmem ⟨c * Real.arctan s, hT s hs0⟩⟩,
    sideAt_add_two k' _, sideAt_add_one k' _,
    injOn_bCuspMapC hs.out hz (h _ hQ).1 (he.trans e.symm)⟩

/-! ### The corner charts -/

omit [Nonempty F] in
/-- A side whose edge is a boundary edge of the triangulation of the glued space is glued to no
other side. -/
theorem isBoundarySide_of_isBoundaryEdge
    {hsurj : ∀ e : E, ∃ f k, side f k = e} {f : F} {k : Fin 3}
    (hb : (IdealTriangulation.ofSide side hsurj hs.out).IsBoundaryEdge (side f k)) :
    IsBoundarySide side f k := by
  obtain ⟨p, -, huniq⟩ := hb
  exact fun q hq => (huniq q hq).trans (huniq (f, k) rfl).symm

/-- **Maps around the cusps on the boundary, as deep as one wishes.**  Let the side `k` of the
face `f` of a glued space of ideal triangles lie on a boundary edge, and let `t₀ > 0`.  There
are a scale `c` with `0 < c ≤ 1 / 16` and a map `ψ` from the half-plane to the glued space which
reads, in the chart around the cusps, as the squeeze of scale `c` around the centre of the cusp
at the first vertex of that side (`Surface.IdealRealization.IsCuspCorner`), and which sends the
boundary point `(0, -1)` to the point of the side `k` of `f` at the parameter `c π / 4 < t₀`. -/
theorem exists_isCuspCorner_of_isBoundaryEdge (hsurj : ∀ e : E, ∃ f k, side f k = e) {f : F}
    {k : Fin 3} (hb : (IdealTriangulation.ofSide side hsurj hs.out).IsBoundaryEdge (side f k))
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ (ψ : EuclideanHalfSpace 2 → IdealRealization side) (c : ℝ),
      0 < c ∧ c ≤ 1 / 16 ∧ c * (Real.pi / 4) < t₀ ∧ IsCuspCorner f k c ψ ∧
      (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint f k (c * (Real.pi / 4))
        (ψ (halfPlanePt 0 (-1))) := by
  have hb' := isBoundarySide_of_isBoundaryEdge hb
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  set c : ℝ := min (t₀ / 4) (1 / 16) with hcdef
  have hc : 0 < c := lt_min (by linarith) (by norm_num)
  have hc' : c ≤ 1 / 16 := min_le_right _ _
  have hct : c ≤ t₀ / 4 := min_le_left _ _
  obtain ⟨ψ, h⟩ := exists_isCuspCorner hb' hc hc'
  have hP := h.isSidePoint_neg hb' hc hc' hsurj one_pos
  rw [Real.arctan_one] at hP
  exact ⟨ψ, c, hc, hc', by nlinarith, h, hP⟩

end IdealRealization

end Surface
