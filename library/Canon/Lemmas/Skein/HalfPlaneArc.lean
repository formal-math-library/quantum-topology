/-
Vertical arcs in the thickened closed half-plane, as stated boundary tangles.
-/
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.HalfPlaneBand
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Vertical arcs in the thickened half-plane

The closed half-plane `EuclideanHalfSpace 2` is the simplest surface with boundary, and an arc
that leaves its boundary line and returns to it is the simplest boundary tangle with ends.  This
file builds such arcs as stated boundary tangles: the vertical band of half-width `r` over the
curve `t ↦ (x t, y₀ + c * t)`, `0 ≤ t ≤ 1`, with height `η t`, where `x` vanishes exactly at the
two end points, and it describes the set of points of the band and the ends with a given label.

## Main definitions and results

* `Skein.HalfPlaneArc.curve x y₀ c`: the curve `t ↦ (x t, y₀ + c * t)` of the half-plane.
* `Skein.HalfPlaneArc.arcSet`, `Skein.HalfPlaneArc.arcEnds`: the band over the curve and its
  labelled ends, as sets.
* `Skein.HalfPlaneArc.isStatedTangle_arc`: they form a stated boundary tangle.
* `Skein.HalfPlaneArc.arc`: the stated tangle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.HalfPlaneArc

open Skein.HalfPlaneBand

/-- The curve `t ↦ (max (x t) 0, y₀ + c * t)` of the closed half-plane. -/
def curve (x : ℝ → ℝ) (y₀ c : ℝ) (t : ℝ) : EuclideanHalfSpace 2 :=
  pt (x t) (y₀ + c * t)

/-- The vertical band of half-width `r` over the curve `curve x y₀ c`, at height `η`: the points
`(curve x y₀ c t, h)` with `0 ≤ t ≤ 1` and `|h - η t| ≤ r`. -/
def arcSet (x : ℝ → ℝ) (y₀ c : ℝ) (η : ℝ → ℝ) (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = curve x y₀ c t ∧ |p.2 - η t| ≤ r}

/-- The ends of the band `arcSet x y₀ c η r` with the label `l`, when the end `t = 0` has the
label `ε₀` and the end `t = 1` has the label `ε₁`. -/
def arcEnds {L : Type*} (x : ℝ → ℝ) (y₀ c : ℝ) (η : ℝ → ℝ) (r : ℝ) (ε₀ ε₁ : L) (l : L) :
    Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | (ε₀ = l ∧ p.1 = curve x y₀ c 0 ∧ |p.2 - η 0| ≤ r) ∨
    (ε₁ = l ∧ p.1 = curve x y₀ c 1 ∧ |p.2 - η 1| ≤ r)}

theorem exists_mem_Icc_eq_add_mul {r h a : ℝ} (hr : 0 < r) (h' : |h - a| ≤ r) :
    ∃ s ∈ Icc (-1 : ℝ) 1, a + r * s = h := by
  rw [abs_le] at h'
  refine ⟨(h - a) / r, ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hr]
    linarith [h'.1]
  · rw [div_le_iff₀ hr]
    linarith [h'.2]
  · field_simp
    ring

theorem abs_add_mul_sub_le {r a s : ℝ} (hr : 0 < r) (hs : s ∈ Icc (-1 : ℝ) 1) :
    |a + r * s - a| ≤ r := by
  rw [abs_le]
  constructor <;> nlinarith [hs.1, hs.2]

/-- The band of the vertical band map over the curve is the set `arcSet`. -/
theorem bandSystemSet_eq_arcSet (cl : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (x : ℝ → ℝ)
    (y₀ c : ℝ) (η : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    bandSystemSet cl (fun _ : Fin 1 => verticalBand (curve x y₀ c) η r) = arcSet x y₀ c η r := by
  ext p
  simp only [bandSystemSet, bandSet, arcBandSet, mem_union, mem_ofPred_eq, mem_iUnion,
    mem_image, arcSet, bandRect, mem_prod, verticalBand]
  constructor
  · rintro (⟨i, -⟩ | ⟨-, q, ⟨hq1, hq2⟩, rfl⟩)
    · exact i.elim0
    · exact ⟨q.1, hq1, rfl, abs_add_mul_sub_le hr hq2⟩
  · rintro ⟨t, ht, h1, h2⟩
    obtain ⟨s, hs, hs'⟩ := exists_mem_Icc_eq_add_mul hr h2
    exact Or.inr ⟨0, (t, s), ⟨ht, hs⟩, Prod.ext h1.symm hs'⟩

/-- The labelled ends of the vertical band map over the curve are the sets `arcEnds`. -/
theorem bandEnds_eq_arcEnds {L : Type*} (x : ℝ → ℝ) (y₀ c : ℝ) (η : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (ε₀ ε₁ : L) :
    bandEnds (fun _ : Fin 1 => verticalBand (curve x y₀ c) η r)
      (fun _ b => bif b then ε₁ else ε₀) = arcEnds x y₀ c η r ε₀ ε₁ := by
  funext l
  ext p
  simp only [bandEnds, mem_ofPred_eq, arcEnds, verticalBand, Bool.cond_false, Bool.cond_true]
  constructor
  · rintro ⟨-, s, hs, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · exact Or.inl ⟨h1, rfl, abs_add_mul_sub_le hr hs⟩
    · exact Or.inr ⟨h1, rfl, abs_add_mul_sub_le hr hs⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · obtain ⟨s, hs, hs'⟩ := exists_mem_Icc_eq_add_mul hr h3
      exact ⟨0, s, hs, Or.inl ⟨h1, Prod.ext h2.symm hs'⟩⟩
    · obtain ⟨s, hs, hs'⟩ := exists_mem_Icc_eq_add_mul hr h3
      exact ⟨0, s, hs, Or.inr ⟨h1, Prod.ext h2.symm hs'⟩⟩

variable {x η : ℝ → ℝ} {y₀ c r : ℝ}

/-- The vertical band over the curve `t ↦ (x t, y₀ + c * t)` of the closed half-plane, with
height `η` and half-width `r`, parametrises a boundary tangle, provided that `x` is smooth,
nonnegative on `[0, 1]` and zero exactly at `0` and `1` there, `c ≠ 0`, `η` is smooth, and the
heights of the two ends differ by more than `2 * r`. -/
theorem isTangleParam_arc (cl : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
    (hx : ContDiff ℝ ∞ x) (hx0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t)
    (hxb : ∀ t ∈ Icc (0 : ℝ) 1, (x t = 0 ↔ t = 0 ∨ t = 1)) (hc : c ≠ 0)
    (hη : ContDiff ℝ ∞ η) (hr : 0 < r) (hh : 2 * r < |η 0 - η 1|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) cl
      (fun _ : Fin 1 => verticalBand (curve x y₀ c) η r) := by
  have hy : ContDiff ℝ ∞ (fun t : ℝ => y₀ + c * t) := contDiff_const.add (contDiff_const.mul contDiff_id)
  have h00 : x 0 = 0 := (hxb 0 (by simp)).2 (Or.inl rfl)
  have h01 : x 1 = 0 := (hxb 1 (by simp)).2 (Or.inr rfl)
  refine isTangleParam_verticalArc cl ?_ ?_ hη.contDiffOn hr ?_ ?_ ?_ ?_ (fun _ => hh)
  · exact contMDiffOn_pt hx.contDiffOn hy.contDiffOn hx0
  · intro t ht
    have hxd : HasFDerivWithinAt x (fderiv ℝ x t) (Icc (0 : ℝ) 1) t :=
      (hx.differentiable (by simp) t).hasFDerivAt.hasFDerivWithinAt
    have hyd : HasFDerivWithinAt (fun t : ℝ => y₀ + c * t)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (c * 1)) (Icc (0 : ℝ) 1) t :=
      (((hasDerivAt_id t).const_mul c).const_add y₀).hasFDerivAt.hasFDerivWithinAt
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht)
    have hd := hasMFDerivWithinAt_pt ht hxd hyd hx0
    have e : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (curve x y₀ c) (Icc (0 : ℝ) 1) t = _ :=
      hd.mfderivWithin hu
    rw [e]
    intro h0
    have h1 : planeMap (fderiv ℝ x t) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (c * 1))
        (1 : ℝ) 1 = 0 := by
      rw [h0]
      rfl
    rw [planeMap_apply_one] at h1
    simp at h1
    exact hc h1
  · intro t ht t' ht' h
    have := (pt_eq_iff.1 h).2
    have h2 : c * t = c * t' := by linarith
    exact mul_left_cancel₀ hc h2
  · intro t ht
    rw [curve, pt_mem_boundary_iff, ← hxb t ht]
    exact ⟨fun h => le_antisymm h (hx0 t ht), fun h => h.le⟩
  · rw [curve, pt_mem_boundary_iff, h00]
  · rw [curve, pt_mem_boundary_iff, h01]

/-- The band `arcSet` with the labelled ends `arcEnds` is a stated boundary tangle of the
thickened closed half-plane, under the hypotheses of `isTangleParam_arc`. -/
theorem isStatedTangle_arc {L : Type*} (hx : ContDiff ℝ ∞ x)
    (hx0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t)
    (hxb : ∀ t ∈ Icc (0 : ℝ) 1, (x t = 0 ↔ t = 0 ∨ t = 1)) (hc : c ≠ 0)
    (hη : ContDiff ℝ ∞ η) (hr : 0 < r) (hh : 2 * r < |η 0 - η 1|) (ε₀ ε₁ : L) :
    IsStatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L (arcSet x y₀ c η r)
      (arcEnds x y₀ c η r ε₀ ε₁) :=
  ⟨0, 1, fun i => i.elim0, fun _ => verticalBand (curve x y₀ c) η r,
    fun _ b => bif b then ε₁ else ε₀, isTangleParam_arc _ hx hx0 hxb hc hη hr hh,
    (bandSystemSet_eq_arcSet _ x y₀ c η hr).symm, (bandEnds_eq_arcEnds x y₀ c η hr ε₀ ε₁).symm⟩

/-- The stated tangle formed by the vertical band over the curve `t ↦ (x t, y₀ + c * t)` of the
closed half-plane, with height `η` and half-width `r`, the end `t = 0` carrying the label `ε₀`
and the end `t = 1` the label `ε₁`. -/
def arc {L : Type*} (hx : ContDiff ℝ ∞ x) (hx0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t)
    (hxb : ∀ t ∈ Icc (0 : ℝ) 1, (x t = 0 ↔ t = 0 ∨ t = 1)) (hc : c ≠ 0)
    (hη : ContDiff ℝ ∞ η) (hr : 0 < r) (hh : 2 * r < |η 0 - η 1|) (ε₀ ε₁ : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  ⟨(arcSet x y₀ c η r, arcEnds x y₀ c η r ε₀ ε₁),
    isStatedTangle_arc hx hx0 hxb hc hη hr hh ε₀ ε₁⟩

/-- A point of the closed half-plane is the point with its own two coordinates. -/
theorem pt_val_self (z : EuclideanHalfSpace 2) : pt (z.val 0) (z.val 1) = z := by
  apply EuclideanHalfSpace.ext
  rw [pt_val, max_eq_left z.property]
  ext i
  fin_cases i <;> rfl

/-- A point of the closed half-plane is a boundary point exactly when its first coordinate
vanishes. -/
theorem mem_boundary_iff (z : EuclideanHalfSpace 2) :
    z ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ z.val 0 = 0 := by
  conv_lhs => rw [← pt_val_self z]
  rw [pt_mem_boundary_iff]
  exact ⟨fun h => le_antisymm h z.property, fun h => h.le⟩

/-- The map `b ↦ (0, b)` from the line to the closed half-plane is continuous. -/
theorem continuous_pt_zero : Continuous fun b : ℝ => pt 0 b := by
  unfold pt
  refine (𝓡∂ 2).continuous_symm.comp ?_
  have h : Continuous fun b : ℝ => (![0, b] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  exact (PiLp.continuous_toLp 2 _).comp h

/-- The boundary of the closed half-plane is the line of the points `(0, b)`. -/
theorem boundary_eq_range :
    (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = range fun b : ℝ => pt 0 b := by
  ext z
  rw [mem_boundary_iff]
  constructor
  · intro h
    refine ⟨z.val 1, ?_⟩
    have e := pt_val_self z
    rw [h] at e
    exact e
  · rintro ⟨b, rfl⟩
    rw [pt_val_zero, max_self]

/-- The boundary of the closed half-plane is connected. -/
theorem isPreconnected_boundary :
    IsPreconnected ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  rw [boundary_eq_range]
  exact isPreconnected_range continuous_pt_zero

/-! ### A cut of the half-plane

The translation `shift` embeds the closed half-plane into itself as the part beyond the line
`a = 1`.  The arc `big` crosses this line twice, at different heights, and its part beyond the
line is the arc `small`; the arc `bad` crosses the line twice at the same height. -/

/-- The translation `(a, b) ↦ (a + 1, b)` of the closed half-plane.  It embeds the half-plane
into itself as the part `a ≥ 1`, the piece lying beyond the line `a = 1`. -/
def shift (z : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  pt (z.val 0 + 1) (z.val 1)

theorem shift_val_zero (z : EuclideanHalfSpace 2) : (shift z).val 0 = z.val 0 + 1 := by
  rw [shift, pt_val_zero, max_eq_left]
  have := z.property
  linarith

theorem shift_val_one (z : EuclideanHalfSpace 2) : (shift z).val 1 = z.val 1 := by
  rw [shift, pt_val_one]

theorem shift_injective : Function.Injective shift := by
  intro z w h
  have h0 : z.val 0 = w.val 0 := by
    have := congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) h
    simp only [shift_val_zero] at this
    linarith
  have h1 : z.val 1 = w.val 1 := by
    have := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
    simpa only [shift_val_one] using this
  rw [← pt_val_self z, ← pt_val_self w, h0, h1]

/-- No point of the translated half-plane is a boundary point. -/
theorem shift_notMem_boundary (z : EuclideanHalfSpace 2) :
    shift z ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_iff, shift_val_zero]
  have := z.property
  intro h
  linarith

theorem shift_pt {a b : ℝ} (ha : 0 ≤ a) : shift (pt a b) = pt (a + 1) b := by
  rw [shift, pt_val_zero, pt_val_one, max_eq_left ha]

/-- The first coordinate of the big arc: `9 u (1 - u) / 2`, which is at least `1` exactly for
`1/3 ≤ u ≤ 2/3`. -/
def bigX (u : ℝ) : ℝ :=
  9 / 2 * (u * (1 - u))

/-- The first coordinate of the small arc: `t (1 - t) / 2`. -/
def smallX (t : ℝ) : ℝ :=
  t * (1 - t) / 2

/-- The height of the small arc: `(1 + t) / 3`. -/
def smallH (t : ℝ) : ℝ :=
  1 / 3 + 1 / 3 * t

/-- The height of the bad arc: a cubic polynomial that vanishes at `1/3` and at `2/3` and takes
the values `-2` and `2` at `0` and `1`. -/
def badH (u : ℝ) : ℝ :=
  9 * (u - 1 / 3) * (u - 2 / 3) * (2 * u - 1)

theorem contDiff_bigX : ContDiff ℝ ∞ bigX := by
  unfold bigX
  fun_prop

theorem bigX_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ bigX t := by
  intro t ht
  unfold bigX
  have := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  linarith

theorem bigX_eq_zero_iff : ∀ t ∈ Icc (0 : ℝ) 1, (bigX t = 0 ↔ t = 0 ∨ t = 1) := by
  intro t _
  unfold bigX
  constructor
  · intro h
    have h' : t * (1 - t) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

theorem contDiff_smallX : ContDiff ℝ ∞ smallX := by
  unfold smallX
  fun_prop

theorem smallX_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ smallX t := by
  intro t ht
  unfold smallX
  have := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  linarith

theorem smallX_eq_zero_iff : ∀ t ∈ Icc (0 : ℝ) 1, (smallX t = 0 ↔ t = 0 ∨ t = 1) := by
  intro t _
  unfold smallX
  constructor
  · intro h
    have h' : t * (1 - t) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

theorem contDiff_smallH : ContDiff ℝ ∞ smallH := by
  unfold smallH
  fun_prop

theorem contDiff_badH : ContDiff ℝ ∞ badH := by
  unfold badH
  fun_prop

/-- The big arc: the band of half-width `1/10` over the curve `u ↦ (9 u (1 - u) / 2, u)`,
`0 ≤ u ≤ 1`, at the height `u`, with the label `ε₀` on its lower end and the label `ε₁` on its
upper end.  It leaves the boundary at `(0, 0)`, crosses the line `a = 1` at `(1, 1/3)` with
height `1/3`, crosses it back at `(1, 2/3)` with height `2/3`, and returns to the boundary at
`(0, 1)`. -/
def big {L : Type*} (ε₀ ε₁ : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arc (x := bigX) (y₀ := 0) (c := 1) (η := fun u => u) (r := 1 / 10) contDiff_bigX bigX_nonneg
    bigX_eq_zero_iff one_ne_zero contDiff_id (by norm_num) (by norm_num) ε₀ ε₁

/-- The small arc: the band of half-width `1/10` over the curve
`t ↦ (t (1 - t) / 2, (1 + t) / 3)`, `0 ≤ t ≤ 1`, at the height `(1 + t) / 3`, with the label `μ₀`
on its lower end and the label `μ₁` on its upper end.  It is the part of the big arc beyond the
line `a = 1`, moved back by the translation. -/
def small {L : Type*} (μ₀ μ₁ : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arc (x := smallX) (y₀ := 1 / 3) (c := 1 / 3) (η := smallH) (r := 1 / 10) contDiff_smallX
    smallX_nonneg smallX_eq_zero_iff (by norm_num) contDiff_smallH (by norm_num)
    (by unfold smallH; norm_num [abs_of_neg]) μ₀ μ₁

/-- The bad arc: the band of half-width `1` over the same curve as the big arc, at the height
`badH u`.  It crosses the line `a = 1` twice, both times at the height `0`. -/
def bad {L : Type*} (ε₀ ε₁ : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arc (x := bigX) (y₀ := 0) (c := 1) (η := badH) (r := 1) contDiff_bigX bigX_nonneg
    bigX_eq_zero_iff one_ne_zero contDiff_badH one_pos
    (by unfold badH; norm_num [abs_of_neg]) ε₀ ε₁

theorem big_bandSet {L : Type*} (ε₀ ε₁ : L) :
    (big ε₀ ε₁).1.1 = arcSet bigX 0 1 (fun u => u) (1 / 10) := rfl

theorem small_bandSet {L : Type*} (μ₀ μ₁ : L) :
    (small μ₀ μ₁).1.1 = arcSet smallX (1 / 3) (1 / 3) smallH (1 / 10) := rfl

theorem small_ends {L : Type*} (μ₀ μ₁ : L) :
    (small μ₀ μ₁).1.2 = arcEnds smallX (1 / 3) (1 / 3) smallH (1 / 10) μ₀ μ₁ := rfl

theorem bad_bandSet {L : Type*} (ε₀ ε₁ : L) :
    (bad ε₀ ε₁).1.1 = arcSet bigX 0 1 badH 1 := rfl

/-- The part of the big arc beyond the line `a = 1` is the small arc: the preimage of the band
of the big arc under the translation is the band of the small arc. -/
theorem preimage_shift_big :
    Prod.map shift id ⁻¹' arcSet bigX 0 1 (fun u => u) (1 / 10) =
      arcSet smallX (1 / 3) (1 / 3) smallH (1 / 10) := by
  ext ⟨z, h⟩
  simp only [mem_preimage, Prod.map_apply, id, arcSet, mem_ofPred_eq, curve]
  constructor
  · rintro ⟨u, hu, hz, hh⟩
    have hz0 : z.val 0 + 1 = bigX u := by
      have := congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) hz
      simp only [shift_val_zero, pt_val_zero] at this
      rw [this, max_eq_left (bigX_nonneg u hu)]
    have hz1 : z.val 1 = u := by
      have := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) hz
      simp only [shift_val_one, pt_val_one] at this
      linarith
    have hzp := z.property
    have hb : 1 ≤ bigX u := by linarith
    unfold bigX at hb hz0
    have hu1 : 1 / 3 ≤ u := by
      by_contra hlt
      push Not at hlt
      nlinarith [hu.1, hu.2]
    have hu2 : u ≤ 2 / 3 := by
      by_contra hlt
      push Not at hlt
      nlinarith [hu.1, hu.2]
    refine ⟨3 * u - 1, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [← pt_val_self z, pt_eq_iff, max_eq_left hzp,
        max_eq_left (smallX_nonneg _ ⟨by linarith, by linarith⟩)]
      refine ⟨?_, by linarith⟩
      unfold smallX
      nlinarith
    · have e : smallH (3 * u - 1) = u := by
        unfold smallH
        ring
      rw [e]
      exact hh
  · rintro ⟨t, ht, hz, hh⟩
    refine ⟨(1 + t) / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
    · rw [hz, shift_pt (smallX_nonneg t ht), pt_eq_iff]
      refine ⟨?_, by ring⟩
      congr 1
      unfold smallX bigX
      ring
    · have e : smallH t = (1 + t) / 3 := by
        unfold smallH
        ring
      rw [← e]
      exact hh

/-- The lower end of the small arc lies over the boundary point `(0, 1/3)`, at the height
`1/3`. -/
theorem mem_small_ends_zero {L : Type*} (μ₀ μ₁ : L) :
    ((pt 0 (1 / 3), (1 / 3 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈ (small μ₀ μ₁).1.2 μ₀ := by
  rw [small_ends]
  refine Or.inl ⟨rfl, ?_, ?_⟩
  · simp [curve, smallX]
  · simp [smallH]

/-- A point of the lower end of the small arc belongs to the ends labelled `l` only if the
lower end is labelled `l`. -/
theorem eq_of_mem_small_ends_zero {L : Type*} {μ₀ μ₁ l : L}
    (h : ((pt 0 (1 / 3), (1 / 3 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈ (small μ₀ μ₁).1.2 l) :
    μ₀ = l := by
  rw [small_ends] at h
  rcases h with ⟨h, -, -⟩ | ⟨-, h, -⟩
  · exact h
  · exfalso
    simp only [curve, smallX] at h
    have := (pt_eq_iff.1 h).2
    norm_num at this

/-- The upper end of the small arc lies over the boundary point `(0, 2/3)`, at the height
`2/3`. -/
theorem mem_small_ends_one {L : Type*} (μ₀ μ₁ : L) :
    ((pt 0 (2 / 3), (2 / 3 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈ (small μ₀ μ₁).1.2 μ₁ := by
  rw [small_ends]
  refine Or.inr ⟨rfl, ?_, ?_⟩
  · simp only [curve, smallX, pt_eq_iff]
    norm_num
  · simp only [smallH]
    norm_num

/-- A point of the upper end of the small arc belongs to the ends labelled `l` only if the
upper end is labelled `l`. -/
theorem eq_of_mem_small_ends_one {L : Type*} {μ₀ μ₁ l : L}
    (h : ((pt 0 (2 / 3), (2 / 3 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈ (small μ₀ μ₁).1.2 l) :
    μ₁ = l := by
  rw [small_ends] at h
  rcases h with ⟨-, h, -⟩ | ⟨h, -, -⟩
  · exfalso
    simp only [curve, smallX] at h
    have := (pt_eq_iff.1 h).2
    norm_num at this
  · exact h

/-- The bad arc passes over the point `(1, 1/3)` of the line `a = 1` at the height `0`. -/
theorem mem_bad_one_third {L : Type*} (ε₀ ε₁ : L) :
    ((shift (pt 0 (1 / 3)), (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈ (bad ε₀ ε₁).1.1 := by
  rw [bad_bandSet]
  refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [shift_pt le_rfl, curve, pt_eq_iff]
    constructor
    · congr 1
      unfold bigX
      norm_num
    · norm_num
  · simp [badH]

/-- The bad arc passes over the point `(1, 2/3)` of the line `a = 1` at the height `0`. -/
theorem mem_bad_two_thirds {L : Type*} (ε₀ ε₁ : L) :
    ((shift (pt 0 (2 / 3)), (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈ (bad ε₀ ε₁).1.1 := by
  rw [bad_bandSet]
  refine ⟨2 / 3, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [shift_pt le_rfl, curve, pt_eq_iff]
    constructor
    · congr 1
      unfold bigX
      norm_num
    · norm_num
  · simp [badH]

theorem pt_zero_one_third_ne : pt 0 (1 / 3) ≠ pt 0 (2 / 3) := by
  intro h
  have := (pt_eq_iff.1 h).2
  norm_num at this

/-! ### Crossing the line `a = 1` -/

/-- The vertical line `a = 1` of the closed half-plane. -/
def line : Set (EuclideanHalfSpace 2) :=
  {z | z.val 0 = 1}

theorem shift_pt_zero_mem_line (b : ℝ) : shift (pt 0 b) ∈ line := by
  show (shift (pt 0 b)).val 0 = 1
  rw [shift_val_zero, pt_val_zero]
  simp

/-- The function `(a, b) ↦ a - 1` on the closed half-plane is smooth. -/
theorem contMDiff_val_zero_sub_one :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (fun z : EuclideanHalfSpace 2 => z.val 0 - 1) := by
  have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : EuclideanHalfSpace 2 => z.val) := (𝓡∂ 2).contMDiff
  have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞
      (fun v : EuclideanSpace ℝ (Fin 2) => v 0 - 1) := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  exact h2.comp h1

theorem bigX_eq_one_iff {u : ℝ} : bigX u = 1 ↔ u = 1 / 3 ∨ u = 2 / 3 := by
  unfold bigX
  constructor
  · intro h
    have h' : (u - 1 / 3) * (u - 2 / 3) = 0 := by nlinarith
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

theorem hasDerivAt_bigX (u : ℝ) : HasDerivAt bigX (9 / 2 * (1 - 2 * u)) u := by
  have h : HasDerivAt (fun y : ℝ => 9 / 2 * (y * (1 - y))) (9 / 2 * (1 * (1 - u) + u * -1)) u :=
    ((hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_sub 1)).const_mul (9 / 2 : ℝ)
  have e : (9 / 2 * (1 - 2 * u) : ℝ) = 9 / 2 * (1 * (1 - u) + u * -1) := by ring
  rw [e]
  exact h

/-- A vertical band over the curve `u ↦ (9 u (1 - u) / 2, u)` crosses the line `a = 1` vertically
and transversally: through a point of the band over the line, the segment across the band is a
vertical segment run through upwards, and the curve along the band crosses the line with nonzero
speed in the direction of the first coordinate. -/
theorem verticalCrossing_bigX (η : ℝ → ℝ) {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hC : (verticalBand (curve bigX 0 1) η r p).1 ∈ line) :
    (∀ s ∈ Icc (-1 : ℝ) 1, (verticalBand (curve bigX 0 1) η r (p.1, s)).1 =
        (verticalBand (curve bigX 0 1) η r p).1) ∧
      StrictMonoOn (fun s => (verticalBand (curve bigX 0 1) η r (p.1, s)).2) (Icc (-1) 1) ∧
      ∃ U ∈ nhds ((fun t => (verticalBand (curve bigX 0 1) η r (t, p.2)).1) p.1),
        ∃ φ : EuclideanHalfSpace 2 → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ φ U ∧
          line ∩ U = {z ∈ U | φ z = 0} ∧
          ∃ d : ℝ, d ≠ 0 ∧
            HasDerivAt (φ ∘ fun t => (verticalBand (curve bigX 0 1) η r (t, p.2)).1) d p.1 := by
  have hC' : max (bigX p.1) 0 = 1 := by
    have : (pt (bigX p.1) (0 + 1 * p.1)).val 0 = 1 := hC
    rwa [pt_val_zero] at this
  have hb : bigX p.1 = 1 := by
    rcases max_choice (bigX p.1) 0 with h | h
    · rw [h] at hC'
      exact hC'
    · rw [h] at hC'
      norm_num at hC'
  refine ⟨fun s _ => rfl, ?_, univ, Filter.univ_mem, fun z => z.val 0 - 1,
    contMDiff_val_zero_sub_one.contMDiffOn, ?_, 9 / 2 * (1 - 2 * p.1), ?_, ?_⟩
  · intro s _ s' _ hss'
    show η p.1 + r * s < η p.1 + r * s'
    have := mul_lt_mul_of_pos_left hss' hr
    linarith
  · ext z
    simp only [line, mem_inter_iff, mem_ofPred_eq, mem_univ, and_true, true_and]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · rcases bigX_eq_one_iff.1 hb with h | h <;> rw [h] <;> norm_num
  · have hev : (fun t : ℝ => bigX t - 1) =ᶠ[nhds p.1]
        ((fun z : EuclideanHalfSpace 2 => z.val 0 - 1) ∘
          fun t => (verticalBand (curve bigX 0 1) η r (t, p.2)).1) := by
      have hpos : ∀ᶠ t in nhds p.1, 0 < bigX t := by
        have hcont : ContinuousAt bigX p.1 := contDiff_bigX.continuous.continuousAt
        have : (0 : ℝ) < bigX p.1 := by rw [hb]; exact one_pos
        exact hcont.eventually (lt_mem_nhds this)
      filter_upwards [hpos] with t ht
      show bigX t - 1 = (pt (bigX t) (0 + 1 * t)).val 0 - 1
      rw [pt_val_zero, max_eq_left ht.le]
    exact ((hasDerivAt_bigX p.1).sub_const 1).congr_of_eventuallyEq hev.symm

/-- Two points of the big arc over the line `a = 1` with the same height are equal. -/
theorem eq_of_mem_big_line {p q : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ arcSet bigX 0 1 (fun u => u) (1 / 10))
    (hq : q ∈ arcSet bigX 0 1 (fun u => u) (1 / 10)) (hpC : p.1 ∈ line) (hqC : q.1 ∈ line)
    (h : p.2 = q.2) : p = q := by
  obtain ⟨u, hu, hpu, hph⟩ := hp
  obtain ⟨v, hv, hqv, hqh⟩ := hq
  have key : ∀ {z : EuclideanHalfSpace 2} {w : ℝ}, z = curve bigX 0 1 w → z ∈ line →
      w = 1 / 3 ∨ w = 2 / 3 := by
    intro z w hz hzC
    have h1 : (pt (bigX w) (0 + 1 * w)).val 0 = 1 := by
      have : z.val 0 = 1 := hzC
      rwa [hz] at this
    rw [pt_val_zero] at h1
    apply bigX_eq_one_iff.1
    rcases max_choice (bigX w) 0 with h' | h'
    · rw [h'] at h1
      exact h1
    · rw [h'] at h1
      norm_num at h1
  have huv : u = v := by
    rw [abs_le] at hph hqh
    rcases key hpu hpC with h1 | h1 <;> rcases key hqv hqC with h2 | h2 <;> rw [h1, h2] <;>
      first
        | rfl
        | (exfalso; rw [h1] at hph; rw [h2] at hqh; rw [h] at hph; linarith [hph.1, hph.2, hqh.1, hqh.2])
  refine Prod.ext ?_ h
  rw [hpu, hqv, huv]

/-! ### An arc tangent to the line `a = 1` -/

/-- The first coordinate of the tangent arc: `4 u (1 - u)`, which is at most `1` and takes the
value `1` only at `u = 1/2`. -/
def tangentX (u : ℝ) : ℝ :=
  4 * (u * (1 - u))

theorem contDiff_tangentX : ContDiff ℝ ∞ tangentX := by
  unfold tangentX
  fun_prop

theorem tangentX_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ tangentX t := by
  intro t ht
  unfold tangentX
  have := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  linarith

theorem tangentX_eq_zero_iff : ∀ t ∈ Icc (0 : ℝ) 1, (tangentX t = 0 ↔ t = 0 ∨ t = 1) := by
  intro t _
  unfold tangentX
  constructor
  · intro h
    have h' : t * (1 - t) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

theorem tangentX_le_one (u : ℝ) : tangentX u ≤ 1 := by
  unfold tangentX
  nlinarith [sq_nonneg (2 * u - 1)]

/-- The tangent arc: the band of half-width `1/10` over the curve `u ↦ (4 u (1 - u), u)`,
`0 ≤ u ≤ 1`, at the height `u`.  It stays in the part `a ≤ 1` of the half-plane and touches the
line `a = 1` at the point `(1, 1/2)`, without crossing it. -/
def tangent {L : Type*} (ε₀ ε₁ : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arc (x := tangentX) (y₀ := 0) (c := 1) (η := fun u => u) (r := 1 / 10) contDiff_tangentX
    tangentX_nonneg tangentX_eq_zero_iff one_ne_zero contDiff_id (by norm_num) (by norm_num)
    ε₀ ε₁

theorem tangent_bandSet {L : Type*} (ε₀ ε₁ : L) :
    (tangent ε₀ ε₁).1.1 = arcSet tangentX 0 1 (fun u => u) (1 / 10) := rfl

/-- The tangent arc passes over the point `(1, 1/2)` of the line `a = 1`. -/
theorem mem_tangent_half {L : Type*} (ε₀ ε₁ : L) :
    ((shift (pt 0 (1 / 2)), (1 / 2 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈ (tangent ε₀ ε₁).1.1 := by
  rw [tangent_bandSet]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, by norm_num⟩
  rw [shift_pt le_rfl, curve, pt_eq_iff]
  refine ⟨?_, by norm_num⟩
  congr 1
  unfold tangentX
  norm_num

/-- The tangent arc lies in the part `a ≤ 1` of the half-plane. -/
theorem val_zero_le_one_of_mem_tangent {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ arcSet tangentX 0 1 (fun u => u) (1 / 10)) : p.1.val 0 ≤ 1 := by
  obtain ⟨u, -, hpu, -⟩ := hp
  rw [hpu, curve, pt_val_zero]
  exact max_le (tangentX_le_one u) zero_le_one

/-- The part `a < 1` of a ball of the closed half-plane is preconnected. -/
theorem isPreconnected_ball_inter_lt (z₀ : EuclideanHalfSpace 2) (ε : ℝ) :
    IsPreconnected {z : EuclideanHalfSpace 2 | dist z.val z₀.val < ε ∧ z.val 0 < 1} := by
  have hconv : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0 ∧ dist v z₀.val < ε ∧ v 0 < 1} := by
    have hlin : IsLinearMap ℝ fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have h1 : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} := convex_halfSpace_ge hlin 0
    have h2 : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | dist v z₀.val < ε} := convex_ball _ _
    have h3 : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | v 0 < 1} := convex_halfSpace_lt hlin 1
    exact h1.inter (h2.inter h3)
  have himg : Subtype.val '' {z : EuclideanHalfSpace 2 | dist z.val z₀.val < ε ∧ z.val 0 < 1} =
      {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0 ∧ dist v z₀.val < ε ∧ v 0 < 1} := by
    ext v
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨z.property, hz1, hz2⟩
    · rintro ⟨hv0, hv1, hv2⟩
      exact ⟨⟨v, hv0⟩, ⟨hv1, hv2⟩, rfl⟩
  have hind : Topology.IsInducing
      (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
    Topology.IsInducing.subtypeVal
  rw [← hind.isPreconnected_image, himg]
  exact hconv.isPreconnected

/-- A curve of the closed half-plane that stays in the part `a ≤ 1` near the time `t₀` does not
cross the line `a = 1` transversally at `t₀`: no smooth function that vanishes near the point
exactly on the line has a nonzero derivative along the curve there. -/
theorem not_transverse_line_of_eventually_le {γ : ℝ → EuclideanHalfSpace 2} {t₀ : ℝ}
    (hc : ContinuousAt γ t₀) (hle : ∀ᶠ t in nhds t₀, (γ t).val 0 ≤ 1) (h0 : γ t₀ ∈ line) :
    ¬ ∃ U ∈ nhds (γ t₀), ∃ φ : EuclideanHalfSpace 2 → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ φ U ∧
      line ∩ U = {z ∈ U | φ z = 0} ∧ ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (φ ∘ γ) d t₀ := by
  rintro ⟨U, hU, φ, hφ, hline, d, hd, hderiv⟩
  have hU' : U ∈ Filter.comap (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2))
      (nhds (γ t₀).val) := by
    rw [← nhds_subtype_eq_comap]
    exact hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.1 hU'
  obtain ⟨ε, hε, hballV⟩ := Metric.mem_nhds_iff.1 hV
  have hball : ∀ z : EuclideanHalfSpace 2, dist z.val (γ t₀).val < ε → z ∈ U :=
    fun z hz => hVU (hballV hz)
  have hWpre := isPreconnected_ball_inter_lt (γ t₀) ε
  have hφc : ContinuousOn φ {z : EuclideanHalfSpace 2 | dist z.val (γ t₀).val < ε ∧ z.val 0 < 1} :=
    hφ.continuousOn.mono fun z hz => hball z hz.1
  have hne : ∀ z ∈ {z : EuclideanHalfSpace 2 | dist z.val (γ t₀).val < ε ∧ z.val 0 < 1}, φ z ≠ 0 := by
    intro z hz hz0
    have hzl : z ∈ line ∩ U := by
      rw [hline]
      exact ⟨hball z hz.1, hz0⟩
    have h1 : z.val 0 = 1 := hzl.1
    exact absurd h1 hz.2.ne
  have h00 : (φ ∘ γ) t₀ = 0 := by
    have hz0 : γ t₀ ∈ line ∩ U := ⟨h0, mem_of_mem_nhds hU⟩
    rw [hline] at hz0
    exact hz0.2
  have hlo := (hasDerivAt_iff_isLittleO.1 hderiv).def (half_pos (abs_pos.2 hd))
  have hnear : ∀ᶠ t in nhds t₀, dist (γ t).val (γ t₀).val < ε :=
    (continuous_subtype_val.continuousAt.comp hc).eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 (hlo.and (hnear.and hle))
  have hest : ∀ t : ℝ, |t - t₀| < δ →
      |(φ ∘ γ) t - (t - t₀) * d| ≤ |d| / 2 * |t - t₀| ∧ dist (γ t).val (γ t₀).val < ε ∧
        (γ t).val 0 ≤ 1 := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hδs (show t ∈ Metric.ball t₀ δ by rwa [Metric.mem_ball, Real.dist_eq])
    refine ⟨?_, h2, h3⟩
    have h1' : ‖(φ ∘ γ) t - (φ ∘ γ) t₀ - (t - t₀) • d‖ ≤ |d| / 2 * ‖t - t₀‖ := h1
    rw [h00, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at h1'
    exact h1'
  have key : ∀ t, dist (γ t).val (γ t₀).val < ε → (γ t).val 0 ≤ 1 → (φ ∘ γ) t ≠ 0 →
      γ t ∈ {z : EuclideanHalfSpace 2 | dist z.val (γ t₀).val < ε ∧ z.val 0 < 1} := by
    intro t hn hl hg
    refine ⟨hn, lt_of_le_of_ne hl fun h1 => hg ?_⟩
    have hz : γ t ∈ line ∩ U := ⟨h1, hball _ hn⟩
    rw [hline] at hz
    exact hz.2
  have hδ2 : |t₀ + δ / 2 - t₀| < δ := by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith
  have hδ2' : |t₀ - δ / 2 - t₀| < δ := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  obtain ⟨e1, n1, l1⟩ := hest _ hδ2
  obtain ⟨e2, n2, l2⟩ := hest _ hδ2'
  rw [add_sub_cancel_left, abs_of_pos (half_pos hδ), abs_le] at e1
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ), abs_le] at e2
  rcases lt_or_gt_of_ne hd with hdneg | hdpos
  · rw [abs_of_neg hdneg] at e1 e2
    have hp : 0 < -d * δ := mul_pos (neg_pos.2 hdneg) hδ
    have g1 : (φ ∘ γ) (t₀ + δ / 2) < 0 := by nlinarith [e1.2]
    have g2 : 0 < (φ ∘ γ) (t₀ - δ / 2) := by nlinarith [e2.1]
    obtain ⟨z, hz, hz0⟩ := hWpre.intermediate_value (key _ n1 l1 g1.ne) (key _ n2 l2 g2.ne') hφc
      ⟨g1.le, g2.le⟩
    exact hne z hz hz0
  · rw [abs_of_pos hdpos] at e1 e2
    have hp : 0 < d * δ := mul_pos hdpos hδ
    have g1 : 0 < (φ ∘ γ) (t₀ + δ / 2) := by nlinarith [e1.1]
    have g2 : (φ ∘ γ) (t₀ - δ / 2) < 0 := by nlinarith [e2.2]
    obtain ⟨z, hz, hz0⟩ := hWpre.intermediate_value (key _ n2 l2 g2.ne) (key _ n1 l1 g1.ne') hφc
      ⟨g2.le, g1.le⟩
    exact hne z hz hz0

end Skein.HalfPlaneArc
