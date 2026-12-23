/-
A straight arc and a teardrop in the closed half-space, as links ending on marked segments.
-/
import Canon.Skein.NLink
import Canon.Lemmas.Skein.HalfSpaceBand
import Canon.Lemmas.Skein.HalfSpaceMarking
import Canon.Lemmas.Skein.NLinkEnds

/-!
# A straight arc and a teardrop in the half-space

The closed half-space `EuclideanHalfSpace 3` is marked by segments `segment 0 c` of its boundary
plane, directed by the increasing second coordinate.

* The straight band `arcBand y`, which joins the segments at the heights `0` and `1`, is an
  `N`-link for `1/4 < y < 3/4`; these bands form a smooth family, and each of them meets every
  component of the marking `segment 0 0 ∪ segment 0 1` in a connected set.
* The *teardrop* `teardrop` is a band which leaves the segment at the height `0` and comes back
  to it further along the segment, after a loop in the interior of the half-space.  It is an
  `N`-link, its two ends lie on one component of the marking, and its middle line bounds, together
  with the piece of the segment between its end points, the disc swept out by `teardropDisc`.
-/

open Set Skein.HalfSpaceSegment
open scoped Manifold ContDiff

noncomputable section

namespace Skein.HalfSpaceBand

attribute [local instance] t2Space_halfSpace secondCountableTopology_halfSpace

/-! ### The two marked segments -/

/-- The third coordinate is a continuous function on the half-space. -/
theorem continuous_val_two : Continuous fun x : EuclideanHalfSpace 3 => x.1 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val

/-- In the marking made of the segments at the heights `0` and `1`, a point of the first segment
and a point of the second one lie in different connected components. -/
theorem connectedComponentIn_ne_of_mem_segment {x y : EuclideanHalfSpace 3}
    (hx : x ∈ segment 0 0) (hy : y ∈ segment 0 1) :
    connectedComponentIn (segment 0 0 ∪ segment 0 1) x ≠
      connectedComponentIn (segment 0 0 ∪ segment 0 1) y := by
  intro h
  have hy' : y ∈ connectedComponentIn (segment 0 0 ∪ segment 0 1) x := by
    rw [h]
    exact mem_connectedComponentIn (Or.inr hy)
  have hpre : IsPreconnected ((fun z : EuclideanHalfSpace 3 => z.1 2) ''
      connectedComponentIn (segment 0 0 ∪ segment 0 1) x) :=
    isPreconnected_connectedComponentIn.image _ continuous_val_two.continuousOn
  have h0 : (0 : ℝ) ∈ (fun z : EuclideanHalfSpace 3 => z.1 2) ''
      connectedComponentIn (segment 0 0 ∪ segment 0 1) x :=
    ⟨x, mem_connectedComponentIn (Or.inl hx), (val_of_mem_segment hx).2⟩
  have h1 : (1 : ℝ) ∈ (fun z : EuclideanHalfSpace 3 => z.1 2) ''
      connectedComponentIn (segment 0 0 ∪ segment 0 1) x :=
    ⟨y, hy', (val_of_mem_segment hy).2⟩
  obtain ⟨w, hw, hw2⟩ := hpre.Icc_subset h0 h1
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hw2 : w.1 2 = 1 / 2 := hw2
  rcases connectedComponentIn_subset _ _ hw with hw | hw
  · have := (val_of_mem_segment hw).2
    rw [hw2] at this
    norm_num at this
  · have := (val_of_mem_segment hw).2
    rw [hw2] at this
    norm_num at this

/-! ### The straight band -/

section ArcBand

variable {N : Set (EuclideanHalfSpace 3)}

/-- The straight band at `y`, for `1/4 < y < 3/4`, parametrises an `N`-link as soon as the
segments at the heights `0` and `1` are marked and directed by the increasing second
coordinate. -/
theorem isNLinkParam_arcBand (S : MarkedThreeManifold (EuclideanHalfSpace 3) N)
    (h0 : segment 0 0 ⊆ N) (h1 : segment 0 1 ⊆ N) (hS : ∀ x, S.direction x = ray x) {y : ℝ}
    (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    IsNLinkParam S (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 3)
      (fun _ : Fin 1 => arcBand y) := by
  refine ⟨isBandSystem_arcBand y, ?_⟩
  intro j t ht s hs
  have hp : (t, s) ∈ bandRect := by
    rcases ht with rfl | rfl
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  have hmem : arcBand y (t, s) ∈ N := by
    rcases ht with rfl | rfl
    · rw [arcBand_zero]
      exact h0 ⟨_, ⟨by linarith [hs.1, hy.1], by linarith [hs.2, hy.2]⟩, rfl⟩
    · rw [arcBand_one]
      exact h1 ⟨_, ⟨by linarith [hs.1, hy.1], by linarith [hs.2, hy.2]⟩, rfl⟩
  have hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (arcBand y) bandRect (t, s)
      ((0, 1) : ℝ × ℝ) ≠ 0 := by
    rw [mfderivWithin_arcBand_snd _ hp]
    exact smul_ne_zero (by norm_num) (e_ne_zero _)
  refine ⟨hmem, hv, ?_⟩
  rw [hS]
  exact ((rayOfNeZero_smul_e hv (mfderivWithin_arcBand_snd _ hp)).1 (by norm_num)).symm

/-- The straight bands `arcBand (y u)` form a smooth family when `y` is a smooth function of the
parameter `u`. -/
theorem isSmoothBandDeformation_arcBand {y : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) :
    IsSmoothBandDeformation (𝓡∂ 3)
      (fun _ : ℝ => (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 3))
      (fun u (_ : Fin 1) => arcBand (y u)) := by
  refine ⟨fun i => i.elim0, fun _ p _ => ?_⟩
  refine contMDiffWithinAt_iff_val.2 (ContDiff.contDiffAt ?_).contDiffWithinAt
  simp only [arcBand_val]
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.2.1 * (1 - q.2.1)) ^ 2
    fun_prop
  · change ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => y q.1 + q.2.2 / 4
    fun_prop
  · change ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1
    fun_prop

/-- In the half-space marked by the segments at the heights `0` and `1`, the straight band meets
every connected component of the marking in a connected set: it has one end on each segment. -/
theorem isPreconnected_arcBand_inter
    (S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 0 ∪ segment 0 1))
    (hS : ∀ x, S.direction x = ray x) {y : ℝ} (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (x : EuclideanHalfSpace 3) :
    IsPreconnected (arcBand y '' bandRect ∩
      connectedComponentIn (segment 0 0 ∪ segment 0 1) x) := by
  have hP := isNLinkParam_arcBand S subset_union_left subset_union_right hS hy
  have hmem0 : arcBand y (0, 0) ∈ segment 0 0 := by
    rw [arcBand_zero]
    exact ⟨_, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
  have hmem1 : arcBand y (1, 0) ∈ segment 0 1 := by
    rw [arcBand_one]
    exact ⟨_, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
  have key := hP.hasSimpleEnds_iff.2 (by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    have hj : j = j' := Subsingleton.elim j j'
    subst hj
    cases b <;> cases b'
    · rfl
    · simp only [bandEndTime_false, bandEndTime_true] at h
      exact absurd h (connectedComponentIn_ne_of_mem_segment hmem0 hmem1)
    · simp only [bandEndTime_false, bandEndTime_true] at h
      exact absurd h.symm (connectedComponentIn_ne_of_mem_segment hmem0 hmem1)
    · rfl) x
  rwa [HalfPlaneBand.bandSystemSet_single] at key

end ArcBand

/-! ### The teardrop -/

section Teardrop

/-- The teardrop: a band of the half-space which leaves the boundary segment at the height `0`
and comes back to it.  The point of parameters `(t, s)` is
`((t (1 - t))², 1/4 + t/2 + s/8, t (1 - t) (1 - 2 t))`: the middle line `s = 0` runs from
`(0, 1/4, 0)` to `(0, 3/4, 0)` and makes one loop in the interior, and the band is everywhere
parallel to the second axis. -/
def teardrop (p : ℝ × ℝ) : EuclideanHalfSpace 3 :=
  ⟨!₂[(p.1 * (1 - p.1)) ^ 2, 1 / 4 + p.1 / 2 + p.2 / 8, p.1 * (1 - p.1) * (1 - 2 * p.1)],
    sq_nonneg _⟩

/-- The coordinates of the points of the teardrop. -/
theorem teardrop_val (p : ℝ × ℝ) :
    (teardrop p).1 =
      !₂[(p.1 * (1 - p.1)) ^ 2, 1 / 4 + p.1 / 2 + p.2 / 8, p.1 * (1 - p.1) * (1 - 2 * p.1)] :=
  rfl

/-- The teardrop is smooth. -/
theorem contMDiff_teardrop : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ teardrop := by
  intro p
  refine contMDiffWithinAt_iff_val.2 (ContDiff.contDiffAt ?_).contDiffWithinAt
  simp only [teardrop_val]
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 * (1 - q.1)) ^ 2
    fun_prop
  · change ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 / 4 + q.1 / 2 + q.2 / 8
    fun_prop
  · change ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 * (1 - q.1) * (1 - 2 * q.1)
    fun_prop

/-- The differential of the teardrop is injective at each point of the rectangle. -/
theorem injective_mfderivWithin_teardrop {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) teardrop bandRect p) := by
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) teardrop bandRect p with hL
  have hval : HasFDerivWithinAt (fun q => (teardrop q).1) L bandRect p :=
    hasFDerivWithinAt_val ((contMDiff_teardrop.contMDiffOn p hp).mdifferentiableWithinAt
      (by simp))
  have hu := HalfPlaneBand.uniqueDiffOn_bandRect p hp
  -- a coordinate of the form `φ t + c s` has the derivative `φ' v₁ + c v₂`
  have hcoord : ∀ (i : Fin 3) (φ : ℝ → ℝ) (φ' c : ℝ), HasDerivAt φ φ' p.1 →
      (∀ q : ℝ × ℝ, (teardrop q).1 i = φ q.1 + c * q.2) →
      ∀ v : ℝ × ℝ, L v i = φ' * v.1 + c * v.2 := by
    intro i φ φ' c hφ hfe v
    have h1 : HasFDerivWithinAt (fun q => (teardrop q).1 i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L) bandRect p :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasFDerivWithinAt p hval
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => φ q.1 + c * q.2)
        (φ' • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hφ.comp_hasFDerivAt p hasFDerivAt_fst).add (hasFDerivAt_snd.const_mul c)
    have h3 : HasFDerivWithinAt (fun q => (teardrop q).1 i)
        (φ' • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ) bandRect p :=
      h2.hasFDerivWithinAt.congr (fun q _ => hfe q) (hfe p)
    have h4 := congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ => F v) (hu.eq h1 h3)
    simpa using h4
  have dU : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * p.1) p.1 :=
    ((hasDerivAt_id' p.1).mul ((hasDerivAt_id' p.1).const_sub 1)).congr_deriv (by ring)
  have dX : HasDerivAt (fun t : ℝ => t * (1 - t) * (t * (1 - t)))
      (2 * (p.1 * (1 - p.1)) * (1 - 2 * p.1)) p.1 :=
    (dU.mul dU).congr_deriv (by ring)
  have dY : HasDerivAt (fun t : ℝ => 1 / 4 + t / 2) (1 / 2) p.1 :=
    (((hasDerivAt_id' p.1).div_const 2).const_add (1 / 4)).congr_deriv (by ring)
  have dZ : HasDerivAt (fun t : ℝ => t * (1 - t) * (1 - 2 * t))
      (1 - 6 * p.1 + 6 * p.1 ^ 2) p.1 :=
    (dU.mul (((hasDerivAt_id' p.1).const_mul 2).const_sub 1)).congr_deriv (by ring)
  have hX := hcoord 0 _ _ 0 dX fun q => by
    simp only [teardrop_val, Matrix.cons_val_zero, zero_mul, add_zero]
    ring
  have hY := hcoord 1 _ _ (1 / 8) dY fun q => by
    simp only [teardrop_val, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have hZ := hcoord 2 _ _ 0 dZ fun q => by
    simp [teardrop_val]
  have key : ∀ v : ℝ × ℝ, L v = 0 → v = 0 := by
    intro v hv
    have e0 := hX v
    have e1 := hY v
    have e2 := hZ v
    rw [hv] at e0 e1 e2
    simp only [PiLp.zero_apply] at e0 e1 e2
    have hv1 : v.1 = 0 := by
      linear_combination (9 * (2 * p.1 - 1)) * e0 - (3 * (2 * p.1 - 1) ^ 2 - 2) * e2
    have hv2 : v.2 = 0 := by
      rw [hv1] at e1
      linarith
    exact Prod.ext hv1 hv2
  intro (v : ℝ × ℝ) (w : ℝ × ℝ) hvw
  have h6 : L v = L w := hvw
  have h7 : L (v - w) = 0 := by rw [map_sub, h6, sub_self]
  exact sub_eq_zero.1 (key _ h7)

/-- The teardrop is injective on the rectangle. -/
theorem injOn_teardrop : InjOn teardrop bandRect := by
  intro p hp q hq h
  have h0 := congrArg Subtype.val h
  rw [teardrop_val, teardrop_val] at h0
  have hx : (p.1 * (1 - p.1)) ^ 2 = (q.1 * (1 - q.1)) ^ 2 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have hy : 1 / 4 + p.1 / 2 + p.2 / 8 = 1 / 4 + q.1 / 2 + q.2 / 8 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  have hz : p.1 * (1 - p.1) * (1 - 2 * p.1) = q.1 * (1 - q.1) * (1 - 2 * q.1) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
  obtain ⟨⟨hp0, hp1⟩, hp2, hp3⟩ := hp
  obtain ⟨⟨hq0, hq1⟩, hq2, hq3⟩ := hq
  have hu : 0 ≤ p.1 * (1 - p.1) := mul_nonneg hp0 (by linarith)
  have hu' : 0 ≤ q.1 * (1 - q.1) := mul_nonneg hq0 (by linarith)
  have huu : p.1 * (1 - p.1) = q.1 * (1 - q.1) := (sq_eq_sq₀ hu hu').1 hx
  have ht : p.1 = q.1 := by
    by_cases hzero : p.1 * (1 - p.1) = 0
    · have hzero' : q.1 * (1 - q.1) = 0 := huu ▸ hzero
      rcases mul_eq_zero.1 hzero with a | a <;> rcases mul_eq_zero.1 hzero' with b | b
      · rw [a, b]
      · exfalso
        rw [a] at hy
        have : q.1 = 1 := by linarith
        rw [this] at hy
        linarith
      · exfalso
        rw [b] at hy
        have : p.1 = 1 := by linarith
        rw [this] at hy
        linarith
      · linarith
    · rw [huu] at hz
      have := mul_left_cancel₀ (huu ▸ hzero) hz
      linarith
  ext
  · exact ht
  · rw [ht] at hy
    linarith

/-- A point of the teardrop lies on the boundary exactly when it lies on one of the two ends. -/
theorem teardrop_mem_boundary_iff (p : ℝ × ℝ) :
    teardrop p ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [Manifold.euclideanHalfSpace_mem_boundary_iff, teardrop_val]
  simp only [Matrix.cons_val_zero]
  rw [sq_eq_zero_iff, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- The teardrop alone is a system of bands of the half-space. -/
theorem isBandSystem_teardrop :
    IsBandSystem (𝓡∂ 3) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 3)
      (fun _ : Fin 1 => teardrop) :=
  HalfPlaneBand.isBandSystem_single contMDiff_teardrop.contMDiffOn
    (fun _ hp => injective_mfderivWithin_teardrop hp) injOn_teardrop
    fun p _ => teardrop_mem_boundary_iff p

/-- The end `t = 0` of the teardrop lies on the segment at the height `0`. -/
theorem teardrop_zero (s : ℝ) : teardrop (0, s) = pt 0 (1 / 4 + s / 8) 0 := by
  apply Subtype.ext
  rw [teardrop_val, pt_val]
  ext i
  fin_cases i <;> simp

/-- The end `t = 1` of the teardrop lies on the segment at the height `0`, further along it. -/
theorem teardrop_one (s : ℝ) : teardrop (1, s) = pt 0 (3 / 4 + s / 8) 0 := by
  apply Subtype.ext
  rw [teardrop_val, pt_val]
  ext i
  fin_cases i <;> simp
  norm_num

/-- Across the teardrop, the velocity is a positive multiple of the vector `e`: each end runs in
the direction of increasing second coordinate. -/
theorem mfderivWithin_teardrop_snd {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) teardrop bandRect p ((0, 1) : ℝ × ℝ) =
      (1 / 8 : ℝ) • e (teardrop p) := by
  obtain ⟨t, s⟩ := p
  refine mfderivWithin_apply_snd hp
    ((contMDiff_teardrop.contMDiffOn _ hp).mdifferentiableWithinAt (by simp)) ?_
  have h : (fun r : ℝ => (teardrop (t, r)).1) = fun r : ℝ =>
      !₂[(t * (1 - t)) ^ 2, 1 / 4 + t / 2, t * (1 - t) * (1 - 2 * t)] +
        r • ((1 / 8 : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) := by
    funext r
    ext i
    fin_cases i <;> simp [teardrop_val]
    ring
  rw [h]
  have h1 := (((hasDerivAt_id s).smul_const
    ((1 / 8 : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)))).const_add
      !₂[(t * (1 - t)) ^ 2, 1 / 4 + t / 2, t * (1 - t) * (1 - 2 * t)]).hasDerivWithinAt
        (s := Icc (-1 : ℝ) 1)
  rw [one_smul] at h1
  exact h1

variable {N : Set (EuclideanHalfSpace 3)}

/-- The teardrop parametrises an `N`-link as soon as the segment at the height `0` is marked and
directed by the increasing second coordinate. -/
theorem isNLinkParam_teardrop (S : MarkedThreeManifold (EuclideanHalfSpace 3) N)
    (h0 : segment 0 0 ⊆ N) (hS : ∀ x, S.direction x = ray x) :
    IsNLinkParam S (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 3)
      (fun _ : Fin 1 => teardrop) := by
  refine ⟨isBandSystem_teardrop, ?_⟩
  intro j t ht s hs
  have hp : (t, s) ∈ bandRect := by
    rcases ht with rfl | rfl
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  have hmem : teardrop (t, s) ∈ N := by
    rcases ht with rfl | rfl
    · rw [teardrop_zero]
      exact h0 ⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    · rw [teardrop_one]
      exact h0 ⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  have hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) teardrop bandRect (t, s)
      ((0, 1) : ℝ × ℝ) ≠ 0 := by
    rw [mfderivWithin_teardrop_snd hp]
    exact smul_ne_zero (by norm_num) (e_ne_zero _)
  refine ⟨hmem, hv, ?_⟩
  rw [hS]
  exact ((rayOfNeZero_smul_e hv (mfderivWithin_teardrop_snd hp)).1 (by norm_num)).symm

/-- The two ends of the teardrop lie on one connected component of the marking: the teardrop
does not meet every component of the marking in a connected set. -/
theorem not_isPreconnected_teardrop_inter (S : MarkedThreeManifold (EuclideanHalfSpace 3) N)
    (h0 : segment 0 0 ⊆ N) (hS : ∀ x, S.direction x = ray x) :
    ¬∀ x, IsPreconnected (teardrop '' bandRect ∩ connectedComponentIn N x) := by
  intro H
  have hP := isNLinkParam_teardrop S h0 hS
  rw [← HalfPlaneBand.bandSystemSet_single] at H
  have hm0 : teardrop (0, 0) ∈ segment 0 0 := by
    rw [teardrop_zero]
    exact ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hm1 : teardrop (1, 0) ∈ segment 0 0 := by
    rw [teardrop_one]
    exact ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hee := hP.hasSimpleEnds_iff.1 H ((0 : Fin 1), false) ((0 : Fin 1), true) (by
    simp only [bandEndTime_false, bandEndTime_true]
    exact connectedComponentIn_eq
      ((isPreconnected_segment 0 0).subset_connectedComponentIn hm0 h0 hm1))
  exact Bool.false_ne_true (congrArg Prod.snd hee)

/-! ### The disc of the teardrop -/

/-- The disc of the teardrop: the point of parameters `(t, r)` is
`((r t (1 - t))², 1/4 + t/2, r t (1 - t) (1 - 2 t))`.  For `r = 1` it runs along the middle line
of the teardrop, for `r = 0` along the boundary segment at the height `0`. -/
def teardropDisc (p : ℝ × ℝ) : EuclideanHalfSpace 3 :=
  ⟨!₂[(p.2 * (p.1 * (1 - p.1))) ^ 2, 1 / 4 + p.1 / 2, p.2 * (p.1 * (1 - p.1) * (1 - 2 * p.1))],
    sq_nonneg _⟩

/-- The coordinates of the points of the disc of the teardrop. -/
theorem teardropDisc_val (p : ℝ × ℝ) :
    (teardropDisc p).1 =
      !₂[(p.2 * (p.1 * (1 - p.1))) ^ 2, 1 / 4 + p.1 / 2,
        p.2 * (p.1 * (1 - p.1) * (1 - 2 * p.1))] :=
  rfl

/-- The disc of the teardrop is continuous. -/
theorem continuous_teardropDisc : Continuous teardropDisc := by
  refine Topology.IsEmbedding.subtypeVal.continuous_iff.2 ?_
  have h : ContDiff ℝ 0 fun q : ℝ × ℝ => (!₂[(q.2 * (q.1 * (1 - q.1))) ^ 2, 1 / 4 + q.1 / 2,
      q.2 * (q.1 * (1 - q.1) * (1 - 2 * q.1))] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · change ContDiff ℝ 0 fun q : ℝ × ℝ => (q.2 * (q.1 * (1 - q.1))) ^ 2
      fun_prop
    · change ContDiff ℝ 0 fun q : ℝ × ℝ => 1 / 4 + q.1 / 2
      fun_prop
    · change ContDiff ℝ 0 fun q : ℝ × ℝ => q.2 * (q.1 * (1 - q.1) * (1 - 2 * q.1))
      fun_prop
  exact h.continuous

/-- The top edge of the disc is the middle line of the teardrop. -/
theorem teardropDisc_top (t : ℝ) : teardropDisc (t, 1) = teardrop (t, 0) := by
  apply Subtype.ext
  rw [teardropDisc_val, teardrop_val]
  ext i
  fin_cases i <;> simp

/-- The bottom edge of the disc lies on the boundary segment at the height `0`. -/
theorem teardropDisc_bot_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    teardropDisc (t, 0) ∈ segment 0 0 := by
  refine ⟨1 / 4 + t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  apply Subtype.ext
  rw [teardropDisc_val, pt_val]
  ext i
  fin_cases i <;> simp

/-- The side `t = 0` of the disc is the first end point of the middle line. -/
theorem teardropDisc_left (r : ℝ) : teardropDisc (0, r) = teardrop (0, 0) := by
  apply Subtype.ext
  rw [teardropDisc_val, teardrop_val]
  ext i
  fin_cases i <;> simp

/-- The side `t = 1` of the disc is the second end point of the middle line. -/
theorem teardropDisc_right (r : ℝ) : teardropDisc (1, r) = teardrop (1, 0) := by
  apply Subtype.ext
  rw [teardropDisc_val, teardrop_val]
  ext i
  fin_cases i <;> simp

/-- Apart from its two sides, the disc of the teardrop is injective on the square. -/
theorem teardropDisc_eq_imp {p p' : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (h : teardropDisc p = teardropDisc p') :
    p = p' ∨ (p.1 = p'.1 ∧ (p.1 = 0 ∨ p.1 = 1)) := by
  have h0 := congrArg Subtype.val h
  rw [teardropDisc_val, teardropDisc_val] at h0
  have hx : (p.2 * (p.1 * (1 - p.1))) ^ 2 = (p'.2 * (p'.1 * (1 - p'.1))) ^ 2 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have hy : 1 / 4 + p.1 / 2 = 1 / 4 + p'.1 / 2 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  have ht : p.1 = p'.1 := by linarith
  obtain ⟨⟨hp0, hp1⟩, hr0, -⟩ := hp
  obtain ⟨-, hr0', -⟩ := hp'
  by_cases hzero : p.1 * (1 - p.1) = 0
  · rcases mul_eq_zero.1 hzero with a | a
    · exact Or.inr ⟨ht, Or.inl a⟩
    · exact Or.inr ⟨ht, Or.inr (by linarith)⟩
  · left
    rw [← ht] at hx
    have hu : 0 ≤ p.1 * (1 - p.1) := mul_nonneg hp0 (by linarith)
    have h1 : p.2 * (p.1 * (1 - p.1)) = p'.2 * (p.1 * (1 - p.1)) :=
      (sq_eq_sq₀ (mul_nonneg hr0 hu) (mul_nonneg hr0' hu)).1 hx
    exact Prod.ext ht (mul_right_cancel₀ hzero h1)

end Teardrop

end Skein.HalfSpaceBand
