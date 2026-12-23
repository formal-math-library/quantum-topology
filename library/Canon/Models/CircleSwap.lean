import Canon.Models.PlaneCircles
import Mathlib.Topology.Homotopy.Basic

noncomputable section

namespace CircleSwap

open Set Module Manifold Topology PlaneCircles
open scoped Manifold ContDiff

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The point `(9, 0)` of `ℝ²`, twice the midpoint of the two centres of `Σ₂`. -/
def c9 : E2 := EuclideanSpace.single 0 9

/-- The first coordinate of `(9, 0)`. -/
theorem c9_zero : c9 0 = 9 := by simp [c9]

/-- The second coordinate of `(9, 0)`. -/
theorem c9_one : c9 1 = 0 := by simp [c9]

/-- The linear map `(x, y) ↦ (-x, y)` of `ℝ²`. -/
def flipX : E2 →L[ℝ] E2 :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight eY - (EuclideanSpace.proj (0 : Fin 2)).smulRight eX

/-- The first coordinate of `flipX p` is `-p₀`. -/
theorem flipX_zero (p : E2) : flipX p 0 = -p 0 := by
  simp [flipX]

/-- The second coordinate of `flipX p` is `p₁`. -/
theorem flipX_one (p : E2) : flipX p 1 = p 1 := by
  simp [flipX]

/-- A point `q` of `Σ₂` on the circle about `(3k, 0)` has `(9 - q₀ - 3(3 - k))² + q₁² = 1`,
so any point with first coordinate `9 - q₀` and second `± q₁` lies on `Σ₂`. -/
theorem mem_of_coords {q p : E2} (hq : q ∈ circlesSet 2)
    (h0 : p 0 = 9 - q 0) (h1 : p 1 ^ 2 = q 1 ^ 2) : p ∈ circlesSet 2 := by
  obtain ⟨k, hk1, hk2, h⟩ := mem_circlesSet_iff.1 hq
  refine mem_circlesSet_iff.2 ⟨3 - k, by omega, by omega, ?_⟩
  rw [h0, h1, Nat.cast_sub (by omega)]
  push_cast
  linear_combination h

/-- The centre of the circle through a point with first coordinate `9 - q₀` and second `± q₁`
is `9 - c`, `c` the centre of the circle of `q`. -/
theorem cx_of_coords {q p : E2} (hq : q ∈ circlesSet 2)
    (h0 : p 0 = 9 - q 0) (h1 : p 1 ^ 2 = q 1 ^ 2) : cx p = 9 - cx q := by
  obtain ⟨h, k, -, -, hk⟩ := circle_of_mem hq
  rw [hk] at h
  have := cx_eq_of (q := p) (k := 3 - (k : ℤ)) (by
    rw [h0, h1]; push_cast; linear_combination h)
  rw [this, hk]
  push_cast
  ring

/-- The rotation by `π` about `(9/2, 0)`, `q ↦ (9, 0) - q`, on `Σ₂`. -/
def swapFun (q : Circles 2) : Circles 2 :=
  ⟨c9 - q.1, mem_of_coords q.2 (by simp [c9_zero]) (by simp [c9_one])⟩

/-- The mirror `(x, y) ↦ (9 - x, y)` in the line `x = 9/2`, on `Σ₂`. -/
def mirrorFun (q : Circles 2) : Circles 2 :=
  ⟨c9 + flipX q.1, mem_of_coords q.2 (by simp [c9_zero, flipX_zero]; ring)
    (by simp [c9_one, flipX_one])⟩

/-- The point `(2, 0)` of the first circle of `Σ₂`. -/
def pt2 : Circles 2 :=
  ⟨EuclideanSpace.single 0 2,
    mem_circlesSet_iff.2 ⟨1, le_rfl, by norm_num, by simp; norm_num⟩⟩

/-- The rotation is an involution. -/
theorem swapFun_swapFun (q : Circles 2) : swapFun (swapFun q) = q :=
  Subtype.ext (sub_sub_cancel _ _)

/-- The mirror is an involution. -/
theorem mirrorFun_mirrorFun (q : Circles 2) : mirrorFun (mirrorFun q) = q := by
  refine Subtype.ext (ext2 ?_ ?_)
  · simp [mirrorFun, c9_zero, flipX_zero]
  · simp [mirrorFun, c9_one, flipX_one]

/-- The inclusion `Σ₂ → ℝ²` is differentiable. -/
theorem mdifferentiableAt_val (q : Circles 2) :
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles 2 → _) q :=
  (isSmoothEmbedding_val.contMDiff q).mdifferentiableAt (by simp)

/-- Read in `ℝ²`, the rotation has differential `w ↦ -w`. -/
theorem mfderiv_swap_val (q : Circles 2) (v : TangentSpace (𝓡 1) q) :
    mfderiv (𝓡 1) 𝓘(ℝ, E2) (fun y => (swapFun y).1) q v =
      -mfderiv (𝓡 1) 𝓘(ℝ, E2) Subtype.val q v := by
  have hA : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (fun p => c9 - p) q.1 :=
    mdifferentiableAt_iff_differentiableAt.2 ((differentiableAt_const _).sub differentiableAt_id)
  have hc := mfderiv_comp_apply (I' := 𝓘(ℝ, E2)) q hA
    (mdifferentiableAt_val q) v
  change mfderiv _ _ ((fun p => c9 - p) ∘ Subtype.val) q v = _
  rw [hc, mfderiv_eq_fderiv, fderiv_const_sub, fderiv_fun_id]
  rfl

/-- Read in `ℝ²`, the mirror has differential `w ↦ flipX w`. -/
theorem mfderiv_mirror_val (q : Circles 2) (v : TangentSpace (𝓡 1) q) :
    mfderiv (𝓡 1) 𝓘(ℝ, E2) (fun y => (mirrorFun y).1) q v =
      flipX (mfderiv (𝓡 1) 𝓘(ℝ, E2) Subtype.val q v) := by
  have hA : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (fun p => c9 + flipX p) q.1 :=
    mdifferentiableAt_iff_differentiableAt.2
      ((differentiableAt_const _).add flipX.differentiableAt)
  have hc := mfderiv_comp_apply (I' := 𝓘(ℝ, E2)) q hA
    (mdifferentiableAt_val q) v
  change mfderiv _ _ ((fun p => c9 + flipX p) ∘ Subtype.val) q v = _
  rw [hc, mfderiv_eq_fderiv, fderiv_const_add, ContinuousLinearMap.fderiv]
  rfl

/-- The rotation is smooth. -/
theorem contMDiff_swapFun : ContMDiff (𝓡 1) (𝓡 1) ∞ swapFun := fun q =>
  contMDiffAt_circles (contMDiffAt_const.sub (isSmoothEmbedding_val.contMDiff q))

/-- The mirror is smooth. -/
theorem contMDiff_mirrorFun : ContMDiff (𝓡 1) (𝓡 1) ∞ mirrorFun := fun q =>
  contMDiffAt_circles (contMDiffAt_const.add
    (flipX.contDiff.contMDiff.contMDiffAt.comp q (isSmoothEmbedding_val.contMDiff q)))

/-- The rotation by `π` about `(9/2, 0)` as a diffeomorphism of `Σ₂`. -/
def swapDiffeo : Diffeomorph (𝓡 1) (𝓡 1) (sigmaCircles 2) (sigmaCircles 2) ∞ where
  toFun := swapFun
  invFun := swapFun
  left_inv := swapFun_swapFun
  right_inv := swapFun_swapFun
  contMDiff_toFun := contMDiff_swapFun
  contMDiff_invFun := contMDiff_swapFun

/-- The mirror in the line `x = 9/2` as a diffeomorphism of `Σ₂`. -/
def mirrorDiffeo : Diffeomorph (𝓡 1) (𝓡 1) (sigmaCircles 2) (sigmaCircles 2) ∞ where
  toFun := mirrorFun
  invFun := mirrorFun
  left_inv := mirrorFun_mirrorFun
  right_inv := mirrorFun_mirrorFun
  contMDiff_toFun := contMDiff_mirrorFun
  contMDiff_invFun := contMDiff_mirrorFun

/-- Read in `ℝ²`, the differential of the rotation negates each coordinate. -/
theorem swap_val_coord (q : Circles 2) (v : TangentSpace (𝓡 1) q) (i : Fin 2) :
    WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, E2) (fun y => (swapFun y).1) q v :
      E2) i =
      -WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, E2) Subtype.val q v :
        E2) i := by
  rw [mfderiv_swap_val]
  rfl

/-- Read in `ℝ²`, the differential of the mirror negates the first coordinate. -/
theorem mirror_val_coord_zero (q : Circles 2) (v : TangentSpace (𝓡 1) q) :
    WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, E2) (fun y => (mirrorFun y).1) q v :
      E2) 0 =
      -WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, E2) Subtype.val q v :
        E2) 0 := by
  rw [mfderiv_mirror_val]
  exact flipX_zero _

/-- Read in `ℝ²`, the differential of the mirror keeps the second coordinate. -/
theorem mirror_val_coord_one (q : Circles 2) (v : TangentSpace (𝓡 1) q) :
    WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, E2) (fun y => (mirrorFun y).1) q v :
      E2) 1 =
      WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, E2) Subtype.val q v :
        E2) 1 := by
  rw [mfderiv_mirror_val]
  exact flipX_one _

/-- The rotation keeps the chart coordinate of a tangent vector. -/
theorem swap_coord (q : Circles 2) (v : TangentSpace (𝓡 1) q) :
    WithLp.ofLp (mfderiv (𝓡 1) (𝓡 1) swapFun q v : EuclideanSpace ℝ (Fin 1)) 0 =
      WithLp.ofLp (v : EuclideanSpace ℝ (Fin 1)) 0 := by
  rw [mfderiv_circles_coord ((contMDiff_swapFun q).mdifferentiableAt (by simp)) v,
    swap_val_coord, swap_val_coord]
  have key := areaForm_eq q v
  unfold areaForm at key
  rw [← key, show (swapFun q).1 = c9 - q.1 from rfl,
    cx_of_coords q.2 (by simp [c9_zero]) (by simp [c9_one])]
  simp only [PiLp.sub_apply, c9_zero, c9_one, cx]
  ring

/-- The mirror negates the chart coordinate of a tangent vector. -/
theorem mirror_coord (q : Circles 2) (v : TangentSpace (𝓡 1) q) :
    WithLp.ofLp (mfderiv (𝓡 1) (𝓡 1) mirrorFun q v : EuclideanSpace ℝ (Fin 1)) 0 =
      -WithLp.ofLp (v : EuclideanSpace ℝ (Fin 1)) 0 := by
  rw [mfderiv_circles_coord ((contMDiff_mirrorFun q).mdifferentiableAt (by simp)) v,
    mirror_val_coord_zero, mirror_val_coord_one]
  have key := areaForm_eq q v
  unfold areaForm at key
  rw [← key, show (mirrorFun q).1 = c9 + flipX q.1 from rfl,
    cx_of_coords q.2 (by simp [c9_zero, flipX_zero]; ring) (by simp [c9_one, flipX_one])]
  simp only [PiLp.add_apply, c9_zero, c9_one, flipX_zero, flipX_one, cx]
  ring

/-- The rotation carries the counterclockwise orientation of `Σ₂` to itself. -/
theorem isPreservedBy_swap :
    (sigmaCircles 2).orientation.IsPreservedBy (sigmaCircles 2).orientation swapDiffeo := by
  intro x b b' hb
  have hc : WithLp.ofLp (b' 0 : EuclideanSpace ℝ (Fin 1)) 0 =
      WithLp.ofLp (b 0 : EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [hb 0]
    exact swap_coord x (b 0)
  have h1 := (orientation_iff x b).1
  have h2 := (orientation_iff (swapFun x) b').1
  exact h1.trans (h2.trans (iff_of_eq (congrArg (0 < ·) hc))).symm

/-- The inverse of the rotation (the rotation itself) preserves the orientation. -/
theorem isPreservedBy_swap_symm :
    (sigmaCircles 2).orientation.IsPreservedBy (sigmaCircles 2).orientation swapDiffeo.symm :=
  isPreservedBy_swap

/-- The mirror does not carry the orientation of `Σ₂` to itself: at any point the positive
basis goes to a negative one. -/
theorem not_isPreservedBy_mirror :
    ¬ (sigmaCircles 2).orientation.IsPreservedBy (sigmaCircles 2).orientation mirrorDiffeo := by
  intro h
  let x : Circles 2 := pt2
  let b := stdBasisT x
  have hb : b.orientation = (sigmaCircles 2).orientation.toFun x := rfl
  have hpos := (orientation_iff x b).1.1 hb
  have hv : mfderiv (𝓡 1) (𝓡 1) mirrorFun x (b 0) ≠ 0 := fun h0 => by
    have := mirror_coord x (b 0)
    rw [h0] at this
    have h3 : (0 : ℝ) = -WithLp.ofLp (b 0 : EuclideanSpace ℝ (Fin 1)) 0 := this
    linarith
  let b' := lineBasis (finrank_tangent (mirrorFun x)) _ hv
  have key := h x b b' fun i => by
    rw [Subsingleton.elim i 0]
    exact lineBasis_apply _ _ hv 0
  have hb' := (orientation_iff (mirrorFun x) b').1.1 (key.1 hb)
  rw [show b' 0 = _ from lineBasis_apply _ _ hv 0, mirror_coord] at hb'
  linarith

/-- The rotation has no fixed point: the only candidate, `(9/2, 0)`, is not on `Σ₂`. -/
theorem swapFun_ne (q : Circles 2) : swapFun q ≠ q := fun h => by
  have h0 := congrArg (fun p : Circles 2 => p.1 0) h
  simp only [swapFun, PiLp.sub_apply, c9_zero] at h0
  exact x_ne_of_circles2 q (by linarith)

/-- The rotation is not homotopic to the identity of `Σ₂`: along a homotopy the point `(2, 0)`
would stay on the clopen first circle `{x < 9/2}`, but the rotation carries it to `(7, 0)`. -/
theorem not_homotopic_swap :
    ¬ (ContinuousMap.id (Circles 2)).Homotopic ⟨swapFun, contMDiff_swapFun.continuous⟩ := by
  rintro ⟨H⟩
  have hc : Continuous fun t : unitInterval => H (t, pt2) := by fun_prop
  have hS := isClopen_first.preimage hc
  have h0 : (0 : unitInterval) ∈
      (fun t : unitInterval => H (t, pt2)) ⁻¹' {p | p.1 0 < 9 / 2} := by
    simp [pt2]
    norm_num
  have h1 := hS.eq_univ ⟨0, h0⟩ ▸ mem_univ (1 : unitInterval)
  simp [swapFun, pt2, c9_zero] at h1
  norm_num at h1

/-- The vector `(3, 0)` from the centre of the first circle of `Σ₂` to that of the second. -/
def e3 : E2 := EuclideanSpace.single 0 3

/-- The first coordinate of `(3, 0)`. -/
theorem e3_zero : e3 0 = 3 := by simp [e3]

/-- The second coordinate of `(3, 0)`. -/
theorem e3_one : e3 1 = 0 := by simp [e3]

/-- A point of `Σ₂` left of `x = 9/2` lies on the first circle, one right of it on the second. -/
theorem circle_cases {q : E2} (hq : q ∈ circlesSet 2) :
    (q 0 < 9 / 2 → (q 0 - 3) ^ 2 + q 1 ^ 2 = 1) ∧
      (¬ q 0 < 9 / 2 → (q 0 - 6) ^ 2 + q 1 ^ 2 = 1) := by
  obtain ⟨k, hk1, hk2, h⟩ := mem_circlesSet_iff.1 hq
  interval_cases k
  · refine ⟨fun _ => by simpa using h, fun hn => ?_⟩
    exfalso; apply hn; norm_num at h; nlinarith [sq_nonneg (q 1), sq_nonneg (q 0 - 3)]
  · refine ⟨fun hl => ?_, fun _ => by norm_num at h; linear_combination h⟩
    exfalso; norm_num at h; nlinarith [sq_nonneg (q 1), sq_nonneg (q 0 - 6)]

/-- The translate by `(3, 0)` of a point of the first circle lies on the second. -/
theorem mem_add_e3 {q : E2} (hq : q ∈ circlesSet 2) (h : q 0 < 9 / 2) :
    q + e3 ∈ circlesSet 2 := by
  refine mem_circlesSet_iff.2 ⟨2, by norm_num, le_rfl, ?_⟩
  simp only [PiLp.add_apply, e3_zero, e3_one]
  push_cast
  linear_combination (circle_cases hq).1 h

/-- The translate by `(-3, 0)` of a point of the second circle lies on the first. -/
theorem mem_sub_e3 {q : E2} (hq : q ∈ circlesSet 2) (h : ¬ q 0 < 9 / 2) :
    q - e3 ∈ circlesSet 2 := by
  refine mem_circlesSet_iff.2 ⟨1, le_rfl, by norm_num, ?_⟩
  simp only [PiLp.sub_apply, e3_zero, e3_one]
  push_cast
  linear_combination (circle_cases hq).2 h

open Classical in
/-- The twist of `Σ₂`: the first circle is translated by `(3, 0)` onto the second, the second by
`(-3, 0)` onto the first. -/
def twistFun (q : Circles 2) : Circles 2 :=
  if h : q.1 0 < 9 / 2 then ⟨q.1 + e3, mem_add_e3 q.2 h⟩ else ⟨q.1 - e3, mem_sub_e3 q.2 h⟩

/-- Read in the plane, the twist is the translation by `(3, 0)` on the first circle. -/
theorem twistFun_of_lt {q : Circles 2} (h : q.1 0 < 9 / 2) : (twistFun q).1 = q.1 + e3 := by
  simp [twistFun, h]

/-- Read in the plane, the twist is the translation by `(-3, 0)` on the second circle. -/
theorem twistFun_of_not_lt {q : Circles 2} (h : ¬ q.1 0 < 9 / 2) :
    (twistFun q).1 = q.1 - e3 := by
  simp [twistFun, h]

/-- The twist is an involution. -/
theorem twistFun_twistFun (q : Circles 2) : twistFun (twistFun q) = q := by
  by_cases h : q.1 0 < 9 / 2
  · have h' : ¬ (twistFun q).1 0 < 9 / 2 := by
      rw [twistFun_of_lt h, PiLp.add_apply, e3_zero]
      have := (circle_cases q.2).1 h
      nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 0 - 3)]
    exact Subtype.ext (by rw [twistFun_of_not_lt h', twistFun_of_lt h, add_sub_cancel_right])
  · have h' : (twistFun q).1 0 < 9 / 2 := by
      rw [twistFun_of_not_lt h, PiLp.sub_apply, e3_zero]
      have := (circle_cases q.2).2 h
      nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 0 - 6)]
    exact Subtype.ext (by rw [twistFun_of_lt h', twistFun_of_not_lt h, sub_add_cancel])

/-- Near each point of `Σ₂` the twist, read in the plane, is a translation by `± (3, 0)`. -/
theorem twist_eventually (q : Circles 2) : ∃ c : E2,
    (fun y => (twistFun y).1) =ᶠ[𝓝 q] (fun y => y.1 + c) := by
  by_cases h : q.1 0 < 9 / 2
  · refine ⟨e3, ?_⟩
    filter_upwards [isClopen_first.isOpen.mem_nhds h] with y hy
    exact twistFun_of_lt hy
  · refine ⟨-e3, ?_⟩
    filter_upwards [isClopen_first.compl.isOpen.mem_nhds h] with y hy
    rw [twistFun_of_not_lt hy, sub_eq_add_neg]

/-- The twist is smooth. -/
theorem contMDiff_twistFun : ContMDiff (𝓡 1) (𝓡 1) ∞ twistFun := fun q => by
  obtain ⟨c, hc⟩ := twist_eventually q
  exact contMDiffAt_circles
    (((isSmoothEmbedding_val.contMDiff q).add contMDiffAt_const).congr_of_eventuallyEq hc)

/-- The twist as a diffeomorphism of `Σ₂`. -/
def twistDiffeo : Diffeomorph (𝓡 1) (𝓡 1) (sigmaCircles 2) (sigmaCircles 2) ∞ where
  toFun := twistFun
  invFun := twistFun
  left_inv := twistFun_twistFun
  right_inv := twistFun_twistFun
  contMDiff_toFun := contMDiff_twistFun
  contMDiff_invFun := contMDiff_twistFun

/-- Read in the plane, the differential of the twist is the identity. -/
theorem mfderiv_twist_val (q : Circles 2) (v : TangentSpace (𝓡 1) q) :
    mfderiv (𝓡 1) 𝓘(ℝ, E2) (fun y => (twistFun y).1) q v =
      mfderiv (𝓡 1) 𝓘(ℝ, E2) Subtype.val q v := by
  obtain ⟨c, hc⟩ := twist_eventually q
  rw [hc.mfderiv_eq]
  have hA : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => p + c) q.1 :=
    mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.add_const _)
  have hcomp := mfderiv_comp_apply (I' := 𝓘(ℝ, E2)) q hA (mdifferentiableAt_val q) v
  change mfderiv _ _ ((fun p => p + c) ∘ Subtype.val) q v = _
  rw [hcomp, mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rfl

/-- The twist keeps the offset of a point from the centre of its circle. -/
theorem twist_offset (q : Circles 2) :
    (twistFun q).1 0 - cx (twistFun q).1 = q.1 0 - cx q.1 ∧ (twistFun q).1 1 = q.1 1 := by
  by_cases h : q.1 0 < 9 / 2
  · have h1 := (circle_cases q.2).1 h
    have hq : cx q.1 = 3 * (1 : ℤ) := cx_eq_of (by push_cast; linear_combination h1)
    have ht : cx (twistFun q).1 = 3 * (2 : ℤ) := cx_eq_of (by
      rw [twistFun_of_lt h, PiLp.add_apply, PiLp.add_apply, e3_zero, e3_one]
      push_cast; linear_combination h1)
    rw [ht, hq, twistFun_of_lt h, PiLp.add_apply, PiLp.add_apply, e3_zero, e3_one]
    push_cast
    constructor <;> ring
  · have h1 := (circle_cases q.2).2 h
    have hq : cx q.1 = 3 * (2 : ℤ) := cx_eq_of (by push_cast; linear_combination h1)
    have ht : cx (twistFun q).1 = 3 * (1 : ℤ) := cx_eq_of (by
      rw [twistFun_of_not_lt h, PiLp.sub_apply, PiLp.sub_apply, e3_zero, e3_one]
      push_cast; linear_combination h1)
    rw [ht, hq, twistFun_of_not_lt h, PiLp.sub_apply, PiLp.sub_apply, e3_zero, e3_one]
    push_cast
    constructor <;> ring

/-- The twist keeps the chart coordinate of a tangent vector. -/
theorem twist_coord (q : Circles 2) (v : TangentSpace (𝓡 1) q) :
    WithLp.ofLp (mfderiv (𝓡 1) (𝓡 1) twistFun q v : EuclideanSpace ℝ (Fin 1)) 0 =
      WithLp.ofLp (v : EuclideanSpace ℝ (Fin 1)) 0 := by
  rw [mfderiv_circles_coord ((contMDiff_twistFun q).mdifferentiableAt (by simp)) v,
    mfderiv_twist_val, (twist_offset q).1, (twist_offset q).2]
  have key := areaForm_eq q v
  unfold areaForm at key
  exact key

/-- The twist carries the counterclockwise orientation of `Σ₂` to itself. -/
theorem isPreservedBy_twist :
    (sigmaCircles 2).orientation.IsPreservedBy (sigmaCircles 2).orientation twistDiffeo := by
  intro x b b' hb
  have hc : WithLp.ofLp (b' 0 : EuclideanSpace ℝ (Fin 1)) 0 =
      WithLp.ofLp (b 0 : EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [hb 0]
    exact twist_coord x (b 0)
  have h1 := (orientation_iff x b).1
  have h2 := (orientation_iff (twistFun x) b').1
  exact h1.trans (h2.trans (iff_of_eq (congrArg (0 < ·) hc))).symm

/-- The inverse of the twist (the twist itself) preserves the orientation. -/
theorem isPreservedBy_twist_symm :
    (sigmaCircles 2).orientation.IsPreservedBy (sigmaCircles 2).orientation twistDiffeo.symm :=
  isPreservedBy_twist

/-- The twist has no fixed point: it moves every point by `± (3, 0)`. -/
theorem twistFun_ne (q : Circles 2) : twistFun q ≠ q := fun h => by
  have h0 := congrArg (fun p : Circles 2 => p.1 0) h
  by_cases hl : q.1 0 < 9 / 2
  · simp only [twistFun_of_lt hl, PiLp.add_apply, e3_zero] at h0
    linarith
  · simp only [twistFun_of_not_lt hl, PiLp.sub_apply, e3_zero] at h0
    linarith

/-- The twist carries `(2, 0)` to `(5, 0)`. -/
theorem twistFun_pt2 : (twistFun pt2).1 = EuclideanSpace.single 0 5 := by
  rw [twistFun_of_lt (by simp [pt2]; norm_num)]
  ext i
  fin_cases i <;> norm_num [pt2, e3]

/-- The twist is not homotopic to the identity of `Σ₂`: along a homotopy the point `(2, 0)`
would stay on the clopen first circle `{x < 9/2}`, but the twist carries it to `(5, 0)`. -/
theorem not_homotopic_twist :
    ¬ (ContinuousMap.id (Circles 2)).Homotopic ⟨twistFun, contMDiff_twistFun.continuous⟩ := by
  rintro ⟨H⟩
  have hc : Continuous fun t : unitInterval => H (t, pt2) := by fun_prop
  have hS := isClopen_first.preimage hc
  have h0 : (0 : unitInterval) ∈
      (fun t : unitInterval => H (t, pt2)) ⁻¹' {p | p.1 0 < 9 / 2} := by
    simp [pt2]
    norm_num
  have h1 : (1 : unitInterval) ∈
      (fun t : unitInterval => H (t, pt2)) ⁻¹' {p | p.1 0 < 9 / 2} :=
    hS.eq_univ ⟨0, h0⟩ ▸ mem_univ (1 : unitInterval)
  change (H (1, pt2)).1 0 < 9 / 2 at h1
  rw [H.apply_one] at h1
  change (twistFun pt2).1 0 < 9 / 2 at h1
  rw [twistFun_pt2] at h1
  simp at h1
  norm_num at h1

end CircleSwap
