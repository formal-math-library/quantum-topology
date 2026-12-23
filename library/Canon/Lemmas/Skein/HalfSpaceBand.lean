/-
Bands in the closed half-space of dimension three: a straight band, a flat band which turns
back, and the directions of the ends of a flat band.
-/
import Canon.Skein.BoundaryTangle
import Canon.Lemmas.Skein.HalfSpaceSegment
import Canon.Lemmas.Skein.HalfTwistBand

/-!
# Bands in the closed half-space of dimension three

The closed half-space `EuclideanHalfSpace 3`, the set of points `(x₀, x₁, x₂)` with `0 ≤ x₀`, is
the simplest 3-manifold with boundary.  This file studies rectangles `[0, 1] × [-1, 1]` embedded
in it which meet the boundary plane `x₀ = 0` exactly in their two ends, as in
`Skein.IsBandSystem`.

## Main results

* `Skein.HalfSpaceBand.arcBand`: a straight band joining the boundary segments at the heights
  `x₂ = 0` and `x₂ = 1`; both ends run in the direction of increasing `x₁`
  (`Skein.HalfSpaceBand.mfderivWithin_arcBand_snd`).
* `Skein.HalfSpaceBand.uTurn`: a flat band, in the plane `x₂ = c`, which leaves the boundary and
  turns back to it; its two ends run in opposite directions
  (`Skein.HalfSpaceBand.mfderivWithin_uTurn_zero`, `Skein.HalfSpaceBand.mfderivWithin_uTurn_one`).
* `Skein.HalfSpaceBand.exists_smul_e_of_flat`: the two ends of any embedded rectangle in a plane
  `x₂ = c` run in opposite directions.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.HalfSpaceBand

open Skein.HalfSpaceSegment

/-! ### Maps into the half-space -/

section Val

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : ℕ} [NeZero n]

/-- A map into the closed half-space is smooth within a set exactly when its underlying map into
the Euclidean space is. -/
theorem contMDiffWithinAt_iff_val {k : WithTop ℕ∞} {f : E' → EuclideanHalfSpace n} {T : Set E'}
    {p : E'} :
    ContMDiffWithinAt 𝓘(ℝ, E') (𝓡∂ n) k f T p ↔
      ContDiffWithinAt ℝ k (fun q => (f q).val) T p := by
  rw [contMDiffWithinAt_iff]
  simp only [extChartAt_self_eq, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersEuclideanHalfSpace_toFun,
    preimage_id, modelWithCornersSelf_coe, range_id, inter_univ, id]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    exact Topology.IsEmbedding.subtypeVal.continuousWithinAt_iff.2 h.continuousWithinAt

/-- A map into the closed half-space has the manifold derivative `f'` within a set exactly when
its underlying map into the Euclidean space has the derivative `f'` within that set. -/
theorem hasMFDerivWithinAt_iff_val {f : E' → EuclideanHalfSpace n} {T : Set E'} {p : E'}
    {f' : E' →L[ℝ] EuclideanSpace ℝ (Fin n)} :
    HasMFDerivWithinAt 𝓘(ℝ, E') (𝓡∂ n) f T p f' ↔
      HasFDerivWithinAt (fun q => (f q).val) f' T p := by
  unfold HasMFDerivWithinAt
  simp only [writtenInExtChartAt, extChartAt_self_eq, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id,
    modelWithCornersEuclideanHalfSpace_toFun, preimage_id, modelWithCornersSelf_coe, range_id,
    inter_univ, id]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    exact Topology.IsEmbedding.subtypeVal.continuousWithinAt_iff.2 h.continuousWithinAt

end Val

/-! ### Rectangles in the half-space -/

section Rectangle

variable {a : ℝ × ℝ → EuclideanHalfSpace 3}

/-- The underlying map of a rectangle of the half-space, differentiable within the rectangle at
one of its points, has there the manifold derivative of the rectangle as its derivative. -/
theorem hasFDerivWithinAt_val {p : ℝ × ℝ}
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect p) :
    HasFDerivWithinAt (fun q => (a q).1)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect p : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
      bandRect p :=
  hasMFDerivWithinAt_iff_val.1 ha.hasMFDerivWithinAt

/-- The derivative across the rectangle of a rectangle of the half-space is the velocity of the
curve `s ↦ a (t, s)`. -/
theorem mfderivWithin_apply_snd {t s : ℝ} (hp : (t, s) ∈ bandRect)
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect (t, s))
    {d : EuclideanSpace ℝ (Fin 3)}
    (hd : HasDerivWithinAt (fun r : ℝ => (a (t, r)).1) d (Icc (-1 : ℝ) 1) s) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect (t, s) ((0, 1) : ℝ × ℝ) = d := by
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect (t, s) with hL
  have hι : HasDerivWithinAt (fun r : ℝ => (t, r)) ((0 : ℝ), (1 : ℝ)) (Icc (-1 : ℝ) 1) s :=
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id s)).hasDerivWithinAt
  have hmaps : MapsTo (fun r : ℝ => (t, r)) (Icc (-1 : ℝ) 1) bandRect := fun r hr => ⟨hp.1, hr⟩
  have hval : HasFDerivWithinAt (fun q => (a q).1) L bandRect (t, s) := hasFDerivWithinAt_val ha
  have h : HasDerivWithinAt (fun r : ℝ => (a (t, r)).1) (L (0, 1)) (Icc (-1 : ℝ) 1) s :=
    hval.comp_hasDerivWithinAt s hι hmaps
  have key : L (0, 1) = d :=
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) s hp.2).eq_deriv _ h hd
  exact key

/-- The derivative of a coordinate of a rectangle of the half-space is the coordinate of its
manifold derivative. -/
theorem fderivWithin_coord {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect p) (i : Fin 3) (v : ℝ × ℝ) :
    fderivWithin ℝ (fun q => (a q).1 i) bandRect p v =
      EuclideanSpace.proj (𝕜 := ℝ) i (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect p v) := by
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect p with hL
  have hval : HasFDerivWithinAt (fun q => (a q).1) L bandRect p := hasFDerivWithinAt_val ha
  have h1 : HasFDerivWithinAt (fun q => (a q).1 i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L) bandRect p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasFDerivWithinAt p hval
  rw [h1.fderivWithin (HalfPlaneBand.uniqueDiffOn_bandRect p hp)]
  rfl

/-- The coordinates of a smooth rectangle of the half-space are continuously differentiable. -/
theorem contDiffOn_coord (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ a bandRect) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun q => (a q).1 i) bandRect := by
  have hφ : ContDiffOn ℝ 1 (fun q => (a q).1) bandRect := fun p hp =>
    contMDiffWithinAt_iff_val.1 ((hsm p hp).of_le (by simp))
  exact contDiffOn_euclidean.1 hφ i

end Rectangle

/-! ### A straight band between two heights -/

section ArcBand

/-- The straight band of the half-space which joins the boundary segments at the heights `0`
and `1`: the point of parameters `(t, s)` is `((t (1 - t))², y + s / 4, t)`. -/
noncomputable def arcBand (y : ℝ) (p : ℝ × ℝ) : EuclideanHalfSpace 3 :=
  ⟨!₂[(p.1 * (1 - p.1)) ^ 2, y + p.2 / 4, p.1], sq_nonneg _⟩

/-- The coordinates of the points of the straight band. -/
theorem arcBand_val (y : ℝ) (p : ℝ × ℝ) :
    (arcBand y p).1 = !₂[(p.1 * (1 - p.1)) ^ 2, y + p.2 / 4, p.1] :=
  rfl

/-- The straight band is smooth. -/
theorem contMDiff_arcBand (y : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ (arcBand y) := by
  intro p
  refine contMDiffWithinAt_iff_val.2 (ContDiff.contDiffAt ?_).contDiffWithinAt
  simp only [arcBand_val]
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 * (1 - q.1)) ^ 2
    fun_prop
  · change ContDiff ℝ ∞ fun q : ℝ × ℝ => y + q.2 / 4
    fun_prop
  · exact contDiff_fst

/-- The differential of the straight band is injective. -/
theorem injective_mfderivWithin_arcBand (y : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (arcBand y) bandRect p) := by
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (arcBand y) bandRect p with hL
  have hval : HasFDerivWithinAt (fun q => (arcBand y q).1) L bandRect p :=
    hasFDerivWithinAt_val (((contMDiff_arcBand y).contMDiffOn p hp).mdifferentiableWithinAt
      (by simp))
  let G : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).prod
      ((4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
  have h1 : HasFDerivWithinAt (fun q => G (arcBand y q).1) (G.comp L) bandRect p :=
    G.hasFDerivAt.comp_hasFDerivWithinAt p hval
  have h2 : (fun q => G (arcBand y q).1) = fun q : ℝ × ℝ => q + (0, 4 * y) := by
    funext q
    ext
    · simp [G, arcBand_val]
    · simp [G, arcBand_val]
      ring
  rw [h2] at h1
  have h3 : HasFDerivWithinAt (fun q : ℝ × ℝ => q + (0, 4 * y))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) bandRect p := (hasFDerivWithinAt_id p bandRect).add_const _
  have h4 : G.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    (HalfPlaneBand.uniqueDiffOn_bandRect p hp).eq h1 h3
  have h5 : ∀ v : ℝ × ℝ, G (L v) = v := fun v =>
    congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ × ℝ => F v) h4
  intro v w hvw
  have h6 : L v = L w := hvw
  rw [← h5 v, ← h5 w, h6]

/-- The straight band is injective. -/
theorem injective_arcBand (y : ℝ) : Function.Injective (arcBand y) := by
  intro p q h
  have h0 := congrArg Subtype.val h
  rw [arcBand_val, arcBand_val] at h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h1 h2
  ext
  · exact h2
  · linarith

/-- A point of the straight band lies on the boundary exactly when it lies on one of the two
ends. -/
theorem arcBand_mem_boundary_iff (y : ℝ) (p : ℝ × ℝ) :
    arcBand y p ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [Manifold.euclideanHalfSpace_mem_boundary_iff, arcBand_val]
  simp only [Matrix.cons_val_zero]
  rw [sq_eq_zero_iff, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- The straight band alone is a system of bands of the half-space. -/
theorem isBandSystem_arcBand (y : ℝ) :
    IsBandSystem (𝓡∂ 3) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 3)
      (fun _ : Fin 1 => arcBand y) :=
  HalfPlaneBand.isBandSystem_single (contMDiff_arcBand y).contMDiffOn
    (fun _ hp => injective_mfderivWithin_arcBand y hp) (injective_arcBand y).injOn
    fun p _ => arcBand_mem_boundary_iff y p

/-- The end `t = 0` of the straight band lies at the height `0`. -/
theorem arcBand_zero (y s : ℝ) : arcBand y (0, s) = pt 0 (y + s / 4) 0 := by
  apply Subtype.ext
  rw [arcBand_val, pt_val]
  ext i
  fin_cases i <;> simp

/-- The end `t = 1` of the straight band lies at the height `1`. -/
theorem arcBand_one (y s : ℝ) : arcBand y (1, s) = pt 0 (y + s / 4) 1 := by
  apply Subtype.ext
  rw [arcBand_val, pt_val]
  ext i
  fin_cases i <;> simp

/-- Across the straight band, the velocity is a positive multiple of the vector `e`: every
segment `t = const` of the band, and in particular each end, runs in the direction of
increasing second coordinate. -/
theorem mfderivWithin_arcBand_snd (y : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (arcBand y) bandRect p ((0, 1) : ℝ × ℝ) =
      (1 / 4 : ℝ) • e (arcBand y p) := by
  obtain ⟨t, s⟩ := p
  refine mfderivWithin_apply_snd hp
    (((contMDiff_arcBand y).contMDiffOn _ hp).mdifferentiableWithinAt (by simp)) ?_
  have h : (fun r : ℝ => (arcBand y (t, r)).1) = fun r : ℝ =>
      !₂[(t * (1 - t)) ^ 2, y, t] +
        r • ((1 / 4 : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) := by
    funext r
    ext i
    fin_cases i <;> simp [arcBand_val]
    ring
  rw [h]
  have h1 := (((hasDerivAt_id s).smul_const
    ((1 / 4 : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)))).const_add
      !₂[(t * (1 - t)) ^ 2, y, t]).hasDerivWithinAt (s := Icc (-1 : ℝ) 1)
  rw [one_smul] at h1
  exact h1

end ArcBand

/-! ### A flat band which turns back -/

section UTurn

/-- The first coordinate of the flat band, before it is cut off at `0`. -/
noncomputable def turnX (p : ℝ × ℝ) : ℝ :=
  2 * p.1 * (1 - p.1) * ((2 + p.2) / 8)

/-- The second coordinate of the flat band. -/
noncomputable def turnY (p : ℝ × ℝ) : ℝ :=
  1 / 2 + (1 - 2 * p.1) * ((2 + p.2) / 8)

/-- The flat band of the half-space, in the plane of height `c`, which leaves the boundary along
the segment at that height and turns back to it: for `(t, s)` in the rectangle
`[0, 1] × [-1, 1]` the point of parameters `(t, s)` is `(2 t (1 - t) R, 1/2 + (1 - 2 t) R, c)`
with `R = (2 + s) / 8`.  Its curves `s = const` are nested arcs of parabolas. -/
noncomputable def uTurn (c : ℝ) (p : ℝ × ℝ) : EuclideanHalfSpace 3 :=
  ⟨!₂[max (turnX p) 0, turnY p, c], le_max_right _ _⟩

/-- On the rectangle, the first coordinate of the flat band is not negative. -/
theorem turnX_nonneg {p : ℝ × ℝ} (hp : p ∈ bandRect) : 0 ≤ turnX p := by
  obtain ⟨⟨h0, h1⟩, h2, -⟩ := hp
  have h3 : 0 ≤ (2 + p.2) / 8 := by linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h0) (by linarith)) h3

/-- The coordinates of the points of the flat band. -/
theorem uTurn_val (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (uTurn c p).1 = !₂[turnX p, turnY p, c] := by
  change !₂[max (turnX p) 0, turnY p, c] = _
  rw [max_eq_left (turnX_nonneg hp)]

/-- The first coordinate of the flat band is differentiable. -/
theorem hasFDerivAt_turnX (p : ℝ × ℝ) :
    HasFDerivAt turnX ((2 * (1 - 2 * p.1) * ((2 + p.2) / 8)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * p.1 * (1 - p.1) / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h := ((h1.const_mul 2).mul (h1.const_sub 1)).mul ((h2.const_add 2).const_mul (1 / 8))
  have hf : turnX = fun q : ℝ × ℝ => 2 * q.1 * (1 - q.1) * (1 / 8 * (2 + q.2)) := by
    funext q
    rw [turnX]
    ring
  rw [hf]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  ring

/-- The second coordinate of the flat band is differentiable. -/
theorem hasFDerivAt_turnY (p : ℝ × ℝ) :
    HasFDerivAt turnY ((-(2 * ((2 + p.2) / 8))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((1 - 2 * p.1) / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h := (((h1.const_mul 2).const_sub 1).mul ((h2.const_add 2).const_mul (1 / 8))).const_add
    (1 / 2)
  have hf : turnY = fun q : ℝ × ℝ => 1 / 2 + (1 - 2 * q.1) * (1 / 8 * (2 + q.2)) := by
    funext q
    rw [turnY]
    ring
  rw [hf]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  ring

/-- The flat band is smooth on the rectangle. -/
theorem contMDiffOn_uTurn (c : ℝ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ (uTurn c) bandRect := by
  intro p hp
  refine contMDiffWithinAt_iff_val.2 ?_
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (!₂[turnX q, turnY q, c] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * q.1 * (1 - q.1) * ((2 + q.2) / 8)
      fun_prop
    · change ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 / 2 + (1 - 2 * q.1) * ((2 + q.2) / 8)
      fun_prop
    · exact contDiff_const
  exact h.contDiffOn.congr (fun q hq => uTurn_val c hq) p hp

/-- The differential of the flat band is injective at each point of the rectangle. -/
theorem injective_mfderivWithin_uTurn (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (uTurn c) bandRect p) := by
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (uTurn c) bandRect p with hL
  have hval : HasFDerivWithinAt (fun q => (uTurn c q).1) L bandRect p :=
    hasFDerivWithinAt_val ((contMDiffOn_uTurn c p hp).mdifferentiableWithinAt (by simp))
  have hu := HalfPlaneBand.uniqueDiffOn_bandRect p hp
  have hcoord : ∀ (i : Fin 3) (f : ℝ × ℝ → ℝ) (f' : ℝ × ℝ →L[ℝ] ℝ), HasFDerivAt f f' p →
      (∀ q ∈ bandRect, (uTurn c q).1 i = f q) → ∀ v, L v i = f' v := by
    intro i f f' hf hfe v
    have h1 : HasFDerivWithinAt (fun q => (uTurn c q).1 i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L) bandRect p :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasFDerivWithinAt p hval
    have h2 : HasFDerivWithinAt (fun q => (uTurn c q).1 i) f' bandRect p :=
      hf.hasFDerivWithinAt.congr hfe (hfe p hp)
    exact congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ => F v) (hu.eq h1 h2)
  have hX := hcoord 0 turnX _ (hasFDerivAt_turnX p) fun q hq => by rw [uTurn_val c hq]; rfl
  have hY := hcoord 1 turnY _ (hasFDerivAt_turnY p) fun q hq => by rw [uTurn_val c hq]; rfl
  have key : ∀ v : ℝ × ℝ, L v = 0 → v = 0 := by
    intro v hv
    have e0 := hX v
    have e1 := hY v
    rw [hv] at e0 e1
    simp only [PiLp.zero_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] at e0 e1
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hp
    have hR : 0 < (2 + p.2) / 8 := by linarith
    have hD : 0 < (2 + p.2) / 8 * ((1 - p.1) ^ 2 + p.1 ^ 2) :=
      mul_pos hR (by nlinarith [sq_nonneg (2 * p.1 - 1)])
    have hv1 : (2 + p.2) / 8 * ((1 - p.1) ^ 2 + p.1 ^ 2) * v.1 = 0 := by
      linear_combination (-(4 * ((1 - 2 * p.1) / 8)) : ℝ) * e0 +
        (4 * (2 * p.1 * (1 - p.1) / 8)) * e1
    have hv2 : (2 + p.2) / 8 * ((1 - p.1) ^ 2 + p.1 ^ 2) * v.2 = 0 := by
      linear_combination (-(4 * (2 * ((2 + p.2) / 8))) : ℝ) * e0 -
        (4 * (2 * (1 - 2 * p.1) * ((2 + p.2) / 8))) * e1
    ext
    · exact (mul_eq_zero.1 hv1).resolve_left hD.ne'
    · exact (mul_eq_zero.1 hv2).resolve_left hD.ne'
  intro (v : ℝ × ℝ) (w : ℝ × ℝ) hvw
  have h6 : L v = L w := hvw
  have h7 : L (v - w) = 0 := by rw [map_sub, h6, sub_self]
  exact sub_eq_zero.1 (key _ h7)

/-- The flat band is injective on the rectangle. -/
theorem injOn_uTurn (c : ℝ) : InjOn (uTurn c) bandRect := by
  intro p hp q hq h
  have h0 := congrArg Subtype.val h
  rw [uTurn_val c hp, uTurn_val c hq] at h0
  have hX : turnX p = turnX q := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have hY : turnY p = turnY q := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  rw [turnX, turnX] at hX
  rw [turnY, turnY] at hY
  obtain ⟨⟨hp0, hp1⟩, hp2, hp3⟩ := hp
  obtain ⟨⟨hq0, hq1⟩, hq2, hq3⟩ := hq
  have hR : 0 < (2 + p.2) / 8 := by linarith
  have hR' : 0 < (2 + q.2) / 8 := by linarith
  have h1 : ((2 + p.2) / 8 - (2 + q.2) / 8) *
      ((2 + p.2) / 8 + (2 + q.2) / 8 - 2 * (2 * p.1 * (1 - p.1) * ((2 + p.2) / 8))) = 0 := by
    linear_combination ((1 - 2 * p.1) * ((2 + p.2) / 8) + (1 - 2 * q.1) * ((2 + q.2) / 8)) * hY +
      2 * ((2 + q.2) / 8) * hX
  have h2 : 0 < (2 + p.2) / 8 + (2 + q.2) / 8 - 2 * (2 * p.1 * (1 - p.1) * ((2 + p.2) / 8)) := by
    nlinarith [mul_nonneg hR.le (sq_nonneg (2 * p.1 - 1))]
  have h3 : (2 + p.2) / 8 = (2 + q.2) / 8 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2.ne')
  rw [← h3] at hY
  have h4 : p.1 = q.1 := by
    have h5 : (1 - 2 * p.1) = (1 - 2 * q.1) := mul_right_cancel₀ hR.ne' (by linarith)
    linarith
  ext
  · exact h4
  · linarith

/-- A point of the flat band lies on the boundary exactly when it lies on one of the two
ends. -/
theorem uTurn_mem_boundary_iff (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    uTurn c p ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [Manifold.euclideanHalfSpace_mem_boundary_iff, uTurn_val c hp]
  change turnX p = 0 ↔ _
  have hR : (2 + p.2) / 8 ≠ 0 := by
    have := hp.2.1
    intro h
    linarith
  rw [turnX, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  simp [hR]

/-- The flat band alone is a system of bands of the half-space. -/
theorem isBandSystem_uTurn (c : ℝ) :
    IsBandSystem (𝓡∂ 3) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 3)
      (fun _ : Fin 1 => uTurn c) :=
  HalfPlaneBand.isBandSystem_single (contMDiffOn_uTurn c)
    (fun _ hp => injective_mfderivWithin_uTurn c hp) (injOn_uTurn c)
    fun _ hp => uTurn_mem_boundary_iff c hp

/-- The end `t = 0` of the flat band. -/
theorem uTurn_zero (c s : ℝ) : uTurn c (0, s) = pt 0 (1 / 2 + (2 + s) / 8) c := by
  apply Subtype.ext
  change !₂[max (turnX (0, s)) 0, turnY (0, s), c] = _
  rw [pt_val]
  ext i
  fin_cases i <;> simp [turnX, turnY]

/-- The end `t = 1` of the flat band. -/
theorem uTurn_one (c s : ℝ) : uTurn c (1, s) = pt 0 (1 / 2 - (2 + s) / 8) c := by
  apply Subtype.ext
  change !₂[max (turnX (1, s)) 0, turnY (1, s), c] = _
  rw [pt_val]
  ext i
  fin_cases i <;> simp [turnX, turnY]
  ring

/-- The flat band lies in the plane of height `c`. -/
theorem uTurn_val_two (c : ℝ) (p : ℝ × ℝ) : (uTurn c p).1 2 = c :=
  rfl

/-- The two ends of the flat band lie on the segment of the boundary at the height `c`. -/
theorem uTurn_mem_segment (c : ℝ) {t s : ℝ} (ht : t ∈ ({0, 1} : Set ℝ))
    (hs : s ∈ Icc (-1 : ℝ) 1) : uTurn c (t, s) ∈ segment 0 c := by
  rcases ht with rfl | rfl
  · rw [uTurn_zero]
    exact ⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  · rw [uTurn_one]
    exact ⟨_, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩

/-- The end `t = 0` of the flat band runs in the direction of increasing second coordinate. -/
theorem mfderivWithin_uTurn_zero (c : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (uTurn c) bandRect (0, s) ((0, 1) : ℝ × ℝ) =
      (1 / 8 : ℝ) • e (uTurn c (0, s)) := by
  have hp : ((0 : ℝ), s) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  refine mfderivWithin_apply_snd hp ((contMDiffOn_uTurn c _ hp).mdifferentiableWithinAt
    (by simp)) ?_
  have h : (fun r : ℝ => (uTurn c (0, r)).1) = fun r : ℝ =>
      !₂[0, 3 / 4, c] +
        r • ((1 / 8 : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) := by
    funext r
    rw [uTurn_zero, pt_val]
    ext i
    fin_cases i <;> simp
    ring
  rw [h]
  have h1 := (((hasDerivAt_id s).smul_const
    ((1 / 8 : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)))).const_add
      !₂[0, 3 / 4, c]).hasDerivWithinAt (s := Icc (-1 : ℝ) 1)
  rw [one_smul] at h1
  exact h1

/-- The end `t = 1` of the flat band runs in the direction of decreasing second coordinate. -/
theorem mfderivWithin_uTurn_one (c : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (uTurn c) bandRect (1, s) ((0, 1) : ℝ × ℝ) =
      (-(1 / 8) : ℝ) • e (uTurn c (1, s)) := by
  have hp : ((1 : ℝ), s) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  refine mfderivWithin_apply_snd hp ((contMDiffOn_uTurn c _ hp).mdifferentiableWithinAt
    (by simp)) ?_
  have h : (fun r : ℝ => (uTurn c (1, r)).1) = fun r : ℝ =>
      !₂[0, 1 / 4, c] +
        r • ((-(1 / 8) : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) := by
    funext r
    rw [uTurn_one, pt_val]
    ext i
    fin_cases i <;> simp
    ring
  rw [h]
  have h1 := (((hasDerivAt_id s).smul_const
    ((-(1 / 8) : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)))).const_add
      !₂[0, 1 / 4, c]).hasDerivWithinAt (s := Icc (-1 : ℝ) 1)
  rw [one_smul] at h1
  exact h1

end UTurn

/-! ### The ends of a flat band -/

section Flat

variable {a : ℝ × ℝ → EuclideanHalfSpace 3}

/-- **The two ends of a flat band run in opposite directions.**  Let a smooth rectangle of the
half-space with injective differential lie in a plane `x₂ = c` and meet the boundary exactly in
its two ends `t = 0` and `t = 1`.  Then across the band, at the middle points of the two ends,
the velocities are multiples of the vector `e` with factors of opposite signs. -/
theorem exists_smul_e_of_flat (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ a bandRect)
    (hinj : ∀ p ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect p))
    (hbd : ∀ p ∈ bandRect,
      (a p ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔ p.1 = 0 ∨ p.1 = 1))
    {c : ℝ} (hflat : ∀ p ∈ bandRect, (a p).1 2 = c) :
    ∃ r₀ r₁ : ℝ, r₀ * r₁ < 0 ∧
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect (0, 1 / 2) ((0, 1) : ℝ × ℝ) =
        r₀ • e (a (0, 1 / 2)) ∧
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect (1, 1 / 2) ((0, 1) : ℝ × ℝ) =
        r₁ • e (a (1, 1 / 2)) := by
  have hmd : ∀ p ∈ bandRect, MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect p :=
    fun p hp => (hsm p hp).mdifferentiableWithinAt (by simp)
  have hXc := contDiffOn_coord hsm 0
  have hYc := contDiffOn_coord hsm 1
  have hZ : ∀ p ∈ bandRect, ∀ v : ℝ × ℝ, EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect p v) = 0 := by
    intro p hp v
    rw [← fderivWithin_coord hp (hmd p hp) 2 v,
      fderivWithin_congr (f := fun _ => c) hflat (hflat p hp)]
    simp
  have hJ : ∀ t ∈ Icc (0 : ℝ) 1,
      HalfPlaneBand.rectJac (fun q => (a q).1 0) (fun q => (a q).1 1) (t, 1 / 2) ≠ 0 := by
    intro t ht hdet
    have hp := HalfPlaneBand.mk_half_mem_bandRect ht
    obtain ⟨v, hv, hv0, hv1⟩ := HalfPlaneBand.exists_ne_zero_of_det_eq_zero hdet
    rw [fderivWithin_coord hp (hmd _ hp)] at hv0 hv1
    have hv2 := hZ _ hp v
    set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect (t, 1 / 2) with hL
    have h0 : L v = L 0 := by
      rw [map_zero]
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
      · exact hv2
    exact hv (hinj _ hp h0)
  have hX0 : ∀ p ∈ bandRect, 0 ≤ (a p).1 0 := fun p _ => (a p).2
  have hXe : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (a p).1 0 = 0 := fun p hp h =>
    (Manifold.euclideanHalfSpace_mem_boundary_iff _).1 ((hbd p hp).2 h)
  have hneg := HalfPlaneBand.snd_mul_snd_neg_of_rectJac_ne_zero hXc hYc hJ hX0 hXe
  have hend : ∀ t : ℝ, t = 0 ∨ t = 1 →
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect (t, 1 / 2) ((0, 1) : ℝ × ℝ) =
        fderivWithin ℝ (fun q => (a q).1 1) bandRect (t, 1 / 2) (0, 1) • e (a (t, 1 / 2)) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hp := HalfPlaneBand.mk_half_mem_bandRect ht'
    have hx : fderivWithin ℝ (fun q => (a q).1 0) bandRect (t, 1 / 2) (0, 1) = 0 :=
      HalfPlaneBand.fderivWithin_apply_snd_eq_zero ht'
        (hXc.differentiableOn one_ne_zero _ hp) (c := 0) fun s hs => hXe _ ⟨ht', hs⟩ ht
    rw [fderivWithin_coord hp (hmd _ hp)] at hx
    rw [fderivWithin_coord hp (hmd _ hp)]
    set w : EuclideanSpace ℝ (Fin 3) :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) a bandRect (t, 1 / 2) ((0, 1) : ℝ × ℝ) with hw
    have hz : w 2 = 0 := hZ _ hp _
    have hx' : w 0 = 0 := hx
    change w = w 1 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))
    ext i
    fin_cases i <;> simp [hx', hz]
  exact ⟨_, _, hneg, hend 0 (Or.inl rfl), hend 1 (Or.inr rfl)⟩

end Flat

end Skein.HalfSpaceBand
