/-
The arc as a cylinder over the zero-sphere with a handle.
-/
import Canon.Manifold.FramedSphere
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Canon.Lemmas.Manifold.Orientation.SphereProdBall

/-!
# The arc as a cylinder over the zero-sphere with a handle

The unit interval `[0, 1]` is cut into three arcs.  The two outer ones, `[0, 1/3]` and
`[2/3, 1]`, make up a cylinder `S⁰ × [0, 1]` over the zero-sphere `S⁰ = {1, -1}`: the point
`(1, t)` is `t / 3` and the point `(-1, t)` is `1 - t / 3`.  The middle one, `[1/3, 2/3]`, is a
handle `D¹ × D⁰`: the point `(u, 0)` is `1/2 + u / 6`.  The ends `u = 1` and `u = -1` of the
handle are the tops `(-1, 1)` and `(1, 1)` of the cylinder.  This file proves the facts that make
the interval the trace of the surgery on `S⁰` along the framed sphere `(u, 0) ↦ -u`.
-/

open scoped Manifold ContDiff
open Module Metric Set

noncomputable section

namespace Manifold.CapTrace

/-- The norm of a vector of the line is the absolute value of its coordinate. -/
theorem norm_eq_abs (v : EuclideanSpace ℝ (Fin (0 + 1))) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- A point of the handle `D¹ × D⁰` has its first coordinate in `[-1, 1]`. -/
theorem abs_le_one_of_mem {q : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)}
    (hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) : |q.1 0| ≤ 1 := by
  have h := hq.1
  rwa [mem_closedBall_zero_iff, norm_eq_abs] at h

/-- The coordinate in `[0, 1]` of the point `(x, t)` of the cylinder `S⁰ × [0, 1]`: it is `t / 3`
for `x = 1` and `1 - t / 3` for `x = -1`. -/
def cylCoord (z : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × unitInterval) : ℝ :=
  1 / 2 - (z.1 : EuclideanSpace ℝ (Fin (0 + 1))) 0 * (1 / 2 - (z.2 : ℝ) / 3)

/-- The coordinate of a point of the cylinder lies in `[0, 1/3]` or in `[2/3, 1]`. -/
theorem cylCoord_mem_or (z : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × unitInterval) :
    ((z.1 : EuclideanSpace ℝ (Fin (0 + 1))) 0 = 1 ∧ cylCoord z = (z.2 : ℝ) / 3) ∨
      ((z.1 : EuclideanSpace ℝ (Fin (0 + 1))) 0 = -1 ∧ cylCoord z = 1 - (z.2 : ℝ) / 3) := by
  rcases coe_sphere_zero_apply_eq_one_or z.1 with h | h
  · exact Or.inl ⟨h, by unfold cylCoord; rw [h]; ring⟩
  · exact Or.inr ⟨h, by unfold cylCoord; rw [h]; ring⟩

/-- The coordinate of a point of the cylinder lies in `[0, 1]`. -/
theorem cylCoord_mem (z : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × unitInterval) :
    cylCoord z ∈ Icc (0 : ℝ) 1 := by
  have h0 := z.2.2.1
  have h1 := z.2.2.2
  rcases cylCoord_mem_or z with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> constructor <;> linarith

/-- The cylinder `S⁰ × [0, 1] → [0, 1]`: the arc `t ↦ t / 3` over the point `1` and the arc
`t ↦ 1 - t / 3` over the point `-1`. -/
def cyl (z : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × unitInterval) : unitInterval :=
  ⟨cylCoord z, cylCoord_mem z⟩

/-- The coordinate in `[0, 1]` of the point `(u, v)` of the handle `D¹ × D⁰`. -/
def handleCoord (q : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) : ℝ :=
  1 / 2 + q.1 0 / 6

/-- The handle `D¹ × D⁰ → [0, 1]`, `(u, v) ↦ 1/2 + u / 6`, extended to `ℝ¹ × ℝ⁰` by the
projection of the line onto `[0, 1]`. -/
def handle (q : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) : unitInterval :=
  projIcc 0 1 zero_le_one (handleCoord q)

/-- On the handle `D¹ × D⁰` the coordinate of `handle (u, v)` is `1/2 + u / 6`. -/
theorem coe_handle {q : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)}
    (hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) : (handle q : ℝ) = 1 / 2 + q.1 0 / 6 := by
  have h := abs_le.1 (abs_le_one_of_mem hq)
  have hmem : handleCoord q ∈ Icc (0 : ℝ) 1 := by
    unfold handleCoord
    constructor <;> linarith [h.1, h.2]
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one hmem)

/-- The cylinder is injective. -/
theorem injective_cyl : Function.Injective cyl := by
  intro z z' h
  have hc : cylCoord z = cylCoord z' := congrArg Subtype.val h
  have h0 := z.2.2.1
  have h1 := z.2.2.2
  have h0' := z'.2.2.1
  have h1' := z'.2.2.2
  have key : (z.1 : EuclideanSpace ℝ (Fin (0 + 1))) 0 = (z'.1 : EuclideanSpace ℝ (Fin (0 + 1))) 0 ∧
      (z.2 : ℝ) = z'.2 := by
    rcases cylCoord_mem_or z with ⟨hx, h⟩ | ⟨hx, h⟩ <;>
      rcases cylCoord_mem_or z' with ⟨hx', h'⟩ | ⟨hx', h'⟩ <;> rw [h, h'] at hc <;>
      first
        | exact ⟨hx.trans hx'.symm, by linarith⟩
        | (exfalso; linarith)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext key.2)
  ext i
  rw [show i = 0 from Fin.ext (by omega)]
  exact key.1

/-- The handle is continuous. -/
theorem continuous_handle : Continuous handle := by
  unfold handle handleCoord
  fun_prop

/-- The handle is injective on `D¹ × D⁰`. -/
theorem injOn_handle : InjOn handle (closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×ˢ
    closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  intro q hq q' hq' h
  have hc : (handle q : ℝ) = handle q' := congrArg Subtype.val h
  rw [coe_handle hq, coe_handle hq'] at hc
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  ext i
  rw [show i = 0 from Fin.ext (by omega)]
  linarith

/-- The two ends of the handle are the tops of the cylinder: `handle (u, v) = cyl (-u, 1)` for
`u` in `S⁰`. -/
theorem handle_eq_cyl (p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :
    handle ((p.1 : EuclideanSpace ℝ (Fin (0 + 1))), (p.2 : EuclideanSpace ℝ (Fin 0))) =
      cyl (-p.1, 1) := by
  refine Subtype.ext ?_
  rw [coe_handle (Set.mk_mem_prod (sphere_subset_closedBall p.1.2) p.2.2)]
  change _ = cylCoord (-p.1, 1)
  unfold cylCoord
  have h1 : (((1 : unitInterval) : ℝ)) = 1 := rfl
  simp only [coe_neg_sphere, PiLp.neg_apply, h1]
  ring

/-- The cylinder and the handle meet only at the ends of the handle. -/
theorem norm_eq_one_of_cyl_eq_handle
    (z : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × unitInterval)
    {q : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)}
    (hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) (h : cyl z = handle q) : ‖q.1‖ = 1 := by
  have hc : cylCoord z = 1 / 2 + q.1 0 / 6 := (congrArg Subtype.val h).trans (coe_handle hq)
  have hq' := abs_le.1 (abs_le_one_of_mem hq)
  have h0 := z.2.2.1
  have h1 := z.2.2.2
  rw [norm_eq_abs]
  rcases cylCoord_mem_or z with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] at hc
  · have : q.1 0 = -1 := by linarith [hq'.1, hq'.2]
    rw [this]
    norm_num
  · have : q.1 0 = 1 := by linarith [hq'.1, hq'.2]
    rw [this]
    norm_num

/-- The cylinder and the handle cover the interval. -/
theorem range_cyl_union_image_handle :
    range cyl ∪ handle '' (closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) = univ := by
  refine eq_univ_of_forall fun s => ?_
  have hs0 := s.2.1
  have hs1 := s.2.2
  let e : EuclideanSpace ℝ (Fin (0 + 1)) := EuclideanSpace.single 0 1
  have he : e 0 = 1 := by simp [e]
  have hmem : e ∈ sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := by simp [e]
  have hmem' : -e ∈ sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := by simp [e]
  by_cases h1 : (s : ℝ) ≤ 1 / 3
  · refine Or.inl ⟨(⟨e, hmem⟩, ⟨3 * s, by constructor <;> linarith⟩), Subtype.ext ?_⟩
    change cylCoord _ = _
    unfold cylCoord
    simp only [he]
    ring
  by_cases h2 : 2 / 3 ≤ (s : ℝ)
  · refine Or.inl ⟨(⟨-e, hmem'⟩, ⟨3 * (1 - s), by constructor <;> linarith⟩), Subtype.ext ?_⟩
    change cylCoord _ = _
    unfold cylCoord
    simp only [PiLp.neg_apply, he]
    ring
  · push Not at h1 h2
    have hq : ((6 * ((s : ℝ) - 1 / 2)) • e, (0 : EuclideanSpace ℝ (Fin 0))) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
      refine ⟨?_, by simp⟩
      rw [mem_closedBall_zero_iff, norm_eq_abs, PiLp.smul_apply, he, smul_eq_mul, mul_one,
        abs_le]
      constructor <;> linarith
    refine Or.inr ⟨_, hq, Subtype.ext ?_⟩
    rw [coe_handle hq]
    simp only [PiLp.smul_apply, he, smul_eq_mul, mul_one]
    ring

/-! ### Smoothness and differentials -/

/-- The coordinate of the cylinder is smooth. -/
theorem contMDiff_cylCoord : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ cylCoord := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (0 + 1))
  have h1 : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × unitInterval =>
        (z.1 : EuclideanSpace ℝ (Fin (0 + 1))) 0) :=
    ((EuclideanSpace.proj (0 : Fin (0 + 1)) :
      EuclideanSpace ℝ (Fin (0 + 1)) →L[ℝ] ℝ).contMDiff).comp
        ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (0 + 1))) (n := 0)).comp contMDiff_fst)
  have h2 : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × unitInterval => (z.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have hg : ContDiff ℝ ∞ (fun w : ℝ × ℝ => 1 / 2 - w.1 * (1 / 2 - w.2 / 3)) := by fun_prop
  exact hg.comp_contMDiff (h1.prodMk_space h2)

/-- The cylinder is smooth. -/
theorem contMDiff_cyl : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) ∞ cyl :=
  contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨contMDiff_cylCoord.continuous.subtype_mk _, contMDiff_cylCoord⟩

/-- The cylinder is a closed embedding. -/
theorem isClosedEmbedding_cyl : Topology.IsClosedEmbedding cyl :=
  contMDiff_cyl.continuous.isClosedEmbedding injective_cyl

/-- The differential of the coordinate of the cylinder is injective at every point. -/
theorem injective_mfderiv_cylCoord
    (z : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × unitInterval) :
    Function.Injective (mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) cylCoord z) := by
  obtain ⟨x, t⟩ := z
  set a : ℝ := (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 with ha
  have ha0 : a ≠ 0 := by
    rcases coe_sphere_zero_apply_eq_one_or x with h | h <;> rw [ha, h] <;> norm_num
  have hcurve : Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ)
      (fun s : unitInterval => (1 / 2 - a * (1 / 2 - (s : ℝ) / 3) : ℝ)) t) := by
    have hd : HasDerivAt (fun s : ℝ => 1 / 2 - a * (1 / 2 - s / 3)) (a / 3) (t : ℝ) := by
      have h := ((hasDerivAt_id (t : ℝ)).const_mul (a / 3)).const_add (1 / 2 - a / 2)
      rw [mul_one] at h
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      simp only [id]
      ring
    exact injective_mfderiv_comp_subtypeVal_Icc t hd.differentiableAt
      (by rw [hd.deriv]; exact div_ne_zero ha0 (by norm_num))
  have hcomp : mfderiv (𝓡∂ 1) 𝓘(ℝ) (cylCoord ∘ fun s : unitInterval => (x, s)) t =
      (mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) cylCoord (x, t)).comp
        (mfderiv (𝓡∂ 1) ((𝓡 0).prod (𝓡∂ 1)) (fun s : unitInterval => (x, s)) t) :=
    mfderiv_comp t ((contMDiff_cylCoord (x, t)).mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [mfderiv_prod_right] at hcomp
  intro v v' hvv'
  have hv : ∀ w : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1),
      mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) cylCoord (x, t) w =
        mfderiv (𝓡∂ 1) 𝓘(ℝ) (cylCoord ∘ fun s : unitInterval => (x, s)) t w.2 := fun w => by
    rw [hcomp]
    change _ = mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) cylCoord (x, t) ((0 : EuclideanSpace ℝ (Fin 0)), w.2)
    exact congrArg _ (Prod.ext (Subsingleton.elim _ _) rfl)
  have h2 : (v : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)).2 =
      (v' : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)).2 :=
    hcurve (((hv v).symm.trans hvv').trans (hv v'))
  exact Prod.ext (Subsingleton.elim _ _) h2

/-- The differential of the cylinder is injective at every point. -/
theorem injective_mfderiv_cyl
    (z : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × unitInterval) :
    Function.Injective (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) cyl z) := by
  have hcomp : mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) ((Subtype.val : unitInterval → ℝ) ∘ cyl) z =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (cyl z)).comp
        (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) cyl z) :=
    mfderiv_comp z ((contMDiff_subtypeVal_Icc (n := 1) (cyl z)).mdifferentiableAt one_ne_zero)
      ((contMDiff_cyl z).mdifferentiableAt (by simp))
  intro v v' hvv'
  refine injective_mfderiv_cylCoord z ?_
  change mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) ((Subtype.val : unitInterval → ℝ) ∘ cyl) z v =
    mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ) ((Subtype.val : unitInterval → ℝ) ∘ cyl) z v'
  rw [hcomp]
  exact congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (cyl z)) hvv'

/-- The handle `D¹ × D⁰` has the unique differential property. -/
theorem uniqueDiffOn_handle : UniqueDiffOn ℝ
    (closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  (uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)).prod
    (uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩))

/-- The coordinate of the handle is smooth. -/
theorem contDiff_handleCoord : ContDiff ℝ ∞ handleCoord := by
  have h : handleCoord = fun q : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0) =>
      1 / 2 + EuclideanSpace.proj (0 : Fin (0 + 1)) q.1 / 6 := rfl
  rw [h]
  fun_prop

/-- The handle is smooth on `D¹ × D⁰`. -/
theorem contMDiffOn_handle :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ 1) ∞ handle
      (closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  contMDiffOn_projIcc.comp contDiff_handleCoord.contMDiff.contMDiffOn fun q hq => by
    have h := abs_le.1 (abs_le_one_of_mem hq)
    show handleCoord q ∈ Icc (0 : ℝ) 1
    unfold handleCoord
    constructor <;> linarith [h.1, h.2]

/-- The differential of the handle within `D¹ × D⁰` is injective at every point of it. -/
theorem injective_mfderivWithin_handle
    {q : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)}
    (hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ 1) handle
        (closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) q) := by
  set D : Set (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 with hD
  have hu : UniqueDiffWithinAt ℝ D q := uniqueDiffOn_handle q hq
  have hcomp : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ)
      ((Subtype.val : unitInterval → ℝ) ∘ handle) D q =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (handle q)).comp
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ 1)
          handle D q) :=
    mfderiv_comp_mfderivWithin q
      ((contMDiff_subtypeVal_Icc (n := 1) (handle q)).mdifferentiableAt one_ne_zero)
      ((contMDiffOn_handle q hq).mdifferentiableWithinAt (by simp)) hu.uniqueMDiffWithinAt
  have hL : HasFDerivAt handleCoord
      ((1 / 6 : ℝ) • ((EuclideanSpace.proj (0 : Fin (0 + 1)) :
        EuclideanSpace ℝ (Fin (0 + 1)) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (0 + 1)))
            (EuclideanSpace ℝ (Fin 0))))) q := by
    have h := ((((EuclideanSpace.proj (0 : Fin (0 + 1)) :
        EuclideanSpace ℝ (Fin (0 + 1)) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (0 + 1)))
            (EuclideanSpace ℝ (Fin 0)))).hasFDerivAt (x := q)).const_smul (1 / 6 : ℝ)).const_add
              (1 / 2 : ℝ)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    show 1 / 2 + y.1 0 / 6 = 1 / 2 + (1 / 6 : ℝ) * y.1 0
    ring
  have e1 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ)
      ((Subtype.val : unitInterval → ℝ) ∘ handle) D q =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ)
        handleCoord D q :=
    mfderivWithin_congr (fun y hy => coe_handle hy) (coe_handle hq)
  have e2 : fderivWithin ℝ handleCoord D q = _ :=
    ((contDiff_handleCoord.differentiable (by simp) q).fderivWithin hu).trans hL.fderiv
  have hval : ∀ w : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0),
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ)
        ((Subtype.val : unitInterval → ℝ) ∘ handle) D q w = (1 / 6 : ℝ) * w.1 0 := fun w => by
    rw [e1, mfderivWithin_eq_fderivWithin, e2]
    rfl
  intro v v' hvv'
  have h1 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ)
      ((Subtype.val : unitInterval → ℝ) ∘ handle) D q v =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ)
        ((Subtype.val : unitInterval → ℝ) ∘ handle) D q v' := by
    rw [hcomp]
    exact congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (handle q)) hvv'
  have h1' := ((hval v).symm.trans h1).trans (hval v')
  have h2 : (v : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)).1 0 =
      (v' : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)).1 0 :=
    mul_left_cancel₀ (by norm_num : (1 / 6 : ℝ) ≠ 0) h1'
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  ext i
  rw [show i = 0 from Fin.ext (by omega)]
  exact h2

/-! ### The boundary and the framed sphere -/

/-- The bottom of the cylinder over the point `1` is the end point `0` of the interval. -/
theorem cyl_zero_of_pos {x : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1}
    (hx : (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 = 1) : (cyl (x, 0) : ℝ) = 0 := by
  change cylCoord (x, 0) = 0
  unfold cylCoord
  rw [hx]
  have h0 : (((0 : unitInterval) : ℝ)) = 0 := rfl
  simp only [h0]
  ring

/-- The bottom of the cylinder over the point `-1` is the end point `1` of the interval. -/
theorem cyl_zero_of_neg {x : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1}
    (hx : (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 = -1) : (cyl (x, 0) : ℝ) = 1 := by
  change cylCoord (x, 0) = 1
  unfold cylCoord
  rw [hx]
  have h0 : (((0 : unitInterval) : ℝ)) = 0 := rfl
  simp only [h0]
  ring

/-- The map of the zero-sphere onto the end points of the interval, `1 ↦ 0` and `-1 ↦ 1`, is the
bottom of the cylinder. -/
theorem ite_eq_cyl_zero :
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 =>
      if 0 < (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 then (0 : unitInterval) else 1) =
      fun x => cyl (x, 0) := by
  funext x
  rcases coe_sphere_zero_apply_eq_one_or x with hx | hx
  · rw [if_pos (by rw [hx]; exact zero_lt_one)]
    exact Subtype.ext (cyl_zero_of_pos hx).symm
  · rw [if_neg (by rw [hx]; norm_num)]
    exact Subtype.ext (cyl_zero_of_neg hx).symm

/-- The bottom `S⁰ × {0}` of the cylinder, with the reverse of the standard orientation of `S⁰`,
is the oriented boundary of the interval with its standard orientation: the point `1`, with the
sign `-`, is the end point `0`, and the point `-1`, with the sign `+`, is the end point `1`. -/
theorem isBoundary_cyl_zero :
    (-sphereOrientation 0).IsBoundary
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 => cyl (x, 0))
      (Orientation.icc 0 1) := by
  have hj : ContMDiff (𝓡 0) (𝓡∂ 1) 1
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 => cyl (x, 0)) :=
    (contMDiff_cyl.comp (contMDiff_id.prodMk contMDiff_const)).of_le (by simp)
  have hinj : Function.Injective
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 => cyl (x, 0)) := fun x x' h =>
    (Prod.ext_iff.1 (injective_cyl h)).1
  let e : EuclideanSpace ℝ (Fin (0 + 1)) := EuclideanSpace.single 0 1
  have he : e 0 = 1 := by simp [e]
  have hmem : e ∈ sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := by simp [e]
  have hmem' : -e ∈ sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := by simp [e]
  refine ⟨hj, (hj.continuous.isClosedEmbedding hinj).isEmbedding, ?_, fun p => ?_,
    Orientation.finrank_point_add_one, ?_⟩
  · rw [boundary_Icc]
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      rcases coe_sphere_zero_apply_eq_one_or x with hx | hx
      · exact Or.inl (Subtype.ext (cyl_zero_of_pos hx))
      · exact Or.inr (Subtype.ext (cyl_zero_of_neg hx))
    · rintro (rfl | rfl)
      · exact ⟨⟨e, hmem⟩, Subtype.ext (cyl_zero_of_pos he)⟩
      · exact ⟨⟨-e, hmem'⟩, Subtype.ext (cyl_zero_of_neg (by simp [he]))⟩
  · exact Function.injective_of_subsingleton (α := EuclideanSpace ℝ (Fin 0)) _
  · rintro x b c hc0 -
    have hneg := ((isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2
    have hb : b.orientation = (show Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ
        (TangentSpace (𝓡 0) x) from finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation := by
      have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
        rw [finrank_euclideanSpace_fin]
        infer_instance
      rw [Basis.orientation_isEmpty, Basis.orientation_isEmpty]
    rcases coe_sphere_zero_apply_eq_one_or x with hx | hx
    · have hz : ((cyl (x, 0) : unitInterval) : ℝ) < 1 := by
        rw [cyl_zero_of_pos hx]
        exact zero_lt_one
      have hL : ¬ b.orientation = (-sphereOrientation 0).toFun x := fun hb' =>
        Module.Ray.ne_neg_self b.orientation (hb'.trans (congrArg (fun r => -r)
          ((sphereOrientation_zero_toFun_of_pos x (by rw [hx]; norm_num)).trans hb.symm)))
      have hR : ¬ c.orientation = (Orientation.icc 0 1).toFun (cyl (x, 0)) := by
        intro hc
        have h2 : c.orientation = (Orientation.euclidean 1).toFun 0 :=
          hc.trans ((Orientation.icc_toFun_of_lt hz).trans
            (Orientation.euclidean_one_toFun 0).symm)
        exact absurd ((Orientation.basis_orientation_eq_euclidean_one_iff c 0).1 h2)
          (not_lt.2 hneg.le)
      exact iff_of_false hL hR
    · have hz : (1 : ℝ) ≤ ((cyl (x, 0) : unitInterval) : ℝ) := by
        rw [cyl_zero_of_neg hx]
      have hL : b.orientation = (-sphereOrientation 0).toFun x :=
        hb.trans (neg_sphereOrientation_zero_toFun_of_neg x (by rw [hx]; norm_num)).symm
      have hR : c.orientation = (Orientation.icc 0 1).toFun (cyl (x, 0)) := by
        have h2 : c.orientation = (-Orientation.euclidean 1).toFun 0 :=
          (Orientation.orientation_eq_neg_euclidean_one_iff c 0).2 hneg
        exact h2.trans ((congrArg (fun o => -o) (Orientation.euclidean_one_toFun 0)).trans
          (Orientation.icc_toFun_of_le hz).symm)
      exact iff_of_true hL hR

/-- The antipodal map `S⁰ × D⁰ → S⁰`, `(u, v) ↦ -u`, is a framed `0`-sphere in the zero-sphere
with its standard orientation: it exchanges the point `1`, of sign `+`, and the point `-1`, of
sign `-`. -/
theorem exists_embedding_neg :
    ∃ S : FramedSphere.Embedding (sphereOrientation 0) 0 0, ∀ p, S.toFun p = -p.1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (0 + 1))
  have hneg : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
      sphereEquiv (LinearIsometryEquiv.neg ℝ) x = -x := fun x => Subtype.ext (by simp)
  refine ⟨{ toFun := fun p => sphereEquiv (LinearIsometryEquiv.neg ℝ) p.1
            injective' := fun p q h => Prod.ext
              ((sphereEquiv (LinearIsometryEquiv.neg ℝ)).injective h)
              (Subtype.ext (Subsingleton.elim _ _))
            exists_extension' := ⟨fun p => sphereEquiv (LinearIsometryEquiv.neg ℝ) p.1,
              ((contMDiff_sphereEquiv (n := 0) _).of_le le_top).comp contMDiff_fst,
              fun _ => rfl, fun p => ?_⟩ },
    fun p => hneg p.1⟩
  obtain ⟨q, hq⟩ : ∃ q : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × EuclideanSpace ℝ (Fin 0),
      q = (p.1, (p.2 : EuclideanSpace ℝ (Fin 0))) := ⟨_, rfl⟩
  rw [← hq]
  have h1 := Orientation.preservesAt_fst_sphere_prod_zero 0 (sphereOrientation 0) q
  have h2 : (sphereOrientation 0).PreservesAt (-sphereOrientation 0)
      (sphereEquiv (LinearIsometryEquiv.neg ℝ)) q.1 :=
    (reverses_sphereEquiv_iff 0 _).2 det_neg_euclideanSpace_one_neg q.1
  exact h2.comp h1 ((contMDiff_sphereEquiv (n := 0) _).mdifferentiable (by simp) q.1)
    mdifferentiableAt_fst

end Manifold.CapTrace
