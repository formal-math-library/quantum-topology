/-
Parabola arcs of the closed half-plane between points of the boundary line.
-/
import Canon.Lemmas.Manifold.IccInterior
import Canon.Lemmas.MarkedSurface.HalfPlaneOvalArcs
import Canon.Skein.GeneralizedMarkedSurfacePLink

/-!
# Parabola arcs of the closed half-plane

Model arcs of the closed half-plane `EuclideanHalfSpace 2 = {(x₀, x₁) | 0 ≤ x₀}` between points
of its boundary line, for tests about pairs of links in generalized marked surfaces. All the
common points of two of these arcs are found by solving polynomial equations.

## Main definitions and results

* `Manifold.HalfPlane.parabolaArc p q c hc`: the arc of the parabola `x₀ = c (x₁ - p) (q - x₁)`
  from `(0, p)` to `(0, q)`. For `p ≠ q` and `0 < c` it is an embedded arc which meets the
  boundary line only at its two ends.
* `Manifold.HalfPlane.exists_mfderiv_arc_eq_smul`: the differential of an arc along a plane path
  takes its values on the line spanned by the velocity of the path.
* `Manifold.HalfPlane.range_mfderiv_arc_inf_eq_bot`: two arcs along plane paths with linearly
  independent velocities have tangent lines which meet only in zero.
* `Manifold.HalfPlane.highParabola`, `Manifold.HalfPlane.lowParabola`,
  `Manifold.HalfPlane.sideParabola`, `Manifold.HalfPlane.innerParabola`,
  `Manifold.HalfPlane.wideParabola c hc`: parabola arcs between the four points of
  `Manifold.HalfPlane.linkedPoints`, of heights `-3`, `-1 / 2`, `1 / 3` and `2`, with their
  common points.
* `Skein.PointedSurface.isPLink_parabolaArc`,
  `Skein.PointedSurface.exists_isotopy_parabolaArc`: parabola arcs between marked
  points are `P`-arcs, and two of them with the same ends are joined by a smooth family of
  `P`-arcs.
* `Skein.PointedSurface.exists_homotopy_parabolaArc`: any two parabola arcs are joined
  by a smooth family of maps, whose ends move.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold.HalfPlane

/-- The plane path `t ↦ (c (x₁ - p) (q - x₁), x₁)` with `x₁ = p + (q - p) t`, along the parabola
`x₀ = c (x₁ - p) (q - x₁)` from `(0, p)` to `(0, q)`. -/
noncomputable def parabolaPath (p q c t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (c * ((q - p) * t) * ((q - p) * (1 - t))) • EuclideanSpace.single 0 1 +
    (p + (q - p) * t) • EuclideanSpace.single 1 1

/-- The first coordinate of the parabola path. -/
theorem parabolaPath_apply_zero (p q c t : ℝ) :
    parabolaPath p q c t 0 = c * ((q - p) * t) * ((q - p) * (1 - t)) := by
  simp [parabolaPath]

/-- The second coordinate of the parabola path. -/
theorem parabolaPath_apply_one (p q c t : ℝ) : parabolaPath p q c t 1 = p + (q - p) * t := by
  simp [parabolaPath]

/-- For `0 ≤ c` and parameters between `0` and `1` the parabola path stays in the closed
half-plane. -/
theorem parabolaPath_apply_zero_nonneg {p q c : ℝ} (hc : 0 ≤ c) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ parabolaPath p q c t 0 := fun t ht => by
  rw [parabolaPath_apply_zero]
  have e : c * ((q - p) * t) * ((q - p) * (1 - t)) = c * ((q - p) ^ 2 * (t * (1 - t))) := by ring
  rw [e]
  exact mul_nonneg hc (mul_nonneg (sq_nonneg _) (mul_nonneg ht.1 (sub_nonneg.2 ht.2)))

/-- The parabola paths depend smoothly on the pair of the coefficient `c` and the parameter. -/
theorem contDiff_parabolaPath_prod (p q : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => parabolaPath p q z.1 z.2 :=
  (((contDiff_fst.mul (contDiff_const.mul contDiff_snd)).mul
    (contDiff_const.mul (contDiff_const.sub contDiff_snd))).smul contDiff_const).add
      ((contDiff_const.add (contDiff_const.mul contDiff_snd)).smul contDiff_const)

/-- Every parabola path is smooth. -/
theorem contDiff_parabolaPath (p q c : ℝ) : ContDiff ℝ ∞ (parabolaPath p q c) :=
  (contDiff_parabolaPath_prod p q).comp (contDiff_const.prodMk contDiff_id)

/-- The velocity of a parabola path. -/
theorem hasDerivAt_parabolaPath (p q c t : ℝ) :
    HasDerivAt (parabolaPath p q c)
      ((c * (q - p) ^ 2 * (1 - 2 * t)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (q - p) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (q - p) * t) (q - p) t := by
    simpa using (hasDerivAt_id t).const_mul (q - p)
  have h2 : HasDerivAt (fun t : ℝ => (q - p) * (1 - t)) (-(q - p)) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).const_mul (q - p)
  have h0 : HasDerivAt (fun t : ℝ => c * ((q - p) * t) * ((q - p) * (1 - t)))
      (c * (q - p) ^ 2 * (1 - 2 * t)) t := by
    exact ((h1.const_mul c).mul h2).congr_deriv (by ring)
  have h4 : HasDerivAt (fun t : ℝ => p + (q - p) * t) (q - p) t := by
    simpa using h1.const_add p
  exact (h0.smul_const _).add (h4.smul_const _)

/-- The first coordinate of the velocity of a parabola path. -/
theorem deriv_parabolaPath_apply_zero (p q c t : ℝ) :
    deriv (parabolaPath p q c) t 0 = c * (q - p) ^ 2 * (1 - 2 * t) := by
  rw [(hasDerivAt_parabolaPath p q c t).deriv]
  simp

/-- The second coordinate of the velocity of a parabola path. -/
theorem deriv_parabolaPath_apply_one (p q c t : ℝ) : deriv (parabolaPath p q c) t 1 = q - p := by
  rw [(hasDerivAt_parabolaPath p q c t).deriv]
  simp

/-- For `p ≠ q` the velocity of a parabola path is never zero. -/
theorem deriv_parabolaPath_ne_zero {p q : ℝ} (hpq : p ≠ q) (c t : ℝ) :
    deriv (parabolaPath p q c) t ≠ 0 := fun h => by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [deriv_parabolaPath_apply_one, PiLp.zero_apply] at h1
  exact hpq (by linarith)

/-- The arc of the parabola `x₀ = c (x₁ - p) (q - x₁)`, `0 ≤ c`, in the closed half-plane, from
the point `(0, p)` to the point `(0, q)` of the boundary line. -/
noncomputable def parabolaArc (p q c : ℝ) (hc : 0 ≤ c) : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  arc (parabolaPath p q c) (parabolaPath_apply_zero_nonneg hc)

/-- The first coordinate of a point of a parabola arc. -/
theorem val_parabolaArc_zero (p q c : ℝ) (hc : 0 ≤ c) (t : Icc (0 : ℝ) 1) :
    (parabolaArc p q c hc t).val 0 = c * ((q - p) * t) * ((q - p) * (1 - t)) :=
  parabolaPath_apply_zero p q c t

/-- The second coordinate of a point of a parabola arc. -/
theorem val_parabolaArc_one (p q c : ℝ) (hc : 0 ≤ c) (t : Icc (0 : ℝ) 1) :
    (parabolaArc p q c hc t).val 1 = p + (q - p) * t :=
  parabolaPath_apply_one p q c t

/-- A parabola arc starts at the point `(0, p)`. -/
theorem parabolaArc_zero (p q c : ℝ) (hc : 0 ≤ c) : parabolaArc p q c hc 0 = linePoint p :=
  eq_of_val_eq (by rw [val_parabolaArc_zero, val_linePoint_zero]; simp)
    (by rw [val_parabolaArc_one, val_linePoint_one]; simp)

/-- A parabola arc ends at the point `(0, q)`. -/
theorem parabolaArc_one (p q c : ℝ) (hc : 0 ≤ c) : parabolaArc p q c hc 1 = linePoint q :=
  eq_of_val_eq (by rw [val_parabolaArc_zero, val_linePoint_zero]; simp)
    (by rw [val_parabolaArc_one, val_linePoint_one]; simp)

/-- A parabola arc is a smooth map of the interval into the half-plane. -/
theorem contMDiff_parabolaArc (p q c : ℝ) (hc : 0 ≤ c) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (parabolaArc p q c hc) :=
  contMDiff_arc _ (contDiff_parabolaPath p q c)

/-- For `p ≠ q` the differential of a parabola arc is injective at every point, end points
included. -/
theorem injective_mfderiv_parabolaArc {p q : ℝ} (hpq : p ≠ q) (c : ℝ) (hc : 0 ≤ c)
    (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (parabolaArc p q c hc) t) :=
  injective_mfderiv_arc _ (contDiff_parabolaPath p q c) t (deriv_parabolaPath_ne_zero hpq c t)

/-- For `p ≠ q` a parabola arc is injective. -/
theorem injective_parabolaArc {p q : ℝ} (hpq : p ≠ q) (c : ℝ) (hc : 0 ≤ c) :
    Function.Injective (parabolaArc p q c hc) := fun s t h => by
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h
  simp only [val_parabolaArc_one] at h1
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hpq.symm) (by linarith))

/-- For `p ≠ q` and `0 < c` the points of a parabola arc other than its two ends are not on the
boundary line. -/
theorem val_parabolaArc_zero_pos {p q c : ℝ} (hpq : p ≠ q) (hc : 0 < c) (t : Icc (0 : ℝ) 1)
    (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) : 0 < (parabolaArc p q c hc.le t).val 0 := by
  rw [val_parabolaArc_zero]
  have e : c * ((q - p) * t) * ((q - p) * (1 - (t : ℝ))) =
      c * ((q - p) ^ 2 * ((t : ℝ) * (1 - t))) := by ring
  rw [e]
  have h2 : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  have h3 : (0 : ℝ) < 1 - t := by linarith
  positivity

/-- Two parabola arcs with the same two ends and different coefficients meet only at their ends,
at equal parameters. -/
theorem parabolaArc_eq_parabolaArc {p q c c' : ℝ} (hpq : p ≠ q) (hcc : c ≠ c') (hc : 0 ≤ c)
    (hc' : 0 ≤ c') {s t : Icc (0 : ℝ) 1} (h : parabolaArc p q c hc s = parabolaArc p q c' hc' t) :
    s = t ∧ (s = 0 ∨ s = 1) := by
  have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 0) h
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h
  simp only [val_parabolaArc_zero, val_parabolaArc_one] at h0 h1
  have hqp : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  have hst : (s : ℝ) = t := mul_left_cancel₀ hqp (by linarith)
  rw [← hst] at h0
  have h2 : (c - c') * ((q - p) ^ 2 * ((s : ℝ) * (1 - s))) = 0 := by linear_combination h0
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3) hcc
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h4) hqp
    · rcases mul_eq_zero.1 h4 with h5 | h5
      · exact ⟨Subtype.ext hst, Or.inl (Subtype.ext h5)⟩
      · exact ⟨Subtype.ext hst, Or.inr (Subtype.ext (by simp only [Icc.coe_one]; linarith))⟩

/-- The differential of an arc along a smooth plane path takes its values on the line spanned by
the velocity of the path: the image of a tangent vector of the interval is a multiple of the
velocity. -/
theorem exists_mfderiv_arc_eq_smul {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ t 0) (hsm : ContDiff ℝ ∞ γ) (t : Icc (0 : ℝ) 1)
    (v : TangentSpace (𝓡∂ 1) t) :
    ∃ k : ℝ, (mfderiv (𝓡∂ 1) (𝓡∂ 2) (arc γ hγ) t v : EuclideanSpace ℝ (Fin 2)) =
      k • deriv γ t := by
  have hf : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 2) (arc γ hγ) t :=
    (contMDiff_arc hγ hsm t).mdifferentiableAt (by simp)
  have hI : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (arc γ hγ t) :=
    (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2)).mdifferentiableAt
  have hcomp : mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 2) ∘ arc γ hγ) t =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (arc γ hγ t)).comp
        (mfderiv (𝓡∂ 1) (𝓡∂ 2) (arc γ hγ) t) :=
    mfderiv_comp t hI hf
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := 1) t).mdifferentiableAt one_ne_zero
  have hγd : DifferentiableAt ℝ γ t := (hsm.differentiable (by simp)).differentiableAt
  have hcomp2 : mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ ∘ Subtype.val) t =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ (t : ℝ)).comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t) :=
    mfderiv_comp t hγd.mdifferentiableAt hval
  have hfun : ((𝓡∂ 2) ∘ arc γ hγ) = γ ∘ Subtype.val := rfl
  rw [hfun, hcomp2, (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2)).mfderiv, mfderiv_eq_fderiv]
    at hcomp
  set k : ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t v with hk
  have h1 := congrArg (fun L : TangentSpace (𝓡∂ 1) t →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) hcomp
  have h2 : fderiv ℝ γ (t : ℝ) k = k • deriv γ (t : ℝ) := fderiv_eq_smul_deriv _
  exact ⟨k, h1.symm.trans h2⟩

/-- Two arcs along smooth plane paths whose velocities at the parameters `s` and `t` are
linearly independent have tangent lines there which meet only in the zero vector. -/
theorem range_mfderiv_arc_inf_eq_bot {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ t 0) (hsm : ContDiff ℝ ∞ γ)
    (hγ' : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ' t 0) (hsm' : ContDiff ℝ ∞ γ') (s t : Icc (0 : ℝ) 1)
    (hdet : deriv γ s 0 * deriv γ' t 1 - deriv γ s 1 * deriv γ' t 0 ≠ 0) :
    (LinearMap.range (mfderiv (𝓡∂ 1) (𝓡∂ 2) (arc γ hγ) s).toLinearMap :
        Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ⊓
      (LinearMap.range (mfderiv (𝓡∂ 1) (𝓡∂ 2) (arc γ' hγ') t).toLinearMap :
        Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
  obtain ⟨k, hk⟩ := exists_mfderiv_arc_eq_smul hγ hsm s v
  obtain ⟨k', hk'⟩ := exists_mfderiv_arc_eq_smul hγ' hsm' t w
  have e : k • deriv γ s = k' • deriv γ' t := hk.symm.trans (hv.trans (hw.symm.trans hk'))
  have e0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) e
  have e1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) e
  simp only [PiLp.smul_apply, smul_eq_mul] at e0 e1
  have hk0 : k * (deriv γ s 0 * deriv γ' t 1 - deriv γ s 1 * deriv γ' t 0) = 0 := by
    linear_combination deriv γ' t 1 * e0 - deriv γ' t 0 * e1
  have hk1 : k = 0 := (mul_eq_zero.1 hk0).resolve_right hdet
  rw [← hv]
  exact hk.trans (by rw [hk1, zero_smul])

/-- The arc of the parabola `x₀ = (x₁ + 1/2) (2 - x₁)` from `(0, -1/2)` to `(0, 2)`. -/
noncomputable def highParabola : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  parabolaArc (-1 / 2) 2 1 zero_le_one

/-- The arc of the parabola `x₀ = (x₁ + 3) (1/3 - x₁)` from `(0, -3)` to `(0, 1/3)`. Its ends and
the ends of `highParabola` alternate along the boundary line, and the two arcs cross once, at
the point `(1, 0)`. -/
noncomputable def lowParabola : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  parabolaArc (-3) (1 / 3) 1 zero_le_one

/-- The arc of the parabola `x₀ = (x₁ + 3) (-1/2 - x₁)` from `(0, -3)` to `(0, -1/2)`. It ends
where `highParabola` starts and has no other point in common with it. -/
noncomputable def sideParabola : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  parabolaArc (-3) (-1 / 2) 1 zero_le_one

/-- The arc of the parabola `x₀ = (x₁ + 1/2) (1/3 - x₁)` from `(0, -1/2)` to `(0, 1/3)`. -/
noncomputable def innerParabola : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  parabolaArc (-1 / 2) (1 / 3) 1 zero_le_one

/-- The arc of the parabola `x₀ = c (x₁ + 3) (2 - x₁)`, `0 ≤ c`, from `(0, -3)` to `(0, 2)`. The
ends of `innerParabola` lie between its ends on the boundary line. For `c = 1/36` it crosses
`innerParabola`, and for `c = 1` it does not meet `innerParabola`. -/
noncomputable def wideParabola (c : ℝ) (hc : 0 ≤ c) : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  parabolaArc (-3) 2 c hc

/-- The points of `linkedPoints` are on the boundary line. -/
theorem val_zero_of_mem_linkedPoints {m : EuclideanHalfSpace 2} (hm : m ∈ linkedPoints) :
    m.val 0 = 0 := by
  rcases hm with rfl | rfl | rfl | rfl <;> exact val_linePoint_zero _

/-- The arcs `highParabola` and `lowParabola` meet exactly at the parameters `1/5` and `9/10`,
where both pass through the point `(1, 0)`. -/
theorem highParabola_eq_lowParabola_iff (s t : Icc (0 : ℝ) 1) :
    highParabola s = lowParabola t ↔ (s : ℝ) = 1 / 5 ∧ (t : ℝ) = 9 / 10 := by
  constructor
  · intro h
    have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 0) h
    have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h
    simp only [highParabola, lowParabola, val_parabolaArc_zero, val_parabolaArc_one] at h0 h1
    have hs : (s : ℝ) = -1 + 4 / 3 * t := by linarith
    rw [hs] at h0
    have ht : (t : ℝ) = 9 / 10 := by linear_combination (9 / 125 : ℝ) * h0
    exact ⟨by rw [hs, ht]; norm_num, ht⟩
  · rintro ⟨hs, ht⟩
    refine eq_of_val_eq ?_ ?_
    · simp only [highParabola, lowParabola, val_parabolaArc_zero, hs, ht]
      norm_num
    · simp only [highParabola, lowParabola, val_parabolaArc_one, hs, ht]
      norm_num

/-- At their common point the tangent lines of `highParabola` and `lowParabola` meet only in the
zero vector. -/
theorem range_mfderiv_highParabola_inf_eq_bot {s t : Icc (0 : ℝ) 1} (hs : (s : ℝ) = 1 / 5)
    (ht : (t : ℝ) = 9 / 10) :
    (LinearMap.range (mfderiv (𝓡∂ 1) (𝓡∂ 2) highParabola s).toLinearMap :
        Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ⊓
      (LinearMap.range (mfderiv (𝓡∂ 1) (𝓡∂ 2) lowParabola t).toLinearMap :
        Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = ⊥ := by
  refine range_mfderiv_arc_inf_eq_bot (parabolaPath_apply_zero_nonneg zero_le_one)
    (contDiff_parabolaPath _ _ _) (parabolaPath_apply_zero_nonneg zero_le_one)
    (contDiff_parabolaPath _ _ _) s t ?_
  rw [deriv_parabolaPath_apply_zero, deriv_parabolaPath_apply_one, deriv_parabolaPath_apply_zero,
    deriv_parabolaPath_apply_one, hs, ht]
  norm_num

/-- The arc `innerParabola` does not meet the arc `wideParabola 1`. -/
theorem innerParabola_ne_wideParabola (s t : Icc (0 : ℝ) 1) :
    innerParabola s ≠ wideParabola 1 zero_le_one t := fun h => by
  have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 0) h
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h
  simp only [innerParabola, wideParabola, val_parabolaArc_zero, val_parabolaArc_one] at h0 h1
  have ht : (t : ℝ) = 1 / 2 + 1 / 6 * s := by linarith
  rw [ht] at h0
  have hs : (s : ℝ) = 9 := by linear_combination (36 / 25 : ℝ) * h0
  linarith [s.2.2]

/-- The arc `innerParabola` meets the arc `wideParabola (1/36)` at the point `(1/6, 0)`. -/
theorem innerParabola_eq_wideParabola :
    innerParabola ⟨3 / 5, by norm_num, by norm_num⟩ =
      wideParabola (1 / 36) (by norm_num) ⟨3 / 5, by norm_num, by norm_num⟩ := by
  refine eq_of_val_eq ?_ ?_
  · simp only [innerParabola, wideParabola, val_parabolaArc_zero]
    norm_num
  · simp only [innerParabola, wideParabola, val_parabolaArc_one]
    norm_num

/-- The point of `innerParabola` at the parameter `3/5` is not on the boundary line. -/
theorem val_innerParabola_zero :
    (innerParabola ⟨3 / 5, by norm_num, by norm_num⟩).val 0 = 1 / 6 := by
  simp only [innerParabola, val_parabolaArc_zero]
  norm_num

/-- The arcs `sideParabola` and `highParabola` meet only where the first ends and the second
starts. -/
theorem sideParabola_eq_highParabola_iff (s t : Icc (0 : ℝ) 1) :
    sideParabola s = highParabola t ↔ s = 1 ∧ t = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h
    simp only [sideParabola, highParabola, val_parabolaArc_one] at h1
    have hs := s.2.2
    have ht := t.2.1
    exact ⟨Subtype.ext (by simp only [Icc.coe_one]; linarith),
      Subtype.ext (by simp only [Icc.coe_zero]; linarith)⟩
  · rintro ⟨rfl, rfl⟩
    rw [sideParabola, highParabola, parabolaArc_one, parabolaArc_zero]

end Manifold.HalfPlane

namespace Skein.PointedSurface

open Manifold Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

variable {S : PointedSurface (EuclideanHalfSpace 2)}

/-- In the closed half-plane with marked points on the boundary line, the parabola arc from a
marked point `(0, p)` to another marked point `(0, q)` with coefficient `0 < c` is a `P`-arc. -/
theorem isPLink_parabolaArc (hS : ∀ m ∈ S.marked, m.val 0 = 0) {p q c : ℝ} (hpq : p ≠ q)
    (hc : 0 < c) (hp : linePoint p ∈ S.marked) (hq : linePoint q ∈ S.marked) :
    S.IsPLink (𝓡∂ 1) (parabolaArc p q c hc.le) := by
  refine ⟨by simp, contMDiff_parabolaArc p q c hc.le, injective_mfderiv_parabolaArc hpq c hc.le,
    ((contMDiff_parabolaArc p q c hc.le).continuous.isClosedEmbedding
      (injective_parabolaArc hpq c hc.le)).isEmbedding.comp Topology.IsEmbedding.subtypeVal,
    fun t ht hm => ?_, fun t ht => ?_⟩
  · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
    exact (val_parabolaArc_zero_pos hpq hc t h0 h1).ne' (hS _ hm)
  · rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
    · rw [show t = 0 from Subtype.ext ht, parabolaArc_zero]
      exact hp
    · rw [show t = 1 from Subtype.ext ht, parabolaArc_one]
      exact hq

/-- In the closed half-plane with marked points on the boundary line, two parabola arcs between
the same two marked points, with positive coefficients, are joined by a smooth one-parameter
family of `P`-arcs: the coefficient moves from the one to the other. -/
theorem exists_isotopy_parabolaArc (hS : ∀ m ∈ S.marked, m.val 0 = 0) {p q c₀ c₁ : ℝ}
    (hpq : p ≠ q) (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hp : linePoint p ∈ S.marked)
    (hq : linePoint q ∈ S.marked) :
    ∃ h : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → EuclideanHalfSpace 2,
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ h ∧ (∀ s, S.IsPLink (𝓡∂ 1) fun t => h (s, t)) ∧
      (∀ t, h (0, t) = parabolaArc p q c₀ h₀.le t) ∧
      ∀ t, h (1, t) = parabolaArc p q c₁ h₁.le t := by
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < c₀ + s * (c₁ - c₀) := fun s hs => by
    have e : c₀ + s * (c₁ - c₀) = (1 - s) * c₀ + s * c₁ := by ring
    rw [e]
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · have := mul_nonneg (sub_nonneg.2 hs.2) h₀.le
      have := mul_pos h0 h₁
      linarith
  have hΓ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ parabolaPath p q (c₀ + s * (c₁ - c₀)) t 0 := fun s hs =>
    parabolaPath_apply_zero_nonneg (hpos s hs).le
  have hsm : ContDiff ℝ ∞ fun z : ℝ × ℝ => parabolaPath p q (c₀ + z.1 * (c₁ - c₀)) z.2 :=
    (contDiff_parabolaPath_prod p q).comp
      ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
  refine ⟨fun z => arc (parabolaPath p q (c₀ + z.1 * (c₁ - c₀))) (hΓ z.1 z.1.2) z.2,
    contMDiff_arcFamily hΓ hsm, fun s => isPLink_parabolaArc hS hpq (hpos s s.2) hp hq,
    fun t => ?_, fun t => ?_⟩
  · refine Subtype.ext ?_
    change parabolaPath p q (c₀ + (0 : ℝ) * (c₁ - c₀)) t = parabolaPath p q c₀ t
    rw [zero_mul, add_zero]
  · refine Subtype.ext ?_
    change parabolaPath p q (c₀ + (1 : ℝ) * (c₁ - c₀)) t = parabolaPath p q c₁ t
    rw [one_mul, add_sub_cancel]

/-- Any two parabola arcs of the closed half-plane are joined by a smooth one-parameter family of
maps of the interval into the half-plane, the straight-line homotopy. The maps of the family need
not be `P`-arcs: their ends move. -/
theorem exists_homotopy_parabolaArc (p q c : ℝ) (hc : 0 ≤ c) (p' q' c' : ℝ) (hc' : 0 ≤ c') :
    ∃ h : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → EuclideanHalfSpace 2,
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ h ∧ (∀ t, h (0, t) = parabolaArc p q c hc t) ∧
      ∀ t, h (1, t) = parabolaArc p' q' c' hc' t := by
  have hΓ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ ((1 - s) • parabolaPath p q c t + s • parabolaPath p' q' c' t) 0 := fun s hs t ht => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (parabolaPath_apply_zero_nonneg hc t ht))
      (mul_nonneg hs.1 (parabolaPath_apply_zero_nonneg hc' t ht))
  have hsm : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      (1 - z.1) • parabolaPath p q c z.2 + z.1 • parabolaPath p' q' c' z.2 :=
    ((contDiff_const.sub contDiff_fst).smul ((contDiff_parabolaPath p q c).comp contDiff_snd)).add
      (contDiff_fst.smul ((contDiff_parabolaPath p' q' c').comp contDiff_snd))
  refine ⟨fun z => arc (fun t => (1 - (z.1 : ℝ)) • parabolaPath p q c t +
      (z.1 : ℝ) • parabolaPath p' q' c' t) (hΓ z.1 z.1.2) z.2,
    contMDiff_arcFamily hΓ hsm, fun t => ?_, fun t => ?_⟩
  · refine Subtype.ext ?_
    change (1 - (0 : ℝ)) • parabolaPath p q c t + (0 : ℝ) • parabolaPath p' q' c' t =
      parabolaPath p q c t
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · refine Subtype.ext ?_
    change (1 - (1 : ℝ)) • parabolaPath p q c t + (1 : ℝ) • parabolaPath p' q' c' t =
      parabolaPath p' q' c' t
    rw [sub_self, zero_smul, one_smul, zero_add]

end Skein.PointedSurface
