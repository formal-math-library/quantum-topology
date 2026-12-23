/-
The double cover of the 4-ball branched along a flat disc.
-/
import Canon.Manifold.BranchedDoubleCoverBall
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The double cover of the 4-ball branched along a flat disc

Write a point of `ℝ⁴` as `(w, z)` with `w = (y₀, y₁)` and `z = y₂ + i y₃`.  The map
`(w, z) ↦ (√(1 + |z|²) w, z²)` carries the closed unit ball onto itself and is two to one away
from the disc `z = 0`.

## Main definitions and results

* `Manifold.FlatDiscCover.proj`: the map of `ℝ⁴`.
* `Manifold.FlatDiscCover.disc`: the flat disc `z = 0` in the closed ball.
* `Manifold.FlatDiscCover.isEvenlyCovered`, `Manifold.FlatDiscCover.preservesAt`,
  `Manifold.FlatDiscCover.exists_charts`: the parts of the assertion that the map of the closed
  ball is the double cover branched along the disc.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module

noncomputable section

namespace Manifold.FlatDiscCover

/-- The factor `√(1 + |z|²)`. -/
def factor (y : EuclideanSpace ℝ (Fin 4)) : ℝ := Real.sqrt (1 + (y 2 ^ 2 + y 3 ^ 2))

/-- The map `(w, z) ↦ (√(1 + |z|²) w, z²)` of `ℝ⁴`. -/
def proj (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[factor y * y 0, factor y * y 1, y 2 ^ 2 - y 3 ^ 2, 2 * y 2 * y 3]

/-- The map of the closed ball. -/
def cover (q : ClosedBall 4) : EuclideanSpace ℝ (Fin 4) := proj q.val

/-- The flat disc `z = 0` of the closed ball. -/
def disc : Set (EuclideanSpace ℝ (Fin 4)) := {y | ‖y‖ ≤ 1 ∧ y 2 = 0 ∧ y 3 = 0}

theorem factor_pos (y : EuclideanSpace ℝ (Fin 4)) : 0 < factor y :=
  Real.sqrt_pos.2 (by positivity)

theorem factor_sq (y : EuclideanSpace ℝ (Fin 4)) : factor y ^ 2 = 1 + (y 2 ^ 2 + y 3 ^ 2) :=
  Real.sq_sqrt (by positivity)

theorem contDiff_coord (i : Fin 4) : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y i :=
  contDiff_piLp_apply 2

theorem contDiff_factor : ContDiff ℝ ∞ factor :=
  ContDiff.sqrt (contDiff_const.add (((contDiff_coord 2).pow 2).add ((contDiff_coord 3).pow 2)))
    fun y => ne_of_gt (by positivity)

theorem contDiff_of_coord {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (h : ∀ i, ContDiff ℝ ∞ fun y => f y i) : ContDiff ℝ ∞ f :=
  contDiff_piLp' 2 h

theorem contDiff_proj : ContDiff ℝ ∞ proj := by
  refine contDiff_of_coord fun i => ?_
  fin_cases i
  · simpa [proj] using contDiff_factor.mul (contDiff_coord 0)
  · simpa [proj] using contDiff_factor.mul (contDiff_coord 1)
  · simpa [proj] using ((contDiff_coord 2).pow 2).sub ((contDiff_coord 3).pow 2)
  · simpa [proj] using (contDiff_const.mul (contDiff_coord 2)).mul (contDiff_coord 3)

theorem norm_sq_eq (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp

theorem one_sub_norm_proj_sq (y : EuclideanSpace ℝ (Fin 4)) :
    1 - ‖proj y‖ ^ 2 = factor y ^ 2 * (1 - ‖y‖ ^ 2) := by
  rw [norm_sq_eq, norm_sq_eq]
  simp only [proj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, PiLp.toLp_apply]
  have h := factor_sq y
  linear_combination (1 - y 2 ^ 2 - y 3 ^ 2) * h * (-1 : ℝ)

theorem norm_proj_le_one_iff (y : EuclideanSpace ℝ (Fin 4)) : ‖proj y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := by
  have h := one_sub_norm_proj_sq y
  have hp := pow_pos (factor_pos y) 2
  constructor <;> intro h1
  · have h2 : 0 ≤ 1 - ‖proj y‖ ^ 2 := by nlinarith [norm_nonneg (proj y)]
    rw [h] at h2
    nlinarith [nonneg_of_mul_nonneg_right h2 hp, norm_nonneg y]
  · have h2 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    nlinarith [mul_nonneg hp.le h2, norm_nonneg (proj y)]

theorem norm_proj_eq_one_iff (y : EuclideanSpace ℝ (Fin 4)) : ‖proj y‖ = 1 ↔ ‖y‖ = 1 := by
  have h := one_sub_norm_proj_sq y
  have hp := pow_pos (factor_pos y) 2
  constructor <;> intro h1
  · rw [h1] at h
    have h2 : 1 - ‖y‖ ^ 2 = 0 := (mul_eq_zero.1 (by linarith : factor y ^ 2 * (1 - ‖y‖ ^ 2) = 0)
      ).resolve_left hp.ne'
    nlinarith [norm_nonneg y]
  · rw [h1] at h
    nlinarith [norm_nonneg (proj y)]

theorem proj_two_three_eq_zero_iff (y : EuclideanSpace ℝ (Fin 4)) :
    proj y 2 = 0 ∧ proj y 3 = 0 ↔ y 2 = 0 ∧ y 3 = 0 := by
  simp only [proj, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    PiLp.toLp_apply]
  constructor
  · rintro ⟨h1, h2⟩
    rcases mul_eq_zero.1 h2 with h | h
    · have h' : y 2 = 0 := by linarith
      exact ⟨h', by nlinarith⟩
    · exact ⟨by nlinarith, h⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- The factor of a point with the square of whose `z` coordinate is `ζ`. -/
theorem factor_eq_of_proj {y x : EuclideanSpace ℝ (Fin 4)} (h : proj y = x) :
    factor y = Real.sqrt (1 + Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) := by
  subst h
  have h1 : proj y 2 ^ 2 + proj y 3 ^ 2 = (y 2 ^ 2 + y 3 ^ 2) ^ 2 := by
    simp only [proj, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, PiLp.toLp_apply]
    ring
  rw [h1, Real.sqrt_sq (by positivity), factor]

theorem ext_four {a b : EuclideanSpace ℝ (Fin 4)} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h2 : a 2 = b 2) (h3 : a 3 = b 3) : a = b := by
  ext i
  fin_cases i <;> assumption

/-- Two points with the same image differ at most by the sign of `z`. -/
theorem eq_or_eq_of_proj_eq {a b : EuclideanSpace ℝ (Fin 4)} (h : proj a = proj b) :
    a = b ∨ a = !₂[b 0, b 1, -b 2, -b 3] := by
  have hf : factor a = factor b := by rw [factor_eq_of_proj h, factor_eq_of_proj rfl]
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp only [proj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, PiLp.toLp_apply, hf] at h0 h1 h2 h3
  have e0 := mul_left_cancel₀ (factor_pos b).ne' h0
  have e1 := mul_left_cancel₀ (factor_pos b).ne' h1
  have hc : (⟨a 2, a 3⟩ : ℂ) ^ 2 = (⟨b 2, b 3⟩ : ℂ) ^ 2 := by
    apply Complex.ext <;> simp [sq] <;> nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc with hz | hz
  · have := congrArg Complex.re hz
    have := congrArg Complex.im hz
    exact Or.inl (ext_four e0 e1 (by simp_all) (by simp_all))
  · have := congrArg Complex.re hz
    have := congrArg Complex.im hz
    refine Or.inr (ext_four ?_ ?_ ?_ ?_) <;> simp_all

/-- The image of the closed ball is the closed ball. -/
theorem range_cover : range cover = closedBall 0 1 := by
  ext x
  rw [mem_closedBall_zero_iff]
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨q, rfl⟩
    exact (norm_proj_le_one_iff _).2 q.norm_val_le
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (⟨x 2, x 3⟩ : ℂ)
    have h2 := congrArg Complex.re hc
    have h3 := congrArg Complex.im hc
    simp at h2 h3
    let r := Real.sqrt (1 + (c.re ^ 2 + c.im ^ 2))
    have hr : r ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    let y : EuclideanSpace ℝ (Fin 4) := !₂[x 0 / r, x 1 / r, c.re, c.im]
    have hy : proj y = x := by
      have hfy : factor y = r := by simp [factor, y, r]
      refine ext_four ?_ ?_ ?_ ?_ <;> simp [proj, hfy] <;> simp [y] <;> (try field_simp) <;>
        nlinarith
    refine ⟨ClosedBall.mk y ((norm_proj_le_one_iff y).1 (hy ▸ hx)), ?_⟩
    exact hy

theorem continuous_cover : Continuous cover :=
  contDiff_proj.continuous.comp ClosedBall.continuous_val

theorem contMDiff_cover : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ cover :=
  contDiff_proj.contMDiff.comp ClosedBall.contMDiff_val

theorem preimage_sphere : cover ⁻¹' sphere 0 1 = (𝓡∂ 4).boundary (ClosedBall 4) := by
  rw [ClosedBall.boundary_eq]
  ext q
  simp [cover, norm_proj_eq_one_iff]

/-- The Jacobian determinant of the map. -/
theorem det_fderiv_proj (y : EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun j => fderiv ℝ proj y (EuclideanSpace.single j (1 : ℝ))) =
      4 * factor y ^ 2 * (y 2 ^ 2 + y 3 ^ 2) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![factor y, 0, y 0 * y 2 / factor y, y 0 * y 3 / factor y;
      0, factor y, y 1 * y 2 / factor y, y 1 * y 3 / factor y;
      0, 0, 2 * y 2, -(2 * y 3);
      0, 0, 2 * y 3, 2 * y 2]
  have hM : ∀ i j, fderiv ℝ proj y (EuclideanSpace.single j (1 : ℝ)) i = M i j := by
    intro i j
    have hd : DifferentiableAt ℝ proj y := (contDiff_proj.differentiable (by simp)).differentiableAt
    have hline : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add y
    have hcomp := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp
      y hd.hasFDerivAt
    have hl := hcomp.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hf : 1 + (y 2 ^ 2 + y 3 ^ 2) ≠ 0 := ne_of_gt (by positivity)
    have hexp : HasDerivAt (fun t : ℝ => proj (y + t • EuclideanSpace.single j (1 : ℝ)) i)
        (M i j) 0 := by
      have hid := hasDerivAt_id (0 : ℝ)
      have ha : ∀ k : Fin 4, HasDerivAt
          (fun t : ℝ => y k + t * (if k = j then 1 else 0)) (if k = j then 1 else 0) 0 := by
        intro k
        simpa using (hid.mul_const (if k = j then (1 : ℝ) else 0)).const_add (y k)
      have hfac := (((ha 2).pow 2).add ((ha 3).pow 2)).const_add 1 |>.sqrt (by simpa using hf)
      have h0 := hfac.mul (ha 0)
      have h1 := hfac.mul (ha 1)
      have h2 := ((ha 2).pow 2).sub ((ha 3).pow 2)
      have h3 := ((ha 2).const_mul 2).mul (ha 3)
      fin_cases i
      · refine (h0.congr_of_eventuallyEq (.of_eq (funext fun t => ?_))).congr_deriv ?_
        · simp [proj, factor, PiLp.single_apply]
        · fin_cases j <;> simp [M, factor] <;> field_simp
      · refine (h1.congr_of_eventuallyEq (.of_eq (funext fun t => ?_))).congr_deriv ?_
        · simp [proj, factor, PiLp.single_apply]
        · fin_cases j <;> simp [M, factor] <;> field_simp
      · refine (h2.congr_of_eventuallyEq (.of_eq (funext fun t => ?_))).congr_deriv ?_
        · simp [proj, PiLp.single_apply]
        · fin_cases j <;> simp [M]
      · refine (h3.congr_of_eventuallyEq (.of_eq (funext fun t => ?_))).congr_deriv ?_
        · simp [proj, PiLp.single_apply]
        · fin_cases j <;> simp [M]
    exact hl.unique hexp
  rw [Basis.det_apply]
  have : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix
      (fun j => fderiv ℝ proj y (EuclideanSpace.single j (1 : ℝ))) = M := by
    ext i j
    simp [Basis.toMatrix_apply, hM]
  rw [this]
  simp [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem det_fderiv_proj_pos {y : EuclideanSpace ℝ (Fin 4)} (hy : ¬(y 2 = 0 ∧ y 3 = 0)) :
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun j => fderiv ℝ proj y (EuclideanSpace.single j (1 : ℝ))) := by
  rw [det_fderiv_proj]
  have hpos : 0 < y 2 ^ 2 + y 3 ^ 2 := by
    rcases not_and_or.1 hy with h | h <;> positivity
  have := pow_pos (factor_pos y) 2
  positivity

theorem notMem_disc {q : ClosedBall 4} (hq : cover q ∉ disc) :
    ¬(q.val 2 = 0 ∧ q.val 3 = 0) := fun h =>
  hq ⟨(norm_proj_le_one_iff _).2 q.norm_val_le, (proj_two_three_eq_zero_iff _).2 h⟩

/-- Away from the disc the map preserves orientation. -/
theorem preservesAt (q : ClosedBall 4) (hq : cover q ∉ disc) :
    (ClosedBall.orientation 4).PreservesAt (Orientation.euclidean 4) cover q :=
  (Orientation.euclidean_preservesAt_iff_det_pos.2 (det_fderiv_proj_pos (notMem_disc hq))).comp
    (ClosedBall.preserves_val q)
    ((contDiff_proj.differentiable (by simp)).differentiableAt.mdifferentiableAt)
    ((ClosedBall.contMDiff_val q).mdifferentiableAt (by simp))

/-- Away from the disc the ball is evenly covered by two sheets. -/
theorem isEvenlyCovered (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 4)) ∉ disc) :
    IsEvenlyCovered ((closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).restrictPreimage cover) x
      (Fin 2) := by
  have hball : ∀ q : ClosedBall 4, q ∈ cover ⁻¹' closedBall 0 1 := fun q =>
    mem_closedBall_zero_iff.2 ((norm_proj_le_one_iff _).2 q.norm_val_le)
  have : CompactSpace (cover ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1
      ((isClosed_closedBall.preimage continuous_cover).isCompact)
  have hxz : ¬(x.1 2 = 0 ∧ x.1 3 = 0) := fun h => hx ⟨mem_closedBall_zero_iff.1 x.2, h⟩
  have hc : Continuous ((closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).restrictPreimage cover) :=
    continuous_cover.restrictPreimage
  have hloc := IsEvenlyCovered.of_openPartialHomeomorph (x := x) hc ?_
  swap
  · intro e he
    have hev : proj e.1.val = x.1 := congrArg Subtype.val (mem_singleton_iff.1 he)
    have hz : ¬(e.1.val 2 = 0 ∧ e.1.val 3 = 0) := fun h =>
      hxz (hev ▸ (proj_two_three_eq_zero_iff _).2 h)
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fderiv ℝ proj e.1.val
    have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
      by
      have h := det_fderiv_proj_pos hz
      have h' : (fun j => fderiv ℝ proj e.1.val (EuclideanSpace.single j (1 : ℝ))) =
          (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
        funext j
        simp [L]
      rw [h', Basis.det_comp, Basis.det_self, mul_one] at h
      exact h.ne'
    let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.2 hdet)).toContinuousLinearEquiv
    have hA : HasFDerivAt proj (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        e.1.val := by
      have hAL : (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) = L :=
        ContinuousLinearMap.ext fun v => LinearMap.equivOfIsUnitDet_apply _ v
      rw [hAL]
      exact (contDiff_proj.differentiable (by simp)).differentiableAt.hasFDerivAt
    let Φ := (contDiff_proj.contDiffAt (x := e.1.val)).toOpenPartialHomeomorph proj hA (by simp)
    have hΦ : ∀ p, Φ p = proj p := fun p => rfl
    have : Nonempty (cover ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨e⟩
    let back : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        cover ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v =>
      if h : ‖Φ.symm v.1‖ ≤ 1 then ⟨ClosedBall.mk (Φ.symm v.1) h, hball _⟩ else e
    have hback : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, v.1 ∈ Φ.target →
        (back v).1.val = Φ.symm v.1 := by
      intro v hv
      have h : ‖Φ.symm v.1‖ ≤ 1 := by
        rw [← norm_proj_le_one_iff, ← hΦ, Φ.right_inv hv]
        exact mem_closedBall_zero_iff.1 v.2
      simp [back, h]
    refine ⟨{
      toFun := (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).restrictPreimage cover
      invFun := back
      source := {p | p.1.val ∈ Φ.source}
      target := {v | v.1 ∈ Φ.target}
      map_source' := fun p hp => Φ.map_source hp
      map_target' := fun v hv => by
        change (back v).1.val ∈ Φ.source
        rw [hback v hv]
        exact Φ.map_target hv
      left_inv' := fun p hp => Subtype.ext <| ClosedBall.ext <| by
        rw [hback _ (Φ.map_source hp)]
        exact Φ.left_inv hp
      right_inv' := fun v hv => Subtype.ext <| by
        change proj (back v).1.val = v.1
        rw [hback v hv, ← hΦ, Φ.right_inv hv]
      open_source := Φ.open_source.preimage
        (ClosedBall.continuous_val.comp continuous_subtype_val)
      open_target := Φ.open_target.preimage continuous_subtype_val
      continuousOn_toFun := hc.continuousOn
      continuousOn_invFun := by
        have h1 : ContinuousOn (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
            (back v).1.val) {v | v.1 ∈ Φ.target} :=
          (Φ.continuousOn_symm.comp continuous_subtype_val.continuousOn fun v hv => hv).congr
            hback
        exact (Topology.IsInducing.subtypeVal.continuousOn_iff).2
          ((ClosedBall.isEmbedding_val.isInducing.continuousOn_iff).2 h1) }, ?_, rfl⟩
    exact (contDiff_proj.contDiffAt (x := e.1.val)).mem_toOpenPartialHomeomorph_source hA (by simp)
  obtain ⟨q₀, hq₀⟩ : (x : EuclideanSpace ℝ (Fin 4)) ∈ range cover := range_cover.symm ▸ x.2
  let flip : EuclideanSpace ℝ (Fin 4) := !₂[q₀.val 0, q₀.val 1, -q₀.val 2, -q₀.val 3]
  have hflip : proj flip = proj q₀.val := by
    have hf : factor flip = factor q₀.val := by simp [factor, flip]
    refine ext_four ?_ ?_ ?_ ?_ <;> simp [proj, hf] <;> simp [flip]
  let q₁ : ClosedBall 4 := ClosedBall.mk flip
    ((norm_proj_le_one_iff _).1 (hflip ▸ (norm_proj_le_one_iff _).2 q₀.norm_val_le))
  have hne : q₀.val ≠ flip := fun h => hxz (by
    rw [← hq₀]
    refine (proj_two_three_eq_zero_iff _).2 ⟨?_, ?_⟩
    · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
      simp [flip] at h2
      linarith
    · have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
      simp [flip] at h3
      linarith)
  let g : Fin 2 →
      ((closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).restrictPreimage cover) ⁻¹' {x} :=
    ![⟨⟨q₀, hball _⟩, Subtype.ext hq₀⟩, ⟨⟨q₁, hball _⟩, Subtype.ext (hflip.trans hq₀)⟩]
  have hg : Function.Bijective g := by
    refine ⟨fun i j h => ?_, fun p => ?_⟩
    · have h' := congrArg (fun r => r.1.1.val) h
      fin_cases i <;> fin_cases j <;> simp [g, q₁] at h' ⊢
      · exact hne h'
      · exact hne h'.symm
    · have hp : proj p.1.1.val = proj q₀.val :=
        (congrArg Subtype.val (mem_singleton_iff.1 p.2)).trans hq₀.symm
      rcases eq_or_eq_of_proj_eq hp with h | h
      · exact ⟨0, Subtype.ext (Subtype.ext (ClosedBall.ext h.symm))⟩
      · exact ⟨1, Subtype.ext (Subtype.ext (ClosedBall.ext h.symm))⟩
  have := hloc.1
  exact hloc.of_fiber_homeomorph (Equiv.toHomeomorphOfDiscrete (Equiv.ofBijective g hg)).symm

/-- A map into the closed ball is smooth on a set when the composite with the inclusion is. -/
theorem contMDiffOn_of_val {f : EuclideanHalfSpace 4 → ClosedBall 4}
    {s : Set (EuclideanHalfSpace 4)}
    (hf : ContMDiffOn (𝓡∂ 4) (𝓡 4) ∞ (fun p => (f p).val) s) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ f s := by
  intro p hp
  obtain ⟨U, hU⟩ : ∃ U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      U (f p).val ≠ ClosedBall.pole 4 := by
    by_cases h : (f p).val = ClosedBall.pole 4
    · exact ⟨LinearIsometryEquiv.neg ℝ, by simpa [h] using ClosedBall.neg_pole_ne_pole⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa using h⟩
  have hcont : ContinuousOn f s :=
    (ClosedBall.isEmbedding_val.isInducing.continuousOn_iff).2 hf.continuousOn
  rw [contMDiffWithinAt_iff_target_of_mem_maximalAtlas (ClosedBall.chart_mem_maximalAtlas U) hU]
  refine ⟨hcont p hp, ?_⟩
  have h1 : ContMDiffWithinAt (𝓡∂ 4) (𝓡 4) ∞
      ((fun v : EuclideanSpace ℝ (Fin 4) =>
        EuclideanGeometry.inversion (ClosedBall.pole 4) (Real.sqrt 2) (U v)) ∘
          fun r => (f r).val) s p := by
    have hinv : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) =>
        EuclideanGeometry.inversion (ClosedBall.pole 4) (Real.sqrt 2) (U v)) (f p).val :=
      ContDiffAt.inversion contDiffAt_const contDiffAt_const U.contDiff.contDiffAt hU
    exact ContDiffAt.comp_contMDiffWithinAt (f := fun r => (f r).val) hinv (hf p hp)
  refine h1.congr_of_eventuallyEq ?_ ?_
  · have hsrc : f ⁻¹' (ClosedBall.chart U).source ∈ 𝓝[s] p :=
      (hcont p hp).preimage_mem_nhdsWithin ((ClosedBall.chart U).open_source.mem_nhds hU)
    filter_upwards [hsrc] with r hr
    exact ClosedBall.val_chart_apply U hr
  · exact ClosedBall.val_chart_apply U (x := f p) hU

/-- From a chart of `ℝ⁴` in which the ball is the half-space and which leaves `z` unchanged, a
chart of the covering ball in which the map is the squaring of `z`. -/
theorem exists_lift
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)))
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφs : ContDiffOn ℝ ∞ φ.symm φ.target)
    (h2 : ∀ v ∈ φ.source, φ v 2 = v 2 ∧ φ v 3 = v 3)
    (hb : ∀ v ∈ φ.source, (‖v‖ ≤ 1 ↔ 0 ≤ φ v 0)) :
    φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ disc) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} ∧
      φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) ∧
      ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (ClosedBall 4),
        e.source = cover ⁻¹' φ.source ∧
        (e.extend (𝓡∂ 4)).target =
          IsBranchedDoubleCoverOfBall.normalSquare ⁻¹' φ.target ∩ {y | 0 ≤ y 0} ∧
        ∀ q ∈ e.source,
          φ (cover q) = IsBranchedDoubleCoverOfBall.normalSquare (e.extend (𝓡∂ 4) q) := by
  have hz : ∀ w ∈ φ.target, φ.symm w 2 = w 2 ∧ φ.symm w 3 = w 3 := fun w hw => by
    have h := h2 _ (φ.map_target hw)
    rw [φ.right_inv hw] at h
    exact ⟨h.1.symm, h.2.symm⟩
  have hbt : ∀ w ∈ φ.target, (‖φ.symm w‖ ≤ 1 ↔ 0 ≤ w 0) := fun w hw => by
    have h := hb _ (φ.map_target hw)
    rwa [φ.right_inv hw] at h
  refine ⟨?_, ?_, φ.mem_maximalAtlas_of_contMDiffOn hφ.contMDiffOn hφs.contMDiffOn, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
      exact ⟨φ.map_source hv, (hb v hv).1 (mem_closedBall_zero_iff.1 hv1)⟩
    · rintro w ⟨hw, hw0⟩
      exact ⟨φ.symm w, ⟨φ.map_target hw, mem_closedBall_zero_iff.2 ((hbt w hw).2 hw0)⟩,
        φ.right_inv hw⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, ⟨hv, hv1, hv2, hv3⟩, rfl⟩
      exact ⟨φ.map_source hv, (hb v hv).1 hv1, by rw [(h2 v hv).1, hv2],
        by rw [(h2 v hv).2, hv3]⟩
    · rintro w ⟨hw, hw0, hw2, hw3⟩
      exact ⟨φ.symm w, ⟨φ.map_target hw, (hbt w hw).2 hw0, by rw [(hz w hw).1, hw2],
        by rw [(hz w hw).2, hw3]⟩, φ.right_inv hw⟩
  let sq := IsBranchedDoubleCoverOfBall.normalSquare
  let Ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v =>
    !₂[φ (proj v) 0, φ (proj v) 1, v 2, v 3]
  let Ξ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun w =>
    !₂[φ.symm (sq w) 0 / factor w, φ.symm (sq w) 1 / factor w, w 2, w 3]
  have hsq : ∀ v, proj v ∈ φ.source → sq (Ψ v) = φ (proj v) := fun v hv => by
    obtain ⟨ha, hb'⟩ := h2 _ hv
    refine ext_four ?_ ?_ ?_ ?_ <;>
      simp [sq, Ψ, IsBranchedDoubleCoverOfBall.normalSquare, ha, hb'] <;> simp [proj]
  have hpr : ∀ w, sq w ∈ φ.target → proj (Ξ w) = φ.symm (sq w) := fun w hw => by
    obtain ⟨ha, hb'⟩ := hz _ hw
    have hf : factor (Ξ w) = factor w := by simp [factor, Ξ]
    have hne := (factor_pos w).ne'
    refine ext_four ?_ ?_ ?_ ?_
    · simp [proj, hf]
      simp [Ξ]
      field_simp
    · simp [proj, hf]
      simp [Ξ]
      field_simp
    · rw [ha]
      simp [proj, Ξ, sq, IsBranchedDoubleCoverOfBall.normalSquare]
    · rw [hb']
      simp [proj, Ξ, sq, IsBranchedDoubleCoverOfBall.normalSquare]
  have hΞΨ : ∀ v, proj v ∈ φ.source → Ξ (Ψ v) = v := fun v hv => by
    have hf : factor (Ψ v) = factor v := by simp [factor, Ψ]
    have hs : φ.symm (sq (Ψ v)) = proj v := by rw [hsq v hv, φ.left_inv hv]
    have hne := (factor_pos v).ne'
    refine ext_four ?_ ?_ ?_ ?_ <;> simp [Ξ, hs, hf] <;> simp [Ψ, proj] <;> field_simp
  have hΨΞ : ∀ w, sq w ∈ φ.target → Ψ (Ξ w) = w := fun w hw => by
    have hs : φ (proj (Ξ w)) = sq w := by rw [hpr w hw, φ.right_inv hw]
    refine ext_four ?_ ?_ ?_ ?_ <;> simp [Ψ, hs] <;>
      simp [Ξ, sq, IsBranchedDoubleCoverOfBall.normalSquare]
  have hsqc : ContDiff ℝ ∞ sq := contDiff_of_coord fun i => by
    fin_cases i
    · simpa [sq, IsBranchedDoubleCoverOfBall.normalSquare] using contDiff_coord 0
    · simpa [sq, IsBranchedDoubleCoverOfBall.normalSquare] using contDiff_coord 1
    · simpa [sq, IsBranchedDoubleCoverOfBall.normalSquare] using
        ((contDiff_coord 2).pow 2).sub ((contDiff_coord 3).pow 2)
    · simpa [sq, IsBranchedDoubleCoverOfBall.normalSquare] using
        (contDiff_const.mul (contDiff_coord 2)).mul (contDiff_coord 3)
  have hΨc : ContDiffOn ℝ ∞ Ψ (proj ⁻¹' φ.source) := contDiffOn_piLp' 2 fun i => by
    have h := hφ.comp contDiff_proj.contDiffOn (mapsTo_preimage proj φ.source)
    fin_cases i
    · simpa [Ψ, Function.comp_def] using (contDiff_coord 0).comp_contDiffOn h
    · simpa [Ψ, Function.comp_def] using (contDiff_coord 1).comp_contDiffOn h
    · simpa [Ψ] using (contDiff_coord 2).contDiffOn (s := proj ⁻¹' φ.source)
    · simpa [Ψ] using (contDiff_coord 3).contDiffOn (s := proj ⁻¹' φ.source)
  have hΞc : ContDiffOn ℝ ∞ Ξ (sq ⁻¹' φ.target) := contDiffOn_piLp' 2 fun i => by
    have h := hφs.comp hsqc.contDiffOn (mapsTo_preimage sq φ.target)
    have hne : ∀ w ∈ sq ⁻¹' φ.target, factor w ≠ 0 := fun w _ => (factor_pos w).ne'
    fin_cases i
    · simpa [Ξ, Function.comp_def, Pi.div_def] using
        ((contDiff_coord 0).comp_contDiffOn h).div contDiff_factor.contDiffOn hne
    · simpa [Ξ, Function.comp_def, Pi.div_def] using
        ((contDiff_coord 1).comp_contDiffOn h).div contDiff_factor.contDiffOn hne
    · simpa [Ξ] using (contDiff_coord 2).contDiffOn (s := sq ⁻¹' φ.target)
    · simpa [Ξ] using (contDiff_coord 3).contDiffOn (s := sq ⁻¹' φ.target)
  have hrange : ∀ v, proj v ∈ φ.source → ‖v‖ ≤ 1 → Ψ v ∈ range (𝓡∂ 4) := fun v hv hv1 => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa [Ψ] using (hb _ hv).1 ((norm_proj_le_one_iff v).2 hv1)
  have hnorm : ∀ w : EuclideanHalfSpace 4, sq w.1 ∈ φ.target → ‖Ξ w.1‖ ≤ 1 := fun w hw => by
    rw [← norm_proj_le_one_iff, hpr _ hw, hbt _ hw]
    simpa [sq, IsBranchedDoubleCoverOfBall.normalSquare] using w.2
  let back : EuclideanHalfSpace 4 → ClosedBall 4 := fun w =>
    if h : ‖Ξ w.1‖ ≤ 1 then ClosedBall.mk (Ξ w.1) h else ClosedBall.mk 0 (by simp)
  have hback : ∀ w : EuclideanHalfSpace 4, sq w.1 ∈ φ.target → (back w).val = Ξ w.1 := fun w hw =>
    by simp [back, hnorm w hw]
  have hval : ∀ q : ClosedBall 4, cover q ∈ φ.source →
      ((𝓡∂ 4).symm (Ψ q.val)).1 = Ψ q.val := fun q hq =>
    (𝓡∂ 4).right_inv (hrange _ hq q.norm_val_le)
  have hopenT : IsOpen {w : EuclideanHalfSpace 4 | sq w.1 ∈ φ.target} :=
    φ.open_target.preimage (hsqc.continuous.comp continuous_subtype_val)
  have hsm : ContMDiffOn (𝓡∂ 4) (𝓡 4) ∞ (fun w => (back w).val)
      {w : EuclideanHalfSpace 4 | sq w.1 ∈ φ.target} :=
    (hΞc.contMDiffOn.comp (𝓡∂ 4).contMDiff.contMDiffOn fun w hw => hw).congr hback
  have hfwd : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (fun q : ClosedBall 4 => (𝓡∂ 4).symm (Ψ q.val))
      (cover ⁻¹' φ.source) :=
    (𝓡∂ 4).contMDiffOn_symm.comp
      (hΨc.contMDiffOn.comp ClosedBall.contMDiff_val.contMDiffOn fun q hq => hq)
      fun q hq => hrange _ hq q.norm_val_le
  let e : OpenPartialHomeomorph (ClosedBall 4) (EuclideanHalfSpace 4) :=
    { toFun := fun q => (𝓡∂ 4).symm (Ψ q.val)
      invFun := back
      source := cover ⁻¹' φ.source
      target := {w | sq w.1 ∈ φ.target}
      map_source' := fun q hq => by
        change sq ((𝓡∂ 4).symm (Ψ q.val)).1 ∈ φ.target
        rw [hval q hq, hsq _ hq]
        exact φ.map_source hq
      map_target' := fun w hw => by
        change proj (back w).val ∈ φ.source
        rw [hback w hw, hpr _ hw]
        exact φ.map_target hw
      left_inv' := fun q hq => by
        refine ClosedBall.ext ?_
        rw [hback _ (by rw [hval q hq, hsq _ hq]; exact φ.map_source hq), hval q hq, hΞΨ _ hq]
      right_inv' := fun w hw => by
        rw [hback w hw, hΨΞ _ hw]
        exact (𝓡∂ 4).left_inv w
      open_source := φ.open_source.preimage continuous_cover
      open_target := hopenT
      continuousOn_toFun := hfwd.continuousOn
      continuousOn_invFun := (contMDiffOn_of_val hsm).continuousOn }
  refine ⟨e, e.mem_maximalAtlas_of_contMDiffOn hfwd (contMDiffOn_of_val hsm), rfl, ?_,
    fun q hq => ?_⟩
  · rw [OpenPartialHomeomorph.extend_target, range_modelWithCornersEuclideanHalfSpace]
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    · have h1 := h.1
      change sq ((𝓡∂ 4).symm w).1 ∈ φ.target at h1
      rwa [show ((𝓡∂ 4).symm w).1 = w from (𝓡∂ 4).right_inv
        (by rw [range_modelWithCornersEuclideanHalfSpace]; exact h.2)] at h1
    · change sq ((𝓡∂ 4).symm w).1 ∈ φ.target
      rw [show ((𝓡∂ 4).symm w).1 = w from (𝓡∂ 4).right_inv
        (by rw [range_modelWithCornersEuclideanHalfSpace]; exact h.2)]
      exact h.1
  · change φ (proj q.val) = sq ((𝓡∂ 4).symm (Ψ q.val)).1
    rw [hval q hq, hsq _ hq]

/-- At every point of the disc there are charts in which the map is the squaring of `z`. -/
theorem exists_charts (x : EuclideanSpace ℝ (Fin 4)) (hx : x ∈ disc) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)), x ∈ φ.source ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ disc) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} ∧
      ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (ClosedBall 4),
        e.source = cover ⁻¹' φ.source ∧
        (e.extend (𝓡∂ 4)).target =
          IsBranchedDoubleCoverOfBall.normalSquare ⁻¹' φ.target ∩ {y | 0 ≤ y 0} ∧
        ∀ q ∈ e.source,
          φ (cover q) = IsBranchedDoubleCoverOfBall.normalSquare (e.extend (𝓡∂ 4) q) := by
  rcases lt_or_eq_of_le hx.1 with hlt | heq
  · let a : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 2
    let φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
      (Homeomorph.addRight a).toOpenPartialHomeomorphOfImageEq (ball 0 1) isOpen_ball
        (Homeomorph.addRight a '' ball 0 1) rfl
    have happ : ∀ v, φ v = v + a := fun v => rfl
    have h2 : ∀ v ∈ φ.source, φ v 2 = v 2 ∧ φ v 3 = v 3 := fun v _ => by simp [happ, a]
    have hb : ∀ v ∈ φ.source, (‖v‖ ≤ 1 ↔ 0 ≤ φ v 0) := fun v hv => by
      have h1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
      have h0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
      refine ⟨fun _ => ?_, fun _ => h1.le⟩
      simp [happ, a]
      linarith [neg_abs_le (v 0)]
    obtain ⟨i1, i2, i3, i4⟩ := exists_lift φ
      ((contDiff_id.add contDiff_const).contDiffOn.congr fun v _ => happ v)
      ((contDiff_id.sub contDiff_const).contDiffOn.congr fun v _ => (sub_eq_add_neg v a).symm)
      h2 hb
    exact ⟨φ, i3, mem_ball_zero_iff.2 hlt, i1, i2, i4⟩
  · have hcs : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have h := norm_sq_eq x
      rw [heq, hx.2.1, hx.2.2] at h
      linarith
    let A : EuclideanSpace ℝ (Fin 4) → ℝ := fun w =>
      1 - w 0 - w 1 ^ 2 - (w 2 ^ 2 + w 3 ^ 2)
    let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v =>
      !₂[1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2), x 0 * v 1 - x 1 * v 0, v 2, v 3]
    let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun w =>
      !₂[x 0 * Real.sqrt (A w) - x 1 * w 1, x 1 * Real.sqrt (A w) + x 0 * w 1, w 2, w 3]
    have hA : ∀ v, A (f v) = (x 0 * v 0 + x 1 * v 1) ^ 2 := fun v => by
      simp [A, f]
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * hcs * (-1 : ℝ)
    have hsA : ∀ v, 0 < x 0 * v 0 + x 1 * v 1 →
        Real.sqrt (A (f v)) = x 0 * v 0 + x 1 * v 1 := fun v hv => by
      rw [hA, Real.sqrt_sq hv.le]
    have hfs : ContDiff ℝ ∞ f := contDiff_of_coord fun i => by
      fin_cases i
      · simpa [f] using contDiff_const.sub (((((contDiff_coord 0).pow 2).add
          ((contDiff_coord 1).pow 2)).add ((contDiff_coord 2).pow 2)).add
            ((contDiff_coord 3).pow 2))
      · simpa [f] using (contDiff_const.mul (contDiff_coord 1)).sub
          (contDiff_const.mul (contDiff_coord 0))
      · simpa [f] using contDiff_coord 2
      · simpa [f] using contDiff_coord 3
    have hAc : ContDiff ℝ ∞ A :=
      ((contDiff_const.sub (contDiff_coord 0)).sub ((contDiff_coord 1).pow 2)).sub
        (((contDiff_coord 2).pow 2).add ((contDiff_coord 3).pow 2))
    have hgs : ContDiffOn ℝ ∞ g {w | 0 < A w} := contDiffOn_piLp' 2 fun i => by
      have hs : ContDiffOn ℝ ∞ (fun w => Real.sqrt (A w)) {w | 0 < A w} :=
        hAc.contDiffOn.sqrt fun w hw => ne_of_gt hw
      fin_cases i
      · simpa [g] using (contDiffOn_const.mul hs).sub
          (contDiff_const.mul (contDiff_coord 1)).contDiffOn
      · simpa [g] using (contDiffOn_const.mul hs).add
          (contDiff_const.mul (contDiff_coord 1)).contDiffOn
      · simpa [g] using (contDiff_coord 2).contDiffOn (s := {w | 0 < A w})
      · simpa [g] using (contDiff_coord 3).contDiffOn (s := {w | 0 < A w})
    let φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
      { toFun := f
        invFun := g
        source := {v | 0 < x 0 * v 0 + x 1 * v 1}
        target := {w | 0 < A w}
        map_source' := fun v hv => by
          change 0 < A (f v)
          rw [hA]
          exact pow_pos hv 2
        map_target' := fun w hw => by
          change 0 < x 0 * g w 0 + x 1 * g w 1
          have : x 0 * g w 0 + x 1 * g w 1 = Real.sqrt (A w) := by
            simp [g]
            linear_combination Real.sqrt (A w) * hcs
          rw [this]
          exact Real.sqrt_pos.2 hw
        left_inv' := fun v hv => by
          have h := hsA v hv
          refine ext_four ?_ ?_ ?_ ?_ <;> simp [g, h] <;> simp [f]
          · linear_combination v 0 * hcs
          · linear_combination v 1 * hcs
        right_inv' := fun w hw => by
          have h := Real.sq_sqrt (le_of_lt (hw : 0 < A w))
          refine ext_four ?_ ?_ ?_ ?_ <;> simp [f, g]
          · simp [A] at h ⊢
            linear_combination (-(Real.sqrt (1 - w 0 - w 1 ^ 2 - (w 2 ^ 2 + w 3 ^ 2)) ^ 2)
              - w 1 ^ 2) * hcs - h
          · linear_combination w 1 * hcs
        open_source := isOpen_lt continuous_const
          (((contDiff_const.mul (contDiff_coord 0)).add
            (contDiff_const.mul (contDiff_coord 1))).continuous (n := ∞))
        open_target := isOpen_lt continuous_const hAc.continuous
        continuousOn_toFun := hfs.continuous.continuousOn
        continuousOn_invFun := hgs.continuousOn }
    have hb : ∀ v ∈ φ.source, (‖v‖ ≤ 1 ↔ 0 ≤ φ v 0) := fun v _ => by
      have h0 : φ v 0 = 1 - ‖v‖ ^ 2 := by simp [φ, f, norm_sq_eq]
      rw [h0]
      constructor <;> intro h <;> nlinarith [norm_nonneg v]
    obtain ⟨i1, i2, i3, i4⟩ := exists_lift φ hfs.contDiffOn hgs
      (fun v _ => by simp [φ, f]) hb
    refine ⟨φ, i3, ?_, i1, i2, i4⟩
    change 0 < x 0 * x 0 + x 1 * x 1
    nlinarith

end Manifold.FlatDiscCover
