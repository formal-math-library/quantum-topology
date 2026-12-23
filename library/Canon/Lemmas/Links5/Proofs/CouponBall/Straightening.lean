/-
A diffeomorphism of the ball that makes the coupon of the source that of the proofs.
-/
import Canon.CGP.StandardSphere
import Canon.Lemmas.Clasper.ArcReparam
import Canon.Lemmas.Links5.Proofs.CouponBall.Lowering
import Canon.Lemmas.Links5.Proofs.CouponBall.Turning
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CouponBall
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# The coupon of the source made that of the proofs

The source puts a coupon with straight legs into the unit ball, over an arc of the great circle.
The proofs put one into the ball which is the image of a box, with legs on rays as well.  A
diffeomorphism of the ball carries the first to the second.

## Main definitions and results

* `Links5.realAxis`: the coordinate on the great circle of the real numbers of the source.
* `Links5.IsStraightening`: the properties of the diffeomorphism.
* `Links5.exists_isStraightening`: it exists.
-/

open scoped Manifold ContDiff Topology
open Set Function Canon Canon.SpherePlane Real

noncomputable section

namespace Links5

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The height in the ball of the proofs at the distance with logarithm `h`. -/
def boxHeight (h : ℝ) : ℝ := 5 / 11 / √(depth h)

theorem depth_pos {h : ℝ} (hh : h < 0) : 0 < depth h := by
  have := Real.exp_lt_one_iff.2 (show 4 * h < 0 by linarith)
  rw [depth]
  linarith

theorem spaceUpturn_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    spaceUpturn.symm v = !₂[v 0, v 2, -v 1] := by
  rw [LinearIsometryEquiv.symm_apply_eq, spaceUpturn_apply]
  ext i
  fin_cases i <;> simp

/-- The inverse of the quarter turn keeps the orientation of space. -/
theorem isOrientationPreserving_spaceUpturn_symm :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) spaceUpturn.symm := by
  intro p
  have hd : mfderiv (𝓡 3) (𝓡 3) spaceUpturn.symm p =
      (spaceUpturn.symm.toContinuousLinearEquiv : E3 →L[ℝ] E3) := by
    rw [mfderiv_eq_fderiv]
    exact spaceUpturn.symm.toContinuousLinearEquiv.fderiv
  show PreservesOrientation (mfderiv (𝓡 3) (𝓡 3) spaceUpturn.symm p).toLinearMap
    (euclideanOrientation 3) (euclideanOrientation 3)
  rw [hd]
  refine (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 3)).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceUpturn_symm_apply]

/-- The turned point of the great circle. -/
theorem spaceUpturn_symm_cone (q b : ℝ) :
    spaceUpturn.symm (cone (!₂[slopePlace q, 0], b)) =
      (exp b * (√(1 + q ^ 2))⁻¹) • (!₂[q, 1, 0] : E3) := by
  have h : embedding !₂[slopePlace q, 0] = (√(1 + q ^ 2))⁻¹ • !₂[q, 0, 1] :=
    coe_axisPoint_slopePlace q
  rw [cone, h, spaceUpturn_symm_apply]
  ext i
  fin_cases i <;> simp [mul_assoc]

/-- In the ball of the proofs a turned point of the great circle has the slope as its first and
`boxHeight h` as its second coordinate. -/
theorem spaceUpturn_symm_cone_eq_boxPoint (q : ℝ) {h : ℝ} (hh : h < 0) :
    spaceUpturn.symm (cone (!₂[slopePlace q, 0], -depth h / (1 + q ^ 2 + 4 * depth h))) =
      boxPoint !₂[q, boxHeight h, 0] := by
  have hD := depth_pos hh
  have hs : 0 < √(depth h) := sqrt_pos.2 hD
  have hs2 : √(depth h) ^ 2 = depth h := sq_sqrt hD.le
  have hq : 0 < √(1 + q ^ 2) := sqrt_one_add_sq_pos q
  have hD1 : depth h ≤ 500 / 363 := by
    rw [depth]
    nlinarith [exp_pos (4 * h)]
  have h1 : 3 / 8 ≤ boxHeight h := by
    rw [boxHeight, le_div_iff₀ hs, ← le_div_iff₀' (by norm_num)]
    exact sqrt_le_iff.2 ⟨by norm_num, hD1.trans (by norm_num)⟩
  have h2 := ballBox_leg q (σ := 1) (Or.inl rfl) h1
  rw [one_mul] at h2
  have hn : ‖(11 / 5 * boxHeight h) • (!₂[q, 1, 0] : E3)‖ ^ 2 = (1 + q ^ 2) / depth h := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, boxHeight, EuclideanSpace.norm_sq_eq,
      ← hs2]
    simp [Fin.sum_univ_three]
    field_simp
    ring
  have h3 : 1 / 2 ≤ (1 + q ^ 2) / depth h := by
    rw [le_div_iff₀ hD]
    nlinarith [sq_nonneg q]
  rw [spaceUpturn_symm_cone, boxPoint, h2, ballPoint, hn, ballFactor_eq h3, smul_smul,
    sqrt_div (by positivity)]
  congr 1
  rw [show -depth h / (1 + q ^ 2 + 4 * depth h) = -1 / ((1 + q ^ 2) / depth h + 4) by field_simp,
    boxHeight]
  field_simp

/-- The differential of the stereographic parametrisation across the great circle. -/
theorem fderiv_embedding_across (a v : ℝ) :
    fderiv ℝ embedding !₂[a, 0] !₂[0, v] = !₂[0, 2 * v / (1 + a ^ 2), 0] := by
  have hl : HasDerivAt (fun t : ℝ => (!₂[a, 0] : E2) + t • !₂[0, v]) !₂[0, v] 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (!₂[0, v] : E2)).const_add (!₂[a, 0] : E2)
  have hd := (contDiff_embedding.differentiable (by simp) (!₂[a, 0] : E2)).hasFDerivAt
  refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
  have hy : HasDerivAt (fun t : ℝ => t * v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const v
  have hq := ((hy.fun_pow 2).const_add (a ^ 2)).const_add 1
  have h0 := (hasDerivAt_const (0 : ℝ) (2 * a)).fun_div hq (by positivity)
  have h1 := (hy.const_mul 2).fun_div hq (by positivity)
  have h2 := (((hy.fun_pow 2).const_add (a ^ 2)).const_sub 1).fun_div hq (by positivity)
  refine ((((h0.smul_const (EuclideanSpace.single 0 1 : E3)).fun_add
    (h1.smul_const (EuclideanSpace.single 1 1 : E3))).fun_add
      (h2.smul_const (EuclideanSpace.single 2 1 : E3))).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun t => ?_)
  · ext i
    fin_cases i <;> simp
    field_simp
  · ext i
    fin_cases i <;> simp [embedding]

open CGP.DecoratedSurface (IsStandardSphere.scale IsStandardSphere.scale_pos)
open CouponBall (legAxis legUnit portRadius)
open Skein (radialCoupon radialPlace)

/-- The coordinate on the great circle of the real number `t` in the standard sphere of a sequence
of `n` terms. -/
def realAxis (n : ℕ) (t : ℝ) : ℝ := IsStandardSphere.scale n * (t - 1) - 1

/-- The diffeomorphism `Φ` of space carries the coupon of the source with its `n` legs to that of
the proofs, and the sphere by the restriction of `Ψ` followed by the quarter turn.  The number `η k`
is the sign of the leg `k`, and `ρ` changes the height in the coupon. -/
structure IsStraightening (n : ℕ) (η : Fin n → ℝ)
    (Ψ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (ρ : ℝ → ℝ) :
    Prop where
  preserves_turn : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) Ψ
  preserves : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) Φ
  norm_turn : ∀ v, ‖Ψ v‖ = 1 ↔ ‖v‖ = 1
  norm_le : ∀ v, ‖Φ v‖ ≤ 1 ↔ ‖v‖ ≤ 1
  south : ∀ᶠ v in 𝓝 (EuclideanSpace.single 2 (-1)), Ψ v = v
  sphere : ∀ v, ‖v‖ = 1 → Φ v = spaceUpturn.symm (Ψ v)
  point : ∀ k : Fin n, Ψ (embedding !₂[realAxis n (k + 1), 0]) = embedding !₂[legAxis n k, 0]
  vector : ∀ k : Fin n, fderiv ℝ Ψ (embedding !₂[realAxis n (k + 1), 0]) !₂[0, η k, 0] =
    fderiv ℝ embedding !₂[legAxis n k, 0] (EuclideanSpace.single 0 1)
  contDiff : ContDiff ℝ ∞ ρ
  strictMonoOn : StrictMonoOn ρ (Icc 0 1)
  zero : ρ 0 = 0
  one : ρ 1 = 1
  coupon : ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
    Φ (((1 + q.2) / 4) • embedding !₂[realAxis n ((n + 1) * q.1), 0]) =
      ballPoint (radialCoupon (q.1, ρ q.2))
  leg : ∀ k : Fin n, ∃ R : ℝ → ℝ, SurjOn R (Ico (1 / 2) 1) (Ico (portRadius n k) 1) ∧
    ∀ t ∈ Ico (1 / 2 : ℝ) 1, R t ∈ Ico (portRadius n k) 1 ∧
      Φ (t • embedding !₂[realAxis n (k + 1), 0]) = R t • legUnit n k ∧
      (∃ c : ℝ, 0 < c ∧ fderiv ℝ Φ (t • embedding !₂[realAxis n (k + 1), 0])
        (embedding !₂[realAxis n (k + 1), 0]) = c • legUnit n k) ∧
      0 < fderiv ℝ Φ (t • embedding !₂[realAxis n (k + 1), 0]) !₂[0, -1, 0] 2

/-- **The coupon of the source is that of the proofs** up to a diffeomorphism of the ball. -/
theorem exists_isStraightening (n : ℕ) (η : Fin n → ℝ) (hη : ∀ k, η k ^ 2 = 1) :
    ∃ Ψ Φ ρ, IsStraightening n η Ψ Φ ρ := by
  let s := IsStandardSphere.scale n
  have hs : 0 < s := IsStandardSphere.scale_pos n
  let a : Fin n → ℝ := fun k => realAxis n (k + 1)
  have ha : Injective a := fun j k h => by
    have h1 : s * ((j : ℝ) + 1 - 1) - 1 = s * ((k : ℝ) + 1 - 1) - 1 := h
    exact Fin.ext (by exact_mod_cast (mul_left_cancel₀ hs.ne' (by linarith) : (j : ℝ) = k))
  let ε : ℝ → ℝ := fun z => (Lagrange.interpolate Finset.univ a η).eval z
  have hε : ContDiff ℝ ∞ ε := Polynomial.contDiff_aeval (𝕜 := ℝ) _ _
  have hεa : ∀ k, ε (a k) = η k := fun k =>
    Lagrange.eval_interpolate_at_node η ha.injOn (Finset.mem_univ k)
  let t : ℝ → ℝ := fun z => (z + 1) / s + 1
  have ht : ContDiff ℝ ∞ t := by fun_prop
  have hta : ∀ y, t (realAxis n y) = y := fun y => by
    show (s * (y - 1) - 1 + 1) / s + 1 = y
    field_simp
    ring
  let x : ℝ → ℝ := fun z => 1 / 10 * (t z / (n + 1)) - 1 / 20
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hx : ContDiff ℝ ∞ x := by fun_prop
  have htd : ∀ z, HasDerivAt t (1 / s) z := fun z =>
    (((hasDerivAt_id' z).add_const 1).div_const s).add_const 1
  have hx' : ∀ z, 0 < deriv x z := fun z => by
    have h : HasDerivAt x (1 / 10 * (1 / s / (n + 1))) z :=
      (((htd z).div_const _).const_mul _).sub_const _
    rw [h.deriv]
    positivity
  let m : ℝ → ℝ := fun z => 2 * ε z / (1 + z ^ 2)
  have hm : ContDiff ℝ ∞ m := (contDiff_const.mul hε).div (by fun_prop) fun z => by positivity
  let g : ℝ → ℝ := fun z => ε z * sin (2 * π * t z)
  have hg : ContDiff ℝ ∞ g := hε.mul (contDiff_sin.comp (contDiff_const.mul ht))
  have hsin : ∀ k, sin (2 * π * t (a k)) = 0 := fun k => by
    have h := sin_nat_mul_pi (2 * (k + 1))
    push_cast at h
    rw [hta, show 2 * π * ((k : ℝ) + 1) = 2 * ((k : ℝ) + 1) * π by ring, h]
  have hcos : ∀ k, cos (2 * π * t (a k)) = 1 := fun k => by
    have h := cos_nat_mul_two_pi (k + 1)
    push_cast at h
    rw [hta, show 2 * π * ((k : ℝ) + 1) = ((k : ℝ) + 1) * (2 * π) by ring, h]
  have hgd : ∀ k, deriv g (a k) = η k * (2 * π / s) := fun k => by
    have h : HasDerivAt g _ (a k) := ((hε.differentiable (by simp) (a k)).hasDerivAt).fun_mul
      (((htd (a k)).const_mul (2 * π)).sin)
    rw [h.deriv, hsin, hcos, hεa]
    ring
  obtain ⟨Ψ, hΨ, hΨle, hΨeq, hsouth, hΨK⟩ := exists_turning hx hm hg hx'
    (A := Icc (realAxis n 0) (realAxis n (n + 1))) (P := range a) isCompact_Icc
    (finite_range a).isCompact (by
      rintro _ ⟨k, rfl⟩
      show ε (a k) * sin _ = 0
      rw [hsin, mul_zero]) (by
      rintro _ ⟨k, rfl⟩
      rw [hgd]
      show 0 < 2 * ε (a k) / (1 + a k ^ 2) * _
      rw [hεa, show 2 * η k / (1 + a k ^ 2) * (η k * (2 * π / s)) =
        η k ^ 2 * (4 * π / (s * (1 + a k ^ 2))) by field_simp; ring, hη, one_mul]
      positivity)
  -- the height in the ball of the proofs
  have hdep2 : depth (-log 2) = (25 / 22) ^ 2 := by
    rw [depth, show 4 * -log 2 = -log (2 ^ 4) by rw [log_pow]; push_cast; ring, exp_neg,
      exp_log (by norm_num)]
    norm_num
  have hdep4 : depth (-log 4) = 500 / 363 * (255 / 256) := by
    rw [depth, show 4 * -log 4 = -log (4 ^ 4) by rw [log_pow]; push_cast; ring, exp_neg,
      exp_log (by norm_num)]
    norm_num
  have hbox2 : boxHeight (-log 2) = 2 / 5 := by
    rw [boxHeight, hdep2, sqrt_sq (by norm_num)]
    norm_num
  have hbox : StrictMonoOn boxHeight (Iio 0) := fun h hh k hk hhk => by
    have h1 := depth_pos hk
    have h2 : depth k < depth h := by
      have := exp_lt_exp.2 (show 4 * h < 4 * k by linarith)
      rw [depth, depth]
      linarith
    exact div_lt_div_of_pos_left (by norm_num) (sqrt_pos.2 h1) (sqrt_lt_sqrt h1.le h2)
  have hlog2 : -log 2 < 0 := neg_neg_of_pos (log_pos one_lt_two)
  have hlog4 : -log 4 < -log 2 := neg_lt_neg (log_lt_log two_pos (by norm_num))
  obtain ⟨Ω, ψ, hΩ, hΩ1, hΩid, hψ, hψ', hψ0, hψ1, hΩψ⟩ := exists_lowering
    (v₀ := boxHeight (-log 4)) ⟨div_pos (by norm_num) (sqrt_pos.2 (depth_pos (hlog4.trans hlog2))),
      (hbox (hlog4.trans hlog2) hlog2 hlog4).trans_eq hbox2⟩
  let U : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := spaceUpturn.symm.toContinuousLinearEquiv.toDiffeomorph
  let Φ : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := (Ψ.trans U).trans Ω
  -- the change of height in the coupon
  let f : ℝ → ℝ := fun q => 5 / 4 * (ψ (boxHeight (log ((1 + q) / 4))) + 2 / 5)
  have hlog : ∀ q ∈ Icc (0 : ℝ) 1, log ((1 + q) / 4) ∈ Icc (-log 4) (-log 2) := fun q hq => by
    rw [← log_inv, ← log_inv]
    exact ⟨log_le_log (by norm_num) (by linarith [hq.1]),
      log_le_log (by linarith [hq.1]) (by linarith [hq.2])⟩
  have hψm : StrictMono ψ := strictMono_of_deriv_pos hψ'
  have hf : ContDiffOn ℝ ∞ f (Icc 0 1) := fun q hq => by
    have h1 : 0 < depth (log ((1 + q) / 4)) := depth_pos ((hlog q hq).2.trans_lt hlog2)
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ => log ((1 + q) / 4)) q :=
      ContDiffAt.log (by fun_prop) (by linarith [hq.1])
    exact (contDiffAt_const.mul ((hψ.contDiffAt.comp q (contDiffAt_const.div
      ((contDiff_depth.contDiffAt.comp q h2).sqrt h1.ne') (sqrt_pos.2 h1).ne')).add
        contDiffAt_const)).contDiffWithinAt
  obtain ⟨ρ, hρ, hρf⟩ := Clasper.exists_contDiff_eqOn_Icc one_pos hf
  have hfm : StrictMonoOn f (Icc 0 1) := fun p hp q hq hpq => by
    have h1 : log ((1 + p) / 4) < log ((1 + q) / 4) :=
      log_lt_log (by linarith [hp.1]) (by linarith)
    have h2 := hψm (hbox ((hlog p hp).2.trans_lt hlog2) ((hlog q hq).2.trans_lt hlog2) h1)
    show 5 / 4 * _ < 5 / 4 * _
    linarith
  have hf0 : f 0 = 0 := by
    show 5 / 4 * (ψ (boxHeight (log ((1 + 0) / 4))) + 2 / 5) = 0
    rw [add_zero, one_div, log_inv, hψ0]
    norm_num
  have hf1 : f 1 = 1 := by
    show 5 / 4 * (ψ (boxHeight (log ((1 + 1) / 4))) + 2 / 5) = 1
    rw [show ((1 : ℝ) + 1) / 4 = 2⁻¹ by norm_num, log_inv, hbox2, hψ1]
    norm_num
  -- the images of the points of the plane of the great circle
  have hturn : ∀ z h, turnShare h * g z = 0 → turn x m g (!₂[z, 0], h) =
      (!₂[slopePlace (x z), 0], -depth h / (1 + x z ^ 2 + 4 * depth h)) := fun z h h0 => by
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [turn, h0]
    · simp [turn]
  have hder : ∀ q ∈ coneFigure (Icc (realAxis n 0) (realAxis n (n + 1))) (range a), q.2 ≤ 0 →
      ∀ w, fderiv ℝ Ψ (cone q) (fderiv ℝ cone q w) =
        fderiv ℝ cone (turn x m g q) (fderiv ℝ (turn x m g) q w) := fun q hq hq0 w => by
    have h1 : DifferentiableAt ℝ (turn x m g) q := ((contDiffOn_turn hx hm hg).contDiffAt
      (((isOpen_lt (by fun_prop) continuous_const).preimage continuous_snd).mem_nhds
        (mem_nearUnit hq0))).differentiableAt (by simp)
    have h2 : Differentiable ℝ cone := contDiff_cone.differentiable (by simp)
    have h3 : Differentiable ℝ Ψ := Ψ.contMDiff.contDiff.differentiable (by simp)
    have h4 : (Ψ ∘ cone) =ᶠ[𝓝 q] (cone ∘ turn x m g) := Filter.Eventually.filter_mono
      (nhds_le_nhdsSet hq) hΨK
    have h5 : fderiv ℝ (Ψ ∘ cone) q = fderiv ℝ (cone ∘ turn x m g) q := h4.fderiv_eq
    rw [fderiv_comp q (h3 _) (h2 q), fderiv_comp q (h2 _) h1] at h5
    exact DFunLike.congr_fun h5 w
  have hΦ : ∀ v, Φ v = Ω (spaceUpturn.symm (Ψ v)) := fun v => rfl
  -- the legs
  have hga : ∀ k, g (a k) = 0 := fun k => by
    show ε (a k) * sin _ = 0
    rw [hsin, mul_zero]
  have hxa : ∀ k, x (a k) = radialPlace n k := fun k => by
    show 1 / 10 * (t (a k) / (n + 1)) - 1 / 20 = _
    rw [hta, radialPlace]
  have hmem : ∀ k, ∀ h ∈ Icc (-log 2) 0,
      ((!₂[a k, 0], h) : E2 × ℝ) ∈ coneFigure (Icc (realAxis n 0) (realAxis n (n + 1))) (range a) :=
    fun k h hh => ⟨(a k, h), Or.inr ⟨⟨k, rfl⟩, hh⟩, rfl⟩
  have hleg : ∀ k h, turn x m g (!₂[a k, 0], h) =
      (!₂[legAxis n k, 0], -depth h / (1 + radialPlace n k ^ 2 + 4 * depth h)) := fun k h => by
    rw [hturn _ _ (by rw [hga, mul_zero]), hxa]
    rfl
  have hacross : ∀ k h v, !₂[0, v, 0] = fderiv ℝ cone (!₂[a k, 0], h)
      (!₂[0, exp (-h) * v * (1 + a k ^ 2) / 2], 0) := fun k h v => by
    rw [fderiv_cone, fderiv_embedding_across, zero_smul, add_zero, exp_neg]
    ext i
    fin_cases i <;> simp
    field_simp
  have hside : ∀ k, ∀ h ∈ Icc (-log 2) 0, ∀ v, fderiv ℝ Ψ (cone (!₂[a k, 0], h)) !₂[0, v, 0] =
      exp (-depth h / (1 + radialPlace n k ^ 2 + 4 * depth h)) •
        fderiv ℝ embedding !₂[legAxis n k, 0]
          !₂[turnShare h * m (a k) * (exp (-h) * v * (1 + a k ^ 2) / 2),
            (1 - turnShare h) * (exp (-h) * v * (1 + a k ^ 2) / 2)] := fun k h hh v => by
    have h1 : ∀ w, fderiv ℝ (turn x m g) (!₂[a k, 0], h) (!₂[0, w], 0) =
        (!₂[turnShare h * m (a k) * w, (1 - turnShare h) * w], 0) := fun w => by
      rw [fderiv_turn hx hm hg _ (mem_nearUnit hh.2)]
      refine Prod.ext ?_ ?_
      · ext i
        fin_cases i <;> simp
      · simp
    rw [hacross k h v, hder _ (hmem k h hh) hh.2, hleg, h1, fderiv_cone, zero_smul, add_zero]
  have hout : ∀ k, ∀ h ∈ Icc (-log 2) 0, ∃ c : ℝ, 0 < c ∧
      fderiv ℝ Ψ (cone (!₂[a k, 0], h)) (embedding !₂[a k, 0]) =
        c • embedding !₂[legAxis n k, 0] := fun k h hh => by
    have h1 : embedding !₂[a k, 0] = fderiv ℝ cone (!₂[a k, 0], h) (0, exp (-h)) := by
      rw [fderiv_cone, map_zero, zero_add, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
    have h2 : fderiv ℝ (turn x m g) (!₂[a k, 0], h) (0, exp (-h)) =
        (0, (1 + x (a k) ^ 2) * (2000 / 363 * exp (4 * h)) / (1 + x (a k) ^ 2 + 4 * depth h) ^ 2 *
          exp (-h)) := by
      rw [fderiv_turn hx hm hg _ (mem_nearUnit hh.2), hga]
      refine Prod.ext ?_ ?_
      · ext i
        fin_cases i <;> simp
      · simp
    have hd := depth_denominator_pos (mem_nearUnit hh.2) (x (a k))
    refine ⟨exp (-depth h / (1 + radialPlace n k ^ 2 + 4 * depth h)) *
      ((1 + x (a k) ^ 2) * (2000 / 363 * exp (4 * h)) / (1 + x (a k) ^ 2 + 4 * depth h) ^ 2 *
        exp (-h)), by positivity, ?_⟩
    rw [h1, hder _ (hmem k h hh) hh.2, hleg, h2, fderiv_cone, map_zero, zero_add, smul_smul]
  refine ⟨Ψ, Φ, ρ, ?_⟩
  exact
    { preserves_turn := hΨ
      preserves := by
        have h : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
            (spaceUpturn.symm ∘ Ψ) := isOrientationPreserving_spaceUpturn_symm.comp hΨ
          (U.mdifferentiable (by simp)) (Ψ.mdifferentiable (by simp))
        exact hΩ.comp h (Ω.mdifferentiable (by simp)) ((Ψ.trans U).mdifferentiable (by simp))
      norm_turn := hΨeq
      norm_le := fun v => by
        have h : ∀ w, ‖Ω w‖ ≤ 1 ↔ ‖w‖ ≤ 1 := fun w => by
          refine ⟨fun h => le_of_not_gt fun h' => ?_, fun h => le_of_not_gt fun h' => ?_⟩
          · rw [hΩ1 w h'.le] at h
            exact h.not_gt h'
          · rw [show Ω w = w from Ω.injective (hΩ1 _ h'.le)] at h'
            exact h.not_gt h'
        rw [hΦ, h, LinearIsometryEquiv.norm_map, hΨle]
      south := hsouth
      sphere := fun v hv => by
        rw [hΦ, hΩ1]
        rw [LinearIsometryEquiv.norm_map, (hΨeq v).2 hv]
      point := fun k => by
        have h := hΨK.self_of_nhdsSet _ (hmem k 0 ⟨hlog2.le, le_rfl⟩)
        rw [hleg, cone, cone] at h
        simpa [depth] using h
      vector := fun k => by
        have h := hside k 0 ⟨hlog2.le, le_rfl⟩ (η k)
        rw [show depth 0 = 0 by simp [depth], neg_zero, zero_div, exp_zero, one_smul,
          turnShare_zero, cone, exp_zero, one_smul] at h
        refine h.trans (congrArg _ ?_)
        ext i
        fin_cases i
        · show 1 * (2 * ε (a k) / (1 + a k ^ 2)) * (1 * η k * (1 + a k ^ 2) / 2) = _
          rw [hεa]
          field_simp
          simpa using hη k
        · simp
      contDiff := hρ
      strictMonoOn := hfm.congr fun q hq => (hρf hq).symm
      zero := (hρf ⟨le_rfl, zero_le_one⟩).trans hf0
      one := (hρf ⟨zero_le_one, le_rfl⟩).trans hf1
      coupon := fun q hq => by
        have hq1 : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1, hq.2.1⟩
        have hq2 : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.2, hq.2.2⟩
        have hh := hlog q.2 hq2
        have h0 : 0 < (1 + q.2) / 4 := by linarith [hq2.1]
        set h := log ((1 + q.2) / 4) with hhdef
        set z := realAxis n ((n + 1) * q.1) with hz
        have hxz : x z = 1 / 10 * q.1 - 1 / 20 := by
          show 1 / 10 * (t z / (n + 1)) - 1 / 20 = _
          rw [hz, hta]
          field_simp
        have hzA : z ∈ Icc (realAxis n 0) (realAxis n (n + 1)) := by
          have h1 : 0 ≤ ((n : ℝ) + 1) * q.1 := mul_nonneg hn.le hq1.1
          have h2 : ((n : ℝ) + 1) * q.1 ≤ n + 1 := mul_le_of_le_one_right hn.le hq1.2
          constructor
          · show s * (0 - 1) - 1 ≤ s * (_ - 1) - 1
            nlinarith
          · show s * (_ - 1) - 1 ≤ s * (_ - 1) - 1
            nlinarith
        have hK := hΨK.self_of_nhdsSet _ ⟨(z, h), Or.inl ⟨hzA, hh⟩, rfl⟩
        rw [hturn z h (by
          rw [turnShare_eq_zero (by linarith [log_two_gt_d9, hh.2]), zero_mul])] at hK
        have hc : cone (!₂[z, 0], h) = ((1 + q.2) / 4) • embedding !₂[z, 0] := by
          rw [cone, hhdef, exp_log h0]
        rw [hΦ, ← hc, hK, spaceUpturn_symm_cone_eq_boxPoint _ (hh.2.trans_lt hlog2), hΩψ, boxPoint,
          Skein.radialCoupon_eq, hρf hq2, hxz]
        · rw [show ψ (boxHeight h) = 4 / 5 * f q.2 - 2 / 5 by
            show _ = 4 / 5 * (5 / 4 * (ψ (boxHeight h) + 2 / 5)) - 2 / 5
            ring]
        · rw [hxz]
          constructor <;> linarith [hq1.1, hq1.2]
        · exact ⟨hbox.monotoneOn (hlog4.trans hlog2) (hh.2.trans_lt hlog2) hh.1,
            (hbox.monotoneOn (hh.2.trans_lt hlog2) hlog2 hh.2).trans_eq hbox2⟩
      leg := fun k => by
        set q := radialPlace n k with hq
        have hlogt : ∀ t ∈ Icc (1 / 2 : ℝ) 1, log t ∈ Icc (-log 2) 0 := fun t ht => by
          rw [← log_inv, ← log_one]
          exact ⟨log_le_log (by norm_num) (by linarith [ht.1]),
            log_le_log (by linarith [ht.1]) ht.2⟩
        let R : ℝ → ℝ := fun t => exp (-depth (log t) / (1 + q ^ 2 + 4 * depth (log t)))
        have hRm : StrictMonoOn R (Icc (1 / 2) 1) := fun t ht u hu htu =>
          exp_lt_exp.2 (turnedHeight_lt (log_lt_log (by linarith [ht.1]) htu) (hlogt u hu).2 q)
        have hRc : ContinuousOn R (Icc (1 / 2) 1) := fun t ht => by
          have h1 : ContinuousAt (fun t => depth (log t)) t :=
            contDiff_depth.continuous.continuousAt.comp (continuousAt_log (by linarith [ht.1]))
          exact (h1.neg.div (continuousAt_const.add (continuousAt_const.mul h1))
            (depth_denominator_pos (mem_nearUnit (hlogt t ht).2) q).ne').rexp.continuousWithinAt
        have hR1 : R 1 = 1 := by simp [R, depth]
        have hR2 : R (1 / 2) = portRadius n k := by
          show exp (-depth (log (1 / 2)) / (1 + q ^ 2 + 4 * depth (log (1 / 2)))) = exp _
          rw [one_div, log_inv, hdep2, norm_smul, mul_pow, CouponBall.norm_legRay,
            sq_sqrt (by positivity), norm_of_nonneg (by norm_num), ← hq]
          congr 1
          field_simp
        have hΨt : ∀ t ∈ Ico (1 / 2 : ℝ) 1,
            spaceUpturn.symm (Ψ (t • embedding !₂[a k, 0])) = R t • legUnit n k ∧
            Ω (R t • legUnit n k) = R t • legUnit n k ∧
            fderiv ℝ Ω (R t • legUnit n k) = ContinuousLinearMap.id ℝ E3 := fun t ht => by
          have hh := hlogt t ⟨ht.1, ht.2.le⟩
          have hh0 : log t < 0 := log_neg (by linarith [ht.1]) ht.2
          have h1 := hΨK.self_of_nhdsSet _ (hmem k _ hh)
          rw [hleg, cone, exp_log (by linarith [ht.1])] at h1
          have h2 := spaceUpturn_symm_cone q (-depth (log t) / (1 + q ^ 2 + 4 * depth (log t)))
          have h3 : (exp (-depth (log t) / (1 + q ^ 2 + 4 * depth (log t))) * (√(1 + q ^ 2))⁻¹) •
              (!₂[q, 1, 0] : E3) = R t • legUnit n k := by
            rw [legUnit, CouponBall.norm_legRay, smul_smul]
          have h4 := hΩid !₂[q, boxHeight (log t), 0] (hbox2.symm.trans_le
            (hbox.monotoneOn hlog2 hh0 hh.1))
          rw [← spaceUpturn_symm_cone_eq_boxPoint q hh0, h2, h3] at h4
          exact ⟨(congrArg _ h1).trans (h2.trans h3), h4⟩
        refine ⟨R, fun y hy => ?_, fun t ht => ?_⟩
        · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by norm_num) hRc
            ⟨hR2.trans_le hy.1, hy.2.le.trans_eq hR1.symm⟩
          exact ⟨t, ⟨ht.1, ht.2.lt_of_ne fun h => hy.2.ne (h ▸ hR1)⟩, rfl⟩
        obtain ⟨hu, hΩu, hΩd⟩ := hΨt t ht
        have ht' : t ∈ Icc (1 / 2 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
        have hd : ∀ v, fderiv ℝ Φ (t • embedding !₂[a k, 0]) v =
            spaceUpturn.symm (fderiv ℝ Ψ (t • embedding !₂[a k, 0]) v) := fun v => by
          have h1 : Differentiable ℝ Ψ :=
            (show ContDiff ℝ ∞ Ψ from Ψ.contMDiff.contDiff).differentiable (by simp)
          have h2 : Differentiable ℝ Ω :=
            (show ContDiff ℝ ∞ Ω from Ω.contMDiff.contDiff).differentiable (by simp)
          have h3 := ((h2 _).hasFDerivAt.comp _
            ((spaceUpturn.symm.toContinuousLinearEquiv.hasFDerivAt).comp _
              (h1 (t • embedding !₂[a k, 0])).hasFDerivAt)).fderiv
          refine (DFunLike.congr_fun h3 v).trans ?_
          show fderiv ℝ Ω (spaceUpturn.symm (Ψ (t • embedding !₂[a k, 0])))
            (spaceUpturn.symm (fderiv ℝ Ψ (t • embedding !₂[a k, 0]) v)) = _
          rw [hu, hΩd]
          rfl
        have hc : t • embedding !₂[a k, 0] = cone (!₂[a k, 0], log t) := by
          rw [cone, exp_log (by linarith [ht.1])]
        refine ⟨⟨hR2.symm.trans_le (hRm.monotoneOn (left_mem_Icc.2 (by norm_num)) ht' ht.1),
          (hRm ht' (right_mem_Icc.2 (by norm_num)) ht.2).trans_eq hR1⟩, ?_, ?_, ?_⟩
        · exact (hΦ _).trans ((congrArg Ω hu).trans hΩu)
        · obtain ⟨c, hc0, h⟩ := hout k (log t) (hlogt t ht')
          have h1 := spaceUpturn_symm_cone q 0
          rw [cone, exp_zero, one_smul, one_mul, ← CouponBall.norm_legRay] at h1
          refine ⟨c, hc0, (hd _).trans ((congrArg spaceUpturn.symm ((congrArg (fun v =>
            fderiv ℝ Ψ v (embedding !₂[a k, 0])) hc).trans h)).trans ?_)⟩
          rw [map_smul]
          exact congrArg (c • ·) h1
        · have h1 := hside k (log t) (hlogt t ht') (-1)
          have h2 : turnShare (log t) < 1 := turnShare_lt_one (log_neg (by linarith [ht.1]) ht.2)
          rw [hd, spaceUpturn_symm_apply,
            show t • embedding !₂[realAxis n (k + 1), 0] = _ from hc, h1]
          show 0 < -(_ * fderiv ℝ embedding !₂[legAxis n k, 0] _ 1)
          rw [fderiv_embedding_apply_one]
          have h3 : 0 < exp (-depth (log t) / (1 + radialPlace n k ^ 2 + 4 * depth (log t))) *
              ((1 - turnShare (log t)) * (exp (-log t) * (1 + a k ^ 2)) /
                (1 + legAxis n k ^ 2)) := by
            have := sub_pos.2 h2
            positivity
          refine h3.trans_eq ?_
          show _ = -(_ *
            (2 * ((1 - turnShare (log t)) * (exp (-log t) * -1 * (1 + a k ^ 2) / 2)) / _))
          ring }

end Links5

end
