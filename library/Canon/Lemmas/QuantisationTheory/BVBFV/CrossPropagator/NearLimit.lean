/-
A boundary kernel near the point under it, against a Lipschitz factor.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.PolarKernel
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# A boundary kernel near its singular point

Around the seam point under a point at height `h` a polar boundary kernel differs from its fibre
part at radius zero by an order less singular than the kernel itself.  The fibre part, symmetrised
by the reflection of the seam, is bounded by the integrable kernel at height `h`, so its integral
over a ball has a limit as `h` tends to zero.  Hence so has the integral of the kernel against any
Lipschitz factor: no logarithm appears, also on velocities not small with the height.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.kernelValue`: a kernel over a scaled seam point.
* `QuantisationTheory.BVBFV.CrossPropagator.radialCutoff`: the cut-off of the ball.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_tendsto_integral_near`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Metric Set Function Filter Module
open scoped Topology

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ}

/-- A point less a point of the seam. -/
def seamDifference (v : EuclideanSpace ℝ (Fin (n + 1))) (α : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  v - seamInclusion α

/-- The polar coordinates of `b + ρ v` around the seam point `b + ρ α`. -/
def kernelPoint (ρ : ℝ) (b : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (α : EuclideanSpace ℝ (Fin n)) : PolarVector n :=
  (ρ * ‖seamDifference v α‖,
    (b + ρ • α, ‖seamDifference v α‖⁻¹ • seamDifference v α))

/-- The motion of the point relative to the seam point. -/
def relativeVelocity :
    PolarVector n × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    (ContinuousLinearMap.fst ℝ _ _))) - seamInclusion.comp (ContinuousLinearMap.snd ℝ _ _)

/-- Polar velocities `(r', (a', θ'))` for motions of `(ρ, (b, v))` and of `α`: they move the seam
point `b + ρ α` and the difference `r θ` from it as these motions do, see `smul_kernelVelocity`.
They are not the derivative of `kernelPoint`, as `θ'` need not be tangent to the sphere of `θ`; a
kernel with `HasPolarLaw` depends on the motion of `r θ` only. -/
def kernelVelocity (ρ : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) (α : EuclideanSpace ℝ (Fin n))
    (q : PolarVector n × EuclideanSpace ℝ (Fin n)) : PolarVector n :=
  (q.1.1 * ‖seamDifference v α‖,
    (q.1.2.1 + q.1.1 • α + ρ • q.2, ‖seamDifference v α‖⁻¹ • relativeVelocity q))

/-- The velocities move the difference `r θ` as the point and the seam point move it. -/
theorem smul_kernelVelocity (ρ : ℝ) (b : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin (n + 1))} {α : EuclideanSpace ℝ (Fin n)}
    (h : seamDifference v α ≠ 0) (q : PolarVector n × EuclideanSpace ℝ (Fin n)) :
    (kernelVelocity ρ v α q).1 • (kernelPoint ρ b v α).2.2 +
        (kernelPoint ρ b v α).1 • (kernelVelocity ρ v α q).2.2 =
      q.1.1 • seamDifference v α + ρ • relativeVelocity q := by
  simp only [kernelVelocity, kernelPoint, ← smul_smul, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]

/-- The value of a kernel on motions. -/
def kernelValue (Φ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ) (ρ : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (α : EuclideanSpace ℝ (Fin n)) (q : Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)) : ℝ :=
  Φ (kernelPoint ρ b v α) fun i => kernelVelocity ρ v α (q i)

/-- The fibre part at radius zero of a kernel at height `h` over the seam point `a`. -/
def fibrePart (Φ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ) (b : EuclideanSpace ℝ (Fin n))
    (h : ℝ) (w : Fin n → EuclideanSpace ℝ (Fin (n + 1))) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖seamDifference (h • normalVector) a‖ ^ n)⁻¹ *
    Φ (0, (b, ‖seamDifference (h • normalVector) a‖⁻¹ • seamDifference (h • normalVector) a))
      fun i => (0, (0, w i))

/-- A cut-off which is one on the ball of radius `δ` and zero off the double ball. -/
def radialCutoff (δ : ℝ) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (min 1 (2 - ‖a‖ / δ))

/-- The cut-off is continuous. -/
theorem continuous_radialCutoff (δ : ℝ) :
    Continuous (radialCutoff δ : EuclideanSpace ℝ (Fin n) → ℝ) := by
  unfold radialCutoff
  fun_prop

/-- The cut-off lies between zero and one. -/
theorem abs_radialCutoff_le (δ : ℝ) (a : EuclideanSpace ℝ (Fin n)) : |radialCutoff δ a| ≤ 1 := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

/-- The cut-off vanishes off the double ball. -/
theorem radialCutoff_eq_zero {δ : ℝ} (hδ : 0 < δ) {a : EuclideanSpace ℝ (Fin n)}
    (ha : 2 * δ ≤ ‖a‖) : radialCutoff δ a = 0 :=
  max_eq_left ((min_le_right _ _).trans (by rw [sub_nonpos, le_div_iff₀ hδ]; exact ha))

/-- The cut-off is one on the ball. -/
theorem radialCutoff_eq_one {δ : ℝ} (hδ : 0 < δ) {a : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ ≤ δ) : radialCutoff δ a = 1 := by
  have : ‖a‖ / δ ≤ 1 := (div_le_one hδ).2 ha
  rw [radialCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The cut-off is even. -/
theorem radialCutoff_neg (δ : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    radialCutoff δ (-a) = radialCutoff δ a := by
  rw [radialCutoff, radialCutoff, norm_neg]

/-- A height over a seam point. -/
theorem norm_sq_seamDifference (h : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    ‖seamDifference (h • normalVector) a‖ ^ 2 = ‖a‖ ^ 2 + h ^ 2 := by
  rw [norm_sq_height_horizontal, add_comm]
  congr 1
  · rw [show horizontal (seamDifference (h • normalVector) a) = -a by ext i; simp [seamDifference],
      norm_neg]
  · simp [seamDifference]

/-- A point less a seam point, around the point under it. -/
theorem seamDifference_horizontal_add (v : EuclideanSpace ℝ (Fin (n + 1)))
    (a : EuclideanSpace ℝ (Fin n)) :
    seamDifference v (horizontal v + a) = seamDifference (v 0 • normalVector) a := by
  conv_lhs => rw [seamDifference, map_add, ← sub_sub]
  rw [seamDifference]
  congr 1
  conv_lhs => arg 1; rw [eq_height_add_horizontal v]
  abel

/-- The distance along the seam is at most the distance. -/
theorem norm_le_norm_seamDifference (h : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    ‖a‖ ≤ ‖seamDifference (h • normalVector) a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_seamDifference]
  exact le_add_of_nonneg_right (sq_nonneg h)

/-- The inverse power of the distance is the kernel. -/
theorem inv_norm_pow_eq_seamKernel (h : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    (‖seamDifference (h • normalVector) a‖ ^ (n + 1))⁻¹ = seamKernel h a := by
  rw [seamKernel, ← norm_sq_seamDifference, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (norm_nonneg _), halfDegree, finrank_euclideanSpace_fin,
    show ((2 : ℕ) : ℝ) * -(((n : ℝ) + 1) / 2) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]

/-- One order less singular. -/
theorem inv_pow_mul_le {N R : ℝ} (hN : 0 < N) (hNR : N ≤ R) (hR : 1 ≤ R) (n : ℕ) :
    (N ^ n)⁻¹ * N ≤ R * (N ^ (n - 1))⁻¹ := by
  rcases n with - | k
  · simpa using hNR
  · rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hN.ne', mul_one, add_tsub_cancel_right]
    exact le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg hN.le _)) hR

/-- The inverse power of order one less than the dimension is integrable near the origin. -/
theorem integrableOn_inv_norm_pow (n : ℕ) (r : ℝ) :
    IntegrableOn (fun a : EuclideanSpace ℝ (Fin n) => (‖a‖ ^ (n - 1))⁻¹) (ball 0 r) := by
  rcases n with - | k
  · simp
  rw [integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => (y ^ (k + 1 - 1))⁻¹),
    finrank_euclideanSpace_fin]
  refine (integrableOn_const (μ := volume) (s := Ioo 0 r) (C := (1 : ℝ))
    measure_Ioo_lt_top.ne).congr_fun (fun y hy => ?_) measurableSet_Ioo
  rw [smul_eq_mul, mul_inv_cancel₀ (pow_ne_zero _ hy.1.ne')]

variable {Φ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ} {ε : ℝ}
  {z₀ : EuclideanSpace ℝ (Fin n)} {L : ℝ}

/-- The coordinates form a closed set. -/
theorem isClosed_polarDomain (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) :
    IsClosed (polarDomain ε z₀) :=
  isClosed_Icc.prod (isClosed_closedBall.prod
    ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))))

/-- A kernel is continuous. -/
theorem IsPolarKernel.continuousOn (hΦ : IsPolarKernel Φ ε z₀ L) :
    ContinuousOn Φ (polarDomain ε z₀) :=
  (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun p hp q hq => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hΦ.nonneg]
    exact hΦ.lipschitz p hp q hq).continuousOn

/-- The values of a kernel follow the coordinates and the velocities. -/
theorem IsPolarKernel.tendsto_apply (hΦ : IsPolarKernel Φ ε z₀ L) {T : Type*} {F : Filter T}
    {p : T → PolarVector n} {u : T → Fin n → PolarVector n} {p₀ : PolarVector n}
    {u₀ : Fin n → PolarVector n} (hp : Tendsto p F (𝓝 p₀))
    (hmem : ∀ᶠ t in F, p t ∈ polarDomain ε z₀) (hu : Tendsto u F (𝓝 u₀)) [F.NeBot] :
    Tendsto (fun t => Φ (p t) (u t)) F (𝓝 (Φ p₀ u₀)) := by
  have hp₀ := (isClosed_polarDomain ε z₀).mem_of_tendsto hp hmem
  exact (continuous_eval.tendsto _).comp
    (((hΦ.continuousOn p₀ hp₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp, hmem⟩)).prodMk_nhds hu)

/-- The values of a kernel are continuous along continuous coordinates and velocities. -/
theorem IsPolarKernel.continuousOn_apply (hΦ : IsPolarKernel Φ ε z₀ L) {X : Type*}
    [TopologicalSpace X] {s : Set X} {p : X → PolarVector n} {u : X → Fin n → PolarVector n}
    (hp : ContinuousOn p s) (hmem : ∀ x ∈ s, p x ∈ polarDomain ε z₀) (hu : ContinuousOn u s) :
    ContinuousOn (fun x => Φ (p x) (u x)) s :=
  continuous_eval.comp_continuousOn ((hΦ.continuousOn.comp hp hmem).prodMk hu)

variable (hΦ : IsPolarKernel Φ ε z₀ L)
include hΦ

omit hΦ in
/-- The unit difference over a seam point lies in the upper half-sphere. -/
theorem fibrePoint_mem {b : EuclideanSpace ℝ (Fin n)} (hε : 0 ≤ ε) (hb : b ∈ closedBall z₀ ε)
    {h : ℝ} (hh : 0 ≤ h) {a : EuclideanSpace ℝ (Fin n)}
    (hu : seamDifference (h • normalVector) a ≠ 0) :
    (0, (b, ‖seamDifference (h • normalVector) a‖⁻¹ • seamDifference (h • normalVector) a)) ∈
      polarDomain ε z₀ := by
  refine ⟨⟨le_rfl, hε⟩, hb, ?_, ?_⟩
  · simp [norm_smul, norm_ne_zero_iff.2 hu]
  · simpa [seamDifference] using mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hh

/-- The fibre part is at most an inverse power of the distance. -/
theorem abs_fibrePart_le {b : EuclideanSpace ℝ (Fin n)} (hε : 0 ≤ ε) (hb : b ∈ closedBall z₀ ε)
    {h : ℝ} (hh : 0 ≤ h) {a : EuclideanSpace ℝ (Fin n)}
    (hu : seamDifference (h • normalVector) a ≠ 0) {w : Fin n → EuclideanSpace ℝ (Fin (n + 1))}
    {B : ℝ} (hw : ∀ i, ‖w i‖ ≤ B) :
    |fibrePart Φ b h w a| ≤ L * B ^ n * (‖seamDifference (h • normalVector) a‖ ^ n)⁻¹ := by
  have hpow : (0 : ℝ) ≤ (‖seamDifference (h • normalVector) a‖ ^ n)⁻¹ := by positivity
  rw [fibrePart, abs_mul, abs_of_nonneg hpow, mul_comm]
  refine mul_le_mul_of_nonneg_right (((Φ _).le_opNorm _).trans (mul_le_mul
    (hΦ.bound _ (fibrePoint_mem hε hb hh hu)) ?_
    (Finset.prod_nonneg fun i _ => norm_nonneg _) hΦ.nonneg)) hpow
  refine (Finset.prod_le_prod (g := fun _ => B) (fun i _ => norm_nonneg _) fun i _ => ?_).trans_eq
    (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  simpa [Prod.norm_def] using hw i

/-- Reflecting the seam point reflects the motions. -/
theorem fibrePart_neg {b : EuclideanSpace ℝ (Fin n)} (hb : b ∈ closedBall z₀ ε) {h : ℝ}
    (hh : 0 < h) (w : Fin n → EuclideanSpace ℝ (Fin (n + 1))) (a : EuclideanSpace ℝ (Fin n)) :
    fibrePart Φ b h w (-a) = fibrePart Φ b h (fun i => mirror (w i)) a := by
  have hu : seamDifference (h • normalVector) (-a) =
      -mirror (seamDifference (h • normalVector) a) := by
    ext i
    induction i using Fin.cases <;> simp [seamDifference]
  have hne : ‖seamDifference (h • normalVector) a‖ ≠ 0 := fun h0 => by
    have := norm_sq_seamDifference h a
    rw [h0] at this
    nlinarith [sq_nonneg ‖a‖]
  have hmm : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), mirror (mirror x) = x := fun x => by
    ext i
    induction i using Fin.cases <;> simp
  have he := hΦ.even b hb (‖seamDifference (h • normalVector) a‖⁻¹ •
    seamDifference (h • normalVector) a) (by simp [norm_smul, hne])
    (by simpa [seamDifference] using mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hh.le)
    fun i => mirror (w i)
  simp only [hmm, map_smul, ← smul_neg] at he
  simp only [fibrePart, hu, norm_neg, norm_mirror, he]

omit hΦ in
/-- A point at a positive height is off the seam. -/
theorem seamDifference_ne_zero {h : ℝ} (hh : h ≠ 0) (a : EuclideanSpace ℝ (Fin n)) :
    seamDifference (h • normalVector) a ≠ 0 := fun h0 => hh (by
  simpa [seamDifference] using congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) h0)

/-- The value of a kernel is continuous in the seam point. -/
theorem continuousOn_kernelValue (ρ : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin (n + 1))) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : ∀ α ∈ s, seamDifference v α ≠ 0 ∧ kernelPoint ρ b v α ∈ polarDomain ε z₀)
    (q : Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun α => kernelValue Φ ρ b v α q) s := by
  have hd : ContinuousOn (fun α => seamDifference v α) s :=
    (continuous_const.sub seamInclusion.continuous).continuousOn
  have hi : ContinuousOn (fun α => ‖seamDifference v α‖⁻¹) s :=
    hd.norm.inv₀ fun α hα => norm_ne_zero_iff.2 (hs α hα).1
  refine hΦ.continuousOn_apply ?_ (fun α hα => (hs α hα).2) (continuousOn_pi.2 fun i => ?_)
  · exact (continuousOn_const.mul hd.norm).prodMk
      ((continuousOn_const.add (continuousOn_id.const_smul ρ)).prodMk (hi.smul hd))
  · have h1 : ContinuousOn (fun α => (q i).1.1 * ‖seamDifference v α‖) s :=
      continuousOn_const.mul hd.norm
    have h2 : ContinuousOn (fun α : EuclideanSpace ℝ (Fin n) =>
        (q i).1.2.1 + (q i).1.1 • α + ρ • (q i).2) s :=
      (continuousOn_const.add (continuousOn_id.const_smul (q i).1.1)).add continuousOn_const
    have h3 : ContinuousOn (fun α => ‖seamDifference v α‖⁻¹ • relativeVelocity (q i)) s :=
      hi.smul continuousOn_const
    exact h1.prodMk (h2.prodMk h3)

/-- The fibre part at a positive height is continuous in the seam point. -/
theorem continuous_fibrePart {b : EuclideanSpace ℝ (Fin n)} (hε : 0 ≤ ε)
    (hb : b ∈ closedBall z₀ ε) {h : ℝ} (hh : 0 < h)
    (w : Fin n → EuclideanSpace ℝ (Fin (n + 1))) : Continuous fun a => fibrePart Φ b h w a := by
  have hd : Continuous fun a : EuclideanSpace ℝ (Fin n) => seamDifference (h • normalVector) a :=
    continuous_const.sub seamInclusion.continuous
  have hne : ∀ a : EuclideanSpace ℝ (Fin n), ‖seamDifference (h • normalVector) a‖ ≠ 0 := fun a =>
    norm_ne_zero_iff.2 (seamDifference_ne_zero hh.ne' a)
  exact ((hd.norm.pow n).inv₀ fun a => pow_ne_zero _ (hne a)).mul
    (continuousOn_univ.1 (hΦ.continuousOn_apply (continuous_const.prodMk
      (continuous_const.prodMk ((hd.norm.inv₀ hne).smul hd))).continuousOn
      (fun a _ => fibrePoint_mem hε hb hh.le (seamDifference_ne_zero hh.ne' a)) continuousOn_const))

variable {T : Type*} {F : Filter T} [F.NeBot]

/-- The value of a kernel follows its arguments off the singular point. -/
theorem tendsto_kernelValue {ρ : T → ℝ} {b α : T → EuclideanSpace ℝ (Fin n)}
    {v : T → EuclideanSpace ℝ (Fin (n + 1))}
    {q : T → Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)} {ρ₀ : ℝ}
    {b₀ α₀ : EuclideanSpace ℝ (Fin n)} {v₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {q₀ : Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)} (hρ : Tendsto ρ F (𝓝 ρ₀))
    (hb : Tendsto b F (𝓝 b₀)) (hv : Tendsto v F (𝓝 v₀)) (hα : Tendsto α F (𝓝 α₀))
    (hq : Tendsto q F (𝓝 q₀)) (hne : seamDifference v₀ α₀ ≠ 0)
    (hmem : ∀ᶠ t in F, kernelPoint (ρ t) (b t) (v t) (α t) ∈ polarDomain ε z₀) :
    Tendsto (fun t => kernelValue Φ (ρ t) (b t) (v t) (α t) (q t)) F
      (𝓝 (kernelValue Φ ρ₀ b₀ v₀ α₀ q₀)) := by
  have hd : Tendsto (fun t => seamDifference (v t) (α t)) F (𝓝 (seamDifference v₀ α₀)) :=
    hv.sub ((seamInclusion.continuous.tendsto _).comp hα)
  have hi := hd.norm.inv₀ (norm_ne_zero_iff.2 hne)
  refine hΦ.tendsto_apply ((hρ.mul hd.norm).prodMk_nhds
    ((hb.add (hρ.smul hα)).prodMk_nhds (hi.smul hd))) hmem (tendsto_pi_nhds.2 fun i => ?_)
  have hqi := tendsto_pi_nhds.1 hq i
  have h1 : Tendsto (fun t => (q t i).1.1) F (𝓝 (q₀ i).1.1) := hqi.fst_nhds.fst_nhds
  have h2 : Tendsto (fun t => (q t i).1.2.1) F (𝓝 (q₀ i).1.2.1) :=
    hqi.fst_nhds.snd_nhds.fst_nhds
  have h3 : Tendsto (fun t => (q t i).2) F (𝓝 (q₀ i).2) := hqi.snd_nhds
  have h4 : Tendsto (fun t => relativeVelocity (q t i)) F (𝓝 (relativeVelocity (q₀ i))) :=
    (relativeVelocity.continuous.tendsto _).comp hqi
  exact (h1.mul hd.norm).prodMk_nhds
    (((h2.add (h1.smul hα)).add (hρ.smul h3)).prodMk_nhds (hi.smul h4))

/-- The fibre part follows its arguments off the singular point. -/
theorem tendsto_fibrePart (hε : 0 ≤ ε) {b : T → EuclideanSpace ℝ (Fin n)} {h : T → ℝ}
    {w : T → Fin n → EuclideanSpace ℝ (Fin (n + 1))} {b₀ : EuclideanSpace ℝ (Fin n)} {h₀ : ℝ}
    {w₀ : Fin n → EuclideanSpace ℝ (Fin (n + 1))} (hb : Tendsto b F (𝓝 b₀))
    (hbmem : ∀ᶠ t in F, b t ∈ closedBall z₀ ε) (hh : Tendsto h F (𝓝 h₀))
    (hpos : ∀ᶠ t in F, 0 < h t) (hw : Tendsto w F (𝓝 w₀)) {a : EuclideanSpace ℝ (Fin n)}
    (hne : seamDifference (h₀ • normalVector) a ≠ 0) :
    Tendsto (fun t => fibrePart Φ (b t) (h t) (w t) a) F (𝓝 (fibrePart Φ b₀ h₀ w₀ a)) := by
  have hd : Tendsto (fun t => seamDifference (h t • normalVector) a) F
      (𝓝 (seamDifference (h₀ • normalVector) a)) := (hh.smul_const _).sub tendsto_const_nhds
  have hne' := norm_ne_zero_iff.2 hne
  refine ((hd.norm.pow n).inv₀ (pow_ne_zero _ hne')).mul (hΦ.tendsto_apply
    (tendsto_const_nhds.prodMk_nhds (hb.prodMk_nhds ((hd.norm.inv₀ hne').smul hd))) ?_
    (tendsto_pi_nhds.2 fun i => tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.1 hw i))))
  filter_upwards [hbmem, hpos] with t ht ht0
  exact fibrePoint_mem hε ht ht0.le (seamDifference_ne_zero ht0.ne' a)

/-- The symmetrised fibre part at height one is at most the kernel at height one. -/
theorem abs_fibrePart_add_mirror_le {b : EuclideanSpace ℝ (Fin n)} (hε : 0 ≤ ε)
    (hb : b ∈ closedBall z₀ ε) {w : Fin n → EuclideanSpace ℝ (Fin (n + 1))} {B : ℝ}
    (hw : ∀ i, ‖w i‖ ≤ B) (z : EuclideanSpace ℝ (Fin n)) :
    |fibrePart Φ b 1 w z + fibrePart Φ b 1 (fun i => mirror (w i)) z| ≤
      4 * L * B ^ n * seamKernel 1 z := by
  have hne := seamDifference_ne_zero (n := n) one_ne_zero z
  have hθ := (fibrePoint_mem (ε := ε) (z₀ := z₀) hε hb zero_le_one hne).2.2
  have hL := hΦ.nonneg
  simp only [fibrePart, ← mul_add, abs_mul]
  rw [← inv_norm_pow_eq_seamKernel, pow_succ, mul_inv,
    abs_of_nonneg (inv_nonneg.2 (pow_nonneg (norm_nonneg _) _))]
  refine (mul_le_mul_of_nonneg_left (hΦ.abs_symmetrised_le hε hb hθ.1 hθ.2 w)
    (by positivity)).trans ?_
  set e := seamDifference ((1 : ℝ) • normalVector) z
  rw [show (‖e‖⁻¹ • e) 0 = ‖e‖⁻¹ by simp [e, seamDifference]]
  have hP : ∏ i, ‖w i‖ ≤ B ^ n :=
    (Finset.prod_le_prod (g := fun _ => B) (fun i _ => norm_nonneg _) fun i _ => hw i).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have h0 : 0 ≤ (‖e‖ ^ n)⁻¹ * ‖e‖⁻¹ * (4 * L) := by positivity
  calc (‖e‖ ^ n)⁻¹ * (4 * L * ‖e‖⁻¹ * ∏ i, ‖w i‖)
      = (‖e‖ ^ n)⁻¹ * ‖e‖⁻¹ * (4 * L) * ∏ i, ‖w i‖ := by ring
    _ ≤ (‖e‖ ^ n)⁻¹ * ‖e‖⁻¹ * (4 * L) * B ^ n := mul_le_mul_of_nonneg_left hP h0
    _ = _ := by ring

omit hΦ in
/-- A cut-off of a function continuous on the double ball is integrable. -/
theorem integrable_radialCutoff_mul {δ : ℝ} (hδ : 0 < δ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closedBall 0 (2 * δ))) :
    Integrable fun a => radialCutoff δ a * f a :=
  (((continuous_radialCutoff δ).continuousOn.mul hf).integrableOn_compact
    (isCompact_closedBall _ _)).integrable_of_forall_notMem_eq_zero fun _ ha => mul_eq_zero_of_left
      (radialCutoff_eq_zero hδ (le_of_lt (not_le.1 fun hle =>
        ha (mem_closedBall_zero_iff.2 hle)))) _

variable [F.IsCountablyGenerated]

/-- **The fibre part has a limit at height zero.** -/
theorem exists_tendsto_integral_fibrePart (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ)
    {b : T → EuclideanSpace ℝ (Fin n)} {h : T → ℝ}
    {w : T → Fin n → EuclideanSpace ℝ (Fin (n + 1))} {b₀ : EuclideanSpace ℝ (Fin n)}
    {w₀ : Fin n → EuclideanSpace ℝ (Fin (n + 1))} (hb : Tendsto b F (𝓝 b₀))
    (hbmem : ∀ᶠ t in F, b t ∈ closedBall z₀ ε) (hh : Tendsto h F (𝓝 0))
    (hpos : ∀ᶠ t in F, 0 < h t) (hw : Tendsto w F (𝓝 w₀)) :
    ∃ y, Tendsto (fun t => ∫ a, radialCutoff δ a * fibrePart Φ (b t) (h t) (w t) a) F (𝓝 y) := by
  have hw' : Tendsto (fun t i => mirror (w t i)) F (𝓝 fun i => mirror (w₀ i)) :=
    tendsto_pi_nhds.2 fun i => (mirror.continuous.tendsto _).comp (tendsto_pi_nhds.1 hw i)
  have hev : ∀ᶠ t in F, ∀ i, ‖w t i‖ ≤ ‖w₀‖ + 1 := by
    filter_upwards [hw.norm.eventually (ge_mem_nhds (lt_add_one ‖w₀‖))] with t ht i
    exact (norm_le_pi_norm _ i).trans ht
  refine ⟨1 / 2 * ∫ z, (fibrePart Φ b₀ 1 w₀ z + fibrePart Φ b₀ 1 (fun i => mirror (w₀ i)) z), ?_⟩
  have hlim : Tendsto (fun t => ∫ z, radialCutoff δ (h t • z) *
      (fibrePart Φ (b t) 1 (w t) z + fibrePart Φ (b t) 1 (fun i => mirror (w t i)) z)) F
      (𝓝 (∫ z, (fibrePart Φ b₀ 1 w₀ z + fibrePart Φ b₀ 1 (fun i => mirror (w₀ i)) z))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => 4 * L * (‖w₀‖ + 1) ^ n * seamKernel 1 z) ?_ ?_
      ((integrable_seamKernel one_pos).const_mul _) (ae_of_all _ fun z => ?_)
    · filter_upwards [hbmem] with t ht
      exact (((continuous_radialCutoff δ).comp (continuous_const_smul (h t))).mul
        ((continuous_fibrePart hΦ hε ht one_pos _).add
          (continuous_fibrePart hΦ hε ht one_pos _))).aestronglyMeasurable
    · filter_upwards [hbmem, hev] with t ht hwt
      refine ae_of_all _ fun z => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_radialCutoff_le δ _)).trans
        (abs_fibrePart_add_mirror_le hΦ hε ht hwt z)
    · have h1 : Tendsto (fun t => radialCutoff δ (h t • z)) F (𝓝 1) := by
        have := ((continuous_radialCutoff δ).tendsto _).comp (hh.smul_const z)
        rwa [zero_smul, radialCutoff_eq_one hδ (by simp [hδ.le])] at this
      have hne := seamDifference_ne_zero (n := n) one_ne_zero z
      have h2 := tendsto_fibrePart hΦ hε hb hbmem tendsto_const_nhds
        (Eventually.of_forall fun _ => one_pos) hw hne
      have h3 := tendsto_fibrePart hΦ hε hb hbmem tendsto_const_nhds
        (Eventually.of_forall fun _ => one_pos) hw' hne
      simpa using h1.mul (h2.add h3)
  refine (hlim.const_mul (1 / 2)).congr' ?_
  filter_upwards [hpos, hbmem] with t ht htb
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun a =>
    radialCutoff δ a * fibrePart Φ (b t) (h t) (w t) a
  have hfi : Integrable f :=
    integrable_radialCutoff_mul hδ (continuous_fibrePart hΦ hε htb ht _).continuousOn
  have hsym : ∫ a, f a = 1 / 2 * ∫ a, (f a + f (-a)) := by
    rw [integral_add hfi hfi.comp_neg, integral_neg_eq_self f volume]
    ring
  have hscale : ∫ a, (f a + f (-a)) = h t ^ n * ∫ z, (f (h t • z) + f (-(h t • z))) := by
    rw [Measure.integral_comp_smul_of_nonneg volume (fun a => f a + f (-a)) (h t) (hR := ht.le),
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]
  show _ = ∫ a, f a
  rw [hsym, hscale, ← integral_const_mul (h t ^ n)]
  refine congrArg (1 / 2 * ·) (integral_congr_ae (ae_of_all _ fun z => ?_))
  set e := seamDifference ((1 : ℝ) • normalVector) z
  have hz : seamDifference (h t • normalVector) (h t • z) = h t • e := by
    simp [e, seamDifference, smul_sub]
  have hscaled : ∀ u, h t ^ n * fibrePart Φ (b t) (h t) u (h t • z) = fibrePart Φ (b t) 1 u z :=
    fun u => by
    simp only [fibrePart, hz, norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_pow, mul_inv]
    rw [show (h t)⁻¹ * ‖e‖⁻¹ * h t = ‖e‖⁻¹ by field_simp, ← mul_assoc,
      mul_inv_cancel_left₀ (pow_ne_zero _ ht.ne')]
  simp only [f, radialCutoff_neg, fibrePart_neg hΦ htb ht, mul_add]
  rw [mul_left_comm (h t ^ n), hscaled, mul_left_comm (h t ^ n), hscaled]

omit [F.NeBot] [F.IsCountablyGenerated] in
/-- A kernel differs from its fibre part by one order less. -/
theorem abs_kernelValue_sub_fibrePart_le (hε : 0 ≤ ε) {ρ R B : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ ≤ R)
    (hR : 1 ≤ R) (hB : 0 ≤ B) {b : EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : 0 < v 0) {a : EuclideanSpace ℝ (Fin n)}
    (hb : b + ρ • horizontal v ∈ closedBall z₀ ε)
    (hdom : kernelPoint ρ b v (horizontal v + a) ∈ polarDomain ε z₀)
    (hN : ‖seamDifference (v 0 • normalVector) a‖ ≤ R) (hα : ‖horizontal v + a‖ ≤ R)
    {q : Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)} (hq : ∀ i, ‖q i‖ ≤ B) :
    |kernelValue Φ ρ b v (horizontal v + a) q -
        fibrePart Φ (b + ρ • horizontal v) (v 0) (fun i => relativeVelocity (q i)) a| ≤
      L * ((6 * R ^ 2 * B) ^ n * R ^ 2 + n * (6 * R ^ 2 * B) ^ (n - 1) * (4 * R * B)) *
        (‖seamDifference (v 0 • normalVector) a‖ ^ (n - 1))⁻¹ := by
  set u := seamDifference (v 0 • normalVector) a
  set N := ‖u‖ with hNdef
  have hN0 : 0 < N := norm_pos_iff.2 fun h0 => by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) h0
    simp [u, seamDifference] at this
    linarith
  set X : Fin n → PolarVector n := fun i => kernelVelocity ρ v (horizontal v + a) (q i)
  set Y : Fin n → PolarVector n := fun i => (0, (0, N⁻¹ • relativeVelocity (q i)))
  have hfib : fibrePart Φ (b + ρ • horizontal v) (v 0) (fun i => relativeVelocity (q i)) a =
      Φ (0, (b + ρ • horizontal v, N⁻¹ • u)) Y := by
    rw [show Y = fun i => N⁻¹ • ((0, (0, relativeVelocity (q i))) : PolarVector n) from
      funext fun i => by simp [Y]]
    erw [(Φ (0, (b + ρ • horizontal v, N⁻¹ • u))).toMultilinearMap.map_smul_univ]
    simp [fibrePart, u, N]
  rw [hfib, kernelValue]
  have hrel : ∀ i, ‖relativeVelocity (q i)‖ ≤ 2 * B := fun i => by
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    refine add_le_add ?_ ?_
    · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (hq i)
    · exact (norm_seamInclusion _).le.trans ((le_max_right _ _).trans (hq i))
  have hscaled : ∀ i, ‖N⁻¹ • relativeVelocity (q i)‖ ≤ 6 * R ^ 2 * B / N := fun i => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hN0.le, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ((hrel i).trans ?_) hN0.le
    nlinarith [mul_le_mul hR hR zero_le_one (by linarith)]
  have hrest : ∀ i, ‖(q i).1.1 * N‖ ≤ 4 * R * B ∧
      ‖(q i).1.2.1 + (q i).1.1 • (horizontal v + a) + ρ • (q i).2‖ ≤ 4 * R * B := fun i => by
    have h1 : ‖(q i).1.1‖ ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans (hq i)
    have h2 : ‖(q i).1.2.1‖ ≤ B :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (hq i)
    have h3 : ‖(q i).2‖ ≤ B := (le_max_right _ _).trans (hq i)
    have hBR : B ≤ R * B := le_mul_of_one_le_left hB hR
    constructor
    · rw [norm_mul, Real.norm_of_nonneg hN0.le]
      nlinarith [mul_le_mul h1 hN hN0.le hB]
    · refine norm_add₃_le.trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ]
      nlinarith [mul_le_mul h1 hα (norm_nonneg _) hB, mul_le_mul hρR h3 (norm_nonneg _)
        (by linarith)]
  have hle : 4 * R * B ≤ 6 * R ^ 2 * B / N := by
    rw [le_div_iff₀ hN0]
    nlinarith [mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * R) hB)]
  have hB' : 0 ≤ 6 * R ^ 2 * B / N := by positivity
  have hXY : ∀ i, ‖X i‖ ≤ 6 * R ^ 2 * B / N ∧ ‖Y i‖ ≤ 6 * R ^ 2 * B / N ∧
      ‖X i - Y i‖ ≤ 4 * R * B := fun i => by
    have hX : X i = ((q i).1.1 * N, ((q i).1.2.1 + (q i).1.1 • (horizontal v + a) + ρ • (q i).2,
        N⁻¹ • relativeVelocity (q i))) := by
      simp [X, kernelVelocity, seamDifference_horizontal_add, u, N]
    refine ⟨?_, ?_, ?_⟩
    · rw [hX]
      exact max_le ((hrest i).1.trans hle) (max_le ((hrest i).2.trans hle) (hscaled i))
    · exact max_le (by simpa [Y] using hB') (max_le (by simpa [Y] using hB') (hscaled i))
    · rw [hX]
      refine max_le (by simpa [Y] using (hrest i).1) (max_le (by simpa [Y] using (hrest i).2) ?_)
      simp only [Y, Prod.snd_sub, sub_self, norm_zero]
      positivity
  refine (hΦ.abs_apply_sub_le hdom (fibrePoint_mem hε hb hv.le (norm_pos_iff.1 hN0))
    ((pi_norm_le_iff_of_nonneg hB').2 fun i => (hXY i).1)
    ((pi_norm_le_iff_of_nonneg hB').2 fun i => (hXY i).2.1)).trans ?_
  have hdist : ‖kernelPoint ρ b v (horizontal v + a) - (0, (b + ρ • horizontal v, N⁻¹ • u))‖ ≤
      R * N := by
    rw [kernelPoint, seamDifference_horizontal_add, ← hNdef]
    refine max_le ?_ (max_le ?_ ?_)
    · simp only [Prod.fst_sub, sub_zero, norm_mul, Real.norm_of_nonneg hρ,
        Real.norm_of_nonneg hN0.le]
      exact mul_le_mul_of_nonneg_right hρR hN0.le
    · simp only [Prod.snd_sub, Prod.fst_sub, add_sub_add_left_eq_sub, ← smul_sub,
        add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ]
      exact mul_le_mul hρR (norm_le_norm_seamDifference _ a) (norm_nonneg _) (by linarith)
    · simp only [Prod.snd_sub, sub_self, norm_zero, u]
      positivity
  rw [mul_assoc L]
  refine mul_le_mul_of_nonneg_left ?_ hΦ.nonneg
  rw [add_mul, div_pow, div_pow]
  refine add_le_add ?_ ?_
  · calc (6 * R ^ 2 * B) ^ n / N ^ n *
          ‖kernelPoint ρ b v (horizontal v + a) - (0, (b + ρ • horizontal v, N⁻¹ • u))‖
        ≤ (6 * R ^ 2 * B) ^ n / N ^ n * (R * N) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (6 * R ^ 2 * B) ^ n * R * ((N ^ n)⁻¹ * N) := by ring
      _ ≤ (6 * R ^ 2 * B) ^ n * R * (R * (N ^ (n - 1))⁻¹) :=
          mul_le_mul_of_nonneg_left (inv_pow_mul_le hN0 hN hR n) (by positivity)
      _ = _ := by ring
  · calc (n : ℝ) * ((6 * R ^ 2 * B) ^ (n - 1) / N ^ (n - 1)) * ‖X - Y‖
        ≤ (n : ℝ) * ((6 * R ^ 2 * B) ^ (n - 1) / N ^ (n - 1)) * (4 * R * B) :=
          mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2
            fun i => (hXY i).2.2) (by positivity)
      _ = _ := by ring

omit [F.NeBot] [F.IsCountablyGenerated] in
/-- The product with a Lipschitz factor less the frozen fibre part is one order less singular. -/
theorem abs_mul_sub_fibrePart_mul_le (hε : 0 ≤ ε) {ρ R B K : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ ≤ R)
    (hR : 1 ≤ R) (hB : 0 ≤ B) {b : EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : 0 < v 0) {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0)
    (hb : b + ρ • horizontal v ∈ closedBall z₀ ε)
    (hdom : kernelPoint ρ b v (horizontal v + a) ∈ polarDomain ε z₀)
    (hN : ‖seamDifference (v 0 • normalVector) a‖ ≤ R) (hα : ‖horizontal v + a‖ ≤ R)
    {q : Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)} (hq : ∀ i, ‖q i‖ ≤ B) {x y : ℝ}
    (hK : 0 ≤ K) (hx : |x| ≤ K) (hxy : |x - y| ≤ K * ‖a‖) :
    |kernelValue Φ ρ b v (horizontal v + a) q * x -
        fibrePart Φ (b + ρ • horizontal v) (v 0) (fun i => relativeVelocity (q i)) a * y| ≤
      (L * ((6 * R ^ 2 * B) ^ n * R ^ 2 + n * (6 * R ^ 2 * B) ^ (n - 1) * (4 * R * B)) * K +
        L * (2 * B) ^ n * K * R) * (‖a‖ ^ (n - 1))⁻¹ := by
  set P := kernelValue Φ ρ b v (horizontal v + a) q
  set P₀ := fibrePart Φ (b + ρ • horizontal v) (v 0) (fun i => relativeVelocity (q i)) a
  set N := ‖seamDifference (v 0 • normalVector) a‖
  have hL := hΦ.nonneg
  have hne := seamDifference_ne_zero hv.ne' a
  have hN0 : 0 < N := norm_pos_iff.2 hne
  have haN : ‖a‖ ≤ N := norm_le_norm_seamDifference _ a
  have hdiff := abs_kernelValue_sub_fibrePart_le hΦ hε hρ hρR hR hB hv hb hdom hN hα hq
  have hfib : |P₀| ≤ L * (2 * B) ^ n * (N ^ n)⁻¹ := abs_fibrePart_le hΦ hε hb hv.le hne fun i => by
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_left _ _)).trans (hq i)) ((norm_seamInclusion _).le.trans
        ((le_max_right _ _).trans (hq i)))
  calc |P * x - P₀ * y| = |(P - P₀) * x + P₀ * (x - y)| := by ring_nf
    _ ≤ |P - P₀| * K + L * (2 * B) ^ n * (N ^ n)⁻¹ * (K * N) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (mul_le_mul hfib
          (hxy.trans (mul_le_mul_of_nonneg_left haN hK)) (abs_nonneg _) (by positivity))
    _ ≤ L * ((6 * R ^ 2 * B) ^ n * R ^ 2 + n * (6 * R ^ 2 * B) ^ (n - 1) * (4 * R * B)) *
          (N ^ (n - 1))⁻¹ * K + L * (2 * B) ^ n * K * (R * (N ^ (n - 1))⁻¹) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hdiff hK) ?_
        rw [show L * (2 * B) ^ n * (N ^ n)⁻¹ * (K * N) =
          L * (2 * B) ^ n * K * ((N ^ n)⁻¹ * N) by ring]
        exact mul_le_mul_of_nonneg_left (inv_pow_mul_le hN0 hN hR n) (by positivity)
    _ = (L * ((6 * R ^ 2 * B) ^ n * R ^ 2 + n * (6 * R ^ 2 * B) ^ (n - 1) * (4 * R * B)) * K +
          L * (2 * B) ^ n * K * R) * (N ^ (n - 1))⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (norm_pos_iff.2 ha) _)
        (pow_le_pow_left₀ (norm_nonneg _) haN _)) (by positivity)

/-- **A kernel near its singular point against a Lipschitz factor has a limit at height zero.** -/
theorem exists_tendsto_integral_near (hn : 0 < n) (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ) {ρ : T → ℝ}
    {b : T → EuclideanSpace ℝ (Fin n)} {v : T → EuclideanSpace ℝ (Fin (n + 1))}
    {q : T → Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)}
    {Q : T → EuclideanSpace ℝ (Fin n) → ℝ} {Q₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ρ₀ K : ℝ}
    {b₀ : EuclideanSpace ℝ (Fin n)} {v₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {q₀ : Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)} (hρ : Tendsto ρ F (𝓝 ρ₀))
    (hb : Tendsto b F (𝓝 b₀)) (hv : Tendsto v F (𝓝 v₀)) (hq : Tendsto q F (𝓝 q₀))
    (hv₀ : v₀ 0 = 0) (hpos : ∀ᶠ t in F, 0 < v t 0)
    (hbase : ∀ᶠ t in F, b t + ρ t • horizontal (v t) ∈ closedBall z₀ ε)
    (hdom : ∀ᶠ t in F, 0 ≤ ρ t ∧ ∀ a, ‖a‖ ≤ 2 * δ →
      kernelPoint (ρ t) (b t) (v t) (horizontal (v t) + a) ∈ polarDomain ε z₀)
    (hQ : ∀ a, ‖a‖ ≤ 2 * δ → Tendsto (fun t => Q t a) F (𝓝 (Q₀ a)))
    (hQK : ∀ᶠ t in F, ∀ a a', ‖a‖ ≤ 2 * δ → ‖a'‖ ≤ 2 * δ →
      |Q t a| ≤ K ∧ |Q t a - Q t a'| ≤ K * ‖a - a'‖) :
    ∃ y, Tendsto (fun t => ∫ a, radialCutoff δ a *
      (kernelValue Φ (ρ t) (b t) (v t) (horizontal (v t) + a) (q t) * Q t a)) F (𝓝 y) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hheight : Tendsto (fun t => v t 0) F (𝓝 0) := by
    have := ((PiLp.continuous_apply 2 _ 0).tendsto v₀).comp hv
    rwa [hv₀] at this
  have hhor : Tendsto (fun t => horizontal (v t)) F (𝓝 (horizontal v₀)) :=
    (horizontal.continuous.tendsto _).comp hv
  have hβ : Tendsto (fun t => b t + ρ t • horizontal (v t)) F (𝓝 (b₀ + ρ₀ • horizontal v₀)) :=
    hb.add (hρ.smul hhor)
  have hw : Tendsto (fun t i => relativeVelocity (q t i)) F
      (𝓝 fun i => relativeVelocity (q₀ i)) := tendsto_pi_nhds.2 fun i =>
    (relativeVelocity.continuous.tendsto _).comp (tendsto_pi_nhds.1 hq i)
  obtain ⟨y, hy⟩ := exists_tendsto_integral_fibrePart hΦ hε hδ hβ hbase hheight hpos hw
  obtain ⟨t₀, ht₀⟩ := hQK.exists
  have hK : 0 ≤ K := (abs_nonneg _).trans (ht₀ 0 0 (by simp [hδ.le]) (by simp [hδ.le])).1
  set R := ‖v₀‖ + 4 * δ + |ρ₀| + 3
  set B := ‖q₀‖ + 1
  have hR : 1 ≤ R := by simp only [R]; linarith [abs_nonneg ρ₀, norm_nonneg v₀]
  have hsmall : ∀ᶠ t in F, ρ t ≤ R ∧ (∀ i, ‖q t i‖ ≤ B) ∧ ∀ a : EuclideanSpace ℝ (Fin n),
      ‖a‖ ≤ 2 * δ → ‖seamDifference (v t 0 • normalVector) a‖ ≤ R ∧
        ‖horizontal (v t) + a‖ ≤ R := by
    filter_upwards [hρ.eventually (ge_mem_nhds (show ρ₀ < R by
        simp only [R]; linarith [le_abs_self ρ₀, norm_nonneg v₀])),
      hq.norm.eventually (ge_mem_nhds (lt_add_one ‖q₀‖)),
      hv.norm.eventually (ge_mem_nhds (lt_add_one ‖v₀‖))] with t h1 h2 h3
    refine ⟨h1, fun i => (norm_le_pi_norm _ i).trans h2, fun a ha => ⟨?_, ?_⟩⟩
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_normalVector, norm_seamInclusion, mul_one, Real.norm_eq_abs]
      simp only [R]; linarith [abs_nonneg ρ₀, abs_apply_zero_le (v t)]
    · have hh : ‖horizontal (v t)‖ ≤ ‖v t‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_height_horizontal (v t)]
        exact le_add_of_nonneg_left (sq_nonneg _)
      refine (norm_add_le _ _).trans ?_
      simp only [R]; linarith [abs_nonneg ρ₀]
  set C := L * ((6 * R ^ 2 * B) ^ n * R ^ 2 + n * (6 * R ^ 2 * B) ^ (n - 1) * (4 * R * B)) * K +
    L * (2 * B) ^ n * K * R
  have hev : ∀ᶠ t in F,
      Integrable (fun a => radialCutoff δ a *
        fibrePart Φ (b t + ρ t • horizontal (v t)) (v t 0) (fun i => relativeVelocity (q t i)) a) ∧
      Integrable (fun a => radialCutoff δ a *
        (kernelValue Φ (ρ t) (b t) (v t) (horizontal (v t) + a) (q t) * Q t a -
          fibrePart Φ (b t + ρ t • horizontal (v t)) (v t 0) (fun i => relativeVelocity (q t i)) a *
            Q t 0)) ∧
      ∀ᵐ a, ‖radialCutoff δ a *
        (kernelValue Φ (ρ t) (b t) (v t) (horizontal (v t) + a) (q t) * Q t a -
          fibrePart Φ (b t + ρ t • horizontal (v t)) (v t 0) (fun i => relativeVelocity (q t i)) a *
            Q t 0)‖ ≤
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * δ)).indicator
            (fun a => C * (‖a‖ ^ (n - 1))⁻¹) a := by
    filter_upwards [hpos, hbase, hdom, hQK, hsmall] with t ht htb ⟨htρ, htd⟩ htQ ⟨h1, h2, h3⟩
    have hcQ : ContinuousOn (Q t) (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * δ)) :=
      (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun a ha a' ha' => by
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hK]
        exact (htQ a a' (mem_closedBall_zero_iff.1 ha)
          (mem_closedBall_zero_iff.1 ha')).2).continuousOn
    have hcP : ContinuousOn (fun a => kernelValue Φ (ρ t) (b t) (v t) (horizontal (v t) + a) (q t))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * δ)) :=
      (continuousOn_kernelValue hΦ (ρ t) (b t) (v t)
        (s := (fun α => α - horizontal (v t)) ⁻¹' closedBall 0 (2 * δ)) (fun α hα => by
          have hd := htd _ (mem_closedBall_zero_iff.1 hα)
          rw [add_sub_cancel] at hd
          refine ⟨fun h0 => ?_, hd⟩
          have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) h0
          simp [seamDifference] at this
          linarith) (q t)).comp (continuous_const.add continuous_id).continuousOn
            fun a ha => by simpa using ha
    have hcP₀ := continuous_fibrePart hΦ hε htb ht fun i => relativeVelocity (q t i)
    refine ⟨integrable_radialCutoff_mul hδ hcP₀.continuousOn, integrable_radialCutoff_mul hδ
      ((hcP.mul hcQ).sub (hcP₀.continuousOn.mul continuousOn_const)), ?_⟩
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with a ha0
    by_cases ha : a ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * δ)
    swap
    · rw [indicator_of_notMem ha, radialCutoff_eq_zero hδ (le_of_lt (not_le.1 fun hle =>
        ha (mem_closedBall_zero_iff.2 hle))), zero_mul, norm_zero]
    rw [indicator_of_mem ha, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have ha' := mem_closedBall_zero_iff.1 ha
    obtain ⟨hQa, hQd⟩ := htQ a 0 ha' (by simp [hδ.le])
    rw [sub_zero] at hQd
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_radialCutoff_le δ _)).trans
      (abs_mul_sub_fibrePart_mul_le hΦ hε htρ h1 hR (by positivity) ht ha0 htb (htd a ha')
        (h3 a ha').1 (h3 a ha').2 h2 hK hQa hQd)
  have hg : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * δ)).indicator
      fun a => C * (‖a‖ ^ (n - 1))⁻¹) :=
    IntegrableOn.integrable_indicator (((integrableOn_inv_norm_pow n (3 * δ)).mono_set
      (closedBall_subset_ball (by linarith))).const_mul C) measurableSet_closedBall
  have hlim := tendsto_integral_filter_of_dominated_convergence (l := F)
    (f := fun a => radialCutoff δ a *
      (kernelValue Φ ρ₀ b₀ v₀ (horizontal v₀ + a) q₀ * Q₀ a -
        fibrePart Φ (b₀ + ρ₀ • horizontal v₀) 0 (fun i => relativeVelocity (q₀ i)) a * Q₀ 0))
    _ (hev.mono fun t ht => ht.2.1.aestronglyMeasurable) (hev.mono fun t ht => ht.2.2) hg (by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
        with a ha0
      rcases lt_or_ge (2 * δ) ‖a‖ with hbig | hball
      · simp [radialCutoff_eq_zero hδ hbig.le]
      have hne : seamDifference ((0 : ℝ) • normalVector : EuclideanSpace ℝ (Fin (n + 1))) a ≠ 0 :=
        fun h0 => ha0 (norm_le_zero_iff.1
          ((norm_le_norm_seamDifference 0 a).trans (le_of_eq (by rw [h0, norm_zero]))))
      have hne' : seamDifference v₀ (horizontal v₀ + a) ≠ 0 := by
        rwa [seamDifference_horizontal_add, hv₀]
      exact (((tendsto_kernelValue hΦ hρ hb hv (hhor.add_const a) hq hne'
        (hdom.mono fun t ht => ht.2 a hball)).mul (hQ a hball)).sub
          ((tendsto_fibrePart hΦ hε hβ hbase hheight hpos hw hne).mul
            (hQ 0 (by simp [hδ.le])))).const_mul _)
  refine ⟨_, (hlim.add (hy.mul (hQ 0 (by simp [hδ.le])))).congr' ?_⟩
  filter_upwards [hev] with t ht
  rw [← integral_mul_const, ← integral_add ht.2.1 (ht.1.mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  ring

end QuantisationTheory.BVBFV.CrossPropagator

end
