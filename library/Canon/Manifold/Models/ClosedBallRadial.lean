/-
Radial homeomorphisms of the closed ball.
-/
import Canon.Lemmas.Manifold.FrameFamily
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Models.ClosedBallInteriorChart
import Canon.Manifold.Models.ClosedBallOrientation
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial homeomorphisms of the closed ball

The map `v ↦ g ‖v‖ • v` is a homeomorphism of the closed unit ball that fixes the sphere if
`r ↦ r * g r` grows from `0` to `1`.  Two of them serve as examples: `v ↦ ‖v‖ ^ 2 • v` is smooth but
no immersion at the centre, and `v ↦ ((1 + ‖v‖) / 2) • v` is differentiable and preserves
orientation, but is not smooth at the centre.

## Main results

* `Manifold.ClosedBall.exists_homeomorph_radial`: the homeomorphisms.
* `Manifold.ClosedBall.preservesAt_of_val`: a map of the ball preserves orientation where it has
  positive determinant in space.
* `hasFDerivAt_norm_smul`: the derivative of `v ↦ ‖v‖ • v`.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

/-- The derivative of `v ↦ ‖v‖ • v`, also at the origin. -/
theorem hasFDerivAt_norm_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : V) :
    HasFDerivAt (fun w : V => ‖w‖ • w)
      (‖v‖ • ContinuousLinearMap.id ℝ V + (‖v‖⁻¹ • innerSL ℝ v).smulRight v) v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [norm_zero, zero_smul, inv_zero, ContinuousLinearMap.smulRight_zero, add_zero]
    refine HasFDerivAt.of_isLittleO ?_
    simp only [norm_zero, zero_smul, sub_zero, zero_apply]
    exact (Asymptotics.isLittleO_norm_pow_id one_lt_two).norm_left.congr_left
      (fun w => by simp [norm_smul, sq]) |>.of_norm_left
  · have h := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt (by simpa using hv)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine (h.smul (hasFDerivAt_id v)).congr_fderiv ?_
    ext w
    simp [mul_assoc]

namespace Manifold.ClosedBall

variable {n : ℕ}

/-- **Radial homeomorphisms:** the map `v ↦ g ‖v‖ • v` of the closed ball. -/
theorem exists_homeomorph_radial {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hm : StrictMonoOn (fun r => r * g r) (Icc 0 1)) (h1 : g 1 = 1) :
    ∃ h : ClosedBall n ≃ₜ ClosedBall n, ∀ x, (h x).val = g ‖x.val‖ • x.val := by
  have hn : ∀ x : ClosedBall n, ‖g ‖x.val‖ • x.val‖ = ‖x.val‖ * g ‖x.val‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (h0 _ (norm_nonneg _)), mul_comm]
  have hI : ∀ x : ClosedBall n, ‖x.val‖ ∈ Icc (0 : ℝ) 1 := fun x => ⟨norm_nonneg _, norm_val_le x⟩
  have hle : ∀ x : ClosedBall n, ‖g ‖x.val‖ • x.val‖ ≤ 1 := fun x => by
    rw [hn]
    simpa [h1] using hm.monotoneOn (hI x) (right_mem_Icc.2 zero_le_one) (norm_val_le x)
  let F : ClosedBall n → ClosedBall n := fun x => mk (g ‖x.val‖ • x.val) (hle x)
  have hF : Continuous F := isEmbedding_val.continuous_iff.2
    ((hg.comp continuous_val.norm).smul continuous_val)
  have hinj : Injective F := fun x y h => by
    have hv : g ‖x.val‖ • x.val = g ‖y.val‖ • y.val := congrArg val h
    have he : ‖x.val‖ = ‖y.val‖ := hm.injOn (hI x) (hI y) (by simp only [← hn, hv])
    rcases eq_or_ne ‖x.val‖ 0 with hx | hx
    · exact ext ((norm_eq_zero.1 hx).trans (norm_eq_zero.1 (he.symm.trans hx)).symm)
    · refine ext (smul_right_injective _ (?_ : g ‖x.val‖ ≠ 0) (hv.trans (by rw [he])))
      intro hz
      have := hm (left_mem_Icc.2 zero_le_one) (hI x) ((norm_nonneg _).lt_of_ne' hx)
      simp [hz] at this
  have hsurj : Surjective F := fun y => by
    obtain ⟨r, hr, hry⟩ := intermediate_value_Icc (zero_le_one' ℝ)
      (continuous_id.mul hg).continuousOn
      (show ‖y.val‖ ∈ Icc _ _ by simpa [h1] using norm_val_le y)
    replace hry : r * g r = ‖y.val‖ := hry
    rcases eq_or_ne ‖y.val‖ 0 with hy | hy
    · exact ⟨y, ext (by simp [F, norm_eq_zero.1 hy])⟩
    · have hx : ‖(r / ‖y.val‖) • y.val‖ = r := by
        rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hy, Real.norm_of_nonneg hr.1]
      refine ⟨mk ((r / ‖y.val‖) • y.val) (hx.le.trans hr.2), ext ?_⟩
      show g ‖(r / ‖y.val‖) • y.val‖ • (r / ‖y.val‖) • y.val = y.val
      rw [hx, smul_smul, mul_div_assoc', mul_comm, hry, div_self hy, one_smul]
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩), fun _ => rfl⟩

/-- The points of the closed ball, from space. -/
def ofSpace (v : EuclideanSpace ℝ (Fin n)) : ClosedBall n :=
  if hv : ‖v‖ ≤ 1 then mk v hv else mk 0 (by simp)

theorem val_ofSpace {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) : (ofSpace v).val = v := by
  rw [ofSpace, dif_pos hv, val_mk]

variable [NeZero n]

theorem contMDiffAt_ofSpace {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ ofSpace v :=
  (contMDiffOn_of_contMDiffOn_val (s := ball 0 1) (contMDiffOn_id.congr fun w hw =>
    val_ofSpace (by simpa using (mem_ball_zero_iff.1 hw).le))).contMDiffAt
      (isOpen_ball.mem_nhds (by simpa using hv))

/-- A map of the ball preserves orientation where it has positive determinant in space. -/
theorem preservesAt_of_val {h : ClosedBall n → ClosedBall n}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ∀ x, (h x).val = f x.val)
    {a : ClosedBall n} (ha : ‖(h a).val‖ < 1) (hd : DifferentiableAt ℝ f a.val)
    (hdet : 0 < (fderiv ℝ f a.val).det) :
    (orientation n).PreservesAt (orientation n) h a := by
  have hv : ∀ x : ClosedBall n, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) val x :=
    fun x => (contMDiff_val x).mdifferentiableAt (by simp)
  have hh : h = ofSpace ∘ f ∘ val := funext fun x => ext (by
    rw [comp_apply, comp_apply, ← hf, val_ofSpace (norm_val_le _)])
  have hhd : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) h a := by
    rw [hh]
    refine ((contMDiffAt_ofSpace ?_).mdifferentiableAt (by simp)).comp a
      (hd.mdifferentiableAt.comp a (hv a))
    rwa [comp_apply, ← hf]
  refine Orientation.PreservesAt.of_comp_left (preserves_val (h a)) ?_ (hv _) hhd
  rw [show val ∘ h = f ∘ val from funext hf]
  exact (Orientation.preservesAt_ofModel_of_det_pos _ hdet).comp (preserves_val a)
    hd.mdifferentiableAt (hv a)

/-- A map of the ball has derivative zero where it has derivative zero in space. -/
theorem mfderiv_eq_zero_of_val {h : ClosedBall n → ClosedBall n}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ∀ x, (h x).val = f x.val)
    {a : ClosedBall n} (hh : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) h a)
    (hd : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) a.val) :
    mfderiv (𝓡∂ n) (𝓡∂ n) h a = 0 := by
  have hv : ∀ x : ClosedBall n, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) val x :=
    fun x => (contMDiff_val x).mdifferentiableAt (by simp)
  have h₁ : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (val ∘ h) a _ :=
    (hv (h a)).hasMFDerivAt.comp a hh.hasMFDerivAt
  have h₂ := hd.hasMFDerivAt.comp a (hv a).hasMFDerivAt
  rw [← show val ∘ h = f ∘ val from funext hf] at h₂
  ext v : 1
  exact injective_mfderiv_val (h a) ((DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) v).trans
    (map_zero _).symm)

/-- The map `v ↦ ((1 + ‖v‖) / 2) • v` of the ball is not smooth at the centre: no map from the ball
to a manifold, of which a smooth function gives back a coordinate, is smooth after it. -/
theorem not_contMDiffAt_of_val {h : ClosedBall n → ClosedBall n}
    (hh : ∀ x, (h x).val = ((1 + ‖x.val‖) / 2) • x.val) {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {j : ClosedBall n → M'} {c : M' → ℝ} (hc : ContMDiff I' 𝓘(ℝ, ℝ) ∞ c)
    (i : Fin n) (hj : ∀ x, c (j x) = x.val i) :
    ¬ ContMDiffAt (𝓡∂ n) I' ∞ (j ∘ h) (ofSpace 0) := by
  intro hs
  let l : ℝ → EuclideanSpace ℝ (Fin n) := fun t => t • EuclideanSpace.single i 1
  have hl : ContDiff ℝ ∞ l := contDiff_id.smul contDiff_const
  have h0 : l 0 = 0 := zero_smul _ _
  have hφ : ContDiffAt ℝ ∞ (fun t => c (j (h (ofSpace (l t))))) 0 := by
    refine ContMDiffAt.contDiffAt ?_
    have h₁ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ n) ∞ (ofSpace ∘ l) 0 :=
      (contMDiffAt_ofSpace (by simp [h0])).comp 0 hl.contMDiff.contMDiffAt
    exact (hc _).comp 0 (ContMDiffAt.comp (g := j ∘ h) 0 (by rwa [h0]) h₁)
  have hψ : ContDiffAt ℝ ∞ (fun t : ℝ => ‖t‖ • t) 0 := by
    refine ((hφ.const_smul (2 : ℝ)).sub contDiffAt_id).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have ht' : ‖l t‖ = |t| := by simp [l, norm_smul]
    rw [hj, hh, val_ofSpace (by rw [ht']; simpa using (mem_ball_zero_iff.1 ht).le), ht']
    simp [l]
    ring
  have hd := (hψ.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  refine not_differentiableAt_abs_zero (((hd.clm_apply (differentiableAt_const 1)).const_mul
    (1 / 2)).congr_of_eventuallyEq (.of_forall fun t => ?_))
  show |t| = 1 / 2 * fderiv ℝ (fun t : ℝ => ‖t‖ • t) t 1
  rw [(hasFDerivAt_norm_smul t).fderiv]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have h : |t|⁻¹ * t * t = |t| := by
      rw [mul_assoc, ← abs_mul_abs_self, inv_mul_cancel_left₀ (abs_ne_zero.2 ht)]
    simp [h]
    ring

/-- The map `v ↦ ‖v‖ ^ 2 • v` of the ball is no immersion at the centre, and no map is after it. -/
theorem not_preservesAt_comp_of_val {h : ClosedBall n → ClosedBall n}
    (hh : ∀ x, (h x).val = ‖x.val‖ ^ 2 • x.val) (hs : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ h)
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {j : ClosedBall n → M'}
    (hj : MDifferentiableAt (𝓡∂ n) I' j (ofSpace 0)) (o : Orientation (𝓡∂ n) (ClosedBall n))
    (o' : Orientation I' M') : ¬ o.PreservesAt o' (j ∘ h) (ofSpace 0) := by
  have hv : (ofSpace (0 : EuclideanSpace ℝ (Fin n))).val = 0 := val_ofSpace (by simp)
  have h0 : h (ofSpace 0) = ofSpace 0 := ext (by rw [hh, hv, smul_zero])
  have hd := (hs (ofSpace 0)).mdifferentiableAt (by simp)
  have hz : mfderiv (𝓡∂ n) (𝓡∂ n) h (ofSpace 0) = 0 := mfderiv_eq_zero_of_val hh hd (by
    rw [hv]
    refine ((hasStrictFDerivAt_norm_sq _).hasFDerivAt.smul (hasFDerivAt_id _)).congr_fderiv ?_
    ext v
    simp)
  rintro ⟨A, hA, -⟩
  have h₁ := hA (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n))
  rw [mfderiv_comp (ofSpace 0) (by rwa [h0]) hd, hz] at h₁
  have h₂ : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) = 0 :=
    A.map_eq_zero_iff.1 (h₁.trans (map_zero (mfderiv (𝓡∂ n) I' j (h (ofSpace 0))) :))
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) h₂

/-- The map `v ↦ ((1 + ‖v‖) / 2) • v` of the ball preserves orientation inside. -/
theorem preservesAt_of_val_eq_half {h : ClosedBall n → ClosedBall n}
    (hh : ∀ x, (h x).val = ((1 + ‖x.val‖) / 2) • x.val) {a : ClosedBall n} (ha : ‖a.val‖ < 1) :
    (orientation n).PreservesAt (orientation n) h a := by
  have hd : HasFDerivAt (fun v => (1 / 2 : ℝ) • (v + ‖v‖ • v)) _ a.val :=
    ((hasFDerivAt_id a.val).add (hasFDerivAt_norm_smul a.val)).const_smul (1 / 2 : ℝ)
  refine preservesAt_of_val (fun x => ?_) ?_ hd.differentiableAt ?_
  · rw [hh]
    module
  · rw [hh, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg a.val]
  · rw [hd.fderiv]
    refine ContinuousLinearMap.det_pos_of_inner_pos fun v hv => ?_
    have h₁ : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
    have h₂ : 0 ≤ ‖a.val‖⁻¹ * ⟪a.val, v⟫ * ⟪a.val, v⟫ := by
      rw [mul_assoc, ← sq]
      positivity
    have h₃ := mul_nonneg (norm_nonneg a.val) h₁.le
    simp [inner_add_left, inner_smul_left]
    linarith

end Manifold.ClosedBall

end
