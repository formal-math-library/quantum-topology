/-
The stabilised hemispheres are carried to the two sides of the Clifford torus.
-/
import Canon.Lemmas.Manifold3.HemisphereTube.Ray
import Canon.Lemmas.Manifold3.CliffordSplitting
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Straightening the stabilised hemispheres

The projective map `tilt` of the three-sphere takes the meridians `rayVec U τ` to the rays on
which the quotient of the two pairs of coordinates has the modulus `τ`.  There the logarithm
`slope` of the modulus is shifted, by a diffeomorphism of the line that moves `log (crossing U)`
to zero and is the identity far out.  So one handle on the upper hemisphere gives the splitting
along the Clifford torus.

## Main results

* `Manifold3.HemisphereTube.exists_diffeomorph_clifford`: the diffeomorphism.
* `Manifold3.exists_stabilisation_hemispheres_clifford`: a stabilisation of the hemispheres
  diffeomorphic to the splitting along the Clifford torus.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.HemisphereTube

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := Manifold.fact_finrank_euclideanSpace_succ 3

/-- The squares of the four coordinates of a point of the sphere have sum one. -/
theorem sum_sq_eq_one (x : S3) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x.1
  rw [norm_eq_of_mem_sphere x, Fin.sum_univ_four] at h
  linarith

/-- A coordinate of a point of the sphere is at most one in absolute value. -/
theorem abs_coord_le (x : S3) (i : Fin 4) : |x.1 i| ≤ 1 := by
  have := PiLp.norm_apply_le x.1 i
  rwa [norm_eq_of_mem_sphere x, Real.norm_eq_abs] at this

/-- The vector of `tilt x`. -/
def tiltVec (V : E4) : E4 :=
  (1 + V 3 / 2)⁻¹ • !₂[√3 / 2 * V 0, -(V 3 + 1 / 2), √3 / 2 * V 1, √3 / 2 * V 2]

/-- The vector of the inverse of `tilt`. -/
def untiltVec (W : E4) : E4 :=
  (1 + W 1 / 2)⁻¹ • !₂[√3 / 2 * W 0, √3 / 2 * W 2, √3 / 2 * W 3, -(W 1 + 1 / 2)]

/-- The tilted vectors lie on the sphere. -/
theorem tiltVec_mem (x : S3) : tiltVec x.1 ∈ sphere (0 : E4) 1 ∧
    untiltVec x.1 ∈ sphere (0 : E4) 1 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs := sum_sq_eq_one x
  have key : ∀ (a b c d : ℝ), a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 → |d| ≤ 1 → ∀ V : E4,
      ‖V‖ ^ 2 = 3 / 4 * (a ^ 2 + b ^ 2 + c ^ 2) + (d + 1 / 2) ^ 2 →
      (1 + d / 2)⁻¹ • V ∈ sphere (0 : E4) 1 := by
    intro a b c d h hd V hV
    have hp : 0 < 1 + d / 2 := by linarith [(abs_le.1 hd).1]
    have : ‖V‖ = 1 + d / 2 :=
      (sq_eq_sq₀ (norm_nonneg _) hp.le).1 (hV.trans (by linear_combination (3 / 4 : ℝ) * h))
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, this,
      inv_mul_cancel₀ hp.ne']
  refine ⟨key (x.1 0) (x.1 1) (x.1 2) (x.1 3) hs (abs_coord_le x 3) _ ?_,
    key (x.1 0) (x.1 2) (x.1 3) (x.1 1) (by linarith) (abs_coord_le x 1) _ ?_⟩ <;>
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] <;> simp
  · linear_combination ((x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2) / 4) * h3
  · linear_combination ((x.1 0 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2) / 4) * h3

/-- The projective map taking meridians to rays of constant pairs of unit vectors. -/
def tilt : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 where
  toFun x := ⟨tiltVec x.1, (tiltVec_mem x).1⟩
  invFun x := ⟨untiltVec x.1, (tiltVec_mem x).2⟩
  left_inv x := by
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hp : 1 + x.1 3 / 2 ≠ 0 := by linarith [(abs_le.1 (abs_coord_le x 3)).1]
    have hp' : 2 + x.1 3 ≠ 0 := by linarith [(abs_le.1 (abs_coord_le x 3)).1]
    have hq : 1 + tiltVec x.1 1 / 2 = 3 / 4 / (1 + x.1 3 / 2) := by
      simp [tiltVec]; field_simp; ring
    refine Subtype.ext ?_
    show untiltVec (tiltVec x.1) = x.1
    rw [untiltVec, hq]
    ext i
    fin_cases i <;> simp [tiltVec] <;> field_simp <;>
      first | ring1 | (rw [h3]; ring1)
  right_inv x := by
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hp : 1 + x.1 1 / 2 ≠ 0 := by linarith [(abs_le.1 (abs_coord_le x 1)).1]
    have hp' : 2 + x.1 1 ≠ 0 := by linarith [(abs_le.1 (abs_coord_le x 1)).1]
    have hq : 1 + untiltVec x.1 3 / 2 = 3 / 4 / (1 + x.1 1 / 2) := by
      simp [untiltVec]; field_simp; ring
    refine Subtype.ext ?_
    show tiltVec (untiltVec x.1) = x.1
    rw [tiltVec, hq]
    ext i
    fin_cases i <;> simp [untiltVec] <;> field_simp <;>
      first | ring1 | (rw [h3]; ring1)
  contMDiff_toFun := by
    refine ContMDiff.codRestrict_sphere (f := fun x : S3 => tiltVec x.1) (fun x => ?_)
      fun x => (tiltVec_mem x).1
    have hp : 1 + x.1 3 / 2 ≠ 0 := by linarith [(abs_le.1 (abs_coord_le x 3)).1]
    have h : ContDiffAt ℝ ∞
        (fun V : E4 => (!₂[√3 / 2 * V 0, -(V 3 + 1 / 2), √3 / 2 * V 1, √3 / 2 * V 2] : E4))
        x.1 :=
      (PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => by
        fin_cases i <;> simp <;> fun_prop)).contDiffAt
    exact ((show ContDiffAt ℝ ∞ (fun V : E4 => (1 + V 3 / 2)⁻¹) x.1 from
      ContDiffAt.inv (by fun_prop) hp).smul h).contMDiffAt.comp x
        contMDiff_coe_sphere.contMDiffAt
  contMDiff_invFun := by
    refine ContMDiff.codRestrict_sphere (f := fun x : S3 => untiltVec x.1) (fun x => ?_)
      fun x => (tiltVec_mem x).2
    have hp : 1 + x.1 1 / 2 ≠ 0 := by linarith [(abs_le.1 (abs_coord_le x 1)).1]
    have h : ContDiffAt ℝ ∞
        (fun W : E4 => (!₂[√3 / 2 * W 0, √3 / 2 * W 2, √3 / 2 * W 3, -(W 1 + 1 / 2)] : E4))
        x.1 :=
      (PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => by
        fin_cases i <;> simp <;> fun_prop)).contDiffAt
    exact ((show ContDiffAt ℝ ∞ (fun W : E4 => (1 + W 1 / 2)⁻¹) x.1 from
      ContDiffAt.inv (by fun_prop) hp).smul h).contMDiffAt.comp x
        contMDiff_coe_sphere.contMDiffAt

/-- The two pairs of coordinates of a vector, each scaled to length one. -/
def pairs (W : E4) : E4 :=
  !₂[W 0 / √(W 0 ^ 2 + W 1 ^ 2), W 1 / √(W 0 ^ 2 + W 1 ^ 2), W 2 / √(W 2 ^ 2 + W 3 ^ 2),
    W 3 / √(W 2 ^ 2 + W 3 ^ 2)]

/-- The logarithm of the quotient of the lengths of the second and the first pair. -/
def slope (W : E4) : ℝ := (Real.log (W 2 ^ 2 + W 3 ^ 2) - Real.log (W 0 ^ 2 + W 1 ^ 2)) / 2

/-- Neither pair of coordinates vanishes. -/
abbrev OffAxes (W : E4) : Prop := 0 < W 0 ^ 2 + W 1 ^ 2 ∧ 0 < W 2 ^ 2 + W 3 ^ 2

/-- The pairs are pairs of unit vectors. -/
theorem isUnitPair_pairs {W : E4} (h : OffAxes W) : IsUnitPair (pairs W) := by
  have h1 := Real.sq_sqrt h.1.le
  have h2 := Real.sq_sqrt h.2.le
  refine ⟨?_, ?_⟩ <;> simp [pairs, div_pow, h1, h2, ← add_div, h.1.ne', h.2.ne']

/-- Scaling the pairs by positive numbers. -/
theorem pairs_scale {W : E4} (h : OffAxes W) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {W' : E4}
    (h0 : W' 0 = s * W 0) (h1 : W' 1 = s * W 1) (h2 : W' 2 = t * W 2) (h3 : W' 3 = t * W 3) :
    OffAxes W' ∧ pairs W' = pairs W ∧
      slope W' = slope W + (Real.log t - Real.log s) := by
  have e1 : W' 0 ^ 2 + W' 1 ^ 2 = s ^ 2 * (W 0 ^ 2 + W 1 ^ 2) := by rw [h0, h1]; ring
  have e2 : W' 2 ^ 2 + W' 3 ^ 2 = t ^ 2 * (W 2 ^ 2 + W 3 ^ 2) := by rw [h2, h3]; ring
  have hs2 := pow_pos hs 2
  have ht2 := pow_pos ht 2
  refine ⟨⟨e1 ▸ mul_pos hs2 h.1, e2 ▸ mul_pos ht2 h.2⟩, ?_, ?_⟩
  · have hA := Real.sqrt_pos.2 h.1
    have hB := Real.sqrt_pos.2 h.2
    unfold pairs
    rw [e1, e2, Real.sqrt_mul hs2.le, Real.sqrt_mul ht2.le, Real.sqrt_sq hs.le,
      Real.sqrt_sq ht.le, h0, h1, h2, h3]
    ext i
    fin_cases i <;> simp <;> field_simp
  · simp only [slope, e1, e2, Real.log_mul hs2.ne' h.1.ne', Real.log_mul ht2.ne' h.2.ne',
      Real.log_pow]
    push_cast
    ring

/-- The point in the direction in which the pairs are scaled by `exp (∓ a / 2)`. -/
def squeeze (a : ℝ) (W : E4) : E4 :=
  ‖(!₂[Real.exp (-(a / 2)) * W 0, Real.exp (-(a / 2)) * W 1, Real.exp (a / 2) * W 2,
      Real.exp (a / 2) * W 3] : E4)‖⁻¹ •
    !₂[Real.exp (-(a / 2)) * W 0, Real.exp (-(a / 2)) * W 1, Real.exp (a / 2) * W 2,
      Real.exp (a / 2) * W 3]

/-- Squeezing keeps the pairs and shifts the slope. -/
theorem squeeze_spec {W : E4} (h : OffAxes W) (a : ℝ) :
    squeeze a W ∈ sphere (0 : E4) 1 ∧ OffAxes (squeeze a W) ∧ pairs (squeeze a W) = pairs W ∧
      slope (squeeze a W) = slope W + a := by
  set V : E4 := !₂[Real.exp (-(a / 2)) * W 0, Real.exp (-(a / 2)) * W 1, Real.exp (a / 2) * W 2,
    Real.exp (a / 2) * W 3] with hV
  have hV0 : V ≠ 0 := by
    intro e
    have a0 : V 0 = 0 := by rw [e]; rfl
    have a1 : V 1 = 0 := by rw [e]; rfl
    simp [hV, Real.exp_ne_zero] at a0 a1
    linarith [h.1, show W 0 ^ 2 + W 1 ^ 2 = 0 by rw [a0, a1]; ring]
  have hn : 0 < ‖V‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hV0)
  refine ⟨?_, ?_⟩
  · show ‖V‖⁻¹ • V ∈ sphere (0 : E4) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hV0)]
  obtain ⟨h1, h2, h3⟩ := pairs_scale (W' := squeeze a W) h
    (mul_pos hn (Real.exp_pos (-(a / 2)))) (mul_pos hn (Real.exp_pos (a / 2)))
    (by simp [squeeze, hV, mul_assoc]) (by simp [squeeze, hV, mul_assoc])
    (by simp [squeeze, hV, mul_assoc]) (by simp [squeeze, hV, mul_assoc])
  refine ⟨h1, h2, ?_⟩
  rw [h3, Real.log_mul hn.ne' (Real.exp_ne_zero _), Real.log_mul hn.ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp]
  ring

/-- A point of the sphere is found back from its pairs and its slope. -/
theorem eq_of_pairs_slope {V W : E4} (hV : V ∈ sphere (0 : E4) 1) (hW : W ∈ sphere (0 : E4) 1)
    (hoV : OffAxes V) (hoW : OffAxes W) (hp : pairs V = pairs W) (hs : slope V = slope W) :
    V = W := by
  have sV : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = 1 := sum_sq_eq_one ⟨V, hV⟩
  have sW : W 0 ^ 2 + W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2 = 1 := sum_sq_eq_one ⟨W, hW⟩
  have hcross : (V 2 ^ 2 + V 3 ^ 2) * (W 0 ^ 2 + W 1 ^ 2) =
      (W 2 ^ 2 + W 3 ^ 2) * (V 0 ^ 2 + V 1 ^ 2) := by
    refine Real.log_injOn_pos (mul_pos hoV.2 hoW.1) (mul_pos hoW.2 hoV.1) ?_
    rw [Real.log_mul hoV.2.ne' hoW.1.ne', Real.log_mul hoW.2.ne' hoV.1.ne']
    simp only [slope] at hs
    linarith
  have hPP : W 0 ^ 2 + W 1 ^ 2 = V 0 ^ 2 + V 1 ^ 2 := by
    linear_combination hcross + (V 0 ^ 2 + V 1 ^ 2) * sW - (W 0 ^ 2 + W 1 ^ 2) * sV
  have hQQ : W 2 ^ 2 + W 3 ^ 2 = V 2 ^ 2 + V 3 ^ 2 := by linarith
  have hA := (Real.sqrt_pos.2 hoV.1).ne'
  have hB := (Real.sqrt_pos.2 hoV.2).ne'
  ext i
  have h := congrArg (fun U : E4 => U i) hp
  simp only [pairs, hPP, hQQ] at h
  fin_cases i <;> simp at h <;> first | exact (div_left_inj' hA).1 h | exact (div_left_inj' hB).1 h

/-- **Shifts of the line.** For `|l| ≤ 3` a diffeomorphism of the line that moves `l` to zero and
is the identity far out, with its inverse, both smooth in `l` as well. -/
theorem exists_shift :
    ∃ (R : ℝ) (f g : ℝ × ℝ → ℝ),
      (∀ p : ℝ × ℝ, |p.1| < 4 → ContDiffAt ℝ ∞ f p ∧ ContDiffAt ℝ ∞ g p) ∧
      ∀ l : ℝ, |l| ≤ 3 → (∀ s, R ≤ |s| → f (l, s) = 0 ∧ g (l, s) = 0) ∧
        (∀ s, g (l, s + f (l, s)) = -f (l, s) ∧ f (l, s + g (l, s)) = -g (l, s)) ∧
        ∀ s, s + f (l, s) ≤ 0 ↔ s ≤ l := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  obtain ⟨C, hC⟩ := (φ.hasCompactSupport.deriv).exists_bound_of_continuous
    (hφ.continuous_deriv (by simp))
  set M := max 3 (5 * C + 1)
  have hM3 : 3 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  set η : ℝ → ℝ := fun t => φ (t / M) with hη
  have hηs : ContDiff ℝ ∞ η := hφ.comp (contDiff_id.div_const M)
  have h1 : ∀ t, |t| ≤ 3 → η t = 1 := fun t ht => φ.one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hM0,
      div_le_iff₀ hM0]
    show |t| ≤ 1 * M
    linarith)
  have h0 : ∀ t, 2 * M ≤ |t| → η t = 0 := fun t ht => φ.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hM0, le_div_iff₀ hM0]
    exact ht)
  have hd : ∀ t, HasDerivAt η (deriv φ (t / M) / M) t := fun t =>
    (((hφ.differentiable (by simp)) _).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const M)).congr_deriv (by simp [div_eq_mul_inv])
  have hpos : ∀ l t, |l| < 4 → 0 < 1 - l * (deriv φ (t / M) / M) := by
    intro l t hl
    have hb : |deriv φ (t / M) / M| < 1 / 5 := by
      rw [abs_div, abs_of_pos hM0, div_lt_iff₀ hM0]
      have h5 : 5 * C + 1 ≤ M := le_max_right _ _
      have hc : |deriv φ (t / M)| ≤ C := hC _
      linarith
    have : |l * (deriv φ (t / M) / M)| < 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg l, abs_nonneg (deriv φ (t / M) / M)]
    linarith [(abs_lt.1 this).2]
  have hmono : ∀ l, |l| < 4 → StrictMono fun t => t - l * η t := fun l hl =>
    strictMono_of_deriv_pos fun t => by
      rw [((hasDerivAt_id' t).fun_sub ((hd t).const_mul l)).deriv]
      exact hpos l t hl
  have hsurj : ∀ l, Function.Surjective fun t => t - l * η t := fun l => by
    refine Continuous.surjective (continuous_id.sub (continuous_const.mul hηs.continuous)) ?_ ?_
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * M)] with t ht
      simp [h0 t (ht.trans (le_abs_self t))]
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot (-(2 * M))] with t ht
      simp [h0 t (by linarith [neg_le_abs t])]
  set T : ℝ × ℝ → ℝ := fun p => Function.invFun (fun t => t - p.1 * η t) p.2 with hT
  have hT1 : ∀ l s, T (l, s) - l * η (T (l, s)) = s := fun l s =>
    Function.invFun_eq (hsurj l s)
  have hT2 : ∀ l, |l| < 4 → ∀ t, T (l, t - l * η t) = t := fun l hl t =>
    Function.leftInverse_invFun (hmono l hl).injective t
  have hTs : ∀ p : ℝ × ℝ, |p.1| < 4 → ContDiffAt ℝ ∞ T p := by
    rintro ⟨l₀, s₀⟩ (hl₀ : |l₀| < 4)
    set t₀ := T (l₀, s₀)
    set F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 - q.1 * η q.2)
    have hFs : ContDiffAt ℝ ∞ F (l₀, t₀) := (by fun_prop : ContDiff ℝ ∞ F).contDiffAt
    set k := 1 - l₀ * (deriv φ (t₀ / M) / M) with hk
    have hk0 : 0 < k := hpos l₀ t₀ hl₀
    let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (k • ContinuousLinearMap.snd ℝ ℝ ℝ - η t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (k⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ + η t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (fun x => Prod.ext rfl (by simp; field_simp; ring))
      (fun x => Prod.ext rfl (by simp; field_simp; ring))
    have hη : HasFDerivAt (fun q : ℝ × ℝ => η q.2)
        ((deriv φ (t₀ / M) / M) • ContinuousLinearMap.snd ℝ ℝ ℝ) (l₀, t₀) :=
      HasDerivAt.comp_hasFDerivAt_of_eq (h₂ := η) (x := (l₀, t₀)) (hd t₀) hasFDerivAt_snd rfl
    have hFd : HasFDerivAt F (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (l₀, t₀) := by
      refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fun_sub
        (hasFDerivAt_fst.mul hη))).congr_fderiv ?_
      ext <;> simp [e, hk]
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hF0 : F (l₀, t₀) = (l₀, s₀) := Prod.ext rfl (hT1 l₀ s₀)
    have hinv : ContDiffAt ℝ ∞ (hFs.localInverse hFd hn) (l₀, s₀) :=
      hF0 ▸ hFs.to_localInverse hFd hn
    have hr := (hFs.hasStrictFDerivAt' hFd hn).eventually_right_inverse
    rw [hF0] at hr
    refine (contDiffAt_snd.comp (l₀, s₀) hinv).congr_of_eventuallyEq ?_
    filter_upwards [hr, (continuous_fst.abs.tendsto (l₀, s₀)).eventually (gt_mem_nhds hl₀)]
      with q hq hql
    obtain ⟨a, b⟩ := q
    have e1 : (hFs.localInverse hFd hn (a, b)).1 = a := congrArg Prod.fst hq
    have e2 := congrArg Prod.snd hq
    simp only [F] at e2
    rw [show HasStrictFDerivAt.localInverse F e (l₀, t₀)
      (hFs.hasStrictFDerivAt' hFd hn) (a, b) = hFs.localInverse hFd hn (a, b) from rfl, e1] at e2
    show T (a, b) = (hFs.localInverse hFd hn (a, b)).2
    conv_lhs => rw [← e2]
    exact hT2 a hql _
  refine ⟨2 * M, fun p => -(p.1 * η p.2), fun p => T p - p.2, fun p hp =>
    ⟨(by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => -(p.1 * η p.2)).contDiffAt,
      (hTs p hp).sub contDiffAt_snd⟩, fun l hl => ?_⟩
  have hl4 : |l| < 4 := by linarith
  refine ⟨fun s hs => ⟨by simp [h0 s hs], ?_⟩, fun s => ⟨?_, ?_⟩, fun s => ?_⟩
  · have := hT2 l hl4 s
    rw [h0 s hs, mul_zero, sub_zero] at this
    show T (l, s) - s = 0
    linarith
  · show T (l, s + -(l * η s)) - (s + -(l * η s)) = -(-(l * η s))
    rw [← sub_eq_add_neg, hT2 l hl4 s]
    ring
  · show -(l * η (s + (T (l, s) - s))) = -(T (l, s) - s)
    rw [add_sub_cancel]
    linarith [hT1 l s]
  · show s + -(l * η s) ≤ 0 ↔ s ≤ l
    rw [← sub_eq_add_neg]
    refine Iff.trans ?_ (hmono l hl4).le_iff_le
    rw [h1 l hl, mul_one, sub_self]

variable {χ : ℝ → ℝ}

/-- The shifted point: squeezed by `f (log crossing, slope)` off the axes. -/
def shifted (χ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (W : E4) : E4 :=
  if OffAxes W then
    squeeze (f (Real.log (crossing χ (pairs W)), slope W)) W
  else W

/-- The logarithm of the crossing is at most three in absolute value. -/
theorem abs_log_crossing_le (hs : ContDiff ℝ ∞ χ) (ha : Antitone χ) (h0 : 0 < χ 0)
    (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) {U : E4} (hU : IsUnitPair U) :
    |Real.log (crossing χ U)| ≤ 3 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := inSide_rayVec_iff hs ha h0 hχ hU
  have he : (15 : ℝ) ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  rw [abs_le]
  constructor
  · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg]
    exact (inv_anti₀ (by norm_num) (show (8 : ℝ) ≤ Real.exp 3 by linarith)).trans (by linarith)
  · rw [Real.log_le_iff_le_exp (by linarith)]
    linarith

/-- The shifted point lies on the sphere. -/
theorem shifted_mem (f : ℝ × ℝ → ℝ) (x : S3) : shifted χ f x.1 ∈ sphere (0 : E4) 1 := by
  unfold shifted
  split_ifs with h
  · exact (squeeze_spec h _).1
  · exact x.2

/-- Shifting is smooth. -/
theorem contMDiff_shifted (hs : ContDiff ℝ ∞ χ) (ha : Antitone χ) (h0 : 0 < χ 0)
    (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) {f : ℝ × ℝ → ℝ} {R : ℝ}
    (hf : ∀ p : ℝ × ℝ, |p.1| < 4 → ContDiffAt ℝ ∞ f p)
    (hR : ∀ l, |l| ≤ 3 → ∀ s, R ≤ |s| → f (l, s) = 0) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : S3 => (⟨shifted χ f x.1, shifted_mem f x⟩ : S3) := by
  refine ContMDiff.codRestrict_sphere (f := fun x : S3 => shifted χ f x.1) (fun x => ?_)
    fun x => shifted_mem f x
  by_cases hx : OffAxes x.1
  · set W₀ := x.1
    have hP := hx.1.ne'
    have hQ := hx.2.ne'
    have hA := (Real.sqrt_pos.2 hx.1).ne'
    have hB := (Real.sqrt_pos.2 hx.2).ne'
    have hpairs : ContDiffAt ℝ ∞ pairs W₀ := by
      refine (PiLp.contDiff_toLp (𝕜 := ℝ)).contDiffAt.comp W₀ (contDiffAt_pi.2 fun i => ?_)
      fin_cases i <;> simp <;>
        exact ContDiffAt.div (by fun_prop) (ContDiffAt.sqrt (by fun_prop) ‹_›) ‹_›
    obtain ⟨lam, hlam, heq⟩ := exists_smooth_crossing hs ha h0 hχ (isUnitPair_pairs hx)
    have hev : ∀ᶠ W in 𝓝 W₀, OffAxes W := by
      exact ((isOpen_lt continuous_const
        (show Continuous fun W : E4 => W 0 ^ 2 + W 1 ^ 2 by fun_prop)).inter
        (isOpen_lt continuous_const
          (show Continuous fun W : E4 => W 2 ^ 2 + W 3 ^ 2 by fun_prop))).mem_nhds hx
    have hlamc : ∀ᶠ W in 𝓝 W₀, lam (pairs W) = crossing χ (pairs W) := by
      filter_upwards [hev, hpairs.continuousAt.eventually heq] with W h1 h2
      exact h2 (isUnitPair_pairs h1)
    have hcr := inSide_rayVec_iff hs ha h0 hχ (isUnitPair_pairs hx)
    have hl0 : lam (pairs W₀) ≠ 0 := by rw [hlamc.self_of_nhds]; linarith [hcr.1.1]
    have hslope : ContDiffAt ℝ ∞ slope W₀ :=
      (((show ContDiffAt ℝ ∞ (fun W : E4 => W 2 ^ 2 + W 3 ^ 2) W₀ by fun_prop).log hQ).sub
        ((show ContDiffAt ℝ ∞ (fun W : E4 => W 0 ^ 2 + W 1 ^ 2) W₀ by fun_prop).log hP)).div_const 2
    have hell : ContDiffAt ℝ ∞ (fun W => Real.log (lam (pairs W))) W₀ :=
      ((hlam.comp W₀ hpairs).log hl0)
    have hfa : ContDiffAt ℝ ∞ (fun W => f (Real.log (lam (pairs W)), slope W)) W₀ := by
      refine (hf _ ?_).comp W₀ (hell.prodMk hslope)
      rw [hlamc.self_of_nhds]
      exact (abs_log_crossing_le hs ha h0 hχ (isUnitPair_pairs hx)).trans_lt (by norm_num)
    set a := fun W => f (Real.log (lam (pairs W)), slope W)
    have hvec : ContDiffAt ℝ ∞ (fun W : E4 => (!₂[Real.exp (-(a W / 2)) * W 0,
        Real.exp (-(a W / 2)) * W 1, Real.exp (a W / 2) * W 2,
        Real.exp (a W / 2) * W 3] : E4)) W₀ := by
      refine (PiLp.contDiff_toLp (𝕜 := ℝ)).contDiffAt.comp W₀ (contDiffAt_pi.2 fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    have hne : (!₂[Real.exp (-(a W₀ / 2)) * W₀ 0, Real.exp (-(a W₀ / 2)) * W₀ 1,
        Real.exp (a W₀ / 2) * W₀ 2, Real.exp (a W₀ / 2) * W₀ 3] : E4) ≠ 0 := fun e => by
      have h := (squeeze_spec hx (a W₀)).1
      rw [squeeze, e, smul_zero, mem_sphere_zero_iff_norm, norm_zero] at h
      norm_num at h
    have hG : ContDiffAt ℝ ∞ (fun W => squeeze (a W) W) W₀ :=
      ((hvec.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul hvec
    refine (hG.contMDiffAt.comp x contMDiff_coe_sphere.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev,
      continuous_subtype_val.continuousAt.eventually hlamc] with y h1 h2
    simp only [Function.comp_apply, shifted, a, h2]
    rw [if_pos h1]
  · refine contMDiff_coe_sphere.contMDiffAt.congr_of_eventuallyEq ?_
    set k := Real.exp (-(2 * R))
    have hk : 0 < k := Real.exp_pos _
    have hev : ∀ᶠ y : S3 in 𝓝 x,
        y.1 0 ^ 2 + y.1 1 ^ 2 < k * (y.1 2 ^ 2 + y.1 3 ^ 2) ∨
          y.1 2 ^ 2 + y.1 3 ^ 2 < k * (y.1 0 ^ 2 + y.1 1 ^ 2) := by
      have h01 : Continuous fun y : S3 => y.1 0 ^ 2 + y.1 1 ^ 2 := by fun_prop
      have h23 : Continuous fun y : S3 => y.1 2 ^ 2 + y.1 3 ^ 2 := by fun_prop
      refine ((isOpen_lt h01 (continuous_const.mul h23)).union
        (isOpen_lt h23 (continuous_const.mul h01))).mem_nhds ?_
      simp only [OffAxes, not_and_or, not_lt] at hx
      rcases hx with h | h
      · exact Or.inl (h.trans_lt (mul_pos hk (by linarith [sum_sq_eq_one x])))
      · exact Or.inr (h.trans_lt (mul_pos hk (by linarith [sum_sq_eq_one x])))
    filter_upwards [hev] with y hy
    unfold shifted
    split_ifs with h
    · have hfz : f (Real.log (crossing χ (pairs y.1)), slope y.1) = 0 := by
        refine hR _ (abs_log_crossing_le hs ha h0 hχ (isUnitPair_pairs h)) _ ?_
        rw [le_abs]
        rcases hy with hy | hy
        · left
          have := Real.log_le_log h.1 hy.le
          rw [Real.log_mul hk.ne' h.2.ne', Real.log_exp] at this
          simp only [slope]
          linarith
        · right
          have := Real.log_le_log h.2 hy.le
          rw [Real.log_mul hk.ne' h.1.ne', Real.log_exp] at this
          simp only [slope]
          linarith
      refine eq_of_pairs_slope (squeeze_spec h _).1 y.2 (squeeze_spec h _).2.1 h
        (squeeze_spec h _).2.2.1 ?_
      rw [(squeeze_spec h _).2.2.2, hfz, add_zero]
    · rfl

/-- **Straightening.** A diffeomorphism of the sphere carries the stabilised upper hemisphere onto
one side of the Clifford torus. -/
theorem exists_diffeomorph_clifford (hs : ContDiff ℝ ∞ χ) (ha : Antitone χ) (h0 : 0 < χ 0)
    (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) :
    ∃ e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3,
      e '' fstPiece χ = {x | x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2} := by
  obtain ⟨R, f, g, hfg, hl⟩ := exists_shift
  have hell : ∀ {W : E4}, OffAxes W → |Real.log (crossing χ (pairs W))| ≤ 3 := fun h =>
    abs_log_crossing_le hs ha h0 hχ (isUnitPair_pairs h)
  have hinv : ∀ (a b : ℝ × ℝ → ℝ), (∀ l, |l| ≤ 3 → ∀ s, b (l, s + a (l, s)) = -a (l, s)) →
      ∀ x : S3, shifted χ b (shifted χ a x.1) = x.1 := by
    intro a b hab x
    by_cases h : OffAxes x.1
    · obtain ⟨-, ho, hp, hsl⟩ := squeeze_spec h (a (Real.log (crossing χ (pairs x.1)), slope x.1))
      obtain ⟨-, ho', hp', hsl'⟩ := squeeze_spec ho
        (b (Real.log (crossing χ (pairs x.1)), slope x.1 +
          a (Real.log (crossing χ (pairs x.1)), slope x.1)))
      simp only [shifted, if_pos h]
      rw [if_pos ho, hp, hsl]
      refine eq_of_pairs_slope (squeeze_spec ho _).1 x.2 ho' h (hp'.trans hp) ?_
      rw [hsl', hsl, hab _ (hell h)]
      ring
    · simp only [shifted, if_neg h]
  let Φ : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 :=
    { toFun := fun x => ⟨shifted χ f x.1, shifted_mem f x⟩
      invFun := fun x => ⟨shifted χ g x.1, shifted_mem g x⟩
      left_inv := fun x => Subtype.ext (hinv f g (fun l h s => ((hl l h).2.1 s).1) x)
      right_inv := fun x => Subtype.ext (hinv g f (fun l h s => ((hl l h).2.1 s).2) x)
      contMDiff_toFun := contMDiff_shifted hs ha h0 hχ (fun p hp => (hfg p hp).1)
        fun l h s hs' => ((hl l h).1 s hs').1
      contMDiff_invFun := contMDiff_shifted hs ha h0 hχ (fun p hp => (hfg p hp).2)
        fun l h s hs' => ((hl l h).1 s hs').2 }
  have hiff : ∀ W : S3, InSide χ (untiltVec W.1) ↔
      (Φ W).1 2 ^ 2 + (Φ W).1 3 ^ 2 ≤ (Φ W).1 0 ^ 2 + (Φ W).1 1 ^ 2 := by
    intro W
    show _ ↔ shifted χ f W.1 2 ^ 2 + shifted χ f W.1 3 ^ 2 ≤
      shifted χ f W.1 0 ^ 2 + shifted χ f W.1 1 ^ 2
    have hd : 0 < 1 + W.1 1 / 2 := by linarith [(abs_le.1 (abs_coord_le W 1)).1]
    have hsum := sum_sq_eq_one W
    have hnn := profile_nonneg ha hχ
    by_cases h : OffAxes W.1
    · obtain ⟨hA, hB⟩ := h
      set A := √(W.1 0 ^ 2 + W.1 1 ^ 2) with hAdef
      set B := √(W.1 2 ^ 2 + W.1 3 ^ 2) with hBdef
      have hA0 : 0 < A := Real.sqrt_pos.2 hA
      have hB0 : 0 < B := Real.sqrt_pos.2 hB
      have hM : untiltVec W.1 =
          ((1 + W.1 1 / 2)⁻¹ * A) • rayVec (pairs W.1) (B / A) := by
        have hr : √(1 + (B / A) ^ 2) = 1 / A := by
          rw [← Real.sqrt_sq (show 0 ≤ 1 / A by positivity)]
          congr 1
          field_simp
          rw [hAdef, hBdef, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
          linarith
        rw [mul_smul, untiltVec]
        congr 1
        ext i
        fin_cases i <;> simp [rayVec, pairs, ← hAdef, ← hBdef, hr] <;> field_simp
      obtain ⟨hbd, hray⟩ := inSide_rayVec_iff hs ha h0 hχ (isUnitPair_pairs ⟨hA, hB⟩)
      obtain ⟨-, ho, -, hsl⟩ :=
        squeeze_spec ⟨hA, hB⟩ (f (Real.log (crossing χ (pairs W.1)), slope W.1))
      have hslope : slope W.1 = Real.log (B / A) := by
        rw [Real.log_div hB0.ne' hA0.ne', hAdef, hBdef, Real.log_sqrt hA.le, Real.log_sqrt hB.le,
          slope]
        ring
      rw [hM, inSide_smul (by positivity), hray _ (div_pos hB0 hA0),
        ← Real.log_le_log_iff (div_pos hB0 hA0) (by linarith [hbd.1]), ← hslope,
        ← (hl _ (hell ⟨hA, hB⟩)).2.2, ← hsl]
      simp only [shifted, if_pos (show OffAxes W.1 from ⟨hA, hB⟩)]
      rw [slope, div_le_iff₀ two_pos, zero_mul, sub_nonpos, Real.log_le_log_iff ho.2 ho.1]
    · simp only [shifted, if_neg h]
      simp only [OffAxes, not_and_or, not_lt] at h
      rcases h with h | h
      · -- the circle around the handle
        have e0 : W.1 0 = 0 := by nlinarith [sq_nonneg (W.1 0), sq_nonneg (W.1 1)]
        have e1 : W.1 1 = 0 := by nlinarith [sq_nonneg (W.1 0), sq_nonneg (W.1 1)]
        rw [e0, e1] at hsum
        refine iff_of_false ?_ (by rw [e0, e1]; nlinarith)
        set V := untiltVec W.1
        have c0 : V 0 = 0 := by simp [V, untiltVec, e0]
        have c3 : V 3 = -(1 / 2) := by simp [V, untiltVec, e1]
        have c12 : V 1 ^ 2 + V 2 ^ 2 = 3 / 4 := by
          have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
          simp [V, untiltVec, e1]
          linear_combination ((W.1 2 ^ 2 + W.1 3 ^ 2) / 4) * h3 + (3 / 4 : ℝ) * hsum
        rintro (h' | ⟨hg, hl'⟩)
        · rw [c3] at h'; norm_num at h'
        have ht := thick_lt_of_level_le hχ (by rw [c3]; norm_num) hl'
        rw [thick, scale, div_pow, c12] at ht
        have hd2 : V 2 ^ 2 ≤ 3 / 4 := by linarith [sq_nonneg (V 1)]
        have hgap : gap V ≤ 4 := by
          have h4 : √(V 2 ^ 2 + 16 * (V 0 ^ 2 + V 3 ^ 2)) ≤ 3 :=
            (Real.sqrt_le_left (by norm_num)).2 (by rw [c0, c3]; linarith)
          have : -1 ≤ V 2 := by nlinarith
          rw [gap]
          linarith
        have hg2 : gap V ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ hg.le hgap 2
        rw [sub_lt_iff_lt_add, div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)] at ht
        linarith
      · -- the core of the handle
        have e2 : W.1 2 = 0 := by nlinarith [sq_nonneg (W.1 2), sq_nonneg (W.1 3)]
        have e3 : W.1 3 = 0 := by nlinarith [sq_nonneg (W.1 2), sq_nonneg (W.1 3)]
        refine iff_of_true ?_ (by rw [e2, e3]; nlinarith)
        set V := untiltVec W.1
        by_cases h3 : 0 ≤ V 3
        · exact Or.inl h3
        have hg : 0 < gap V := gap_pos (Or.inr (ne_of_lt (not_le.1 h3)))
        refine Or.inr ⟨hg, sub_nonpos.2 ?_⟩
        have hz : 0 < height V :=
          neg_pos.2 (mul_neg_of_pos_of_neg (div_pos (by norm_num) hg) (not_le.1 h3))
        refine (mul_nonpos_of_nonneg_of_nonpos hz.le ?_).trans (hnn _)
        simp [thick, V, untiltVec, e2, e3]
  refine ⟨tilt.trans Φ, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_fst_iff ha hχ] at hx
    have := hiff (tilt x)
    rw [show untiltVec (tilt x).1 = x.1 from congrArg Subtype.val (tilt.symm_apply_apply x)]
      at this
    exact this.1 hx
  · intro hy
    refine ⟨tilt.symm (Φ.symm y), (mem_fst_iff ha hχ).2 ?_, ?_⟩
    · have := hiff (Φ.symm y)
      rw [Φ.apply_symm_apply] at this
      exact this.2 hy
    · show Φ (tilt (tilt.symm (Φ.symm y))) = y
      rw [tilt.apply_symm_apply, Φ.apply_symm_apply]

end Manifold3.HemisphereTube

namespace Manifold3

open HemisphereTube

/-- **A genus one splitting from one stabilisation.** Some stabilisation of the pair of closed
hemispheres is carried by a diffeomorphism of the sphere onto the pair of solid tori on the two
sides of the Clifford torus. -/
theorem exists_stabilisation_hemispheres_clifford :
    ∃ (H₁ H₂ : Set S3) (e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3),
      IsStabilisation {x : S3 | 0 ≤ x.1 3} {x | x.1 3 ≤ 0} H₁ H₂ ∧
      e '' H₁ = {x | x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2} ∧
      e '' H₂ = {x | x.1 0 ^ 2 + x.1 1 ^ 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2} := by
  set χ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (16 * s) with hdef
  have hs : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have ha : Antitone χ := fun a b h =>
    sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) _
  have h0 : 0 < χ 0 := by simp [hdef]
  have hχ : ∀ s, 1 / 16 ≤ s → χ s = 0 := fun s h => by
    simp [hdef, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 16 * s by linarith)]
  obtain ⟨e, he⟩ := exists_diffeomorph_clifford hs ha h0 hχ
  refine ⟨_, _, e, isStabilisation_hemispheres hs ha h0 hχ, he, ?_⟩
  have hc := isSmoothHeegaardSplitting_clifford
  set T₁ := {x : S3 | x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2}
  set T₂ := {x : S3 | x.1 0 ^ 2 + x.1 1 ^ 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2}
  rw [show ⇑e = ⇑e.toHomeomorph from rfl, Homeomorph.image_closure, image_compl_eq
    e.toHomeomorph.bijective, show e.toHomeomorph '' fstPiece χ = T₁ from he]
  refine Subset.antisymm (closure_minimal (fun x hx => (not_le.1 (show ¬ x.1 2 ^ 2 + x.1 3 ^ 2 ≤
      x.1 0 ^ 2 + x.1 1 ^ 2 from hx)).le)
    (isClosed_le (by fun_prop) (by fun_prop))) fun x hx => ?_
  by_cases h1 : x ∈ T₁
  · have : x ∈ frontier T₁ := hc.inter_eq_frontier_fst ▸ ⟨h1, hx⟩
    rw [closure_compl]
    exact this.2
  · exact subset_closure h1

end Manifold3
