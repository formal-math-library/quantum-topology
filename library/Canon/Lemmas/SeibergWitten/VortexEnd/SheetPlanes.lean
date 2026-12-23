/-
The planes along a holomorphic curve near an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowTubeField
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalMap
import Canon.Lemmas.SeibergWitten.VortexSurface.Plane
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetSection

/-!
# Planes along a curve and its sheets

Near the ends with many sheets there are two families of planes that are nearly tangent to a
holomorphic curve: those of a section with the curve as zeros, and those along the sheets of
`VortexEnd.Slope`. We compare them with each other, and with the planes of the cylinder.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_sub_tubePlane_le`: the planes of a section.
* `SeibergWitten.VortexEnd.IsSheets.exists_norm_tubePlane_sub_le`: the planes near a sheet that is
  zero.
* `SeibergWitten.VortexEnd.IsSheets.exists_norm_tubePlane_sub_le_exp`: the planes at late times.
-/

open Complex Filter Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Vectors of length at most one in the supremum norm. -/
theorem norm_le_one_of_dotProduct_self_le {c : Fin 3 → ℝ} (hc : c ⬝ᵥ c ≤ 1) : ‖c‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le_one_iff_mul_self_le_one.2
    ((Finset.single_le_sum (fun i _ => mul_self_nonneg (c i)) (Finset.mem_univ i)).trans hc)

/-- The planes are given by unit vectors. -/
theorem dotProduct_slopePlane_self (w : ℂ) : slopePlane w ⬝ᵥ slopePlane w = 1 := by
  have h1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have h2 : 0 < 1 + (w.re ^ 2 + w.im ^ 2) := by positivity
  rw [dotProduct, Fin.sum_univ_three]
  simp only [slopePlane, h1, Pi.smul_apply, Matrix.cons_val, smul_eq_mul]
  field_simp
  ring

/-- The planes depend on the slope like points of the sphere on their projection. -/
theorem norm_slopePlane_sub_le (a b : ℂ) : ‖slopePlane a - slopePlane b‖ ≤ 2 * ‖a - b‖ := by
  have h0 (c : ℂ) : 1 + ‖c‖ ^ 2 = 1 + (c.re ^ 2 + c.im ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have h1 (c : ℂ) : 1 ≤ 1 + (c.re ^ 2 + c.im ^ 2) := le_add_of_nonneg_right (by positivity)
  have h2 : ∑ i, (slopePlane a i - slopePlane b i) ^ 2 =
      4 * ‖a - b‖ ^ 2 / ((1 + ‖a‖ ^ 2) * (1 + ‖b‖ ^ 2)) := by
    have h3 : ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, sq, sq]
    have ha := zero_lt_one.trans_le (h1 a)
    have hb := zero_lt_one.trans_le (h1 b)
    have h4 (c : ℂ) : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := add_left_cancel (h0 c)
    rw [h3, Fin.sum_univ_three]
    simp only [slopePlane, h4, Pi.smul_apply, Matrix.cons_val, smul_eq_mul]
    field_simp
    ring
  have h3 : ∑ i, (slopePlane a i - slopePlane b i) ^ 2 ≤ (2 * ‖a - b‖) ^ 2 := by
    rw [h2, mul_pow]
    refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le ?_ ?_)).trans_eq (by ring)
    · rw [h0]
      exact h1 a
    · rw [h0]
      exact h1 b
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  exact abs_le_of_sq_le_sq ((Finset.single_le_sum (fun i _ => sq_nonneg
    (slopePlane a i - slopePlane b i)) (Finset.mem_univ i)).trans h3) (by positivity)

/-- The plane with slope zero. -/
theorem slopePlane_zero : slopePlane 0 = ![-1, 0, 0] := by
  ext i
  fin_cases i <;> simp [slopePlane]

section Sheets

variable {τ φ S₀ ς : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} (ha : IsSheets τ φ S₀ a) (hτ : 0 < τ)

include ha hτ

/-- **The planes near a sheet that is zero** are nearly those of the cylinder. -/
theorem IsSheets.exists_norm_tubePlane_sub_le (hς : |ς| = 1) : ∃ C S₁ : ℝ, S₀ ≤ S₁ ∧ 0 ≤ C ∧
    ∀ {ρ ν s : ℝ} {p : ℝ × ℂ} {j : Fin m}, 1 ≤ ρ → S₁ < ς * s → (∀ b, S₁ < b.re → a j b = 0) →
      ‖tubePlane ρ (fun i b => a i (ς * b)) ν s p - ![-1, 0, 0]‖ ≤ C * (‖p.2‖ + ρ⁻¹) := by
  obtain ⟨C, S₁, hS, h1⟩ := ha.exists_norm_sheetSlope_le hτ
  refine ⟨2 * |C|, S₁, hS, by positivity, fun {ρ ν s p j} hρ hs hj => ?_⟩
  have h2 : S₁ < (ς * (⟨s, p.1⟩ : ℂ)).re := by rwa [re_ofReal_mul]
  have h3 := (h1 ρ (ς * ⟨s, p.1⟩, exp (-(ν * p.1 * I)) * p.2) _ hρ h2 rfl).2.1 j
  have h4 : a j =ᶠ[𝓝 (ς * (⟨s, p.1⟩ : ℂ))] fun _ => 0 :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds h2) hj
  have h6 : ‖exp (ν * p.1 * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have h5 : ‖exp (-(ν * p.1 * I)) * p.2‖ = ‖p.2‖ := by
    rw [norm_mul, exp_neg, norm_inv, h6, inv_one, one_mul]
  rw [h4.deriv_eq, deriv_const, h4.self_of_nhds, sub_zero, sub_zero, h5] at h3
  rw [← slopePlane_zero, tubePlane]
  refine (norm_slopePlane_sub_le _ _).trans ?_
  rw [sub_zero, norm_mul, h6, one_mul, sheetSlope_comp_mul, norm_mul, norm_real, Real.norm_eq_abs,
    hς, one_mul, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity))) zero_le_two

/-- **The planes at late times** are nearly those of the cylinder. -/
theorem IsSheets.exists_norm_tubePlane_sub_le_exp (hς : |ς| = 1) : ∃ μ C S₁ : ℝ, S₀ ≤ S₁ ∧ 0 < μ ∧
    0 ≤ C ∧ ∀ {ρ ν s : ℝ} {p : ℝ × ℂ}, S₁ < ς * s →
      ‖tubePlane ρ (fun i b => a i (ς * b)) ν s p - ![-1, 0, 0]‖ ≤
        C * Real.exp (-(μ * (ς * s))) := by
  obtain ⟨μ, K, S', hμ, hK, hS, h1⟩ := ha.exists_norm_le hτ
  refine ⟨μ, 2 * (K * Real.exp μ), S' + 1, by linarith, hμ, by positivity,
    fun {ρ ν s p} hs => ?_⟩
  set b : ℂ := ς * ⟨s, p.1⟩
  have hb : b.re = ς * s := by rw [re_ofReal_mul]
  have h2 (i : Fin m) : ‖deriv (a i) b‖ ≤ K * Real.exp μ * Real.exp (-(μ * (ς * s))) := by
    have h3 {z : ℂ} (hz : z ∈ closedBall b 1) : ς * s - 1 ≤ z.re := by
      have h4 := (abs_le.1 ((abs_re_le_norm (z - b)).trans (mem_closedBall_iff_norm.1 hz))).1
      rw [sub_re, hb] at h4
      linarith
    have h4 := norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
      ((ha.differentiableOn i).diffContOnCl_ball fun z hz => hS.trans_lt
        (by linarith [h3 hz] : S' < z.re)) fun z hz => (h1 i z (by
          linarith [h3 (sphere_subset_closedBall hz)])).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
              (h3 (sphere_subset_closedBall hz)) hμ.le))) hK)
    refine h4.trans_eq ?_
    rw [div_one, mul_assoc, ← Real.exp_add]
    ring_nf
  have h3 (z : ℂ) : ‖sheetSlope ρ a b z‖ ≤ K * Real.exp μ * Real.exp (-(μ * (ς * s))) := by
    have h4 (i : Fin m) : 0 ≤ sheetWeight ρ a b z i := inv_nonneg.2 (by positivity)
    have h5 : 0 ≤ ∑ i, sheetWeight ρ a b z i := Finset.sum_nonneg fun i _ => h4 i
    rw [sheetSlope, norm_div, ← ofReal_sum, norm_real, Real.norm_of_nonneg h5]
    refine div_le_of_le_mul₀ h5 (by positivity) ((norm_sum_le _ _).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (h4 i), mul_comm]
    exact mul_le_mul_of_nonneg_right (h2 i) (h4 i)
  have h4 : ‖exp (ν * p.1 * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  rw [← slopePlane_zero, tubePlane]
  refine (norm_slopePlane_sub_le _ _).trans ?_
  rw [sub_zero, norm_mul, h4, one_mul, sheetSlope_comp_mul, norm_mul, norm_real, Real.norm_eq_abs,
    hς, one_mul, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (h3 _) zero_le_two

end Sheets

/-- The plane with the normal vector `N`. -/
private theorem eq_slopePlane {c : ℂ} {N : ℍ[ℝ]} {m : Fin 3 → ℝ} (h0 : N ≠ 0)
    (h1 : N.re + c.re * N.imJ + c.im * N.imK = 0) (h2 : N.imI - c.im * N.imJ + c.re * N.imK = 0)
    (hm : N * imQ m = imQ ![1, 0, 0] * N) : m = slopePlane c := by
  have h3 : 0 < 1 + (c.re ^ 2 + c.im ^ 2) := by positivity
  have h4 : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have h5 : N * imQ (slopePlane c) = imQ ![1, 0, 0] * N := by
    have h6 : N.re = -(c.re * N.imJ + c.im * N.imK) := by linear_combination h1
    have h7 : N.imI = c.im * N.imJ - c.re * N.imK := by linear_combination h2
    ext <;> simp [slopePlane, imQ_re, imQ_imI, imQ_imJ, imQ_imK, h4, h6, h7] <;> field_simp <;> ring
  have h6 : imQ m = imQ (slopePlane c) := mul_left_cancel₀ h0 (hm.trans h5.symm)
  ext i
  fin_cases i
  · simpa [imQ_imI] using congrArg (fun q : ℍ[ℝ] => q.imI) h6
  · simpa [imQ_imJ] using congrArg (fun q : ℍ[ℝ] => q.imJ) h6
  · simpa [imQ_imK] using congrArg (fun q : ℍ[ℝ] => q.imK) h6

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}
  {σ : ℝ → Y → ℍ[ℝ]} {ν : ℝ} {q : ℝ × ℝ × ℂ}

include he in
/-- At a zero on a sheet the plane is tangent to the sheet, and the derivative across it is
injective. -/
private theorem eq_slopePlane_of_sheet (hq : ‖q.2.2‖ < T.radius)
    (hν : T.rotation q.2.1 = ν ∧ T.shear q.2.1 = 0)
    (hσ : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) q) {f : ℂ → ℂ} {f' : ℂ}
    (hf : HasDerivAt f f' ⟨q.1, q.2.1⟩) (hfq : exp (ν * q.2.1 * I) * f ⟨q.1, q.2.1⟩ = q.2.2)
    (h0 : ∀ᶠ x : ℝ × ℝ in 𝓝 (q.1, q.2.1), σ x.1 (T (x.2, exp (ν * x.2 * I) * f ⟨x.1, x.2⟩)) = 0)
    {m : Fin 3 → ℝ} (hN : ∀ w, imQ ![1, 0, 0] * w = w * imQ ![-1, 0, 0] →
      ‖normalVector e σ q.1 (T q.2) w‖ = ‖w‖ ∧ normalVector e σ q.1 (T q.2) (w * imQ ![-1, 0, 0]) =
        -(imQ ![1, 0, 0] * normalVector e σ q.1 (T q.2) w) ∧
      normalVector e σ q.1 (T q.2) w * imQ m = imQ ![1, 0, 0] * normalVector e σ q.1 (T q.2) w) :
    m = slopePlane (exp (ν * q.2.1 * I) * f') ∧ ∀ w : ℂ,
      fderiv ℝ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) q (0, 0, w) = 0 → w = 0 := by
  set c := exp (ν * q.2.1 * I) * f' with hc
  set N := normalVector e σ q.1 (T q.2) (unit 2) with hN'
  have hj : imQ ![1, 0, 0] * unit 2 = unit 2 * imQ ![-1, 0, 0] := by
    ext <;> simp [components_unit, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  obtain ⟨hN1, hN2, hN3⟩ := hN (unit 2) hj
  have hg : HasFDerivAt (fun x : ℝ × ℝ => exp (ν * x.2 * I) * f ⟨x.1, x.2⟩)
      (c • (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) +
        (ν * I * q.2.2) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (q.1, q.2.1) := by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => exp (ν * x.2 * I)) _ (q.1, q.2.1) :=
      (((ofRealCLM.hasFDerivAt.comp (q.1, q.2.1) hasFDerivAt_snd).const_mul (ν : ℂ)).mul_const
        I).cexp
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => f ⟨x.1, x.2⟩) _ (q.1, q.2.1) :=
      HasFDerivAt.comp (g := f) (q.1, q.2.1) (hf.hasFDerivAt.restrictScalars ℝ)
        equivRealProdCLM.symm.hasFDerivAt
    refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    have h3 : (equivRealProdCLM.symm x : ℂ) = x.1 + x.2 * I := by
      apply Complex.ext <;> simp
    simp [← hfq, h3, hc]
    ring
  have hi {a b x y : ℝ} (w : ℍ[ℝ]) (h1 : pathDeriv e σ q.1 (T q.2) ⟨a, b, x, y⟩ = 0) :
      a * (normalVector e σ q.1 (T q.2) w).re + b * (normalVector e σ q.1 (T q.2) w).imI +
        x * (normalVector e σ q.1 (T q.2) w).imJ +
          y * (normalVector e σ q.1 (T q.2) w).imK = 0 := by
    obtain ⟨h, hh, ha, hb, hx, hy⟩ : ∃ h : ℍ[ℝ], h = ⟨a, b, x, y⟩ ∧ h.re = a ∧ h.imI = b ∧
      h.imJ = x ∧ h.imK = y := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    have h2 := inner_pathDeriv (e := e) σ q.1 (T q.2) h w
    rw [hh, h1, ← hh, inner_zero_left, Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, ha, hb, hx, hy] at h2
    linear_combination -h2
  have hd (a b : ℝ) : pathDeriv e σ q.1 (T q.2) ⟨a, b, (c * (a + b * I)).re, (c * (a + b * I)).im⟩ =
      0 := by
    have h1 := HasFDerivAt.comp (g := fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) (q.1, q.2.1)
      (f := fun x : ℝ × ℝ => (x.1, x.2, exp (ν * x.2 * I) * f ⟨x.1, x.2⟩))
      (by rw [hfq]; exact hσ.hasFDerivAt) (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hg))
    have h2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℍ[ℝ] => L (a, b))
      (h1.unique ((hasFDerivAt_const (0 : ℍ[ℝ]) _).congr_of_eventuallyEq h0))
    refine (pathDeriv_tube (he := he) T hq hσ _).trans (Eq.trans (congrArg _ ?_) h2)
    have h3 : (equivRealProdCLM.symm (a, b) : ℂ) = a + b * I := by
      apply Complex.ext <;> simp
    refine Prod.ext rfl (Prod.ext (by simp [LinearTube.field]) ?_)
    change b • flow (T.rotation q.2.1) (T.shear q.2.1) q.2.2 + c * (a + b * I) =
      c * equivRealProdCLM.symm (a, b) + ν * I * q.2.2 * b
    rw [h3, hν.1, hν.2, flow, zero_mul, add_zero, real_smul]
    ring
  have hN0 : N ≠ 0 := by
    rw [← norm_ne_zero_iff, hN', hN1, norm_unit]
    exact one_ne_zero
  have h1 := hi (unit 2) (hd 1 0)
  have h2 := hi (unit 2) (hd 0 1)
  simp only [ofReal_one, ofReal_zero, zero_mul, add_zero, mul_one, one_mul, zero_add, mul_I_re,
    mul_I_im, neg_mul] at h1 h2
  refine ⟨eq_slopePlane hN0 h1 (by linear_combination h2) hN3, fun w hw => ?_⟩
  have h3 : pathDeriv e σ q.1 (T q.2) ⟨0, 0, w.re, w.im⟩ = 0 :=
    (pathDeriv_tube (he := he) T hq hσ _).trans (Eq.trans (congrArg _ (by simp)) hw)
  have h4 := hi (unit 2) h3
  have h5 := hi (unit 2 * imQ ![-1, 0, 0]) h3
  rw [hN2] at h5
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h4 h5
  have h6 : N.imJ ^ 2 + N.imK ^ 2 ≠ 0 := fun h => hN0 <| by
    obtain ⟨hJ, hK⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    ext <;> simp_all
  refine Complex.ext (mul_right_cancel₀ h6 ?_) (mul_right_cancel₀ h6 ?_)
  · rw [zero_re, zero_mul]
    linear_combination N.imJ * h4 + N.imK * h5
  · rw [zero_im, zero_mul]
    linear_combination N.imK * h4 - N.imJ * h5

include he in
/-- Near a zero on a sheet the planes of the section are close to those of the sheets. -/
private theorem exists_eventually_norm_sub_tubePlane_le (hq : ‖q.2.2‖ < T.radius)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {n : ℝ → Y → Fin 3 → ℝ}
    (hσ : ContDiffAt ℝ 1 (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) q)
    (hn : ContDiffAt ℝ 1 (fun x : ℝ × ℝ × ℂ => n x.1 (T x.2)) q) {m : ℕ} {f : Fin m → ℂ → ℂ}
    {j : Fin m} {C : ℝ} (hf : ∀ᶠ b in 𝓝 (⟨q.1, q.2.1⟩ : ℂ), DifferentiableAt ℂ (f j) b ∧
      ∀ ρ z, 1 ≤ ρ → ‖sheetSlope ρ f b z - deriv (f j) b‖ ≤ C * (‖z - f j b‖ + ρ⁻¹))
    (hfq : exp (ν * q.2.1 * I) * f j ⟨q.1, q.2.1⟩ = q.2.2)
    (h0 : ∀ᶠ x in 𝓝 q, exp (ν * x.2.1 * I) * f j ⟨x.1, x.2.1⟩ = x.2.2 → σ x.1 (T x.2) = 0 ∧
      ∀ w, imQ ![1, 0, 0] * w = w * imQ ![-1, 0, 0] →
        ‖normalVector e σ x.1 (T x.2) w‖ = ‖w‖ ∧ normalVector e σ x.1 (T x.2)
          (w * imQ ![-1, 0, 0]) = -(imQ ![1, 0, 0] * normalVector e σ x.1 (T x.2) w) ∧
        normalVector e σ x.1 (T x.2) w * imQ (n x.1 (T x.2)) =
          imQ ![1, 0, 0] * normalVector e σ x.1 (T x.2) w) :
    ∃ K, ∀ᶠ x in 𝓝 q, ∀ ρ, 1 ≤ ρ → ‖n x.1 (T x.2) - tubePlane ρ f ν x.1 x.2‖ ≤
      K * (‖σ x.1 (T x.2)‖ + ρ⁻¹) := by
  set g : ℝ × ℝ → ℝ × ℝ × ℂ := fun x => (x.1, x.2, exp (ν * x.2 * I) * f j ⟨x.1, x.2⟩) with hg
  have hgq : g (q.1, q.2.1) = q := Prod.ext rfl (Prod.ext rfl hfq)
  have hb : Continuous fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ) := equivRealProdCLM.symm.continuous
  have hgc : ContinuousAt g (q.1, q.2.1) := by
    refine continuousAt_fst.prodMk (continuousAt_snd.prodMk (ContinuousAt.mul (by fun_prop) ?_))
    exact ContinuousAt.comp (g := f j) hf.self_of_nhds.1.continuousAt hb.continuousAt
  have hgt : Tendsto g (𝓝 (q.1, q.2.1)) (𝓝 q) := by simpa only [ContinuousAt, hgq] using hgc
  have h1 : ∀ᶠ x in 𝓝 (q.1, q.2.1), σ (g x).1 (T (g x).2) = 0 :=
    (hgt.eventually h0).mono fun x hx => (hx rfl).1
  have h2 : ∀ᶠ x in 𝓝 (q.1, q.2.1), σ (g x).1 (T (g x).2) = 0 ∧
      n (g x).1 (T (g x).2) = slopePlane (exp (ν * x.2 * I) * deriv (f j) ⟨x.1, x.2⟩) ∧
      ∀ w : ℂ, fderiv ℝ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) (g x) (0, 0, w) = 0 → w = 0 := by
    filter_upwards [hgt.eventually h0, eventually_eventually_nhds.2 h1, hgt.eventually
      ((isOpen_lt continuous_snd.snd.norm continuous_const).mem_nhds hq),
      hb.continuousAt.eventually hf, hgt.eventually (hσ.eventually (by simp))] with x h2 h3 h4 h5 h6
    exact ⟨h3.self_of_nhds, eq_slopePlane_of_sheet (he := he) h4 (hν _)
      (h6.differentiableAt (by simp)) h5.1.hasDerivAt rfl h3 (h2 rfl).2⟩
  -- the derivative across the sheet
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℍ[ℝ],
      ∀ w, L w = fderiv ℝ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) q (0, 0, w) :=
    ⟨(fderiv ℝ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) q).comp
      ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)).comp (.inr ℝ ℝ ℂ)), fun w => rfl⟩
  obtain ⟨A, hA, hAL⟩ := (L : ℂ →ₗ[ℝ] ℍ[ℝ]).exists_antilipschitzWith <|
    LinearMap.ker_eq_bot'.2 fun w hw => h2.self_of_nhds.2.2 w (by
      rw [hgq, ← hL]
      exact hw)
  have h3 := (hσ.hasStrictFDerivAt one_ne_zero).isLittleO.def
    (inv_pos.2 (by positivity : (0 : ℝ) < 2 * A))
  obtain ⟨B, hB⟩ := (hn.hasStrictFDerivAt one_ne_zero).isBigO_sub.bound
  have h4 : Tendsto (fun x : ℝ × ℝ × ℂ => (x.1, x.2.1)) (𝓝 q) (𝓝 (q.1, q.2.1)) :=
    (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have h5 : Tendsto (fun x : ℝ × ℝ × ℂ => (x, g (x.1, x.2.1))) (𝓝 q) (𝓝 (q, q)) :=
    tendsto_id.prodMk_nhds (hgt.comp h4)
  refine ⟨2 * A * (|B| + 2 * |C|) + 2 * |C|, ?_⟩
  filter_upwards [h5.eventually h3, h5.eventually hB, h4.eventually h2,
    h4.eventually (hb.continuousAt.eventually hf)] with x h6 h7 h8 h9 ρ hρ
  set b : ℂ := ⟨x.1, x.2.1⟩
  set w := x.2.2 - exp (ν * x.2.1 * I) * f j b with hw
  have h10 : x - g (x.1, x.2.1) = (0, 0, w) :=
    Prod.ext (sub_self _) (Prod.ext (sub_self _) rfl)
  have h11 : ‖((0, 0, w) : ℝ × ℝ × ℂ)‖ = ‖w‖ := by simp [Prod.norm_def]
  rw [h10, h8.1, sub_zero, ← hL, h11] at h6
  rw [h10, h11, h8.2.1] at h7
  have h12 : ‖w‖ ≤ 2 * A * ‖σ x.1 (T x.2)‖ := by
    have h13 : ‖w‖ ≤ A * ‖L w‖ := by simpa using hAL.le_mul_dist w 0
    have h14 : ‖L w‖ ≤ ‖σ x.1 (T x.2)‖ + (2 * A : ℝ)⁻¹ * ‖w‖ :=
      (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl h6)
    have hA' : (0 : ℝ) < A := hA
    have h15 := h13.trans (mul_le_mul_of_nonneg_left h14 hA'.le)
    have h16 : A * ((2 * A : ℝ)⁻¹ * ‖w‖) = ‖w‖ / 2 := by field_simp
    linarith
  have h13 : ‖exp (ν * x.2.1 * I)‖ = 1 := by
    rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have h14 : w = exp (ν * x.2.1 * I) * (exp (-(ν * x.2.1 * I)) * x.2.2 - f j b) := by
    rw [mul_sub, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have h15 : ‖slopePlane (exp (ν * x.2.1 * I) * deriv (f j) b) - tubePlane ρ f ν x.1 x.2‖ ≤
      2 * (|C| * (‖w‖ + ρ⁻¹)) := by
    refine (norm_slopePlane_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [← mul_sub, norm_mul, h13, one_mul, norm_sub_rev, h14, norm_mul, h13, one_mul]
    exact (h9.2 ρ _ hρ).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h16 := norm_sub_le_norm_sub_add_norm_sub (n x.1 (T x.2))
    (slopePlane (exp (ν * x.2.1 * I) * deriv (f j) b)) (tubePlane ρ f ν x.1 x.2)
  have h17 : ‖n x.1 (T x.2) - slopePlane (exp (ν * x.2.1 * I) * deriv (f j) b)‖ ≤ |B| * ‖w‖ :=
    h7.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg w))
  have h18 : 0 ≤ ρ⁻¹ := by positivity
  have h19 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ |B| + 2 * |C|)
  have h20 : 0 ≤ A * (|B| + 2 * |C|) * ρ⁻¹ := by positivity
  have h21 : 0 ≤ |C| * ‖σ x.1 (T x.2)‖ := by positivity
  linarith

variable [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hu hu0 hv hv1 hT hν

/-- **The planes of a section and those of its sheets** differ at most by a multiple of the distance
from the sheets. -/
theorem IsSheets.exists_norm_sub_tubePlane_le {ς S₀ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets T.period (ς * ν * T.period) S₀ a) : ∃ S₁, S₀ ≤ S₁ ∧
      ∀ {σ P B : ℝ → Y → ℍ[ℝ]} {n : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {d : ℝ}
        {E : Set (ℝ × ℝ × ℂ)}, IsNormalSection he u (fun _ => v) Ω σ P B →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => n p.1 p.2) →
        (∀ t y, n t y ⬝ᵥ n t y ≤ 1) → 0 < d → (∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d →
          ∀ w : ℍ[ℝ], imQ (v y) * w = w * imQ (direction he u y) →
            ‖normalVector e σ t y w * imQ (n t y) - imQ (v y) * normalVector e σ t y w‖ ≤
              C * ‖σ t y‖ * ‖w‖) → IsCompact E →
        (∀ q ∈ E, S₁ < ς * q.1 ∧ ‖q.2.2‖ < T.radius ∧ (σ q.1 (T q.2) = 0 → ∀ᶠ x in 𝓝 q,
          (x.1, T x.2) ∈ Ω ∧ (σ x.1 (T x.2) = 0 ↔
            ∃ j, exp (-(ν * x.2.1 * I)) * x.2.2 = a j (ς * ⟨x.1, x.2.1⟩)))) →
        ∃ K, ∀ ρ, 1 ≤ ρ → ∀ q ∈ E,
          ‖n q.1 (T q.2) - tubePlane ρ (fun i b => a i (ς * b)) ν q.1 q.2‖ ≤
            K * (‖σ q.1 (T q.2)‖ + ρ⁻¹) := by
  obtain ⟨C, S₁, hS₁, h1⟩ := ha.exists_norm_sheetSlope_le T.period_pos
  refine ⟨S₁, hS₁, fun {σ P B n Ω d E} hσ hn hn1 hd hm hE hE' => ?_⟩
  have hdir := contMDiff_direction he u hu hu0
  have hdir1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hdir hdir1 (hv.comp contMDiff_snd) fun l =>
    exists_norm_pathDerivs_const_le he hv l
  obtain ⟨C₁, -, h2⟩ := hσ.exists_norm_normalVector_add_le hdir1 (fun _ => hv1) hK
  obtain ⟨C₂, h3⟩ := hσ.exists_normalVector_le
  obtain ⟨C₃, h4⟩ := hm
  refine hE.induction_on (p := fun s => ∃ K, ∀ ρ, 1 ≤ ρ → ∀ q ∈ s,
    ‖n q.1 (T q.2) - tubePlane ρ (fun i b => a i (ς * b)) ν q.1 q.2‖ ≤
      K * (‖σ q.1 (T q.2)‖ + ρ⁻¹)) ⟨0, by simp⟩ (fun s t hst ⟨K, hK⟩ => ⟨K, fun ρ hρ q hq =>
        hK ρ hρ q (hst hq)⟩) (fun s t ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', fun ρ hρ q hq => ?_⟩)
    fun q hq => ?_
  · have h5 : 0 ≤ ‖σ q.1 (T q.2)‖ + ρ⁻¹ := by positivity
    exact hq.elim (fun hq => (hK ρ hρ q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h5))
      fun hq => (hK' ρ hρ q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h5)
  obtain ⟨hq1, hq2, hq3⟩ := hE' q hq
  suffices h : ∃ K, ∀ᶠ x in 𝓝 q, ∀ ρ, 1 ≤ ρ →
      ‖n x.1 (T x.2) - tubePlane ρ (fun i b => a i (ς * b)) ν x.1 x.2‖ ≤
        K * (‖σ x.1 (T x.2)‖ + ρ⁻¹) by
    obtain ⟨K, hK⟩ := h
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hK, K, fun ρ hρ x hx => hx ρ hρ⟩
  have h5 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) :
      ContDiffAt ℝ 1 (fun x : ℝ × ℝ × ℂ => f x.1 (T x.2)) q :=
    (ContMDiffAt.comp (g := fun p : ℝ × Y => f p.1 p.2) q hf.contMDiffAt
      (contMDiffAt_tube T hq2)).contDiffAt.of_le (by simp)
  by_cases h0 : σ q.1 (T q.2) = 0
  · obtain ⟨j, hj⟩ := (hq3 h0).self_of_nhds.2.1 h0
    refine exists_eventually_norm_sub_tubePlane_le (he := he) (C := |ς| * C) (j := j) hq2 hν
      (h5 hσ.contMDiff) (h5 hn) ?_ ?_ ?_
    · have h6 : IsOpen {b : ℂ | S₁ < (ς * b).re} :=
        isOpen_lt continuous_const (continuous_re.comp (continuous_const.mul continuous_id))
      filter_upwards [h6.mem_nhds (show S₁ < (ς * (⟨q.1, q.2.1⟩ : ℂ)).re by
        rwa [re_ofReal_mul])] with b hb
      have h7 : DifferentiableAt ℂ (a j) (ς * b) :=
        (ha.differentiableOn j).differentiableAt
          ((isOpen_lt continuous_const continuous_re).mem_nhds (hS₁.trans_lt hb))
      refine ⟨h7.comp b (differentiableAt_id.const_mul (ς : ℂ)), fun ρ z hρ => ?_⟩
      have h8 : deriv (fun b => a j (ς * b)) b = ς * deriv (a j) (ς * b) := by
        simpa using deriv_comp_mul_left (ς : ℂ) (a j) b
      rw [sheetSlope_comp_mul, h8, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((h1 ρ (ς * b, z) _ hρ hb rfl).2.1 j) (abs_nonneg ς)
    · rw [← hj, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    · filter_upwards [hq3 h0, (isOpen_lt continuous_snd.snd.norm continuous_const).mem_nhds hq2]
        with x ⟨hx, hx'⟩ hxr hxj
      have h6 : σ x.1 (T x.2) = 0 := hx'.2 ⟨j, by
        rw [← hxj, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]⟩
      refine ⟨h6, fun w hw => ?_⟩
      rw [← hT.field_eq x.2 hxr, ← hT.direction_eq x.2 hxr] at hw ⊢
      have h7 := h2 x.1 (T x.2) hx w hw
      have h8 := h3 x.1 (T x.2) hx w hw
      have h9 := h4 x.1 (T x.2) hx (by rwa [h6, norm_zero]) w hw
      rw [h6, norm_zero, mul_zero, zero_mul] at h7 h9
      rw [h6, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul] at h8
      exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sub_eq_zero.1
          (abs_nonpos_iff.1 h8)), eq_neg_of_add_eq_zero_left (norm_le_zero_iff.1 h7),
        sub_eq_zero.1 (norm_le_zero_iff.1 h9)⟩
  · have h6 : 0 < ‖σ q.1 (T q.2)‖ := norm_pos_iff.2 h0
    refine ⟨4 / ‖σ q.1 (T q.2)‖, ?_⟩
    filter_upwards [(h5 hσ.contMDiff).continuousAt.norm.eventually_const_lt (half_lt_self h6)]
      with x hx ρ hρ
    refine (norm_sub_le_of_le (norm_le_one_of_dotProduct_self_le (hn1 x.1 (T x.2)))
      (norm_le_one_of_dotProduct_self_le (dotProduct_slopePlane_self _).le)).trans ?_
    have h9 : 0 ≤ ρ⁻¹ := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h6]
    linarith

end SeibergWitten.VortexEnd
