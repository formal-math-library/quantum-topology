/-
Curves that leave a point in different directions pass over each other near this point.
-/
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Passages of curves near their common starting point

Curves in `ℂ × ℝ` start at `0` in directions whose parts in `ℂ` are not positive multiples of each
other.  Near `0` they can be moved, without meeting each other, so that the parts in `ℂ` of their
directions are permuted in any given way.

Route: first each curve gets a slope of its own, then it is turned about the axis `0 × ℝ`.  Points
of two curves at the same distance from the axis have different heights while they are turned.

## Main results

* `Skein.exists_passage`: the motions.
-/

open Complex Filter Function Set
open scoped ContDiff Topology

noncomputable section

namespace Skein

namespace Passage

/-- A family of maps with injective differentials, reparametrised. -/
theorem isIsotopy_of_injective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Φ : ℝ → F → F} {C : Set F}
    (hΦ : ContDiff ℝ ∞ fun q : ℝ × F => Φ q.1 q.2) (h0 : ∀ p, Φ 0 p = p) (hC : IsCompact C)
    (hfix : ∀ s p, p ∉ C → Φ s p = p)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, Injective (fderiv ℝ (Φ s) p)) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : g 0 = 0) (hg1 : ∀ s, g s ∈ Icc (0 : ℝ) 1) :
    CompactFamily.IsIsotopy C fun s => Φ (g s) := by
  have hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (fderiv ℝ (Φ s) p).det ≠ 0 := fun s hs p hd =>
    (LinearMap.bot_lt_ker_of_det_eq_zero hd).ne' (LinearMap.ker_eq_bot.2 (h s hs p))
  refine ⟨hΦ.comp ((hg.comp contDiff_fst).prodMk contDiff_snd), fun p => ?_, hC,
    fun s p => hfix _ p, fun s => CompactFamily.bijective hΦ hC hfix h0 hdet (hg1 s), fun s p => ?_⟩
  · rw [hg0, h0]
  · by_contra! hn
    have hc : Continuous fun t : ℝ => (fderiv ℝ (Φ t) p).det :=
      ContinuousLinearMap.continuous_det.comp
        (ContDiff.fderiv (m := 1) (n := 0) (hΦ.of_le (by simp)) contDiff_const (by simp)).continuous
    have h₁ : 0 ≤ (fderiv ℝ (Φ 0) p).det := by
      rw [show Φ 0 = id from funext h0, fderiv_id]
      simp [ContinuousLinearMap.det]
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' (hg1 s).1 hc.continuousOn ⟨hn, h₁⟩
    exact hdet t ⟨ht.1, ht.2.trans (hg1 s).2⟩ p ht'

/-- A function of the distance from the origin: it is `1` near the origin and `0` from the radius
`R` on, already earlier for larger `j`. -/
def cutoff (R j : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (2 - 2 * j * (‖z‖ / R) ^ 2)

variable {R M j : ℝ} {z : ℂ}

theorem contDiff_cutoff (R j : ℝ) : ContDiff ℝ ∞ (cutoff R j) := by
  refine Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul ?_))
  simpa only [div_pow] using (contDiff_norm_sq ℝ).div_const _

theorem cutoff_eq_one (h : 2 * j * (‖z‖ / R) ^ 2 ≤ 1) : cutoff R j z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_eq_zero (h : 1 ≤ j * (‖z‖ / R) ^ 2) : cutoff R j z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem eventually_cutoff (R j : ℝ) : ∀ᶠ z in 𝓝 (0 : ℂ), cutoff R j z = 1 := by
  have h : Continuous fun z : ℂ => 2 * j * (‖z‖ / R) ^ 2 := by fun_prop
  exact ((h.tendsto 0).eventually_lt_const (u := 1) (by simp)).mono fun q hq => cutoff_eq_one hq.le

/-- The turn about the axis by the angle `a`, in the middle of the cutoffs. -/
def turn (R M a : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (exp ((a * (cutoff R 2 q.1 * cutoff M 1 q.2) : ℝ) * I) * q.1, q.2)

theorem norm_turn (R M a : ℝ) (q : ℂ × ℝ) : ‖(turn R M a q).1‖ = ‖q.1‖ := by
  rw [turn, norm_mul, norm_exp_ofReal_mul_I, one_mul]

theorem turn_neg_turn (R M a : ℝ) (q : ℂ × ℝ) : turn R M (-a) (turn R M a q) = q := by
  have h : cutoff R 2 (turn R M a q).1 = cutoff R 2 q.1 := by rw [cutoff, norm_turn, cutoff]
  refine Prod.ext ?_ rfl
  change exp ((-a * (cutoff R 2 (turn R M a q).1 * cutoff M 1 q.2) : ℝ) * I) * (exp _ * q.1) = q.1
  rw [h, ← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, neg_mul, neg_add_cancel, ofReal_zero,
    zero_mul, exp_zero, one_mul]

theorem contDiff_turn (R M : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => turn R M p.1 p.2 :=
  (((ofRealCLM.contDiff.comp (contDiff_fst.mul (((contDiff_cutoff R 2).comp contDiff_snd.fst).mul
    ((contDiff_cutoff M 1).comp (ofRealCLM.contDiff.comp contDiff_snd.snd))))).mul
      contDiff_const).cexp.mul contDiff_snd.fst).prodMk contDiff_snd.snd

theorem injective_fderiv_turn (R M a : ℝ) (q : ℂ × ℝ) : Injective (fderiv ℝ (turn R M a) q) := by
  have hd : ∀ a, Differentiable ℝ (turn R M a) := fun a =>
    ((contDiff_turn R M).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have h := ((hd (-a) _).hasFDerivAt.comp q (hd a q).hasFDerivAt).unique
    ((LeftInverse.comp_eq_id (turn_neg_turn R M a)).symm ▸ hasFDerivAt_id q)
  exact LeftInverse.injective fun w => congrArg (· w) h

/-- The shear along the axis by `b` times a linear function `L` of the place, in the middle of the
cutoffs. -/
def shear (R M : ℝ) (L : ℂ →L[ℝ] ℝ) (b : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (q.1, q.2 + b * (cutoff R 1 q.1 * L q.1 * cutoff M 1 q.2))

variable (L : ℂ →L[ℝ] ℝ)

theorem contDiff_shear (R M : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => shear R M L p.1 p.2 :=
  contDiff_snd.fst.prodMk (contDiff_snd.snd.add (contDiff_fst.mul
    ((((contDiff_cutoff R 1).comp contDiff_snd.fst).mul (L.contDiff.comp contDiff_snd.fst)).mul
      ((contDiff_cutoff M 1).comp (ofRealCLM.contDiff.comp contDiff_snd.snd)))))

theorem injective_fderiv_shear {b : ℝ} {q : ℂ × ℝ}
    (h : |b * (cutoff R 1 q.1 * L q.1 * deriv (cutoff M 1 ∘ ofRealCLM) q.2)| < 1) :
    Injective (fderiv ℝ (shear R M L b) q) := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have h₁ := (((contDiff_cutoff R 1).mul L.contDiff).differentiable
    (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun q : ℂ × ℝ => cutoff M 1 q.2) _ q :=
    (((contDiff_cutoff M 1).comp ofRealCLM.contDiff).differentiable (by simp)
      q.2).hasDerivAt.comp_hasFDerivAt q hs
  have h₃ := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk (hs.add ((h₁.mul h₂).const_mul b))
  rw [show fderiv ℝ (shear R M L b) q = _ from h₃.fderiv, injective_iff_map_eq_zero]
  rintro ⟨z, k⟩ hw
  obtain ⟨rfl, hk⟩ := Prod.ext_iff.1 hw
  replace hk : k + b * (cutoff R 1 q.1 * L q.1 * (deriv (cutoff M 1 ∘ ofRealCLM) q.2 * k)) = 0 := by
    simpa using hk
  have hk' : k * (1 + b * (cutoff R 1 q.1 * L q.1 * deriv (cutoff M 1 ∘ ofRealCLM) q.2)) = 0 := by
    linear_combination hk
  rcases mul_eq_zero.1 hk' with rfl | hk'
  · rfl
  · rw [← neg_eq_of_add_eq_zero_right hk', abs_neg, abs_one] at h
    exact absurd h (lt_irrefl 1)

/-- Near the origin the motion is linear. -/
theorem fderiv_turn_shear_zero (R M a b : ℝ) (w : ℂ × ℝ) :
    fderiv ℝ (fun q => turn R M a (shear R M L b q)) 0 w =
      (exp (a * I) * w.1, w.2 + b * L w.1) := by
  have h : (fun q => turn R M a (shear R M L b q)) =ᶠ[𝓝 0]
      ((exp (a * I) • ContinuousLinearMap.fst ℝ ℂ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℂ ℝ + b • L.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))) := by
    have h₁ : Tendsto (fun q : ℂ × ℝ => (q.2 : ℂ)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h₂ : Tendsto (fun q : ℂ × ℝ => ((q.2 + b * L q.1 : ℝ) : ℂ)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [(continuous_fst.tendsto (0 : ℂ × ℝ)).eventually (eventually_cutoff R 1),
      (continuous_fst.tendsto (0 : ℂ × ℝ)).eventually (eventually_cutoff R 2),
      h₁.eventually (eventually_cutoff M 1), h₂.eventually (eventually_cutoff M 1)]
      with q h₁ h₂ h₃ h₄
    change turn R M a (shear R M L b q) = (exp (a * I) * q.1, q.2 + b * L q.1)
    rw [shear, h₁, h₃, one_mul, mul_one, turn, h₂, h₄, one_mul, mul_one]
  rw [h.fderiv_eq, ContinuousLinearMap.fderiv]
  rfl

/-- A curve that starts at `0` with the velocity `v` is close to the ray of `v`. -/
theorem eventually_near {γ : ℝ → ℂ × ℝ} {v : ℂ × ℝ} (h0 : γ 0 = 0)
    (hv : HasDerivWithinAt γ v (Ici 0) 0) (hne : v.1 ≠ 0) {N κ : ℝ}
    (hκ : v.2 + κ * L v.1 = N * ‖v.1‖) {U : Set ℂ} (hU : U ∈ 𝓝 (‖v.1‖⁻¹ • v.1)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |(γ t).2 + κ * L (γ t).1 - N * ‖(γ t).1‖| < ‖(γ t).1‖ / 2 ∧
      ‖(γ t).1‖⁻¹ • (γ t).1 ∈ U := by
  have hg : Tendsto (fun t : ℝ => t⁻¹ • γ t) (𝓝[>] 0) (𝓝 v) := by
    refine ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hasDerivWithinAt_Ioi_iff_Ici.2 hv)).congr fun t => ?_
    rw [slope_def_module, h0, sub_zero, sub_zero]
  have h₁ : ∀ᶠ g : ℂ × ℝ in 𝓝 v, |g.2 + κ * L g.1 - N * ‖g.1‖| - ‖g.1‖ / 2 < 0 := by
    have h : Continuous fun g : ℂ × ℝ => |g.2 + κ * L g.1 - N * ‖g.1‖| - ‖g.1‖ / 2 := by fun_prop
    refine (h.tendsto v).eventually_lt_const ?_
    rw [hκ, sub_self, abs_zero, zero_sub, neg_lt_zero]
    exact half_pos (norm_pos_iff.2 hne)
  have h₂ : ∀ᶠ g : ℂ × ℝ in 𝓝 v, ‖g.1‖⁻¹ • g.1 ∈ U :=
    ((continuous_fst.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hne)).smul
      continuous_fst.continuousAt).tendsto hU
  filter_upwards [hg.eventually h₁, hg.eventually h₂, self_mem_nhdsWithin] with t h₁ h₂ (ht : 0 < t)
  constructor
  · have h := mul_neg_of_pos_of_neg ht h₁
    simp only [Prod.smul_snd, Prod.smul_fst, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
      map_smul, smul_eq_mul] at h
    have e : |t⁻¹ * (γ t).2 + κ * (t⁻¹ * L (γ t).1) - N * (t⁻¹ * ‖(γ t).1‖)| =
        t⁻¹ * |(γ t).2 + κ * L (γ t).1 - N * ‖(γ t).1‖| := by
      rw [← abs_of_pos (inv_pos.2 ht), ← abs_mul, abs_of_pos (inv_pos.2 ht)]
      congr 1
      ring
    rw [e, mul_sub, mul_inv_cancel_left₀ ht.ne', mul_div_assoc, mul_inv_cancel_left₀ ht.ne'] at h
    linarith
  · rwa [Prod.smul_fst, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, mul_inv, inv_inv, smul_smul,
      mul_right_comm, mul_inv_cancel₀ ht.ne', one_mul] at h₂

/-- The cutoffs of a point away from the origin. -/
theorem cutoff_mul_cutoff_eq_zero {ρ : ℝ} (hR : 0 < R) (hρ : R ≤ ρ) (hj : 1 ≤ j) {q : ℂ × ℝ}
    (hq : q ∉ Metric.closedBall 0 ρ) : cutoff R j q.1 = 0 ∨ cutoff ρ 1 q.2 = 0 := by
  have h : ∀ {r t : ℝ}, 0 < r → r ≤ t → 1 ≤ (t / r) ^ 2 := fun hr ht =>
    one_le_pow₀ ((one_le_div hr).2 ht)
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, not_and_or, not_le, not_le] at hq
  refine hq.imp (fun hq => cutoff_eq_zero ?_) fun hq => cutoff_eq_zero ?_
  · exact one_le_mul_of_one_le_of_one_le hj (h hR (hρ.trans hq.le))
  · rw [norm_real, one_mul]
    exact h (hR.trans_le hρ) hq.le

theorem abs_cutoff_mul_le (hR : 0 < R) (hL : ∀ z, |L z| ≤ ‖z‖) (z : ℂ) :
    |cutoff R 1 z * L z| ≤ R := by
  rcases le_total R ‖z‖ with h | h
  · rw [cutoff_eq_zero ((one_le_pow₀ ((one_le_div hR).2 h)).trans_eq (one_mul _).symm), zero_mul,
      abs_zero]
    exact hR.le
  · rw [abs_mul, abs_of_nonneg (a := cutoff R 1 z) (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
      ((hL z).trans h)

/-- The slopes of the vertical cutoff are bounded. -/
theorem exists_abs_deriv_cutoff_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K, ∀ h, |deriv (cutoff ρ 1 ∘ ofRealCLM) h| ≤ K := by
  have h₁ : HasCompactSupport (cutoff ρ 1 ∘ ofRealCLM) :=
    HasCompactSupport.intro (isCompact_closedBall 0 ρ) fun h hh => by
      rw [mem_closedBall_zero_iff, not_le] at hh
      refine cutoff_eq_zero ?_
      rw [one_mul, ofRealCLM_apply, norm_real]
      exact one_le_pow₀ ((one_le_div hρ).2 hh.le)
  exact (((contDiff_cutoff ρ 1).comp ofRealCLM.contDiff).continuous_deriv
    (by simp)).bounded_above_of_compact_support h₁.deriv

end Passage

open Passage

/-- **Passages of curves near their common starting point.** Curves `γ x` in `ℂ × ℝ` start at `0`,
in directions whose parts in `ℂ` are not positive multiples of each other. For every permutation `σ`
there are isotopies `φ x` with support near `0` which fix `0` and the vertical direction there, keep
the curves apart, and turn the part in `ℂ` of the direction of `γ x` into that of `γ (σ x)`. -/
theorem exists_passage {X : Type*} [Finite X] (γ : X → ℝ → ℂ × ℝ) (v : X → ℂ × ℝ) {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hγ : ∀ x, ContinuousOn (γ x) (Icc 0 δ)) (h0 : ∀ x, γ x 0 = 0)
    (hv : ∀ x, HasDerivWithinAt (γ x) (v x) (Icc 0 δ) 0) (hne : ∀ x, (v x).1 ≠ 0)
    (hpos : ∀ x, ∀ t ∈ Ioc 0 δ, γ x t ≠ 0)
    (hdis : ∀ x y, x ≠ y → ∀ t ∈ Ioc 0 δ, ∀ t' ∈ Ioc 0 δ, γ x t ≠ γ y t')
    (hdir : ∀ x y, x ≠ y → ∀ a : ℝ, 0 < a → (v y).1 ≠ a • (v x).1) (σ : Equiv.Perm X) :
    ∃ (C : Set (ℂ × ℝ)) (φ : X → ℝ → ℂ × ℝ → ℂ × ℝ), C ⊆ Metric.ball 0 r ∧
      (∀ x, CompactFamily.IsIsotopy C (φ x)) ∧
      (∀ x u, φ x u 0 = 0 ∧ fderiv ℝ (φ x u) 0 (0, 1) = (0, 1)) ∧
      (∀ x y, x ≠ y → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc 0 δ, ∀ t' ∈ Ioc 0 δ,
        φ x u (γ x t) ≠ φ y u (γ y t')) ∧
      ∀ x, ∃ a : ℝ, 0 < a ∧ (fderiv ℝ (φ x 1) 0 (v x)).1 = a • (v (σ x)).1 := by
  have hw : ∀ x, 0 < ‖(v x).1‖ := fun x => norm_pos_iff.2 (hne x)
  -- The directions, separated by open sets.
  have hunit : Injective fun x => ‖(v x).1‖⁻¹ • (v x).1 := fun x y h => by
    by_contra hxy
    refine hdir x y hxy (‖(v y).1‖ * ‖(v x).1‖⁻¹) (mul_pos (hw y) (inv_pos.2 (hw x))) ?_
    rw [mul_smul, show ‖(v x).1‖⁻¹ • (v x).1 = _ from h, smul_inv_smul₀ (hw y).ne']
  obtain ⟨U, hU, hdisj⟩ := (finite_range fun x => ‖(v x).1‖⁻¹ • (v x).1).t2_separation
  -- The slopes.
  obtain ⟨N, hN⟩ : ∃ N : X → ℤ, Injective N := ⟨fun x => (Finite.equivFin X x : ℕ), fun x y h =>
    (Finite.equivFin X).injective (Fin.ext (Int.natCast_inj.1 h))⟩
  let L : X → ℂ →L[ℝ] ℝ := fun x => innerSL ℝ (‖(v x).1‖⁻¹ • (v x).1)
  have hL : ∀ x, L x (v x).1 = ‖(v x).1‖ := fun x => by
    simp only [L, innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (hw x).ne']
  have hL' : ∀ x z, |L x z| ≤ ‖z‖ := fun x z => by
    refine (abs_real_inner_le_norm (‖(v x).1‖⁻¹ • (v x).1) z).trans_eq ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hw x).ne', one_mul]
  let κ : X → ℝ := fun x => N x - (v x).2 / ‖(v x).1‖
  have hκ : ∀ x, (v x).2 + κ x * L x (v x).1 = N x * ‖(v x).1‖ := fun x => by
    rw [hL, sub_mul, div_mul_cancel₀ _ (hw x).ne', add_sub_cancel]
  -- The times up to which the curves are close to their rays.
  obtain ⟨η, hη, hnear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((eventually_all.2 fun x =>
    eventually_near (L x) (h0 x) ((hv x).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hδ)) (hne x)
      (hκ x) ((hU _).2.mem_nhds (hU (‖(v x).1‖⁻¹ • (v x).1)).1)).and (Ioc_mem_nhdsGT hδ))
  have hη : 0 < η := hη
  -- A ball which the curves have left at this time.
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, Metric.closedBall 0 ρ ⊆
      Metric.ball 0 r \ ⋃ x, γ x '' Icc η δ := by
    refine Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (Metric.ball_mem_nhds 0 hr)
      ((isCompact_iUnion fun x => isCompact_Icc.image_of_continuousOn
        ((hγ x).mono (Icc_subset_Icc_left hη.le))).isClosed.isOpen_compl.mem_nhds ?_))
    rw [mem_compl_iff, mem_iUnion]
    rintro ⟨x, t, ht, h⟩
    exact hpos x t ⟨hη.trans_le ht.1, ht.2⟩ h
  obtain ⟨K, hK⟩ := exists_abs_deriv_cutoff_le hρ
  -- The radius.
  obtain ⟨R, hR, hRρ, hRK⟩ : ∃ R, 0 < R ∧ R ≤ ρ ∧
      ∀ x, |κ x| * (R * K) < 1 ∧ (|(N x : ℝ)| + |κ x| + 1) * R < ρ / 2 := by
    have h : ∀ x, ∀ᶠ R in 𝓝[>] (0 : ℝ), |κ x| * (R * K) < 1 ∧
        (|(N x : ℝ)| + |κ x| + 1) * R < ρ / 2 := fun x =>
      ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).eventually_lt_const one_pos).and
        ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).eventually_lt_const (half_pos hρ))
        |>.filter_mono nhdsWithin_le_nhds
    obtain ⟨R, hR, hR'⟩ := ((eventually_all.2 h).and (Ioc_mem_nhdsGT hρ)).exists
    exact ⟨R, hR'.1, hR'.2, hR⟩
  let A : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
  let B : ℝ → ℝ := fun u => Real.smoothTransition (2 * u)
  let θ : X → ℝ := fun x => arg ((v (σ x)).1 / (v x).1)
  have hA : ContDiff ℝ ∞ A :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hB : ContDiff ℝ ∞ B := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hC : IsCompact (Metric.closedBall (0 : ℂ × ℝ) ρ) := isCompact_closedBall 0 ρ
  have hturn : ∀ x, CompactFamily.IsIsotopy (Metric.closedBall 0 ρ)
      fun u => turn R ρ (θ x * A u) := fun x =>
    isIsotopy_of_injective (Φ := fun s => turn R ρ (θ x * s))
      ((contDiff_turn R ρ).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
      (fun p => by simp [turn]) hC (fun s p hp => by
        rcases cutoff_mul_cutoff_eq_zero hR hRρ one_le_two hp with h | h <;> simp [turn, h])
      (fun s _ p => injective_fderiv_turn _ _ _ p) hA
      (Real.smoothTransition.zero_of_nonpos (by norm_num))
      fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hshear : ∀ x, CompactFamily.IsIsotopy (Metric.closedBall 0 ρ)
      fun u => shear R ρ (L x) (κ x * B u) := fun x =>
    isIsotopy_of_injective (Φ := fun s => shear R ρ (L x) (κ x * s))
      ((contDiff_shear (L x) R ρ).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
      (fun p => by simp [shear]) hC (fun s p hp => by
        rcases cutoff_mul_cutoff_eq_zero hR hRρ le_rfl hp with h | h <;> simp [shear, h])
      (fun s hs p => injective_fderiv_shear (L x) (by
        rw [abs_mul, abs_mul, abs_mul (_ * _), abs_of_nonneg hs.1]
        exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hs.2)
          (mul_le_mul (abs_cutoff_mul_le (L x) hR (hL' x) _) (hK _) (abs_nonneg _) hR.le)
          (by positivity) (abs_nonneg _)).trans_lt (hRK x).1))
      hB (Real.smoothTransition.zero_of_nonpos (by norm_num))
      fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hφ : ∀ x, CompactFamily.IsIsotopy (Metric.closedBall 0 ρ)
      fun u q => turn R ρ (θ x * A u) (shear R ρ (L x) (κ x * B u) q) := fun x => by
    simpa only [union_self] using (hturn x).comp (hshear x)
  have hη' : ∀ {x t}, t ∈ Ioc 0 δ → γ x t ∈ Metric.closedBall 0 ρ → t ∈ Ioc 0 η :=
    fun {x t} ht h => ⟨ht.1, le_of_not_gt fun h' =>
      (hball h).2 (mem_iUnion.2 ⟨x, t, ⟨h'.le, ht.2⟩, rfl⟩)⟩
  refine ⟨_, fun x u q => turn R ρ (θ x * A u) (shear R ρ (L x) (κ x * B u) q),
    fun q hq => (hball hq).1, hφ, fun x u => ⟨by simp [turn, shear], ?_⟩,
    fun x y hxy u hu t ht t' ht' h => ?_, fun x => ?_⟩
  · rw [fderiv_turn_shear_zero]
    simp
  · dsimp only at h
    by_cases hx : γ x t ∈ Metric.closedBall 0 ρ <;> by_cases hy : γ y t' ∈ Metric.closedBall 0 ρ
    · obtain ⟨h₁, h₂⟩ := (hnear (hη' ht hx)).1 x
      obtain ⟨h₁', h₂'⟩ := (hnear (hη' ht' hy)).1 y
      have hz : ‖(γ x t).1‖ = ‖(γ y t').1‖ := by
        simpa only [norm_turn, shear] using congrArg (‖·.1‖) h
      by_cases hu' : 2 * u - 1 ≤ 0 ∨ 1 ≤ 2 * (‖(γ x t).1‖ / R) ^ 2
      · -- The curves are not turned.
        have hz' : (γ x t).1 = (γ y t').1 := by
          have h := congrArg Prod.fst h
          rcases hu' with hu' | hu'
          · simpa [turn, shear, show A u = 0 from Real.smoothTransition.zero_of_nonpos hu'] using h
          · simpa [turn, shear, cutoff_eq_zero hu', cutoff_eq_zero (hz ▸ hu')] using h
        rw [hz'] at h₂
        exact disjoint_left.1 (hdisj (mem_range_self x) (mem_range_self y) (hunit.ne hxy)) h₂ h₂'
      · -- The curves have different slopes.
        rw [not_or, not_le, not_le] at hu'
        have hBu : B u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have hcut : ∀ {x t}, 2 * (‖(γ x t).1‖ / R) ^ 2 < 1 →
            |(γ x t).2 + κ x * L x (γ x t).1 - N x * ‖(γ x t).1‖| < ‖(γ x t).1‖ / 2 →
            (shear R ρ (L x) (κ x * B u) (γ x t)).2 = (γ x t).2 + κ x * L x (γ x t).1 := by
          intro x t h h'
          have h₁ : ‖(γ x t).1‖ ≤ R := by
            have h₁ := (sq_le_one_iff₀ (div_nonneg (norm_nonneg _) hR.le)).1
              (show (‖(γ x t).1‖ / R) ^ 2 ≤ 1 by linarith [sq_nonneg (‖(γ x t).1‖ / R)])
            rwa [div_le_one hR] at h₁
          have h₂ : |(γ x t).2| < ρ / 2 := by
            refine lt_of_le_of_lt ?_
              ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_lt (hRK x).2)
            have h₃ := abs_mul (κ x) (L x (γ x t).1)
            have h₄ := mul_le_mul_of_nonneg_left (hL' x (γ x t).1) (abs_nonneg (κ x))
            have h₅ := mul_le_mul_of_nonneg_right (le_abs_self (N x : ℝ)) (norm_nonneg (γ x t).1)
            have h₆ := mul_le_mul_of_nonneg_right (neg_abs_le (N x : ℝ)) (norm_nonneg (γ x t).1)
            have h₇ := norm_nonneg (γ x t).1
            have h₈ := abs_le.1 (h₃.trans_le h₄)
            rw [abs_lt] at h'
            rw [abs_le]
            constructor <;> linarith [h₈.1, h₈.2, h'.1, h'.2]
          have h₃ : 2 * 1 * (‖((γ x t).2 : ℂ)‖ / ρ) ^ 2 ≤ 1 := by
            have h₃ : ‖((γ x t).2 : ℂ)‖ / ρ ≤ 1 / 2 := by
              rw [div_le_iff₀ hρ, norm_real]
              exact h₂.le.trans_eq (by ring)
            nlinarith [div_nonneg (norm_nonneg ((γ x t).2 : ℂ)) hρ.le]
          rw [shear, hBu, cutoff_eq_one (by linarith), cutoff_eq_one h₃, mul_one, one_mul, mul_one]
        have hh : (γ x t).2 + κ x * L x (γ x t).1 = (γ y t').2 + κ y * L y (γ y t').1 := by
          rw [← hcut hu'.2 h₁, ← hcut (hz ▸ hu'.2) h₁']
          have h := congrArg Prod.snd h
          exact h
        rw [hh, hz] at h₁
        have h₃ : |(N x - N y : ℝ)| * ‖(γ y t').1‖ < 1 * ‖(γ y t').1‖ := by
          rw [← abs_of_nonneg (norm_nonneg (γ y t').1), ← abs_mul, abs_of_nonneg (norm_nonneg _)]
          rw [abs_lt] at h₁ h₁' ⊢
          constructor <;> linarith
        have h₄ := lt_of_mul_lt_mul_right h₃ (norm_nonneg _)
        exact hxy (hN (sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h₄))))
    · rw [(hφ y).eq_self u _ hy] at h
      exact hy (h ▸ (hφ x).apply_mem hx)
    · rw [(hφ x).eq_self u _ hx] at h
      exact hx (h ▸ (hφ y).apply_mem hy)
    · rw [(hφ x).eq_self u _ hx, (hφ y).eq_self u _ hy] at h
      exact hdis x y hxy t ht t' ht' h
  · have hq : (v (σ x)).1 / (v x).1 ≠ 0 := div_ne_zero (hne _) (hne x)
    refine ⟨‖(v (σ x)).1 / (v x).1‖⁻¹, inv_pos.2 (norm_pos_iff.2 hq), ?_⟩
    rw [fderiv_turn_shear_zero, show A 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num),
      mul_one, eq_inv_smul_iff₀ (norm_ne_zero_iff.2 hq), real_smul, ← mul_assoc,
      norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ (hne x)]

end Skein

end
