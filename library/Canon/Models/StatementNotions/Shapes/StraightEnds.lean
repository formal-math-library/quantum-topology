/-
A born annulus along its arc is carried to the one with straight ends.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedPerturbation
import Canon.Models.StatementNotions.Shapes.Lift
import Canon.Models.StatementNotions.Shapes.Primitives
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Straightening the ends of a born annulus

Near the unit sphere the radius is a parameter on each half of the arc of a born annulus, so a
shift of the disc coordinate that depends on the radius, cut off around the two new places, turns
the arc into the curve with straight ends.  For short ends the shift is small, hence the last
stage of a supported family of the pairs, and its lift keeps the norm and the vector `I`.

## Main results

* `Lasagna.exists_shearFamily`: small cut-off shifts are stages of supported families.
* `Lasagna.Shape.exists_straightening`: the straightening.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The pairs with radius between `1/2` and `3/2`. -/
private abbrev Band : Set (ℝ × ℂ) := Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ univ

/-- **Small cut-off shifts are stages of supported families.**  The differential in the radius is
made small by scaling it. -/
theorem exists_shearFamily {χ₁ χ₂ : ℂ → ℝ} {d₁ d₂ : ℝ → ℂ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hχ₂ : ContDiff ℝ ∞ χ₂) (hc₁ : HasCompactSupport χ₁) (hc₂ : HasCompactSupport χ₂)
    (hd₁ : ContDiff ℝ ∞ d₁) (hd₂ : ContDiff ℝ ∞ d₂) {a b C θ : ℝ}
    (hab : Icc a b ⊆ Ioo (1 / 2 : ℝ) (3 / 2)) (hd₁0 : ∀ ρ ∉ Icc a b, d₁ ρ = 0)
    (hd₂0 : ∀ ρ ∉ Icc a b, d₂ ρ = 0) (hC₁ : ∀ z, ‖fderiv ℝ χ₁ z‖ ≤ C)
    (hC₂ : ∀ z, ‖fderiv ℝ χ₂ z‖ ≤ C) (hθ₁ : ∀ ρ, ‖d₁ ρ‖ ≤ θ) (hθ₂ : ∀ ρ, ‖d₂ ρ‖ ≤ θ)
    (hsmall : 8 * C * θ ≤ 1) :
    ∃ Θ : ℝ → ℝ × ℂ → ℝ × ℂ, Manifold.IsSupportedFamily Band Θ ∧
      ∀ p, Θ 1 p = (p.1, p.2 + (χ₁ p.2 • d₁ p.1 + χ₂ p.2 • d₂ p.1)) := by
  have hcd₁ : HasCompactSupport d₁ := HasCompactSupport.intro isCompact_Icc hd₁0
  have hcd₂ : HasCompactSupport d₂ := HasCompactSupport.intro isCompact_Icc hd₂0
  obtain ⟨B₁, hB₁⟩ := hχ₁.continuous.bounded_above_of_compact_support hc₁
  obtain ⟨B₂, hB₂⟩ := hχ₂.continuous.bounded_above_of_compact_support hc₂
  obtain ⟨M₁, hM₁⟩ :=
    (hd₁.continuous_deriv (by simp)).bounded_above_of_compact_support hcd₁.deriv
  obtain ⟨M₂, hM₂⟩ :=
    (hd₂.continuous_deriv (by simp)).bounded_above_of_compact_support hcd₂.deriv
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC₁ 0)
  set K : ℝ := 1 + 4 * (B₁ * M₁ + B₂ * M₂) with hK
  have hK0 : 0 < K := by positivity
  let W : ℝ × ℂ → ℂ := fun q => χ₁ q.2 • d₁ (q.1 / K) + χ₂ q.2 • d₂ (q.1 / K)
  have hterm : ∀ {χ : ℂ → ℝ} {d : ℝ → ℂ} {B M : ℝ}, ContDiff ℝ ∞ χ → ContDiff ℝ ∞ d →
      (∀ z, ‖χ z‖ ≤ B) → (∀ z, ‖fderiv ℝ χ z‖ ≤ C) → (∀ r, ‖d r‖ ≤ θ) → (∀ r, ‖deriv d r‖ ≤ M) →
      ∀ q : ℝ × ℂ, ∃ D : ℝ × ℂ →L[ℝ] ℂ, HasFDerivAt (fun q => χ q.2 • d (q.1 / K)) D q ∧
        ∀ v, ‖D v‖ ≤ (B * M / K + C * θ) * ‖v‖ := by
    intro χ d B M hχ hd hB hC hθ hM q
    have h1 : HasFDerivAt (fun q : ℝ × ℂ => d (q.1 / K))
        (((K⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv d (q.1 / K))) q := by
      simp only [div_eq_mul_inv]
      have h := ((hd.differentiable (by simp)) (q.1 * K⁻¹)).hasDerivAt.hasFDerivAt.comp q
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := q)).mul_const K⁻¹)
      exact h.congr_fderiv (by ext <;> simp)
    have h2 : HasFDerivAt (fun q : ℝ × ℂ => χ q.2)
        ((fderiv ℝ χ q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) q :=
      ((hχ.differentiable (by simp)) q.2).hasFDerivAt.comp q hasFDerivAt_snd
    refine ⟨_, h2.smul h1, fun v => ?_⟩
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_mul, norm_inv, Real.norm_of_nonneg hK0.le, add_mul]
    refine add_le_add ?_ ?_
    · have hv : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
      calc ‖χ q.2‖ * (K⁻¹ * ‖v.1‖ * ‖deriv d (q.1 / K)‖)
          ≤ B * (K⁻¹ * ‖v‖ * M) := by
            gcongr
            exacts [(norm_nonneg _).trans (hB 0), hB _, hM _]
        _ = _ := by ring
    · have hv : ‖fderiv ℝ χ q.2 v.2‖ ≤ C * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hC _) (norm_snd_le v) (norm_nonneg _) hC0)
      exact (mul_le_mul hv (hθ _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  let g : ℝ → ℝ × ℂ → ℝ × ℂ := fun t q => (0, Real.smoothTransition t • W q)
  have hW : ContDiff ℝ ∞ W :=
    ((hχ₁.comp contDiff_snd).smul (hd₁.comp (contDiff_fst.div_const K))).add
      ((hχ₂.comp contDiff_snd).smul (hd₂.comp (contDiff_fst.div_const K)))
  have hg : ContDiff ℝ ∞ (uncurry g) := contDiff_const.prodMk
    ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hW.comp contDiff_snd))
  have hgn : ∀ t q, ‖fderiv ℝ (g t) q‖₊ ≤ 1 / 2 := by
    intro t q
    obtain ⟨D₁, hD₁, hn₁⟩ := hterm hχ₁ hd₁ hB₁ hC₁ hθ₁ hM₁ q
    obtain ⟨D₂, hD₂, hn₂⟩ := hterm hχ₂ hd₂ hB₂ hC₂ hθ₂ hM₂ q
    have hd : HasFDerivAt (g t)
        ((0 : ℝ × ℂ →L[ℝ] ℝ).prod (Real.smoothTransition t • (D₁ + D₂))) q :=
      (hasFDerivAt_const (0 : ℝ) q).prodMk
        ((show HasFDerivAt W (D₁ + D₂) q from hD₁.add hD₂).const_smul (Real.smoothTransition t))
    rw [hd.fderiv, ← NNReal.coe_le_coe, coe_nnnorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    simp only [ContinuousLinearMap.prod_apply, _root_.zero_apply, _root_.smul_apply,
      _root_.add_apply, Prod.norm_def, norm_zero]
    refine max_le (by positivity) ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans ?_
    refine ((norm_add_le _ _).trans (add_le_add (hn₁ v) (hn₂ v))).trans ?_
    have hq : B₁ * M₁ / K + B₂ * M₂ / K ≤ 1 / 4 := by
      rw [← add_div, div_le_iff₀ hK0, hK]
      linarith
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    push_cast
    linarith
  have hsub : (fun r => K * r) '' Icc a b ⊆ Ioo (K / 2) (3 * K / 2) := by
    rintro _ ⟨r, hr, rfl⟩
    constructor <;> nlinarith [(hab hr).1, (hab hr).2]
  let G : Set (ℝ × ℂ) := Ioo (K / 2) (3 * K / 2) ×ˢ univ
  have hΨ : Manifold.IsSupportedFamily G fun t q => q + g t q := by
    refine Manifold.isSupportedFamily_add hg (fun q => by simp [g])
      ((isCompact_Icc.image (continuous_const.mul continuous_id)).prod (hc₁.union hc₂))
      (prod_mono hsub (subset_univ _)) (fun t q hq => ?_) hgn
    rw [mem_prod, not_and_or, mem_union, not_or] at hq
    rcases hq with hq | hq
    · have hr : q.1 / K ∉ Icc a b := fun h => hq ⟨_, h, mul_div_cancel₀ _ hK0.ne'⟩
      simp [g, W, hd₁0 _ hr, hd₂0 _ hr]
    · simp [g, W, image_eq_zero_of_notMem_tsupport hq.1, image_eq_zero_of_notMem_tsupport hq.2]
  let φ : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    ((K⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hφ : ∀ q : ℝ × ℂ, φ q = (q.1 / K, q.2) := fun q => by simp [φ, div_eq_inv_mul]
  have hφb : Bijective φ := by
    refine bijective_iff_has_inverse.2 ⟨fun q => (K * q.1, q.2), fun q => ?_, fun q => ?_⟩ <;>
      simp [hφ, mul_div_cancel₀ _ hK0.ne', mul_div_cancel_left₀ _ hK0.ne']
  obtain ⟨R, hR, hRφ⟩ := hΨ.exists_conj (isOpen_Ioo.prod isOpen_univ) φ.contDiff.contDiffOn
    hφb.1.injOn fun x _ => by rw [ContinuousLinearMap.fderiv]; exact hφb
  have himg : φ '' G = Band := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      rw [hφ]
      refine ⟨?_, mem_univ _⟩
      show q.1 / K ∈ Ioo _ _
      rw [mem_Ioo, lt_div_iff₀ hK0, div_lt_iff₀ hK0]
      constructor <;> linarith [hq.1, hq.2]
    · rintro ⟨hp, -⟩
      refine ⟨(K * p.1, p.2), ⟨?_, mem_univ _⟩, by simp [hφ, hK0.ne']⟩
      constructor <;> nlinarith [hp.1, hp.2]
  have hR' : Manifold.IsSupportedFamily Band R := himg ▸ hR
  refine ⟨R, hR', fun p => ?_⟩
  by_cases hp : p ∈ Band
  · obtain ⟨q, hq, rfl⟩ := himg.ge hp
    rw [hRφ 1 q hq, hφ, hφ]
    simp [g, W]
  · rw [hR'.eq_of_notMem 1 hp]
    have hr : p.1 ∉ Icc a b := fun h => hp ⟨hab h, mem_univ _⟩
    simp [hd₁0 _ hr, hd₂0 _ hr]

/-- Along a shift that is locally constant in the disc coordinate the vector `I` is kept. -/
theorem fderiv_shear_I {W : ℝ × ℂ → ℂ} {p : ℝ × ℂ} (hd : DifferentiableAt ℝ W p)
    (h : ∀ᶠ z in 𝓝 p.2, W (p.1, z) = W p) :
    fderiv ℝ (fun q : ℝ × ℂ => (q.1, q.2 + W q)) p (0, Complex.I) = (0, Complex.I) := by
  have hl : HasDerivAt (fun t : ℝ => p.2 + t • Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add p.2
  have hγ : HasDerivAt (fun t : ℝ => (p.1, p.2 + t • Complex.I)) ((0, Complex.I) : ℝ × ℂ) 0 :=
    (hasDerivAt_const 0 p.1).prodMk hl
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℂ => (q.1, q.2 + W q)) p :=
    differentiableAt_fst.prodMk (differentiableAt_snd.add hd)
  have h1 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  have h2 : HasDerivAt (fun t : ℝ => (p.1, p.2 + t • Complex.I + W p))
      ((0, Complex.I) : ℝ × ℂ) 0 := (hasDerivAt_const 0 p.1).prodMk (hl.add_const _)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun t : ℝ => p.2 + t • Complex.I) (𝓝 0) (𝓝 p.2) := by
    simpa using hl.continuousAt.tendsto
  filter_upwards [ht.eventually h] with t ht
  simp only [Function.comp_apply, ht]

variable {m : ℕ}

/-- The radius determines the parameter of a born annulus on its first half. -/
def endTime (ρ : ℝ) : ℝ := Real.arcsin (4 * (1 - ρ)) / Real.pi

/-- On an arc the parameter read from the radius is the distance to the nearer end. -/
theorem endTime_bornRadius {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    endTime (bornRadius σ) = min σ (1 - σ) := by
  have hs : Real.sin (Real.pi * σ) = Real.sin (Real.pi * min σ (1 - σ)) := by
    rcases le_total σ (1 - σ) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, mul_sub, mul_one, Real.sin_pi_sub]
  rw [endTime, bornRadius, sub_sub_cancel, mul_div_cancel₀ _ (four_ne_zero' ℝ), hs,
    Real.arcsin_sin]
  · rw [mul_div_cancel_left₀ _ Real.pi_pos.ne']
  · have : (0 : ℝ) ≤ min σ (1 - σ) := le_min hσ.1 (by linarith [hσ.2])
    nlinarith [Real.pi_pos]
  · have : min σ (1 - σ) ≤ 1 / 2 := by
      rcases le_total σ (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    nlinarith [Real.pi_pos]

/-- A cutoff of width `3 ε` about the radius `1`, which is `1` up to the width `2 ε`. -/
def endCutoff (ε ρ : ℝ) : ℝ := Real.smoothTransition (2 - ((1 - ρ) / (2 * ε)) ^ 2)

/-- The shift of the disc coordinate that makes the end of the arc `A` read at the parameters `σ`
straight. -/
def endShift (A : ℝ → ℂ) (σ : ℝ → ℝ) (ε ρ : ℝ) : ℂ :=
  endCutoff ε ρ • (A (bornTime ε (σ ρ)) - A (σ ρ))

theorem endShift_eq_zero {A : ℝ → ℂ} {σ : ℝ → ℝ} {ε ρ : ℝ} (hε : 0 < ε)
    (h : 3 * ε ≤ |1 - ρ|) : endShift A σ ε ρ = 0 := by
  have h9 : (3 * ε) ^ 2 ≤ (1 - ρ) ^ 2 := by
    rw [← sq_abs (1 - ρ)]
    exact pow_le_pow_left₀ (by positivity) h 2
  have h0 : 2 - ((1 - ρ) / (2 * ε)) ^ 2 ≤ 0 := by
    rw [sub_nonpos, div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  rw [endShift, endCutoff, Real.smoothTransition.zero_of_nonpos h0, zero_smul]

theorem endShift_eq {A : ℝ → ℂ} {σ : ℝ → ℝ} {ε ρ : ℝ} (hε : 0 < ε)
    (h : |1 - ρ| ≤ 2 * ε) : endShift A σ ε ρ = A (bornTime ε (σ ρ)) - A (σ ρ) := by
  have h1 : 1 ≤ 2 - ((1 - ρ) / (2 * ε)) ^ 2 := by
    have : ((1 - ρ) / (2 * ε)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos (show 0 < 2 * ε by positivity),
        div_le_one (by positivity)]
      exact h
    linarith
  rw [endShift, endCutoff, Real.smoothTransition.one_of_one_le h1, one_smul]

theorem endShift_eq_zero_of_mem {A : ℝ → ℂ} {σ : ℝ → ℝ} {ε ρ : ℝ} (hε : 0 < ε)
    (h : σ ρ ∈ Icc (2 * ε) (1 - 2 * ε)) : endShift A σ ε ρ = 0 := by
  rw [endShift, bornTime_of_mem hε h, sub_self, smul_zero]

theorem contDiff_endShift {A : ℝ → ℂ} {σ : ℝ → ℝ} {ε : ℝ} (hA : ContDiff ℝ ∞ A) (hε : 0 < ε)
    (hε' : ε < 1 / 16) (hσ : ∀ ρ, |1 - ρ| < 1 / 4 → ContDiffAt ℝ ∞ σ ρ) :
    ContDiff ℝ ∞ (endShift A σ ε) := by
  have hcut : ContDiff ℝ ∞ (endCutoff ε) := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (((contDiff_const.sub contDiff_id).div_const _).pow 2))
  refine contDiff_iff_contDiffAt.2 fun ρ => ?_
  by_cases h : |1 - ρ| < 1 / 4
  · exact hcut.contDiffAt.smul
      (((hA.comp (contDiff_bornTime ε)).contDiffAt.comp ρ (hσ ρ h)).sub
        (hA.contDiffAt.comp ρ (hσ ρ h)))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have ho : IsOpen {x : ℝ | 3 * ε < |1 - x|} :=
      isOpen_lt continuous_const (continuous_const.sub continuous_id).abs
    filter_upwards [ho.mem_nhds (show 3 * ε < |1 - ρ| by linarith [not_lt.1 h])] with x hx
    exact endShift_eq_zero hε hx.le

theorem contDiffAt_endTime {ρ : ℝ} (h : |1 - ρ| < 1 / 4) : ContDiffAt ℝ ∞ endTime ρ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact ((Real.contDiffAt_arcsin (x := 4 * (1 - ρ)) (by intro e; linarith)
    (by intro e; linarith)).comp ρ
    (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))).div_const _

namespace Shape

/-- Arcs of curves that agree on the interval agree. -/
theorem arc_congr (i : Fin m) {M M' : ℝ → ℝ × ℂ} (hM : Differentiable ℝ M)
    (hM' : Differentiable ℝ M') {a b : ℝ} (hab : a < b) (h : EqOn M M' (Icc a b)) :
    arc i M (Icc a b) = arc i M' (Icc a b) := by
  have hd : ∀ u ∈ Icc a b, deriv M u = deriv M' u := fun u hu =>
    (uniqueDiffOn_Icc hab u hu).eq_deriv _ (hM u).hasDerivAt.hasDerivWithinAt
      ((hM' u).hasDerivAt.hasDerivWithinAt.congr h (h hu))
  ext q
  constructor <;> rintro ⟨u, hu, c, hc, rfl⟩ <;> exact ⟨u, hu, c, hc, by rw [h hu, hd u hu]⟩

variable (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The bare annulus born along its arc, with the old strands. -/
def roundShape : Shape m :=
  strands k (constPath k) (Icc (1 / 2) 1) ∪
    arc i (fun u => (bornRadius (1 - u), bornArc k i (1 - u))) (Icc 0 1)

/-- The born curve with straight ends that is not scaled ends at the unit parameter. -/
theorem bornInterval_one : bornInterval 1 = Icc 0 1 := by
  obtain ⟨h1, h2⟩ := bornEnd_spec one_pos le_rfl
  have he : bornHeight 1 = 1 := by
    rw [bornHeight_eq ⟨zero_le_one, le_rfl⟩, bornRadius, mul_one, Real.sin_pi]
    norm_num
  have : bornEnd 1 = 1 := strictMonoOn_bornHeight.injOn (show 1 / 2 ≤ bornEnd 1 by linarith)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) (by rw [he]; linarith)
  rw [bornInterval, this, sub_self]

/-- An old strand is away from the two new places. -/
theorem point_ne_bornArc (a : Strand k) (ha : a.1 = i) :
    a.point ≠ bornArc k i 0 ∧ a.point ≠ bornArc k i 1 := by
  rw [(bornArc_ends k i).1, (bornArc_ends k i).2, (Strand.point_new k i).1,
    (Strand.point_new k i).2]
  obtain ⟨j, x | x⟩ := a <;> obtain rfl : j = i := ha <;>
    simp only [Strand.point, Sum.elim_inl, Sum.elim_inr] <;> constructor <;> intro h
  · exact absurd (Strand.copyRadius_injective (Complex.ofReal_injective h)) x.2.ne
  · have := congrArg Complex.re h
    simp at this
    linarith [Strand.copyRadius_pos x, Strand.copyRadius_pos (k.2 j)]
  · have := congrArg Complex.re h
    simp at this
    linarith [Strand.copyRadius_pos x, Strand.copyRadius_pos (k.1 j)]
  · exact absurd (Strand.copyRadius_injective (Complex.ofReal_injective (neg_injective h))) x.2.ne

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m}

/-- **Straightening.**  For all short ends a diffeomorphism of `ℝ⁴`, the identity on the unit
sphere and on the ball of radius `1/2`, carries the born annulus along its arc, with the old
strands, to the one with straight ends. -/
theorem exists_straightening (T : Knot.Tube L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ ∀ ε ∈ Ioo 0 ε₀, ∃ f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f ∧
      f '' closedBall 0 1 = closedBall 0 1 ∧ (∀ p ∈ sphere (0 : E4) 1, f p = p) ∧
      (∀ p ∈ closedBall (0 : E4) (1 / 2), f p = p) ∧
      f '' carrier T (roundShape k i) = carrier T (bareShape k i ε (1 / 2)) ∧
      Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) ''
          frames T (roundShape k i) = frames T (bareShape k i ε (1 / 2)) ∧
      tangentMap (𝓡 4) (𝓡 4) f '' normal T (roundShape k i) =
        normal T (bareShape k i ε (1 / 2)) := by
  set A := bornArc k i
  have hA : ContDiff ℝ ∞ A := contDiff_bornArc k i
  -- room around the two new places
  have hpm : A 0 ≠ A 1 := fun h => by
    have h' := congrArg Complex.re h
    rw [show A 0 = _ from (bornArc_ends k i).1, show A 1 = _ from (bornArc_ends k i).2,
      (Strand.point_new k i).1, (Strand.point_new k i).2] at h'
    simp at h'
    linarith [Strand.copyRadius_pos (k.1 i), Strand.copyRadius_pos (k.2 i)]
  have hroom : ∀ c : ℝ, 0 < c → ∀ᶠ η : ℝ in 𝓝[>] 0, 4 * η ≤ c := fun c hc => by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < c / 4 by positivity)] with η hη
    linarith [hη.2]
  obtain ⟨η, hη0, hη1, hηs⟩ : ∃ η : ℝ, 0 < η ∧ 4 * η ≤ ‖A 0 - A 1‖ ∧
      ∀ a : Strand k, a.1 = i → 4 * η ≤ ‖a.point - A 0‖ ∧ 4 * η ≤ ‖a.point - A 1‖ := by
    have hall : ∀ᶠ η : ℝ in 𝓝[>] 0,
        ∀ a : Strand k, a.1 = i → 4 * η ≤ ‖a.point - A 0‖ ∧ 4 * η ≤ ‖a.point - A 1‖ := by
      refine eventually_all.2 fun a => ?_
      by_cases ha : a.1 = i
      · obtain ⟨h0, h1⟩ := point_ne_bornArc k i a ha
        filter_upwards [hroom _ (norm_pos_iff.2 (sub_ne_zero.2 h0)),
          hroom _ (norm_pos_iff.2 (sub_ne_zero.2 h1))] with η e0 e1 _ using ⟨e0, e1⟩
      · exact Eventually.of_forall fun _ h => absurd h ha
    obtain ⟨η, h0, h1, h2⟩ := (eventually_mem_nhdsWithin.and
      ((hroom _ (norm_pos_iff.2 (sub_ne_zero.2 hpm))).and hall)).exists
    exact ⟨η, h0, h1, h2⟩
  let χ₀ : ContDiffBump (A 0) := ⟨η, 2 * η, hη0, by linarith⟩
  let χ₁ : ContDiffBump (A 1) := ⟨η, 2 * η, hη0, by linarith⟩
  obtain ⟨C₀, hC₀⟩ := ((χ₀.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp))
    |>.bounded_above_of_compact_support (χ₀.hasCompactSupport.fderiv (𝕜 := ℝ))
  obtain ⟨C₁, hC₁⟩ := ((χ₁.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp))
    |>.bounded_above_of_compact_support (χ₁.hasCompactSupport.fderiv (𝕜 := ℝ))
  set C := max (max C₀ C₁) 1 with hC
  set θ := min (1 / (8 * C)) η with hθ
  have hC1 : 1 ≤ C := le_max_right _ _
  have hθ0 : 0 < θ := lt_min (by positivity) hη0
  obtain ⟨ν₀, hν₀, hA₀⟩ := Metric.continuousAt_iff.1 (hA.continuous.continuousAt (x := (0 : ℝ)))
    (θ / 2) (by positivity)
  obtain ⟨ν₁, hν₁, hA₁⟩ := Metric.continuousAt_iff.1 (hA.continuous.continuousAt (x := (1 : ℝ)))
    (θ / 2) (by positivity)
  set ν := min (min ν₀ ν₁) (1 / 2)
  have hν : 0 < ν := lt_min (lt_min hν₀ hν₁) (by norm_num)
  obtain ⟨δ, hδ, hT⟩ := Metric.continuousAt_iff.1
    (contDiffAt_endTime (ρ := 1) (by norm_num)).continuousAt ν hν
  have hT1 : endTime 1 = 0 := by simp [endTime]
  refine ⟨min (1 / 16) (min (δ / 3) (ν / 2)), by positivity,
    (min_le_left _ _).trans (by norm_num), fun ε hε => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  simp only [lt_min_iff] at hεlt
  obtain ⟨hε16, hεδ, hεν⟩ := hεlt
  have hε4 : ε < 1 / 4 := by linarith
  have hν2 : ν ≤ 1 / 2 := min_le_right _ _
  have near₀ : ∀ x : ℝ, |x| < ν → ‖A x - A 0‖ < θ / 2 ∧ ‖A (bornTime ε x) - A 0‖ < θ / 2 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    have hb := (bornTime_bounds hε0 hε4 (s := x)).1 (by linarith)
    have hb' : |bornTime ε x| < ν :=
      abs_lt.2 ⟨by linarith [hb.1], hb.2.trans_lt (max_lt hx2 hν)⟩
    constructor <;> rw [← dist_eq_norm] <;> refine hA₀ ?_ <;>
      rw [dist_zero_right, Real.norm_eq_abs] <;>
      exact (lt_of_lt_of_le (by assumption) ((min_le_left _ _).trans (min_le_left _ _)))
  have near₁ : ∀ x : ℝ, |x - 1| < ν → ‖A x - A 1‖ < θ / 2 ∧ ‖A (bornTime ε x) - A 1‖ < θ / 2 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    have hb := (bornTime_bounds hε0 hε4 (s := x)).2 (by linarith)
    have hb' : |bornTime ε x - 1| < ν :=
      abs_lt.2 ⟨by linarith [lt_of_lt_of_le (lt_min (show 1 - ν < x by linarith)
        (show 1 - ν < 1 by linarith)) hb.1], by linarith [hb.2]⟩
    constructor <;> rw [← dist_eq_norm] <;> refine hA₁ ?_ <;> rw [Real.dist_eq] <;>
      exact (lt_of_lt_of_le (by assumption) ((min_le_left _ _).trans (min_le_right _ _)))
  have htime : ∀ ρ : ℝ, |1 - ρ| < 3 * ε → |endTime ρ| < ν := fun ρ h => by
    have := hT (show dist ρ 1 < δ by rw [Real.dist_eq, abs_sub_comm]; linarith)
    rwa [hT1, dist_zero_right, Real.norm_eq_abs] at this
  set d₀ := endShift A endTime ε with hd₀
  set d₁ := endShift A (fun ρ => 1 - endTime ρ) ε with hd₁
  have hbound : ∀ ρ, ‖d₀ ρ‖ ≤ θ ∧ ‖d₁ ρ‖ ≤ θ := by
    intro ρ
    by_cases h : 3 * ε ≤ |1 - ρ|
    · simp [hd₀, hd₁, endShift_eq_zero hε0 h, hθ0.le]
    have key : ∀ (σ : ℝ → ℝ) (c : ℂ), ‖A (σ ρ) - c‖ < θ / 2 →
        ‖A (bornTime ε (σ ρ)) - c‖ < θ / 2 → ‖endShift A σ ε ρ‖ ≤ θ := fun σ c h1 h2 => by
      rw [endShift, norm_smul, endCutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
      rw [← sub_sub_sub_cancel_right (A (bornTime ε (σ ρ))) (A (σ ρ)) c]
      linarith [norm_sub_le (A (bornTime ε (σ ρ)) - c) (A (σ ρ) - c)]
    have hs := htime ρ (not_le.1 h)
    obtain ⟨a1, a2⟩ := near₀ _ hs
    obtain ⟨b1, b2⟩ := near₁ (1 - endTime ρ) (by simpa using hs)
    exact ⟨key _ _ a1 a2, key _ _ b1 b2⟩
  have hzero : ∀ σ : ℝ → ℝ, ∀ ρ ∉ Icc (1 - 3 * ε) (1 + 3 * ε), endShift A σ ε ρ = 0 :=
    fun σ ρ h => endShift_eq_zero hε0 (by
      rcases not_and_or.1 h with h | h <;> rw [le_abs] <;>
        [left; right] <;> linarith [not_le.1 h])
  obtain ⟨Θ, hΘ, hΘ1⟩ := exists_shearFamily (a := 1 - 3 * ε) (b := 1 + 3 * ε) (C := C) (θ := θ)
    χ₀.contDiff χ₁.contDiff χ₀.hasCompactSupport χ₁.hasCompactSupport
    (contDiff_endShift hA hε0 hε16 fun ρ h => contDiffAt_endTime h)
    (contDiff_endShift hA hε0 hε16 fun ρ h => contDiffAt_const.sub (contDiffAt_endTime h))
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (hzero _) (hzero _)
    (fun z => (hC₀ z).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun z => (hC₁ z).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun ρ => (hbound ρ).1) (fun ρ => (hbound ρ).2) (by
      have := min_le_left (1 / (8 * C)) η
      rw [← hθ, le_div_iff₀ (by positivity)] at this
      linarith)
  rw [← hd₀, ← hd₁] at hΘ1
  set W : ℝ × ℂ → ℂ := fun q => χ₀ q.2 • d₀ q.1 + χ₁ q.2 • d₁ q.1
  have hΘW : Θ 1 = fun q => (q.1, q.2 + W q) := funext hΘ1
  have hWd : Differentiable ℝ W :=
    (((χ₀.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd).smul
      ((contDiff_endShift hA hε0 hε16 fun ρ h => contDiffAt_endTime h).comp contDiff_fst)).add
      (((χ₁.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd).smul
        ((contDiff_endShift hA hε0 hε16 fun ρ h =>
          contDiffAt_const.sub (contDiffAt_endTime h)).comp contDiff_fst)) |>.differentiable
        (by simp)
  -- the values of the bumps
  have hχ : ∀ z : ℂ, (2 * η ≤ ‖z - A 0‖ → χ₀ z = 0) ∧ (2 * η ≤ ‖z - A 1‖ → χ₁ z = 0) ∧
      (‖z - A 0‖ ≤ η → χ₀ z = 1 ∧ χ₁ z = 0) ∧ (‖z - A 1‖ ≤ η → χ₁ z = 1 ∧ χ₀ z = 0) :=
    fun z => by
    have e0 : 2 * η ≤ ‖z - A 0‖ → χ₀ z = 0 := fun h =>
      χ₀.zero_of_le_dist (by rwa [dist_eq_norm])
    have e1 : 2 * η ≤ ‖z - A 1‖ → χ₁ z = 0 := fun h =>
      χ₁.zero_of_le_dist (by rwa [dist_eq_norm])
    refine ⟨e0, e1, fun h => ⟨χ₀.one_of_mem_closedBall (mem_closedBall_iff_norm.2 h), e1 ?_⟩,
      fun h => ⟨χ₁.one_of_mem_closedBall (mem_closedBall_iff_norm.2 h), e0 ?_⟩⟩
    · linarith [norm_sub_le_norm_sub_add_norm_sub (A 0) z (A 1), norm_sub_rev (A 0) z]
    · linarith [norm_sub_le_norm_sub_add_norm_sub (A 1) z (A 0), norm_sub_rev (A 1) z,
        norm_sub_rev (A 0) (A 1)]
  -- the shift along the arc
  have harc : ∀ σ ∈ Icc (0 : ℝ) 1,
      W (bornRadius σ, A σ) = A (bornTime ε σ) - A σ ∧
        ∀ᶠ z in 𝓝 (A σ), W (bornRadius σ, z) = W (bornRadius σ, A σ) := by
    intro σ hσ
    have htσ := endTime_bornRadius hσ
    have hρ : ∀ s : ℝ, 0 ≤ s → s ≤ 2 * ε → Real.sin (Real.pi * σ) = Real.sin (Real.pi * s) →
        |1 - bornRadius σ| ≤ 2 * ε := fun s hs0 hs he => by
      rw [bornRadius, sub_sub_cancel, he, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      have h1 : |Real.sin (Real.pi * s)| ≤ |Real.pi * s| := Real.abs_sin_le_abs
      rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi * s)] at h1
      nlinarith [Real.pi_lt_four]
    have hθη : θ / 2 < η := by linarith [min_le_right (1 / (8 * C)) η]
    rcases lt_or_ge σ (2 * ε) with h | h
    · have hT0 : endTime (bornRadius σ) = σ := by rw [htσ, min_eq_left (by linarith)]
      have hin : ‖A σ - A 0‖ < η :=
        (near₀ σ (by rw [abs_of_nonneg hσ.1]; linarith)).1.trans hθη
      have hev : ∀ᶠ z in 𝓝 (A σ), W (bornRadius σ, z) = d₀ (bornRadius σ) := by
        filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm
          continuous_const).mem_nhds hin] with z hz
        obtain ⟨e0, e1⟩ := (hχ z).2.2.1 (le_of_lt hz)
        simp only [W, e0, e1, one_smul, zero_smul, add_zero]
      refine ⟨?_, hev.mono fun z hz => hz.trans hev.self_of_nhds.symm⟩
      rw [hev.self_of_nhds, hd₀, endShift_eq hε0 (hρ σ hσ.1 h.le rfl), hT0]
    rcases lt_or_ge (1 - 2 * ε) σ with h' | h'
    · have hT0 : 1 - endTime (bornRadius σ) = σ := by
        rw [htσ, min_eq_right (by linarith)]; ring
      have hin : ‖A σ - A 1‖ < η :=
        (near₁ σ (abs_lt.2 ⟨by linarith, by linarith [hσ.2]⟩)).1.trans hθη
      have hev : ∀ᶠ z in 𝓝 (A σ), W (bornRadius σ, z) = d₁ (bornRadius σ) := by
        filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm
          continuous_const).mem_nhds hin] with z hz
        obtain ⟨e0, e1⟩ := (hχ z).2.2.2 (le_of_lt hz)
        simp only [W, e0, e1, one_smul, zero_smul, zero_add]
      refine ⟨?_, hev.mono fun z hz => hz.trans hev.self_of_nhds.symm⟩
      rw [hev.self_of_nhds, hd₁, endShift_eq hε0 (hρ (1 - σ) (by linarith [hσ.2]) (by linarith)
        (by rw [mul_sub, mul_one, Real.sin_pi_sub]))]
      simp only [hT0]
    · have hm0 : endTime (bornRadius σ) ∈ Icc (2 * ε) (1 - 2 * ε) := by
        rw [htσ]
        exact ⟨le_min h (by linarith), (min_le_left _ _).trans h'⟩
      have hm1 : 1 - endTime (bornRadius σ) ∈ Icc (2 * ε) (1 - 2 * ε) :=
        ⟨by linarith [hm0.2], by linarith [hm0.1]⟩
      have hz : ∀ z, W (bornRadius σ, z) = 0 := fun z => by
        simp only [W, hd₀, hd₁, endShift_eq_zero_of_mem hε0 hm0,
          endShift_eq_zero_of_mem (σ := fun ρ => 1 - endTime ρ) hε0 hm1, smul_zero, add_zero]
      exact ⟨by rw [hz, bornTime_of_mem hε0 ⟨h, h'⟩, sub_self],
        Eventually.of_forall fun z => by rw [hz, hz]⟩
  -- the family of the pairs
  let Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ := fun j => if j = i then Θ else fun _ p => p
  have hΦ : ∀ j, Manifold.IsSupportedFamily Band (Φ j) := fun j => by
    by_cases hj : j = i
    · simpa [Φ, hj] using hΘ
    · simpa [Φ, hj] using Manifold.IsSupportedFamily.refl Band
  have hfst : ∀ j p, (Φ j 1 p).1 = p.1 := fun j p => by
    by_cases hj : j = i <;> simp [Φ, hj, hΘ1]
  have hone : ∀ j (z : ℂ), Φ j 1 (1, z) = (1, z) := fun j z => by
    by_cases hj : j = i
    · have e0 : d₀ 1 = 0 := by
        rw [hd₀, endShift_eq hε0 (by simp; linarith), hT1, bornTime_of_le hε0 hε4 hε0.le, sub_self]
      have e1 : d₁ 1 = 0 := by
        rw [hd₁, endShift_eq hε0 (by simp; linarith)]
        simp only [hT1, sub_zero]
        rw [bornTime_of_ge hε0 (by linarith), sub_self]
      simp [Φ, hj, hΘ1, e0, e1]
    · simp [Φ, hj]
  have hstrand : ∀ a : Strand k, ∀ ρ : ℝ,
      Φ a.1 1 =ᶠ[𝓝 (ρ, a.point)] fun p => p := fun a ρ => by
    by_cases ha : a.1 = i
    · obtain ⟨h0, h1⟩ := hηs a ha
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (show ball a.point η ∈ 𝓝 ((ρ, a.point) : ℝ × ℂ).2 from ball_mem_nhds _ hη0)] with p hp
      rw [mem_ball, dist_eq_norm] at hp
      have e0 : χ₀ p.2 = 0 := (hχ _).1 (by
        linarith [norm_sub_le_norm_sub_add_norm_sub a.point p.2 (A 0), norm_sub_rev a.point p.2])
      have e1 : χ₁ p.2 = 0 := (hχ _).2.1 (by
        linarith [norm_sub_le_norm_sub_add_norm_sub a.point p.2 (A 1), norm_sub_rev a.point p.2])
      simp [Φ, ha, hΘ1, e0, e1]
    · exact Eventually.of_forall fun p => by simp [Φ, ha]
  obtain ⟨Ξ, hΞ, hΞeq⟩ := exists_shellLift (fun _ => isOpen_Ioo.prod isOpen_univ)
    (fun _ p hp => (show (0 : ℝ) < 1 / 2 by norm_num).trans hp.1.1) hΦ T
  obtain ⟨Ξ', hΞ', hinv⟩ := hΞ.exists_inverse
  have hnorm : ∀ x, ‖Ξ 1 x‖ = ‖x‖ ∧ (‖x‖ = 1 ∨ ‖x‖ ≤ 1 / 2 → Ξ 1 x = x) := fun x => by
    by_cases hx : x ∈ {x | ∃ j, ∃ p ∈ Band, ∃ t, x = shellMap T j (p.1, t, p.2)}
    · obtain ⟨j, p, hp, t, rfl⟩ := hx
      have hp0 : 0 < p.1 := (show (0 : ℝ) < 1 / 2 by norm_num).trans hp.1.1
      have hn : ∀ z : ℂ, ‖shellMap T j (p.1, t, z)‖ = p.1 := fun z => by
        rw [shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_of_nonneg hp0.le]
      rw [hΞeq 1 j p t hp0, hfst, hn, hn]
      refine ⟨rfl, fun h => ?_⟩
      rcases h with h | h
      · obtain ⟨ρ, z⟩ := p
        simp only at h
        subst h
        rw [hone j z]
      · exact absurd h (not_le.2 hp.1.1)
    · rw [hΞ.eq_of_notMem 1 hx]
      exact ⟨rfl, fun _ => rfl⟩
  have hposS : ∀ j p v, (j, p, v) ∈ roundShape k i → 0 < p.1 := by
    rintro j p v (⟨a, ρ, hρ, c, hc, e⟩ | ⟨u, hu, c, hc, e⟩) <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨-, rfl, -⟩ := e
    · linarith [hρ.1]
    · have := Real.sin_le_one (Real.pi * (1 - u))
      simp only [bornRadius]
      linarith
  have hlift : Lifts T (Ξ 1) (fun j => Φ j 1) (roundShape k i) := fun j p v hS =>
    ⟨((hΦ j).contDiff 1).differentiable (by simp) p, fun t =>
      ⟨(hΞ.contDiff 1).differentiable (by simp) _, by
        filter_upwards [continuous_fst.continuousAt.eventually_mem (show Ioi (0 : ℝ) ∈
          𝓝 (p.1, t, p.2).1 from isOpen_Ioi.mem_nhds (hposS j p v hS))] with q hq
        exact hΞeq 1 j (q.1, q.2.2) q.2.1 hq⟩⟩
  have hrad : ContDiff ℝ ∞ bornRadius :=
    contDiff_const.sub ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _)
  have hM : Differentiable ℝ fun u => (bornRadius (1 - u), A (1 - u)) :=
    ((hrad.comp (contDiff_const.sub contDiff_id)).prodMk
      (hA.comp (contDiff_const.sub contDiff_id))).differentiable (by simp)
  have hmap : map (fun j => Φ j 1) (roundShape k i) = bareShape k i ε (1 / 2) := by
    rw [roundShape, bareShape, map, image_union]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · refine (image_congr ?_).trans (image_id _)
      rintro _ ⟨a, ρ, hρ, c, hc, rfl⟩
      refine Prod.ext rfl (Prod.ext (hstrand a ρ).self_of_nhds ?_)
      show fderiv ℝ (Φ a.1 1) (ρ, a.point) _ = _
      rw [(hstrand a ρ).fderiv_eq, fderiv_fun_id]
      rfl
    · show map (fun j => Φ j 1) _ = _
      rw [map_arc _ _ _ _ (((hΦ i).contDiff 1).differentiable (by simp)) hM, bornShape,
        bornInterval_one]
      refine arc_congr i ((((hΦ i).contDiff 1).differentiable (by simp)).comp hM)
        ((contDiff_bornCurve k i ε 1).differentiable (by simp)) zero_lt_one fun u hu => ?_
      have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp only [Function.comp_apply, Φ, if_true, hΘ1, bornCurve, one_mul, bornHeight_eq hu']
      refine Prod.ext rfl ?_
      show A (1 - u) + W (bornRadius (1 - u), A (1 - u)) = _
      rw [(harc _ hu').1, add_sub_cancel]
  have hI : ∀ j p v, (j, p, v) ∈ roundShape k i →
      fderiv ℝ (Φ j 1) p (0, Complex.I) = (0, Complex.I) := by
    rintro j p v (⟨a, ρ, hρ, c, hc, e⟩ | ⟨u, hu, c, hc, e⟩) <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, -⟩ := e
    · show fderiv ℝ (Φ a.1 1) (ρ, a.point) _ = _
      rw [(hstrand a ρ).fderiv_eq, fderiv_fun_id]
      rfl
    · have e : Φ j 1 = fun q => (q.1, q.2 + W q) := by simp [Φ, hΘW]
      rw [e]
      exact fderiv_shear_I (hWd _) (harc (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2
  refine ⟨⟨⟨Ξ 1, Ξ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩,
    (hΞ.contDiff 1).contMDiff, (hΞ'.contDiff 1).contMDiff⟩, fun p => ?_, ?_,
    fun p hp => (hnorm p).2 (.inl (mem_sphere_zero_iff_norm.1 hp)),
    fun p hp => (hnorm p).2 (.inr (mem_closedBall_zero_iff.1 hp)), ?_, ?_, ?_⟩
  · exact Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hΞ.det_fderiv_pos 1 p)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      exact (hnorm x).1.trans_le hx
    · intro hy
      refine ⟨Ξ' 1 y, ?_, (hinv 1 y).2⟩
      rw [mem_closedBall_zero_iff] at hy ⊢
      rwa [← (hnorm (Ξ' 1 y)).1, (hinv 1 y).2]
  · exact (image_carrier hlift).trans (congrArg (carrier T) hmap)
  · exact (image_frames hlift).trans (congrArg (frames T) hmap)
  · exact (image_normal hlift hI).trans (congrArg (normal T) hmap)

end Shape

end Lasagna

end
