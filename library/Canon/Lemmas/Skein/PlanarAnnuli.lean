/-
Round annuli in the plane as framed links: concentric annuli and annuli side by side.
-/
import Canon.Lemmas.Skein.BandLog
import Canon.Lemmas.Skein.CircleBand
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Round annuli in the plane

A round annulus `ρ₁ ≤ ‖z - c‖ ≤ ρ₂` of the plane `ℂ` is swept out by the band
`(s, t) ↦ c + ρ(t) exp (2πis)`, where `ρ(t)` runs from `ρ₁` to `ρ₂`, and pairwise disjoint round
annuli form a band family.  Two concentric annuli are nested in the sense of `Skein.IsNested`, two
annuli side by side are not; hence the two framed links are not isotopic, although each has two
components.

## Main results

* `Skein.PlanarAnnuli.isBandFamily_annuli`: pairwise disjoint round annuli form a band family.
* `Skein.PlanarAnnuli.image_annulusBand`: the set swept out by one of them.
* `Skein.PlanarAnnuli.isNested_concentric`, `Skein.PlanarAnnuli.not_isNested_sideBySide`:
  the annuli `1 ≤ ‖z‖ ≤ 2` and `3 ≤ ‖z‖ ≤ 4` are nested, the annuli `1 ≤ ‖z‖ ≤ 2` and
  `1 ≤ ‖z - 10‖ ≤ 2` are not.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.PlanarAnnuli

open CircleBand

/-- The radius of the circle of parameter `t` in the round annulus of radii `ρ₁ ≤ ρ₂`: it runs
from `ρ₁` to `ρ₂` as `t` runs from `-1` to `1`. -/
def radius (ρ₁ ρ₂ t : ℝ) : ℝ := (ρ₁ + ρ₂) / 2 + t * ((ρ₂ - ρ₁) / 2)

/-- The band sweeping out the round annulus of centre `c` and radii `ρ₁ < ρ₂`. -/
def annulusBand (c : ℂ) (ρ₁ ρ₂ : ℝ) (p : ℝ × ℝ) : ℂ := c + (radius ρ₁ ρ₂ p.2 : ℂ) * curve p.1

/-- For `|t| ≤ 1` the radius lies between `ρ₁` and `ρ₂`. -/
theorem radius_mem {ρ₁ ρ₂ t : ℝ} (ht : |t| ≤ 1) (h : ρ₁ ≤ ρ₂) :
    ρ₁ ≤ radius ρ₁ ρ₂ t ∧ radius ρ₁ ρ₂ t ≤ ρ₂ := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  unfold radius
  constructor <;> nlinarith

/-- The distance from the centre to a point of the band is the absolute value of its radius. -/
theorem norm_annulusBand_sub (c : ℂ) (ρ₁ ρ₂ s t : ℝ) :
    ‖annulusBand c ρ₁ ρ₂ (s, t) - c‖ = |radius ρ₁ ρ₂ t| := by
  rw [annulusBand, add_sub_cancel_left, norm_mul, norm_curve, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- The band of a round annulus is smooth. -/
theorem contDiff_annulusBand (c : ℂ) (ρ₁ ρ₂ : ℝ) : ContDiff ℝ ∞ (annulusBand c ρ₁ ρ₂) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => radius ρ₁ ρ₂ p.2 := by
    unfold radius
    fun_prop
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp h1).mul
    (contDiff_curve.comp contDiff_fst))

/-- The derivative of the band of a round annulus along its circles. -/
theorem hasDerivAt_annulusBand_fst (c : ℂ) (ρ₁ ρ₂ s t : ℝ) :
    HasDerivAt (fun s : ℝ => annulusBand c ρ₁ ρ₂ (s, t))
      ((radius ρ₁ ρ₂ t : ℂ) * (curve s * (2 * Real.pi * Complex.I))) s := by
  show HasDerivAt (fun s : ℝ => c + (radius ρ₁ ρ₂ t : ℂ) * curve s) _ s
  exact ((hasDerivAt_curve s).const_mul _).const_add c

/-- The derivative of the band of a round annulus across its circles. -/
theorem hasDerivAt_annulusBand_snd (c : ℂ) (ρ₁ ρ₂ s t : ℝ) :
    HasDerivAt (fun t : ℝ => annulusBand c ρ₁ ρ₂ (s, t))
      ((((ρ₂ - ρ₁) / 2 : ℝ) : ℂ) * curve s) t := by
  have h1 : HasDerivAt (fun t : ℝ => radius ρ₁ ρ₂ t) ((ρ₂ - ρ₁) / 2) t := by
    unfold radius
    simpa using ((hasDerivAt_id t).mul_const ((ρ₂ - ρ₁) / 2)).const_add ((ρ₁ + ρ₂) / 2)
  show HasDerivAt (fun t : ℝ => c + (radius ρ₁ ρ₂ t : ℂ) * curve s) _ t
  exact (h1.ofReal_comp.mul_const (curve s)).const_add c

/-- The band of a round annulus is an immersion wherever its radius does not vanish. -/
theorem injective_fderiv_annulusBand (c : ℂ) {ρ₁ ρ₂ : ℝ} (h : ρ₁ < ρ₂) {p : ℝ × ℝ}
    (hp : radius ρ₁ ρ₂ p.2 ≠ 0) : Function.Injective (fderiv ℝ (annulusBand c ρ₁ ρ₂) p) := by
  set L := fderiv ℝ (annulusBand c ρ₁ ρ₂) p with hL_def
  have hL : HasFDerivAt (annulusBand c ρ₁ ρ₂) L p :=
    ((contDiff_annulusBand c ρ₁ ρ₂).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : L (1, 0) = (radius ρ₁ ρ₂ p.2 : ℂ) * (curve p.1 * (2 * Real.pi * Complex.I)) := by
    have e0 : HasDerivAt (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
    have e1 : HasDerivAt (annulusBand c ρ₁ ρ₂ ∘ fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (L (1, 0)) p.1 :=
      HasFDerivAt.comp_hasDerivAt p.1
        (hL : HasFDerivAt (annulusBand c ρ₁ ρ₂) L ((fun s : ℝ => ((s, p.2) : ℝ × ℝ)) p.1)) e0
    exact e1.unique (hasDerivAt_annulusBand_fst c ρ₁ ρ₂ p.1 p.2)
  have h2 : L (0, 1) = (((ρ₂ - ρ₁) / 2 : ℝ) : ℂ) * curve p.1 := by
    have e0 : HasDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
    have e1 : HasDerivAt (annulusBand c ρ₁ ρ₂ ∘ fun t : ℝ => ((p.1, t) : ℝ × ℝ)) (L (0, 1)) p.2 :=
      HasFDerivAt.comp_hasDerivAt p.2
        (hL : HasFDerivAt (annulusBand c ρ₁ ρ₂) L ((fun t : ℝ => ((p.1, t) : ℝ × ℝ)) p.2)) e0
    exact e1.unique (hasDerivAt_annulusBand_snd c ρ₁ ρ₂ p.1 p.2)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv' : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hv', map_add, map_smul, map_smul, h1, h2] at hv
  have hz : curve p.1 ≠ 0 := fun h0 => by
    have := norm_curve p.1
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have key : curve p.1 * (((v.1 * radius ρ₁ ρ₂ p.2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I +
      ((v.2 * ((ρ₂ - ρ₁) / 2) : ℝ) : ℂ)) = 0 := by
    rw [← hv]
    simp only [Complex.real_smul]
    push_cast
    ring
  have key' := (mul_eq_zero.1 key).resolve_left hz
  have hre := congrArg Complex.re key'
  have him := congrArg Complex.im key'
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.zero_re,
    Complex.add_im, Complex.mul_im, add_zero, Complex.zero_im] at hre him
  have hw : (ρ₂ - ρ₁) / 2 ≠ 0 := by
    have : 0 < ρ₂ - ρ₁ := sub_pos.2 h
    positivity
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  have hv2 : v.2 = 0 := (mul_eq_zero.1 hre).resolve_right hw
  have hv1 : v.1 = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 him).resolve_right h2π)).resolve_right hp
  exact Prod.ext hv1 hv2

/-- Pairwise disjoint round annuli of the plane, of centres `c i` and radii
`0 < ρ₁ i < ρ₂ i`, form a band family. -/
theorem isBandFamily_annuli {n : ℕ} {c : Fin n → ℂ} {ρ₁ ρ₂ : Fin n → ℝ} (h0 : ∀ i, 0 < ρ₁ i)
    (h12 : ∀ i, ρ₁ i < ρ₂ i)
    (hd : ∀ i j z, ρ₁ i ≤ ‖z - c i‖ → ‖z - c i‖ ≤ ρ₂ i → ρ₁ j ≤ ‖z - c j‖ →
      ‖z - c j‖ ≤ ρ₂ j → i = j) :
    IsBandFamily 𝓘(ℝ, ℂ) fun i => annulusBand (c i) (ρ₁ i) (ρ₂ i) := by
  refine ⟨fun i => contMDiff_iff_contDiff.2 (contDiff_annulusBand _ _ _), fun i s t => ?_,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · show c i + _ * curve (s + 1) = c i + _ * curve s
    rw [periodic_curve s]
  · rw [mfderiv_eq_fderiv]
    exact injective_fderiv_annulusBand _ (h12 i)
      (lt_of_lt_of_le (h0 i) (radius_mem ht (h12 i).le).1).ne'
  · obtain ⟨hr1, hr2⟩ := radius_mem ht (h12 i).le
    obtain ⟨hr1', hr2'⟩ := radius_mem ht' (h12 j).le
    have hn : ‖annulusBand (c i) (ρ₁ i) (ρ₂ i) (s, t) - c i‖ = radius (ρ₁ i) (ρ₂ i) t := by
      rw [norm_annulusBand_sub, abs_of_pos (lt_of_lt_of_le (h0 i) hr1)]
    have hn' : ‖annulusBand (c j) (ρ₁ j) (ρ₂ j) (s', t') - c j‖ = radius (ρ₁ j) (ρ₂ j) t' := by
      rw [norm_annulusBand_sub, abs_of_pos (lt_of_lt_of_le (h0 j) hr1')]
    have h' : annulusBand (c i) (ρ₁ i) (ρ₂ i) (s, t) = annulusBand (c j) (ρ₁ j) (ρ₂ j) (s', t') :=
      h
    have hij : i = j := hd i j (annulusBand (c i) (ρ₁ i) (ρ₂ i) (s, t)) (by rw [hn]; exact hr1)
      (by rw [hn]; exact hr2) (by rw [h', hn']; exact hr1') (by rw [h', hn']; exact hr2')
    subst hij
    have hrad : radius (ρ₁ i) (ρ₂ i) t = radius (ρ₁ i) (ρ₂ i) t' := by rw [← hn, h', hn']
    have hw : (ρ₂ i - ρ₁ i) / 2 ≠ 0 := by
      have : 0 < ρ₂ i - ρ₁ i := sub_pos.2 (h12 i)
      positivity
    have htt : t = t' := by
      unfold radius at hrad
      exact mul_right_cancel₀ hw (add_left_cancel hrad)
    subst htt
    have hne : (radius (ρ₁ i) (ρ₂ i) t : ℂ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le (h0 i) hr1).ne'
    have hc : curve s = curve s' := mul_left_cancel₀ hne (add_left_cancel h')
    exact ⟨rfl, rfl, curve_eq_imp hc⟩

/-- The band of the round annulus of centre `c` and radii `0 < ρ₁ < ρ₂` sweeps out the set
`ρ₁ ≤ ‖z - c‖ ≤ ρ₂`. -/
theorem image_annulusBand (c : ℂ) {ρ₁ ρ₂ : ℝ} (h0 : 0 < ρ₁) (h12 : ρ₁ < ρ₂) :
    annulusBand c ρ₁ ρ₂ '' (univ ×ˢ Icc (-1) 1) = {z | ρ₁ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ₂} := by
  ext z
  constructor
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    have hr := radius_mem (abs_le.2 ht) h12.le
    show ρ₁ ≤ ‖annulusBand c ρ₁ ρ₂ (s, t) - c‖ ∧ ‖annulusBand c ρ₁ ρ₂ (s, t) - c‖ ≤ ρ₂
    rw [norm_annulusBand_sub, abs_of_pos (lt_of_lt_of_le h0 hr.1)]
    exact hr
  · rintro ⟨h1, h2⟩
    have hρ : 0 < ‖z - c‖ := lt_of_lt_of_le h0 h1
    have hmem : ((‖z - c‖ : ℂ)⁻¹ * (z - c)) ∈ range curve := by
      rw [range_curve]
      show ‖(‖z - c‖ : ℂ)⁻¹ * (z - c)‖ = 1
      rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hρ.ne']
    obtain ⟨s, hs⟩ := hmem
    have hw : 0 < ρ₂ - ρ₁ := sub_pos.2 h12
    refine ⟨(s, (2 * ‖z - c‖ - ρ₁ - ρ₂) / (ρ₂ - ρ₁)), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hw]
      linarith
    · rw [div_le_one hw]
      linarith
    · have hrad : radius ρ₁ ρ₂ ((2 * ‖z - c‖ - ρ₁ - ρ₂) / (ρ₂ - ρ₁)) = ‖z - c‖ := by
        unfold radius
        field_simp
        ring
      show c + (radius ρ₁ ρ₂ ((2 * ‖z - c‖ - ρ₁ - ρ₂) / (ρ₂ - ρ₁)) : ℂ) * curve s = z
      rw [hrad, hs, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hρ.ne'), one_mul,
        add_sub_cancel]

/-- The function `z ↦ z - p` has no continuous logarithm on a set that contains a circle around
`p`: the circle of centre `c` and radius `ρ > ‖p - c‖`. -/
theorem not_hasLogOn_of_circle {S : Set ℂ} {c p : ℂ} {ρ : ℝ} (hρ : ‖p - c‖ < ρ)
    (hS : ∀ z : ℂ, ‖z - c‖ = ρ → z ∈ S) : ¬HasLogOn S fun z => z - p := by
  rintro ⟨l, hl, hexp⟩
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ
  have hmem : ∀ w : Circle, c + (ρ : ℂ) * w ∈ S := fun w => hS _ (by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0,
      Circle.norm_coe, mul_one])
  have hcont : Continuous fun w : Circle => c + (ρ : ℂ) * w :=
    continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hne : ∀ q : unitInterval × Circle,
      (ρ : ℂ) * q.2 - ((1 - (q.1 : ℝ) : ℝ) : ℂ) * (p - c) ≠ 0 := by
    rintro ⟨τ, w⟩ h0
    have h1 : (ρ : ℂ) * w = ((1 - (τ : ℝ) : ℝ) : ℂ) * (p - c) := sub_eq_zero.1 h0
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hρ0, Circle.norm_coe, mul_one,
      abs_of_nonneg (sub_nonneg.2 τ.2.2)] at h2
    nlinarith [τ.2.1, τ.2.2, norm_nonneg (p - c)]
  have hstart : ∀ w : Circle, Complex.exp (l (c + (ρ : ℂ) * w)) =
      (ρ : ℂ) * w - ((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * (p - c) := by
    intro w
    rw [hexp _ (hmem w)]
    have e : ((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) = 1 := by simp
    simp only [e, one_mul]
    ring
  obtain ⟨l₁, hl₁, hexp₁⟩ := CircleLog.exists_log_of_homotopy
    (fun q : unitInterval × Circle => (ρ : ℂ) * q.2 - ((1 - (q.1 : ℝ) : ℝ) : ℂ) * (p - c))
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
      ((Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).mul continuous_const))
    hne (fun w : Circle => l (c + (ρ : ℂ) * w)) (hl.comp_continuous hcont hmem) hstart
  refine CircleLog.not_exists_log_sq
    ⟨fun w => 2 * l₁ w - 2 * (Real.log ρ : ℂ), by fun_prop, fun w => ?_⟩
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  rw [Complex.exp_sub, two_mul, Complex.exp_add, hexp₁, two_mul, Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_log hρ0]
  have e : ((1 - ((1 : unitInterval) : ℝ) : ℝ) : ℂ) = 0 := by simp
  simp only [e, zero_mul, sub_zero]
  field_simp

/-- The function `z ↦ z - p` has a continuous logarithm on a set lying to the right of `p`. -/
theorem hasLogOn_of_re_pos {S : Set ℂ} {p : ℂ} (h : ∀ z ∈ S, 0 < (z - p).re) :
    HasLogOn S fun z => z - p :=
  ⟨fun z => Complex.log (z - p),
    (continuous_id.sub continuous_const).continuousOn.clog fun z hz =>
      Complex.mem_slitPlane_iff.2 (Or.inl (h z hz)),
    fun z hz => Complex.exp_log fun h0 => by
      have := h z hz
      rw [h0] at this
      simp at this⟩

/-- The function `z ↦ z - p` has a continuous logarithm on a set lying to the left of `p`. -/
theorem hasLogOn_of_re_neg {S : Set ℂ} {p : ℂ} (h : ∀ z ∈ S, (z - p).re < 0) :
    HasLogOn S fun z => z - p := by
  refine ⟨fun z => Complex.log (p - z) + Real.pi * Complex.I,
    ((continuous_const.sub continuous_id).continuousOn.clog fun z hz =>
      Complex.mem_slitPlane_iff.2 (Or.inl ?_)).add continuousOn_const, fun z hz => ?_⟩
  · have := h z hz
    show 0 < (p - z).re
    rw [Complex.sub_re] at this ⊢
    linarith
  · have hne : p - z ≠ 0 := fun h0 => by
      have := h z hz
      rw [← neg_sub, h0] at this
      simp at this
    rw [Complex.exp_add, Complex.exp_log hne, Complex.exp_pi_mul_I]
    ring

/-- The concentric annuli `1 ≤ ‖z‖ ≤ 2` and `3 ≤ ‖z‖ ≤ 4`. -/
def concentric (i : Fin 2) : ℝ × ℝ → ℂ := annulusBand 0 (![1, 3] i) (![2, 4] i)

/-- The annuli `1 ≤ ‖z‖ ≤ 2` and `1 ≤ ‖z - 10‖ ≤ 2`, side by side. -/
def sideBySide (i : Fin 2) : ℝ × ℝ → ℂ := annulusBand (![0, 10] i) 1 2

/-- The two concentric annuli form a family of pairwise disjoint embedded annuli. -/
theorem isBandFamily_concentric : IsBandFamily 𝓘(ℝ, ℂ) concentric := by
  refine isBandFamily_annuli (c := fun _ => 0) (ρ₁ := ![1, 3]) (ρ₂ := ![2, 4]) ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> norm_num
  · intro i j z h1 h2 h3 h4
    fin_cases i <;> fin_cases j <;> simp at h1 h2 h3 h4 ⊢ <;> linarith

/-- The two annuli side by side form a family of pairwise disjoint embedded annuli. -/
theorem isBandFamily_sideBySide : IsBandFamily 𝓘(ℝ, ℂ) sideBySide := by
  refine isBandFamily_annuli (c := ![0, 10]) (ρ₁ := fun _ => 1) (ρ₂ := fun _ => 2)
    (fun _ => one_pos) (fun _ => one_lt_two) ?_
  intro i j z h1 h2 h3 h4
  have key : ∀ w : ℂ, ‖w‖ ≤ 2 → ‖w - 10‖ ≤ 2 → False := fun w hw hw' => by
    have h5 : ‖(10 : ℂ)‖ ≤ ‖w‖ + ‖w - 10‖ :=
      calc ‖(10 : ℂ)‖ = ‖w - (w - 10)‖ := by
            congr 1
            ring
        _ ≤ ‖w‖ + ‖w - 10‖ := norm_sub_le _ _
    have h6 : ‖(10 : ℂ)‖ = 10 := by simp
    linarith
  fin_cases i <;> fin_cases j <;> simp at h1 h2 h3 h4 ⊢
  · exact key z h2 h4
  · exact key z h4 h2

/-- The inner one of the concentric annuli is the set `1 ≤ ‖z‖ ≤ 2`. -/
theorem band_concentric_zero : band concentric 0 = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
  have h := image_annulusBand 0 one_pos one_lt_two
  simp only [sub_zero] at h
  exact h

/-- The outer one of the concentric annuli is the set `3 ≤ ‖z‖ ≤ 4`. -/
theorem band_concentric_one : band concentric 1 = {z | 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 4} := by
  have h := image_annulusBand 0 (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
  simp only [sub_zero] at h
  exact h

/-- The first of the annuli side by side is the set `1 ≤ ‖z‖ ≤ 2`. -/
theorem band_sideBySide_zero : band sideBySide 0 = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
  band_concentric_zero

/-- The second of the annuli side by side is the set `1 ≤ ‖z - 10‖ ≤ 2`. -/
theorem band_sideBySide_one : band sideBySide 1 = {z | 1 ≤ ‖z - 10‖ ∧ ‖z - 10‖ ≤ 2} :=
  image_annulusBand 10 one_pos one_lt_two

/-- The set swept out by a family of two bands is the union of the two bands. -/
theorem bandSet_fin_two {M : Type*} (b : Fin 2 → ℝ × ℝ → M) :
    bandSet b = band b 0 ∪ band b 1 := by
  rw [bandSet_eq_iUnion]
  ext x
  simp [Fin.exists_fin_two]

/-- The set swept out by the concentric annuli. -/
theorem bandSet_concentric :
    bandSet concentric = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∪ {z | 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 4} := by
  rw [bandSet_fin_two, band_concentric_zero, band_concentric_one]

/-- The set swept out by the annuli side by side. -/
theorem bandSet_sideBySide :
    bandSet sideBySide = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∪ {z | 1 ≤ ‖z - 10‖ ∧ ‖z - 10‖ ≤ 2} := by
  rw [bandSet_fin_two, band_sideBySide_zero, band_sideBySide_one]

/-- Two concentric annuli are nested: the outer one winds around the points of the inner one. -/
theorem isNested_concentric : IsNested (bandSet concentric) := by
  rw [isNested_bandSet_iff isBandFamily_concentric]
  refine ⟨0, 1, by decide, ((3 / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [band_concentric_zero]
    show 1 ≤ ‖((3 / 2 : ℝ) : ℂ)‖ ∧ ‖((3 / 2 : ℝ) : ℂ)‖ ≤ 2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  · rw [band_concentric_one]
    refine not_hasLogOn_of_circle (c := 0) (ρ := 7 / 2) ?_ fun z hz => ?_
    · rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      norm_num
    · rw [sub_zero] at hz
      show 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 4
      rw [hz]
      norm_num

/-- Two annuli side by side are not nested: each lies in a half-plane missing the other. -/
theorem not_isNested_sideBySide : ¬IsNested (bandSet sideBySide) := by
  rw [isNested_bandSet_iff isBandFamily_sideBySide]
  rintro ⟨i, j, hij, p, hp, hlog⟩
  have hre : ∀ w : ℂ, ‖w‖ ≤ 2 → w.re ≤ 2 := fun w hw =>
    le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm w)) hw
  have hre' : ∀ w : ℂ, ‖w - 10‖ ≤ 2 → 8 ≤ w.re := fun w hw => by
    have h1 := le_trans (neg_abs_le _) (le_refl (w - 10).re)
    have h2 := le_trans (Complex.abs_re_le_norm (w - 10)) hw
    have h3 : (w - 10).re = w.re - 10 := by simp
    linarith
  apply hlog
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have hp' : p ∈ band sideBySide 0 := hp
    rw [band_sideBySide_zero] at hp'
    show HasLogOn (band sideBySide 1) fun z => z - p
    rw [band_sideBySide_one]
    refine hasLogOn_of_re_pos fun z hz => ?_
    have h1 := hre p hp'.2
    have h2 := hre' z hz.2
    rw [Complex.sub_re]
    linarith
  · have hp' : p ∈ band sideBySide 1 := hp
    rw [band_sideBySide_one] at hp'
    show HasLogOn (band sideBySide 0) fun z => z - p
    rw [band_sideBySide_zero]
    refine hasLogOn_of_re_neg fun z hz => ?_
    have h1 := hre z hz.2
    have h2 := hre' p hp'.2
    rw [Complex.sub_re]
    linarith
  · exact absurd rfl hij

end Skein.PlanarAnnuli
