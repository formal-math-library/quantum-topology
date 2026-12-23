/-
The values of reducible zeros for large perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearTimeValues
import Canon.Lemmas.MonopoleFloer.Levels.ReducibleDegree

/-!
# The values of reducible zeros

Let the perturbation of the monopole equations be near `r` times the exterior derivative of a form
which is negative on it, in the mean.  Then the functional at the reducible zeros is a multiple of
`r ^ 2`, up to errors of smaller order, if the class of the spin-c structure is torsion.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.le_value_of_spinor_eq_zero`: the value at a reducible
  zero.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_fieldNorm_gaugeField_le_slopeNorm`: pairs are
  bounded by the gradient, with one constant for many times.
* `FurtherProofs.MonopoleKnot.DataPath.exists_le_value_of_spinor_eq_zero`: large perturbations.
-/

open scoped ContDiff Manifold Matrix
open Manifold MeasureTheory MonopoleFloer Set SeibergWitten
open SeibergWitten.LargeField (IsFrameFamily exists_norm_le_of_isCompact)

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

variable {D : SliceDatum} {c l : D.Slice → Fin 3 → ℝ}
  {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {hq : IsTame D.isLocalFrameOn D.field q} {x : MonopoleFloer.Field D.Slice}

/-- The values of a pair without spinor for two perturbations. -/
private theorem abs_value_perturb_sub_le_of_spinor_eq_zero
    (h : ∀ x, IsSmoothField x → fieldNorm D.frame 0 (q x - D.perturbation x) ≤
      √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1) (hx : IsSmoothField x) (hx0 : x.2 = 0) :
    |(D.perturb hq).value x 0 - D.value x 0| ≤ fieldNorm D.frame 0 x := by
  have he := D.isLocalFrameOn
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  set f := D.isTame.exists_gradient.choose
  set f' := hq.exists_gradient.choose
  have hf : IsGradientOf D.frame f D.perturbation := D.isTame.exists_gradient.choose_spec.2
  have hf' : IsGradientOf D.frame f' q := hq.exists_gradient.choose_spec.2
  have h1 : (D.perturb hq).value x 0 - D.value x 0 =
      f' (0 + (1 : ℝ) • x) - f (0 + (1 : ℝ) • x) -
        (f' (0 + (0 : ℝ) • x) - f (0 + (0 : ℝ) • x)) := by
    simp only [zero_add, one_smul, zero_smul, value, functional]
    ring
  rw [h1]
  refine norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => f' (0 + s • x) -
    f (0 + s • x)) (fun s _ => ((hf'.hasDerivAt_line h0 hx s).sub
      (hf.hasDerivAt_line h0 hx s)).hasDerivWithinAt) fun s hs => ?_
  have h2 : IsSmoothField (0 + s • x) := isSmoothField_add_smul h0 hx s
  have h3 := isSmoothField_apply hq.smooth h2
  have h4 := isSmoothField_apply D.isTame.smooth h2
  rw [← fieldInner_sub_left he h3 h4 hx]
  refine (abs_fieldInner_le he ⟨h3.1.sub h4.1, h3.2.sub h4.2⟩ hx).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) ((h _ h2).trans_eq ?_))
  simp [hx0]

/-- **The value at a reducible zero** of a perturbation near an exact one-form. -/
theorem le_value_of_spinor_eq_zero (hc : D.perturbation = fun _ => (c, 0))
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hdl : ∀ y k, frameCurl D.isLocalFrameOn (fun k y => l y k) k y = c y k)
    (h : ∀ x, IsSmoothField x → fieldNorm D.frame 0 (q x - (c, 0)) ≤
      √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)
    (hx : IsStationary D.isLocalFrameOn D.field q x) (hx0 : x.2 = 0) {A : ℝ}
    (hA : fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field (fun _ => 0) 0) ≤ A) :
    -(1 / 8) * ∫ y, l y ⬝ᵥ c y ∂frameVolume D.frame ≤ (D.perturb hq).value x 0 +
      (A + 3) / 2 * fieldNorm D.frame 0 x + (A + 1) / 2 * fieldNorm D.frame 0 (l, 0) := by
  have he := D.isLocalFrameOn
  have hdir := contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have hx1 := hx.smooth
  have hcs : IsSmoothField ((c, 0) : MonopoleFloer.Field D.Slice) := by
    have h1 := isSmoothField_apply D.isTame.smooth h0
    rwa [hc] at h1
  have hls : IsSmoothField ((l, 0) : MonopoleFloer.Field D.Slice) := ⟨hl, contMDiff_const⟩
  have hqs := isSmoothField_apply hq.smooth hx1
  have hδ : IsSmoothField (q x - (c, 0)) := ⟨hqs.1.sub hcs.1, hqs.2.sub hcs.2⟩
  have hδ1 := (h x hx1).trans_eq (by simp [hx0] : _ = (1 : ℝ))
  set δ := q x - (c, 0)
  set G := gradient he D.field (fun _ => 0) 0
  have hG : IsSmoothField G := isSmoothField_gradient he hdir h0
  have hgr : gradient he D.field (fun _ => 0) x = -(δ + (c, 0)) := by
    have h1 := hx.gradient_eq_zero
    rw [gradient_eq_add] at h1
    rw [sub_add_cancel]
    exact eq_neg_of_add_eq_zero_left h1
  have hδc : IsSmoothField (δ + (c, 0)) := ⟨hδ.1.add hcs.1, hδ.2.add hcs.2⟩
  -- the functional
  have h1 := abs_value_perturb_sub_le_of_spinor_eq_zero (hq := hq) (by rwa [hc]) hx1 hx0
  have h2 := value_eq hc hx1 0
  have h3 := chernSimonsDirac_sub_eq he D.field D.contMDiff_field D.field_ne_zero h0 hx1
  have h4 : fieldInner D.frame (quadraticPart he D.field x) x = 0 := by
    simp [fieldInner, quadraticPart, hx0]
  have h5 : chernSimonsDirac he D.field 0 = 0 := by
    rw [chernSimonsDirac_eq _ _ h0]
    simp [functionalDensity]
  rw [h4, h5, zero_add, hgr, fieldInner_comm (-(δ + (c, 0))), fieldInner_neg_right,
    fieldInner_comm x, fieldInner_add_left he hδ hcs hx1] at h3
  -- the primitive
  have h6 : fieldInner D.frame (c, 0) x =
      fieldInner D.frame (gradient he D.field (fun _ => 0) x - G) (l, 0) := by
    have h6 := integral_dotProduct_starCurvature_sub (u := D.field) hl hdl hx1.1 (b := 0)
      contMDiff_const
    have h7 (y : D.Slice) : (gradient he D.field (fun _ => 0) x - G).1 y =
        starCurvature he D.field x.1 y - starCurvature he D.field 0 y := by
      simp [MonopoleFloer.gradient, G, hx0, funext_iff]
    simp only [fieldInner, h7, Pi.zero_apply, inner_zero_right, inner_zero_left, zero_add,
      integral_const_mul]
    simp only [dotProduct, sub_zero, mul_comm] at h6 ⊢
    rw [h6]
  have h7 : fieldInner D.frame (c, 0) (l, 0) = 1 / 4 * ∫ y, l y ⬝ᵥ c y ∂frameVolume D.frame := by
    simp [fieldInner, integral_const_mul, dotProduct, mul_comm]
  rw [hgr, fieldInner_sub_left he ⟨hδc.1.neg, hδc.2.neg⟩ hG hls, fieldInner_comm (-(δ + (c, 0))),
    fieldInner_neg_right, fieldInner_comm (l, 0), fieldInner_add_left he hδ hcs hls, h7] at h6
  have h8 := abs_le.1 (abs_fieldInner_le he hG hx1)
  have h9 := abs_le.1 (abs_fieldInner_le he hδ hx1)
  have h10 := abs_le.1 (abs_fieldInner_le he hG hls)
  have h11 := abs_le.1 (abs_fieldInner_le he hδ hls)
  have h12 : 0 ≤ fieldNorm D.frame 0 x := Real.sqrt_nonneg _
  have h13 : 0 ≤ fieldNorm D.frame 0 (l, 0) := Real.sqrt_nonneg _
  have h14 := mul_le_mul_of_nonneg_right hA h12
  have h15 := mul_le_mul_of_nonneg_right hA h13
  have h16 := mul_le_mul_of_nonneg_right hδ1 h12
  have h17 := mul_le_mul_of_nonneg_right hδ1 h13
  have h18 := (abs_le.1 h1).1
  simp only [Int.cast_zero, mul_zero, add_zero] at h2
  linarith

/-- The value at a reducible zero, if all norms are bounded by `B`. -/
private theorem mul_sq_le_value_add (hf : HasFlatConnection D.isLocalFrameOn D.field)
    {v : D.Slice → Fin 3 → ℝ} {r κ B : ℝ} (hr : 1 ≤ r) (hc : D.perturbation = fun _ => (r • v, 0))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hdl : ∀ k y, frameCurl D.isLocalFrameOn (fun k y => l y k) k y = v y k) (hB : 0 ≤ B)
    (hvB : fieldNorm D.frame 0 (v, 0) ≤ B) (hlB : fieldNorm D.frame 0 (l, 0) ≤ B)
    (h0B : fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field (fun _ => 0) 0) ≤ B)
    (hg : ∀ x, IsSmoothField x → ∃ g ∈ gaugeGroup D.Slice,
      fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g x) ≤
        B * (1 + fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field (fun _ => 0) x)))
    (hlv : ∫ y, l y ⬝ᵥ v y ∂frameVolume D.frame ≤ -κ) (hch : D.IsSmallChange 1 q)
    (hx : IsStationary D.isLocalFrameOn D.field q x) (hx0 : x.2 = 0) :
    κ / 8 * r ^ 2 ≤ (D.perturb hq).value x 0 +
      r * ((B + 3) / 2 * (B * (2 + B)) + (B + 1) / 2 * B) := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hdir := contMDiff_direction he D.field hu hu0
  obtain ⟨g, hg, h1⟩ := hg x hx.smooth
  obtain ⟨c', hc', h2⟩ := hch.exists_fieldNorm_sub_le
  set z := gaugeField D.isLocalFrameOn D.field g x
  have hz : IsStationary D.isLocalFrameOn D.field q z :=
    ⟨isSmoothField_gaugeField hdir hg hx.smooth,
      (gradient_gaugeField_eq_zero_iff hu hu0 hq hg hx.smooth).2 hx.gradient_eq_zero⟩
  have hz0 : z.2 = 0 := funext fun y => by
    change spinorSMul _ (g y) (x.2 y) = 0
    rw [hx0]
    simp [spinorSMul]
  have h3 : (D.perturb hq).value z 0 = (D.perturb hq).value x 0 := by
    have h3 : (D.perturb hq).functional z = (D.perturb hq).functional x :=
      congrArg₂ (· + ·) (chernSimonsDirac_gaugeField_of_hasFlatConnection hu hu0 hf hg hx.smooth)
        (hq.exists_gradient.choose_spec.1 g hg x hx.smooth)
    simp only [value, h3]
  have h4 (x : MonopoleFloer.Field D.Slice) (hx : IsSmoothField x) :
      fieldNorm D.frame 0 (q x - (r • v, 0)) ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1 := by
    have h4 := h2 x hx
    rw [hc] at h4
    exact h4.trans (mul_le_of_le_one_left (by positivity) hc'.le)
  have h5 := le_value_of_spinor_eq_zero (hq := hq) (l := r • l) hc
    ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hl) (fun y k =>
      (frameCurl_const_mul he r (fun i => (contMDiff_pi_space.1 hl i).mdifferentiableAt
        (by simp)) k).trans (congrArg (r * ·) (hdl k y))) h4 hz hz0 h0B
  have h6 : ∫ y, (r • l) y ⬝ᵥ (r • v) y ∂frameVolume D.frame =
      r ^ 2 * ∫ y, l y ⬝ᵥ v y ∂frameVolume D.frame := by
    simp only [Pi.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, integral_const_mul]
    ring
  have hsm {f : D.Slice → Fin 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f) :
      fieldNorm D.frame 0 (r • f, 0) = r * fieldNorm D.frame 0 (f, 0) := by
    have h7 := fieldNorm_smul he 0 (x := (f, 0)) ⟨hf, contMDiff_const⟩ r
    rwa [Prod.smul_mk, smul_zero, abs_of_nonneg (zero_le_one.trans hr)] at h7
  have h7 : fieldNorm D.frame 0 (gradient he D.field (fun _ => 0) x) ≤ 1 + r * B := by
    have hqs := isSmoothField_apply hq.smooth hx.smooth
    have hrv : IsSmoothField ((r • v, 0) : MonopoleFloer.Field D.Slice) :=
      ⟨(r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hv, contMDiff_const⟩
    have h8 := fieldNorm_add_le he 0 (x := q x - (r • v, 0))
      ⟨hqs.1.sub hrv.1, hqs.2.sub hrv.2⟩ hrv
    rw [sub_add_cancel, hsm hv] at h8
    rw [fieldNorm_gradient_zero_eq hx hqs]
    refine h8.trans (add_le_add ((h4 x hx.smooth).trans_eq (by simp [hx0])) (by gcongr))
  have h8 : fieldNorm D.frame 0 z ≤ r * (B * (2 + B)) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add_right h7 1) hB).trans ?_)
    nlinarith
  rw [h6, h3, hsm hl] at h5
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (B + 3) / 2)
  have h10 := mul_le_mul_of_nonneg_left hlB (by positivity : 0 ≤ (B + 1) / 2 * r)
  have h11 := mul_le_mul_of_nonneg_left hlv (sq_nonneg r)
  linarith

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- The constants. -/
private theorem two_mul_le_of_sq_le {C S T W : ℝ} (hC : 0 ≤ C) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (h : W ^ 2 ≤ C * (1 + T ^ 2)) (h1 : T ≤ 4 * S + 1) : 2 * W ≤ √(68 * C) * (1 + S) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h2 : 1 + T ^ 2 ≤ 17 * (1 + S) ^ 2 := by nlinarith [pow_le_pow_left₀ hT h1 2]
  linarith [mul_le_mul_of_nonneg_left h2 hC]

omit [ConnectedSpace Y] in
/-- The one-form of the path is near itself. -/
private theorem isNearForm_form (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x : MonopoleFloer.Field Y) :
    P.IsNearForm s ρ x (P.form s, 0) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h := fieldNorm_smul (P.isLocalFrameOn s) 0 (P.isSmoothField_form s) 0
  rw [zero_smul, abs_zero, zero_mul, ← sub_self (P.form s, 0)] at h
  exact h.trans_le (by positivity)

/-- Pairs are bounded by the gradient at near times. -/
private theorem exists_forall_fieldNorm_gaugeField_le_near (t : ℝ) :
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∃ ρ > 0, ∃ C, ∀ s, |s - t| ≤ ρ → ∀ x, IsSmoothField x → ∃ g ∈ gaugeGroup Y,
      fieldNorm (P.frame s) 0 (gaugeField (P.isLocalFrameOn s) (P.datum s).field g x) ≤
        C * (1 + P.slopeNorm s x (P.form s, 0)) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨C, hC, h1⟩ := P.exists_fieldNorm_gaugeField_sq_le_slopeNorm t
  obtain ⟨ρ₁, hρ₁, h2⟩ := P.exists_forall_slopeNorm_transfer_le t
  obtain ⟨ρ₂, hρ₂, h3⟩ := P.exists_fieldNorm_transfer_le t
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, √(68 * C), fun s hs x hx => ?_⟩
  obtain ⟨g, hg, h6⟩ := h1 (P.transfer s t x) (isSmoothField_transfer hx)
  refine ⟨g, hg, ?_⟩
  have h8 := (h3 s (hs.trans (min_le_right _ _))
    (gaugeField (P.isLocalFrameOn s) (P.datum s).field g x) (isSmoothField_gaugeField
      (SeibergWitten.contMDiff_direction _ _ (P.datum s).contMDiff_field
        (P.datum s).field_ne_zero) hg hx)).2.trans_eq
          (congrArg (2 * fieldNorm (P.frame t) 0 ·) (transfer_gaugeField g))
  exact h8.trans (two_mul_le_of_sq_le hC (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h6
    (h2 s (hs.trans (min_le_left _ _)) x _ hx (P.isSmoothField_form s)
      (P.isNearForm_form s hρ₁ x)))

/-- The gradient at the pair zero is bounded at near times. -/
private theorem exists_forall_slopeNorm_zero_le_near (t : ℝ) :
    ∃ ρ > 0, ∃ C, ∀ s, |s - t| ≤ ρ → P.slopeNorm s 0 (P.form s, 0) ≤ C := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨ρ₁, hρ₁, h1⟩ := P.exists_forall_fieldNorm_sub_le t one_pos
  obtain ⟨ρ₂, hρ₂, h2⟩ := P.exists_fieldNorm_transfer_le t
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, 2 * (1 + 2 * P.slopeNorm t 0 (P.form t, 0)), fun s hs => ?_⟩
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h3 : P.transfer s t 0 = 0 := by simp [transfer, Prod.ext_iff, funext_iff]
  have h4 := h1 s (hs.trans (min_le_left _ _)) 0 _ h0 (P.isSmoothField_form s)
    (P.isNearForm_form s hρ₁ 0)
  have hG := P.isSmoothField_slope t h0 (P.isSmoothField_form t)
  have hH := P.isSmoothField_slope s h0 (P.isSmoothField_form s)
  have hH' := isSmoothField_transfer (P := P) (s := s) (t := t) hH
  rw [h3] at h4
  have h5 := fieldNorm_add_le (P.isLocalFrameOn t) 0 (x := P.transfer s t
    (P.slope s 0 (P.form s, 0)) - P.slope t 0 (P.form t, 0)) ⟨hH'.1.sub hG.1, hH'.2.sub hG.2⟩ hG
  rw [sub_add_cancel] at h5
  refine (h2 s (hs.trans (min_le_right _ _)) _ hH).2.trans
    (mul_le_mul_of_nonneg_left (h5.trans ((add_le_add_left h4 _).trans_eq ?_)) zero_le_two)
  change 1 * (1 + P.slopeNorm t 0 (P.form t, 0)) + P.slopeNorm t 0 (P.form t, 0) = _
  ring

/-- Constants for near times give one for the times in a compact set. -/
private theorem exists_forall_of_near {M : Set ℝ} (hM : IsCompact M) {p : ℝ → ℝ → Prop}
    (hp : ∀ {s C C'}, C ≤ C' → p s C → p s C')
    (h : ∀ t, ∃ ρ > 0, ∃ C, ∀ s, |s - t| ≤ ρ → p s C) : ∃ C, ∀ s ∈ M, p s C :=
  hM.induction_on (p := fun A => ∃ C, ∀ s ∈ A, p s C) ⟨0, fun _ h => h.elim⟩
    (fun _ _ hAB ⟨C, h⟩ => ⟨C, fun s hs => h s (hAB hs)⟩)
    (fun _ _ ⟨C, h⟩ ⟨C', h'⟩ => ⟨max C C', fun s hs => hs.elim
      (fun hs => hp (le_max_left _ _) (h s hs)) fun hs => hp (le_max_right _ _) (h' s hs)⟩)
    fun t _ => let ⟨_, hρ, C, h⟩ := h t
      ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds t hρ), C, h⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Pairs are bounded by the gradient** after gauge transformations, with one constant for the
times in a compact set. -/
theorem exists_forall_fieldNorm_gaugeField_le_slopeNorm {M : Set ℝ} (hM : IsCompact M)
    {v l : ℝ → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v) (hl : IsSmoothFunctionFamily l) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ M, fieldNorm (P.frame t) 0 (v t, 0) ≤ C ∧
      fieldNorm (P.frame t) 0 (l t, 0) ≤ C ∧ P.slopeNorm t 0 0 ≤ C ∧ ∀ x, IsSmoothField x →
        ∃ g ∈ gaugeGroup Y, fieldNorm (P.frame t) 0
          (gaugeField (P.isLocalFrameOn t) (P.datum t).field g x) ≤
            C * (1 + P.slopeNorm t x 0) := by
  borelize Y
  obtain ⟨C₁, h1⟩ := exists_forall_of_near hM (p := fun s C => ∀ x, IsSmoothField x →
    ∃ g ∈ gaugeGroup Y, fieldNorm (P.frame s) 0
      (gaugeField (P.isLocalFrameOn s) (P.datum s).field g x) ≤
        C * (1 + P.slopeNorm s x (P.form s, 0)))
    (fun hC h x hx => (h x hx).imp fun g hg => ⟨hg.1, hg.2.trans
      (mul_le_mul_of_nonneg_right hC (add_nonneg zero_le_one (Real.sqrt_nonneg _)))⟩)
    P.exists_forall_fieldNorm_gaugeField_le_near
  obtain ⟨C₂, h2⟩ := exists_forall_of_near hM (p := fun s C => P.slopeNorm s 0 (P.form s, 0) ≤ C)
    (fun hC h => h.trans hC) P.exists_forall_slopeNorm_zero_le_near
  obtain ⟨W, hW0, hW⟩ := IsFrameFamily.exists_frameVolume_le
    ⟨_, P.isLocalFrameOn 0, P.contMDiff_frameMatrix 0⟩ P.isLocalFrameOn hM
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_of_isCompact hM (f := ![v, l, P.form])
    (Fin.forall_fin_succ.2 ⟨hv, Fin.forall_fin_succ.2 ⟨hl, fun i => by
      rw [Subsingleton.elim i 0]; exact P.contMDiff_form⟩⟩)
  have h3 {f : Y → Fin 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f) {t : ℝ} (ht : t ∈ M)
      (h : ∀ y, ‖f y‖ ≤ K) : fieldNorm (P.frame t) 0 (f, 0) ≤ 2 * √W * K :=
    (SliceDatum.fieldNorm_zero_le_of_forall_norm_le (D := P.datum t) (w := (f, 0))
      ⟨hf, contMDiff_const⟩ hK0 fun y => ⟨h y, by simpa using hK0⟩).trans
        (by gcongr; exact hW t ht)
  set B := 2 * √W * K
  have hB : 0 ≤ B := by positivity
  refine ⟨|C₁| * (1 + B) + |C₂| + B, by positivity, fun t ht => ?_⟩
  have hB1 : B ≤ |C₁| * (1 + B) + |C₂| + B := le_add_of_nonneg_left (by positivity)
  have he := P.isLocalFrameOn t
  have hw := P.isSmoothField_form t
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hw1 : fieldNorm (P.frame t) 0 (P.form t, 0) ≤ B := h3 hw.1 ht (hK 2 t ht)
  have hs (x : MonopoleFloer.Field Y) :
      P.slope t x (P.form t, 0) = P.slope t x 0 + (P.form t, 0) := by
    rw [← slope_add, zero_add]
  have h4 : 0 ≤ |C₁| * (1 + B) := by positivity
  refine ⟨(h3 (hv.contMDiff t) ht (hK 0 t ht)).trans hB1,
    (h3 (hl.contMDiff t) ht (hK 1 t ht)).trans hB1, ?_, fun x hx => ?_⟩
  · have h5 := fieldNorm_sub_le he (P.isSmoothField_slope t h0 hw) h0 hw 0
    rw [fieldNorm_sub_comm he h0 hw, sub_zero, sub_zero, hs, add_sub_cancel_right, ← hs] at h5
    have h6 := h2 t ht
    refine h5.trans ?_
    change fieldNorm (P.frame t) 0 _ ≤ _ at h6
    linarith [le_abs_self C₂]
  · obtain ⟨g, hg, h5⟩ := h1 t ht x hx
    refine ⟨g, hg, h5.trans ?_⟩
    have h6 := fieldNorm_add_le he 0 (P.isSmoothField_slope t hx h0) hw
    rw [← hs] at h6
    have h7 : 0 ≤ P.slopeNorm t x 0 := Real.sqrt_nonneg _
    have h8 : 0 ≤ P.slopeNorm t x (P.form t, 0) := Real.sqrt_nonneg _
    have h9 : P.slopeNorm t x (P.form t, 0) ≤ P.slopeNorm t x 0 + B :=
      h6.trans (add_le_add_right hw1 _)
    calc _ ≤ |C₁| * (1 + P.slopeNorm t x (P.form t, 0)) := by gcongr; exact le_abs_self C₁
      _ ≤ |C₁| * ((1 + B) * (1 + P.slopeNorm t x 0)) := by
        gcongr
        nlinarith
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        linarith [abs_nonneg C₂]

/-- **Reducible zeros have large values**, for large perturbations. -/
theorem exists_le_value_of_spinor_eq_zero (hf : HasFlatConnection (P.isLocalFrameOn 0)
    (P.datum 0).field) {v l : ℝ → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v)
    (hl : IsSmoothFunctionFamily l)
    (hdl : ∀ t k y, frameCurl (P.isLocalFrameOn t) (fun k y => l t y k) k y = v t y k) {M : Set ℝ}
    (hM : IsCompact M) {κ : ℝ} (hκ : 0 < κ)
    (hlv : ∀ t ∈ M, ∫ y, l t y ⬝ᵥ v t y ∂frameVolume (P.frame t) ≤ -κ) :
    ∃ C : ℝ, ∀ t ∈ M, ∀ r ≥ C, ∀ (P' : DataPath Y) τ, P'.frame τ = P.frame t →
      P'.direction = P.direction → P'.form τ = r • v t →
      ∀ {q} (hq : IsTame (P'.datum τ).isLocalFrameOn (P'.datum τ).field q),
        (P'.datum τ).IsSmallChange 1 q → ∀ x,
          IsStationary (P'.datum τ).isLocalFrameOn (P'.datum τ).field q x → x.2 = 0 →
            κ / 16 * r ^ 2 ≤ ((P'.datum τ).perturb hq).value x 0 := by
  borelize Y
  obtain ⟨B, hB, h1⟩ := P.exists_forall_fieldNorm_gaugeField_le_slopeNorm hM hv hl
  set Q := (B + 3) / 2 * (B * (2 + B)) + (B + 1) / 2 * B
  have hQ : 0 ≤ Q := by positivity
  refine ⟨1 + 16 * Q / κ, fun t ht r hr P' τ hfr hd hform q hq hch x hx hx0 => ?_⟩
  have hr1 : 1 ≤ r := (le_add_of_nonneg_right (by positivity)).trans hr
  have hu : (P'.datum τ).field = (P.datum t).field := by
    change (fun y => ∑ k, P'.direction y k • P'.frame τ k y) = _
    rw [hfr, hd]
    rfl
  have key (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (y : Y) → TangentSpace (𝓡 3) y) (h2 : e = P.frame t) (h3 : u = (P.datum t).field) :
      (∀ k y, frameCurl he (fun k y => l t y k) k y = v t y k) ∧ fieldNorm e 0 (v t, 0) ≤ B ∧
        fieldNorm e 0 (l t, 0) ≤ B ∧ fieldNorm e 0 (gradient he u (fun _ => 0) 0) ≤ B ∧
        (∀ x, IsSmoothField x → ∃ g ∈ gaugeGroup Y, fieldNorm e 0 (gaugeField he u g x) ≤
          B * (1 + fieldNorm e 0 (gradient he u (fun _ => 0) x))) ∧
        ∫ y, l t y ⬝ᵥ v t y ∂frameVolume e ≤ -κ := by
    subst h2 h3
    obtain ⟨h2, h3, h4, h5⟩ := h1 t ht
    exact ⟨hdl t, h2, h3, h4, h5, hlv t ht⟩
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := key _ (P'.isLocalFrameOn τ) _ hfr hu
  have h8 : κ / 8 * r ^ 2 ≤ ((P'.datum τ).perturb hq).value x 0 + r * Q :=
    SliceDatum.mul_sq_le_value_add (hasFlatConnection_of_eq hd.symm hf) hr1
      (funext fun _ => Prod.ext hform rfl) (hv.contMDiff t) (hl.contMDiff t) h2 hB h3 h4 h5 h6 h7
      hch hx hx0
  have h9 : r * Q ≤ κ / 16 * r ^ 2 := by
    have h9 : 16 * Q / κ ≤ r := by linarith
    rw [div_le_iff₀ hκ] at h9
    nlinarith
  linarith

end DataPath

end FurtherProofs.MonopoleKnot
