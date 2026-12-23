/-
The cores of two parametrisations of a Möbius band.
-/
import Canon.Lemmas.Skein.SameBands.CorePath
import Canon.Lemmas.Skein.SameBands.KeyPath
import Canon.Lemmas.Skein.SameBands.LiftedCurves
import Canon.Lemmas.Skein.SameBands.MoebiusTube
import Canon.Lemmas.Skein.SameBands.NormalizedLift

/-!
# The cores of two parametrisations of a Möbius band

Let the `i`-th band of the family `b` be a Möbius band in an oriented three-manifold and let it
be, as a set, the `i'`-th band of the family `b'`.  Then the core `s ↦ b i (s, 0)` moves to the
core `s ↦ b' i' (± s, 0)` through embedded closed curves (`Skein.IsCorePath`).  Unlike for an
annulus (`Skein.IsTwistedBandFamily.exists_isCorePath_of_periodic`) the curves cannot stay
inside the band: they leave it into a tube along the band
(`Skein.MoebiusTube.exists_tube`), whose parameters `(s, u, v)` are read up to the glide
`(s, u, v) ↦ (s + 2π, -u, -v)`, and stay in a given open set containing the band.

In the parameters of the second band, reflected so that the change of parameters `ψ`
(`Skein.IsTwistedBandFamily.exists_isStripImmersion`) is a strip immersion which commutes with
the glide, the way from the first core `t ↦ ψ (2πt, 0)` to the second core `t ↦ (2πt, 0)` has
four parts:

* inside the band, the first core is narrowed to the width `w` of the tube
  (`Skein.IsStripImmersion.isCorePath_shrink`);
* it moves to the image under `ψ` of the key path (`Skein.keyPath`), reparametrised so that the
  final descent of the key lemma takes the second half of the time, while it is lifted to the
  height `l sin (πt)` in the tube (`Skein.IsStripImmersion.isCorePath_tube_keyFamily`); these
  curves are embedded since `ψ` is injective;
* the lifted curve moves to the lifted circle `t ↦ (2πt, w cos (πt), l sin (πt))` by the
  straight-line homotopy (`Skein.isCorePath_tube_of_isDescending`); the plane curves in between
  cross themselves, but they are *descending* (`Skein.IsDescending`), and the lift of a
  descending curve is embedded (`Skein.injective_lift_of_lt`);
* the lifted circle shrinks to the core (`Skein.isCorePath_tube_cos`).

## Main definitions

* `Skein.keyFamily η δ`: the curves of the strip between its centre line and the key path.
* `Skein.IsDescending B`: the plane curve `B`, going once around the Möbius strip, is higher at
  the time `t` than at the time `1 - t` and goes down at the time `1/2`.

## Main results

* `Skein.isCorePath_tube`: families of embedded curves in a tube along a Möbius band.
* `Skein.IsStripImmersion.isDescending_keyPath`: the image of the key path is descending.
* `Skein.IsTwistedBandFamily.exists_isCorePath_of_anti`: the cores of two parametrisations of a
  Möbius band are joined by a family of embedded closed curves in a given open set containing
  the band, up to the direction of the second core.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Velocities of plane curves -/

/-- A plane curve whose first coordinate has nonzero derivative has nonzero velocity. -/
theorem deriv_ne_zero_of_fst {γ : ℝ → ℝ × ℝ} {t a : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (h : HasDerivAt (fun t => (γ t).1) a t) (ha : a ≠ 0) : deriv γ t ≠ 0 := by
  intro h0
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ.hasDerivAt
  rw [h0] at h1
  exact ha ((h.unique h1).trans (map_zero _))

/-- A plane curve whose second coordinate has nonzero derivative has nonzero velocity. -/
theorem deriv_ne_zero_of_snd {γ : ℝ → ℝ × ℝ} {t a : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (h : HasDerivAt (fun t => (γ t).2) a t) (ha : a ≠ 0) : deriv γ t ≠ 0 := by
  intro h0
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ.hasDerivAt
  rw [h0] at h1
  exact ha ((h.unique h1).trans (map_zero _))

/-- The image under a strip immersion of a curve in the open strip with nonzero velocity has
nonzero velocity, also after a rescaling of its second coordinate. -/
theorem IsStripImmersion.deriv_comp_ne_zero {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : IsStripImmersion ψ)
    {P : ℝ → ℝ × ℝ} {t : ℝ} (hP : DifferentiableAt ℝ P t) (hPt : |(P t).2| < 1)
    (hP' : deriv P t ≠ 0) {w : ℝ} (hw : w ≠ 0) :
    deriv (fun t => ((ψ (P t)).1, w * (ψ (P t)).2)) t ≠ 0 := by
  have h1 := (hψ.hasFDerivAt hPt).comp_hasDerivAt t hP.hasDerivAt
  have hv : fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (P t) (deriv P t) ≠ 0 :=
    (map_ne_zero_iff _ (hψ.injective_fderivWithin _ (mem_closedStrip hPt.le))).2 hP'
  have h11 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ψ (P t))).comp_hasDerivAt t h1
  have h12 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := ψ (P t))).comp_hasDerivAt t h1).const_mul w
  intro h0
  have h2 := (h11.prodMk h12).deriv.symm.trans h0
  rw [Prod.mk_eq_zero] at h2
  exact hv (Prod.ext h2.1 ((mul_eq_zero.1 h2.2).resolve_left hw))

/-! ### From the centre line of the strip to the key path -/

/-- The curves between the centre line of the strip and the key path: the curve of parameter `r`
runs along the key path with its second coordinate scaled down by the factor `Fibred.step r`, and
with the reparametrisation `lateParam` between the identity, for `r = 0`, and `lateParam δ`, for
`r = 1`. -/
def keyFamily (η δ r t : ℝ) : ℝ × ℝ :=
  (2 * Real.pi * lateParam ((1 - r) / 2 + r * δ) t,
    Fibred.step r * (keyPath η (lateParam ((1 - r) / 2 + r * δ) t)).2)

/-- The first curve of the family is the centre line. -/
theorem keyFamily_zero (η δ t : ℝ) : keyFamily η δ 0 t = (2 * Real.pi * t, 0) := by
  unfold keyFamily
  rw [Fibred.step_eq_zero (by norm_num), zero_mul, zero_mul, add_zero, sub_zero,
    lateParam_one_half]

/-- The last curve of the family is the key path, reparametrised by `lateParam δ`. -/
theorem keyFamily_one (η δ t : ℝ) : keyFamily η δ 1 t = keyPath η (lateParam δ t) := by
  unfold keyFamily
  rw [Fibred.step_eq_one (by norm_num), one_mul, one_mul, sub_self, zero_div, zero_add]
  rfl

/-- The family is smooth. -/
theorem contDiff_keyFamily (η δ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => keyFamily η δ q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => lateParam ((1 - q.1) / 2 + q.1 * δ) q.2 :=
    contDiff_lateParam_prod.comp (f := fun q : ℝ × ℝ => ((1 - q.1) / 2 + q.1 * δ, q.2))
      (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (keyPath η (lateParam ((1 - q.1) / 2 + q.1 * δ) q.2)).2 :=
    contDiff_snd.comp ((contDiff_keyPath η).comp h1)
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Fibred.step q.1 :=
    Fibred.contDiff_step.comp contDiff_fst
  exact (contDiff_const.mul h1).prodMk (h3.mul h2)

/-- Each curve of the family is differentiable. -/
theorem differentiable_keyFamily (η δ r : ℝ) : Differentiable ℝ (keyFamily η δ r) :=
  ((contDiff_keyFamily η δ).comp (contDiff_const.prodMk contDiff_id) :
    ContDiff ℝ ∞ (keyFamily η δ r)).differentiable (by simp)

/-- The curves of the family commute with the glide `(s, u) ↦ (s + 2π, -u)`. -/
theorem keyFamily_add_one (η δ r t : ℝ) :
    keyFamily η δ r (t + 1) = ((keyFamily η δ r t).1 + 2 * Real.pi, -(keyFamily η δ r t).2) := by
  unfold keyFamily
  rw [lateParam_add_one, keyPath_add_one]
  ext
  · simp only
    ring
  · simp only
    ring

/-- The curves of the family stay in the open strip. -/
theorem abs_keyFamily_snd_lt {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (δ r t : ℝ) :
    |(keyFamily η δ r t).2| < 1 := by
  show |Fibred.step r * (keyPath η (lateParam ((1 - r) / 2 + r * δ) t)).2| < 1
  rw [abs_mul, abs_of_nonneg (Fibred.step_mem_Icc r).1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (Fibred.step_mem_Icc r).2)
    (abs_keyPath_snd_lt h0 h1 _)

/-- For `0 ≤ r ≤ 1` the reparametrisation of the curve of parameter `r` is one of the increasing
ones. -/
private theorem lateParam_param_mem {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hr : r ∈ Icc (0 : ℝ) 1) : 0 < (1 - r) / 2 + r * δ ∧ (1 - r) / 2 + r * δ ≤ 1 / 2 := by
  constructor
  · rcases hr.1.eq_or_lt with h0 | h0
    · rw [← h0]
      norm_num
    · have := mul_pos h0 hδ0
      linarith [hr.2]
  · have := mul_le_mul_of_nonneg_left hδ1.le hr.1
    linarith

/-- The curves of the family have nowhere vanishing velocity. -/
theorem deriv_keyFamily_ne_zero (η : ℝ) {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) : deriv (keyFamily η δ r) t ≠ 0 := by
  obtain ⟨h0, h1⟩ := lateParam_param_mem hδ0 hδ1 hr
  have h2 : HasDerivAt (fun t => 2 * Real.pi * lateParam ((1 - r) / 2 + r * δ) t)
      (2 * Real.pi * deriv (lateParam ((1 - r) / 2 + r * δ)) t) t :=
    (hasDerivAt_lateParam _ t).differentiableAt.hasDerivAt.const_mul _
  exact deriv_ne_zero_of_fst (differentiable_keyFamily η δ r t) h2
    (mul_ne_zero (by positivity) (deriv_lateParam_pos h0 h1 t).ne')

/-- The curves of the family are injective. -/
theorem injective_keyFamily (η : ℝ) {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hr : r ∈ Icc (0 : ℝ) 1) : Injective (keyFamily η δ r) := by
  obtain ⟨h0, h1⟩ := lateParam_param_mem hδ0 hδ1 hr
  intro t t' htt'
  have h2 : 2 * Real.pi * lateParam ((1 - r) / 2 + r * δ) t =
      2 * Real.pi * lateParam ((1 - r) / 2 + r * δ) t' := congrArg Prod.fst htt'
  exact (strictMono_lateParam h0 h1).injective (mul_left_cancel₀ (by positivity) h2)

/-! ### Descending curves -/

/-- A plane curve `B` which goes once around the Möbius strip in the time `1` is *descending* if
it is smooth, stays in the closed strip, is higher at the time `t` than at the time `1 - t` for
`0 ≤ t < 1/2`, and goes down at the time `1/2`.  The lift `t ↦ (B t, ε sin (π t))` of such a
curve is an embedded curve (`Skein.injective_lift_of_lt`), and the descending curves form a
convex set. -/
structure IsDescending (B : ℝ → ℝ × ℝ) : Prop where
  /-- The curve is smooth. -/
  contDiff : ContDiff ℝ ∞ B
  /-- The curve commutes with the glide `(s, u) ↦ (s + 2π, -u)`. -/
  apply_add_one : ∀ t, B (t + 1) = ((B t).1 + 2 * Real.pi, -(B t).2)
  /-- The curve stays in the closed strip. -/
  abs_snd_le : ∀ t, |(B t).2| ≤ 1
  /-- The curve is higher at the time `t` than at the time `1 - t`. -/
  snd_lt : ∀ t ∈ Ico (0 : ℝ) (1 / 2), (B (1 - t)).2 < (B t).2
  /-- The curve goes down at the time `1/2`. -/
  deriv_snd_neg : deriv (fun t => (B t).2) (1 / 2) < 0

/-- The curve `t ↦ (2πt, cos (πt))` is descending. -/
theorem isDescending_cos : IsDescending fun t => (2 * Real.pi * t, Real.cos (Real.pi * t)) := by
  have hpi := Real.pi_pos
  refine ⟨by fun_prop, fun t => ?_, fun t => Real.abs_cos_le_one _, fun t ht => ?_, ?_⟩
  · ext
    · simp only
      ring
    · simp only [mul_add, mul_one, Real.cos_add_pi]
  · show Real.cos (Real.pi * (1 - t)) < Real.cos (Real.pi * t)
    rw [mul_sub, mul_one, Real.cos_pi_sub]
    have h1 : 0 < Real.cos (Real.pi * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    linarith
  · have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi (1 / 2 : ℝ) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul Real.pi
    have h2 := h1.cos
    rw [h2.deriv, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    linarith

/-- **The image of the key path is descending.**  Let `ψ` be a strip immersion which commutes
with the glide, and let `η` and `δ` be as in the key lemma
`Skein.IsStripImmersion.exists_keyPath`.  Then the image under `ψ` of the key path,
reparametrised by `lateParam δ`, is descending. -/
theorem IsStripImmersion.isDescending_keyPath {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : IsStripImmersion ψ)
    (hequi : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, -p.2) = ((ψ p).1 + 2 * Real.pi, -(ψ p).2))
    {η δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hkey1 : ∀ x ∈ Icc (1 - δ) 1, deriv (fun y => (ψ (keyPath η y)).2) x < 0)
    (hkey2 : ∀ x ∈ Ico 0 (1 - δ), (ψ (keyPath η (1 - δ))).2 < (ψ (keyPath η x)).2) :
    IsDescending fun t => ψ (keyPath η (lateParam δ t)) := by
  have hA : ContDiff ℝ ∞ fun x => (ψ (keyPath η x)).2 :=
    contDiff_snd.comp (hψ.contDiff_comp_keyPath hη0 hη1)
  have hAd : ∀ x, HasDerivAt (fun y => (ψ (keyPath η y)).2)
      (deriv (fun y => (ψ (keyPath η y)).2) x) x := fun x =>
    (hA.differentiable (by simp) x).hasDerivAt
  have hmono := strictMono_lateParam hδ0 hδ1.le
  refine ⟨(hψ.contDiff_comp_keyPath hη0 hη1).comp (contDiff_lateParam δ), fun t => ?_,
    fun t => hψ.abs_snd_le (abs_keyPath_snd_lt hη0 hη1 _).le, fun t ht => ?_, ?_⟩
  · rw [lateParam_add_one, keyPath_add_one, hequi _ (abs_keyPath_snd_lt hη0 hη1 _).le]
  · -- the later time is on the final descent, below everything before it
    have hanti : StrictAntiOn (fun y => (ψ (keyPath η y)).2) (Icc (1 - δ) 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y _ => (hAd y).continuousAt.continuousWithinAt)
        fun y hy => hkey1 y (interior_subset hy)
    have h1 : lateParam δ t ∈ Ico 0 (1 - δ) := by
      constructor
      · rw [← lateParam_zero δ]
        exact hmono.monotone ht.1
      · rw [← lateParam_half δ]
        exact hmono ht.2
    have h2 : 1 - δ < lateParam δ (1 - t) := by
      rw [← lateParam_half δ]
      exact hmono (by linarith [ht.2])
    have h3 : lateParam δ (1 - t) ≤ 1 := by
      have := hmono.monotone (show 1 - t ≤ 1 by linarith [ht.1])
      rwa [lateParam_one] at this
    exact (hanti ⟨le_rfl, by linarith⟩ ⟨h2.le, h3⟩ h2).trans (hkey2 _ h1)
  · have h1 := (hAd (lateParam δ (1 / 2))).comp (1 / 2 : ℝ) (hasDerivAt_lateParam δ (1 / 2))
    have h2 : deriv (fun t => (ψ (keyPath η (lateParam δ t))).2) (1 / 2) = _ := h1.deriv
    rw [h2, lateParam_half, ← (hasDerivAt_lateParam δ (1 / 2)).deriv]
    exact mul_neg_of_neg_of_pos (hkey1 _ ⟨le_rfl, by linarith⟩)
      (deriv_lateParam_pos hδ0 hδ1.le _)

/-! ### Narrowing inside a Möbius band -/

/-- **Narrowing the core inside a Möbius band.**  Let `f` be a Möbius band, an immersion of the
closed strip which is injective up to the powers of the glide, and `ψ` a strip immersion which
commutes with the glide.  Then the closed curve `s ↦ f (ψ (s, 0))` moves, through embedded
closed curves, to the curve with its second parameter scaled down by a factor `0 < w ≤ 1`. -/
theorem IsStripImmersion.isCorePath_shrink {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : IsStripImmersion ψ)
    {V : Set M} {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    (hanti : ∀ s u, f (s + 2 * Real.pi, u) = f (s, -u))
    (himm : ∀ s u, |u| ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, u)) ∧
      I.IsInteriorPoint (f (s, u)) ∧ f (s, u) ∈ V)
    (hinj : ∀ s u s' u', |u| ≤ 1 → |u'| ≤ 1 → f (s, u) = f (s', u') →
      ∃ k : ℤ, s' = s + k * (2 * Real.pi) ∧ u' = (-1) ^ k * u)
    (hequi : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, -p.2) = ((ψ p).1 + 2 * Real.pi, -(ψ p).2))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    IsCorePath I V fun r s => f ((ψ (s, 0)).1, (1 - r * (1 - w)) * (ψ (s, 0)).2) := by
  have hμ : ∀ r ∈ Icc (0 : ℝ) 1, 0 < 1 - r * (1 - w) ∧ 1 - r * (1 - w) ≤ 1 := fun r hr => by
    have h1 : r * (1 - w) ≤ 1 * (1 - w) := mul_le_mul_of_nonneg_right hr.2 (by linarith)
    have h2 : 0 ≤ r * (1 - w) := mul_nonneg hr.1 (by linarith)
    constructor <;> linarith
  have hcore : ∀ s : ℝ, |((s, (0 : ℝ)) : ℝ × ℝ).2| < 1 := fun s => by simp
  have hle : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s, |(1 - r * (1 - w)) * (ψ (s, 0)).2| ≤ 1 := fun r hr s => by
    rw [abs_mul, abs_of_pos (hμ r hr).1]
    exact mul_le_one₀ (hμ r hr).2 (abs_nonneg _) (hψ.abs_snd_le (hcore s).le)
  have hstep : ∀ s, ψ (s + 2 * Real.pi, 0) = ((ψ (s, 0)).1 + 2 * Real.pi, -(ψ (s, 0)).2) :=
    fun s => by
      have := hequi (s, 0) (hcore s).le
      simpa using this
  have hψc : ContDiff ℝ ∞ fun s : ℝ => ψ (s, 0) :=
    contDiff_iff_contDiffAt.2 fun s =>
      (hψ.contDiffAt (hcore s)).comp s (contDiff_id.prodMk contDiff_const).contDiffAt
  refine isCorePath_comp (f := f)
    (Γ := fun r s => ((ψ (s, 0)).1, (1 - r * (1 - w)) * (ψ (s, 0)).2)) hf ?_
    (fun r hr s => himm _ _ (hle r hr s)) (fun r hr s => ?_) (fun r hr s => ?_)
    fun r hr s s' hss' => ?_
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ψ (q.2, 0) := hψc.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (ψ (q.2, 0)).1 := contDiff_fst.comp h1
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (ψ (q.2, 0)).2 := contDiff_snd.comp h1
    fun_prop
  · show f ((ψ (s + 2 * Real.pi, 0)).1, (1 - r * (1 - w)) * (ψ (s + 2 * Real.pi, 0)).2) = _
    rw [hstep, hanti, mul_neg, neg_neg]
  · exact hψ.deriv_comp_ne_zero (P := fun s => (s, 0)) (by fun_prop) (hcore s)
      (deriv_ne_zero_of_fst (a := 1) (by fun_prop) (hasDerivAt_id s) one_ne_zero)
      (hμ r hr).1.ne'
  · obtain ⟨k, hk1, hk2⟩ := hinj _ _ _ _ (hle r hr s) (hle r hr s') hss'
    refine ⟨k, ?_⟩
    -- the point of parameter `s'` is the point of parameter `s` after `k` turns
    have e1 := apply_add_int_of_add_one (g := fun x => (ψ (s + x * (2 * Real.pi), 0)).1)
      (c := 2 * Real.pi) (fun x => by
        rw [show s + (x + 1) * (2 * Real.pi) = s + x * (2 * Real.pi) + 2 * Real.pi by ring,
          hstep]) k 0
    have e2 := apply_add_int_of_neg (g := fun x => (ψ (s + x * (2 * Real.pi), 0)).2)
      (fun x => by
        rw [show s + (x + 1) * (2 * Real.pi) = s + x * (2 * Real.pi) + 2 * Real.pi by ring,
          hstep]) k 0
    simp only [zero_add, zero_mul, add_zero] at e1 e2
    have h1 : ψ (s', 0) = ψ (s + k * (2 * Real.pi), 0) := by
      refine Prod.ext (hk1.trans e1.symm) ?_
      rw [e2]
      have h2 : (1 - r * (1 - w)) * (ψ (s', 0)).2 =
          (1 - r * (1 - w)) * ((-1) ^ k * (ψ (s, 0)).2) := by
        rw [hk2]
        ring
      exact mul_left_cancel₀ (hμ r hr).1.ne' h2
    exact congrArg Prod.fst
      (hψ.injOn (mem_closedStrip (hcore s').le) (mem_closedStrip (hcore _).le) h1)

section Tube

variable {V : Set M} {l : ℝ} {N : ℝ × ℝ × ℝ → M} (hN : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ N)
  (hglide : ∀ s u v, N (s + 2 * Real.pi, -u, -v) = N (s, u, v))
  (himm : ∀ s u v, |u| ≤ l → |v| ≤ l → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I N (s, u, v)) ∧
    I.IsInteriorPoint (N (s, u, v)) ∧ N (s, u, v) ∈ V)
  (hinj : ∀ s u v s' u' v', |u| ≤ l → |v| ≤ l → |u'| ≤ l → |v'| ≤ l →
    N (s, u, v) = N (s', u', v') →
    ∃ k : ℤ, s' = s + k * (2 * Real.pi) ∧ u' = (-1) ^ k * u ∧ v' = (-1) ^ k * v)

include hN hglide himm hinj

/-- **Curves in a tube along a Möbius band.**  Let `N` be a tube along a Möbius band: a smooth
map of three variables, invariant under the glide `(s, u, v) ↦ (s + 2π, -u, -v)`, which at the
points with `|u|, |v| ≤ l` is an immersion into the interior of `M` and into `V`, injective up
to the powers of the glide.  Let `γ r`, `0 ≤ r ≤ 1`, be a smooth family of plane curves and
`h r` a smooth family of heights which go once around in the time `1`:
`γ r (t + 1) = ((γ r t).1 + 2π, -(γ r t).2)` and `h r (t + 1) = -h r t`.  If the space curves
`t ↦ (γ r t, h r t)` stay in the tube, are injective and have nowhere vanishing velocity, their
images under `N`, run through in the time `2π`, form a family of embedded closed curves inside
`V`. -/
theorem isCorePath_tube {γ : ℝ → ℝ → ℝ × ℝ} {h : ℝ → ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 q.2)
    (hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 q.2)
    (hγ1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, γ r (t + 1) = ((γ r t).1 + 2 * Real.pi, -(γ r t).2))
    (hh1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, h r (t + 1) = -h r t)
    (hγl : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, |(γ r t).2| ≤ l)
    (hhl : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, |h r t| ≤ l)
    (hd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, deriv (γ r) t ≠ 0 ∨ deriv (h r) t ≠ 0)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective fun t => (γ r t, h r t)) :
    IsCorePath I V fun r s => N ((γ r (s / (2 * Real.pi))).1, (γ r (s / (2 * Real.pi))).2,
      h r (s / (2 * Real.pi))) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine isCorePath_comp (f := N) (Γ := fun r s => ((γ r (s / (2 * Real.pi))).1,
    (γ r (s / (2 * Real.pi))).2, h r (s / (2 * Real.pi)))) hN ?_
    (fun r hr s => himm _ _ _ (hγl r hr _) (hhl r hr _)) (fun r hr s => ?_) (fun r hr s => ?_)
    fun r hr s s' hss' => ?_
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, q.2 / (2 * Real.pi)) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 (q.2 / (2 * Real.pi)) := hγ.comp h1
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 (q.2 / (2 * Real.pi)) := hh.comp h1
    exact (contDiff_fst.comp h2).prodMk ((contDiff_snd.comp h2).prodMk h3)
  · show N ((γ r ((s + 2 * Real.pi) / (2 * Real.pi))).1,
      (γ r ((s + 2 * Real.pi) / (2 * Real.pi))).2, h r ((s + 2 * Real.pi) / (2 * Real.pi))) = _
    rw [show (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 by field_simp,
      hγ1 r hr, hh1 r hr]
    exact hglide _ _ _
  · -- the velocity of the space curve, slowed down by the factor `2π`
    have ht : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (2 * Real.pi)⁻¹ s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2 * Real.pi)⁻¹
    have hγr : ContDiff ℝ ∞ (γ r) := hγ.comp (contDiff_const.prodMk contDiff_id)
    have hhr : ContDiff ℝ ∞ (h r) := hh.comp (contDiff_const.prodMk contDiff_id)
    have d1 : HasDerivAt (γ r) (deriv (γ r) (s / (2 * Real.pi))) (s / (2 * Real.pi)) :=
      (hγr.differentiable (by simp) _).hasDerivAt
    have d2 : HasDerivAt (h r) (deriv (h r) (s / (2 * Real.pi))) (s / (2 * Real.pi)) :=
      (hhr.differentiable (by simp) _).hasDerivAt
    have c1 : HasDerivAt (fun s : ℝ => γ r (s / (2 * Real.pi)))
        ((2 * Real.pi)⁻¹ • deriv (γ r) (s / (2 * Real.pi))) s := d1.scomp s ht
    have c2 : HasDerivAt (fun s : ℝ => h r (s / (2 * Real.pi)))
        ((2 * Real.pi)⁻¹ • deriv (h r) (s / (2 * Real.pi))) s := d2.scomp s ht
    have c11 := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ r (s / (2 * Real.pi)))).comp_hasDerivAt s c1
    have c12 := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ r (s / (2 * Real.pi)))).comp_hasDerivAt s c1
    intro h0
    have h1 := (c11.prodMk (c12.prodMk c2)).deriv.symm.trans h0
    rw [Prod.mk_eq_zero, Prod.mk_eq_zero] at h1
    have hc : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := inv_ne_zero hpi
    rcases hd r hr (s / (2 * Real.pi)) with h2 | h2
    · exact h2 ((smul_eq_zero.1 (Prod.ext h1.1 h1.2.1 :
        (2 * Real.pi)⁻¹ • deriv (γ r) (s / (2 * Real.pi)) = 0)).resolve_left hc)
    · exact h2 ((smul_eq_zero.1 h1.2.2).resolve_left hc)
  · obtain ⟨k, hk1, hk2, hk3⟩ := hinj _ _ _ _ _ _ (hγl r hr _) (hhl r hr _) (hγl r hr _)
      (hhl r hr _) hss'
    have e1 := apply_add_int_of_add_one (g := fun t => (γ r t).1) (c := 2 * Real.pi)
      (fun t => by rw [hγ1 r hr]) k (s / (2 * Real.pi))
    have e2 := apply_add_int_of_neg (g := fun t => (γ r t).2) (fun t => by rw [hγ1 r hr]) k
      (s / (2 * Real.pi))
    have e3 := apply_add_int_of_neg (g := h r) (hh1 r hr) k (s / (2 * Real.pi))
    have h1 : (γ r (s' / (2 * Real.pi)), h r (s' / (2 * Real.pi))) =
        (γ r (s / (2 * Real.pi) + k), h r (s / (2 * Real.pi) + k)) :=
      Prod.ext (Prod.ext (hk1.trans e1.symm) (hk2.trans e2.symm)) (hk3.trans e3.symm)
    have h2 : s' / (2 * Real.pi) = s / (2 * Real.pi) + k := hi r hr h1
    refine ⟨k, ?_⟩
    field_simp at h2
    linarith

/-- **From the core to the lifted key path.**  Let `ψ` be a strip immersion which commutes with
the glide.  In a tube along a Möbius band, of width at least `w`, the curves
`Skein.keyFamily`, mapped by `ψ`, narrowed by the factor `w` and lifted to the heights
`r l sin (πt)`, form a family of embedded closed curves: injective, since `ψ` is injective. -/
theorem IsStripImmersion.isCorePath_tube_keyFamily {ψ : ℝ × ℝ → ℝ × ℝ}
    (hψ : IsStripImmersion ψ)
    (hequi : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, -p.2) = ((ψ p).1 + 2 * Real.pi, -(ψ p).2))
    {η δ w : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hw0 : 0 < w)
    (hwl : w ≤ l) :
    IsCorePath I V fun r s => N ((ψ (keyFamily η δ r (s / (2 * Real.pi)))).1,
      w * (ψ (keyFamily η δ r (s / (2 * Real.pi)))).2,
      r * (l * Real.sin (Real.pi * (s / (2 * Real.pi))))) := by
  have hl : 0 < l := hw0.trans_le hwl
  have hin : ∀ r t, |(keyFamily η δ r t).2| < 1 := abs_keyFamily_snd_lt hη0 hη1 δ
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => ψ (keyFamily η δ q.1 q.2) :=
    contDiff_iff_contDiffAt.2 fun q =>
      (hψ.contDiffAt (hin q.1 q.2)).comp q (contDiff_keyFamily η δ).contDiffAt
  refine isCorePath_tube hN hglide himm hinj
    (γ := fun r t => ((ψ (keyFamily η δ r t)).1, w * (ψ (keyFamily η δ r t)).2))
    (h := fun r t => r * (l * Real.sin (Real.pi * t)))
    ((contDiff_fst.comp hc).prodMk (contDiff_const.mul (contDiff_snd.comp hc))) (by fun_prop)
    (fun r _ t => ?_) (fun r _ t => ?_) (fun r _ t => ?_) (fun r hr t => ?_)
    (fun r hr t => Or.inl ?_) fun r hr t t' htt' => ?_
  · simp only
    rw [keyFamily_add_one, hequi _ (hin r t).le, mul_neg]
  · simp only [mul_add, mul_one, Real.sin_add_pi]
    ring
  · show |w * (ψ (keyFamily η δ r t)).2| ≤ l
    rw [abs_mul, abs_of_pos hw0]
    exact (mul_le_of_le_one_right hw0.le (hψ.abs_snd_le (hin r t).le)).trans hwl
  · show |r * (l * Real.sin (Real.pi * t))| ≤ l
    rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_pos hl]
    calc r * (l * |Real.sin (Real.pi * t)|) ≤ 1 * (l * 1) :=
          mul_le_mul hr.2 (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hl.le)
            (by positivity) zero_le_one
      _ = l := by ring
  · exact hψ.deriv_comp_ne_zero (differentiable_keyFamily η δ r t) (hin r t)
      (deriv_keyFamily_ne_zero η hδ0 hδ1 hr t) hw0.ne'
  · have h1 : ψ (keyFamily η δ r t) = ψ (keyFamily η δ r t') :=
      Prod.ext (congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) htt')
        (mul_left_cancel₀ hw0.ne' (congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) htt'))
    exact injective_keyFamily η hδ0 hδ1 hr
      (hψ.injOn (mem_closedStrip (hin r t).le) (mem_closedStrip (hin r t').le) h1)

/-- **The lifts of the curves between two descending curves.**  In a tube along a Möbius band,
of width at least `w`, the convex combinations of two descending curves, narrowed by the factor
`w` and lifted to the height `l sin (πt)`, form a family of embedded closed curves. -/
theorem isCorePath_tube_of_isDescending {B B' : ℝ → ℝ × ℝ} (hB : IsDescending B)
    (hB' : IsDescending B') {w : ℝ} (hw0 : 0 < w) (hwl : w ≤ l) :
    IsCorePath I V fun r s =>
      N ((1 - r) * (B (s / (2 * Real.pi))).1 + r * (B' (s / (2 * Real.pi))).1,
        w * ((1 - r) * (B (s / (2 * Real.pi))).2 + r * (B' (s / (2 * Real.pi))).2),
        l * Real.sin (Real.pi * (s / (2 * Real.pi)))) := by
  have hl : 0 < l := hw0.trans_le hwl
  have hpi := Real.pi_pos
  have hB2 : ContDiff ℝ ∞ fun t => (B t).2 := contDiff_snd.comp hB.contDiff
  have hB2' : ContDiff ℝ ∞ fun t => (B' t).2 := contDiff_snd.comp hB'.contDiff
  -- the second coordinate of the combination and its derivative
  have hgd : ∀ r t, HasDerivAt (fun t => w * ((1 - r) * (B t).2 + r * (B' t).2))
      (w * ((1 - r) * deriv (fun t => (B t).2) t + r * deriv (fun t => (B' t).2) t)) t :=
    fun r t => (((hB2.differentiable (by simp) t).hasDerivAt.const_mul (1 - r)).add
      ((hB2'.differentiable (by simp) t).hasDerivAt.const_mul r)).const_mul w
  have hconv : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - r) * x + r * y :=
    fun r hr x y hx hy => by
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hx
      · have := mul_pos h0 hy
        have := mul_nonneg (sub_nonneg.2 hr.2) hx.le
        linarith
  refine isCorePath_tube hN hglide himm hinj
    (γ := fun r t => ((1 - r) * (B t).1 + r * (B' t).1, w * ((1 - r) * (B t).2 + r * (B' t).2)))
    (h := fun _ t => l * Real.sin (Real.pi * t)) ?_ (by fun_prop) (fun r _ t => ?_)
    (fun r _ t => ?_) (fun r hr t => ?_) (fun r _ t => ?_) (fun r hr t => ?_) fun r hr => ?_
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.2 := hB.contDiff.comp contDiff_snd
    have h1' : ContDiff ℝ ∞ fun q : ℝ × ℝ => B' q.2 := hB'.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (B q.2).1 := contDiff_fst.comp h1
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (B q.2).2 := contDiff_snd.comp h1
    have h2' : ContDiff ℝ ∞ fun q : ℝ × ℝ => (B' q.2).1 := contDiff_fst.comp h1'
    have h3' : ContDiff ℝ ∞ fun q : ℝ × ℝ => (B' q.2).2 := contDiff_snd.comp h1'
    fun_prop
  · simp only [hB.apply_add_one, hB'.apply_add_one]
    ext
    · simp only
      ring
    · simp only
      ring
  · simp only [mul_add, mul_one, Real.sin_add_pi]
    ring
  · show |w * ((1 - r) * (B t).2 + r * (B' t).2)| ≤ l
    rw [abs_mul, abs_of_pos hw0]
    have h1 : |(1 - r) * (B t).2 + r * (B' t).2| ≤ 1 :=
      calc |(1 - r) * (B t).2 + r * (B' t).2| ≤ |(1 - r) * (B t).2| + |r * (B' t).2| :=
            abs_add_le _ _
        _ = (1 - r) * |(B t).2| + r * |(B' t).2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2), abs_of_nonneg hr.1]
        _ ≤ (1 - r) * 1 + r * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hB.abs_snd_le t) (sub_nonneg.2 hr.2))
              (mul_le_mul_of_nonneg_left (hB'.abs_snd_le t) hr.1)
        _ = 1 := by ring
    exact (mul_le_of_le_one_right hw0.le h1).trans hwl
  · show |l * Real.sin (Real.pi * t)| ≤ l
    rw [abs_mul, abs_of_pos hl]
    exact mul_le_of_le_one_right hl.le (Real.abs_sin_le_one _)
  · by_cases hcos : Real.cos (Real.pi * t) = 0
    · -- at the times `1/2 + m` the second coordinate of the plane curve goes down or up
      left
      obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 hcos
      have ht : t = 1 / 2 + (m : ℝ) := by
        have : Real.pi * t = Real.pi * (1 / 2 + m) := by
          rw [hm]
          ring
        exact mul_left_cancel₀ hpi.ne' this
      have hdiff : DifferentiableAt ℝ (fun t => ((1 - r) * (B t).1 + r * (B' t).1,
          w * ((1 - r) * (B t).2 + r * (B' t).2))) t := by
        have h1 : DifferentiableAt ℝ B t := hB.contDiff.differentiable (by simp) t
        have h1' : DifferentiableAt ℝ B' t := hB'.contDiff.differentiable (by simp) t
        fun_prop
      refine deriv_ne_zero_of_snd hdiff (hgd r t) ?_
      have e1 := apply_add_int_of_neg (g := deriv fun t => (B t).2)
        (deriv_add_one_of_neg fun t => by rw [hB.apply_add_one]) m (1 / 2)
      have e2 := apply_add_int_of_neg (g := deriv fun t => (B' t).2)
        (deriv_add_one_of_neg fun t => by rw [hB'.apply_add_one]) m (1 / 2)
      rw [ht, e1, e2, show (1 - r) * ((-1) ^ m * deriv (fun t => (B t).2) (1 / 2)) +
        r * ((-1) ^ m * deriv (fun t => (B' t).2) (1 / 2)) = (-1) ^ m *
          ((1 - r) * deriv (fun t => (B t).2) (1 / 2) +
            r * deriv (fun t => (B' t).2) (1 / 2)) by ring]
      have h1 := hconv r hr _ _ (neg_pos.2 hB.deriv_snd_neg) (neg_pos.2 hB'.deriv_snd_neg)
      exact mul_ne_zero hw0.ne' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (by linarith))
    · -- at the other times the height changes
      right
      have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi t := by
        simpa using (hasDerivAt_id t).const_mul Real.pi
      rw [(h1.sin.const_mul l).deriv]
      exact mul_ne_zero hl.ne' (mul_ne_zero hcos hpi.ne')
  · refine injective_lift_of_lt (γ := fun t => ((1 - r) * (B t).1 + r * (B' t).1,
      w * ((1 - r) * (B t).2 + r * (B' t).2))) hl.ne' (fun t => ?_) (fun t => ?_) fun t ht => ?_
    · simp only [hB.apply_add_one, hB'.apply_add_one]
      ring
    · simp only [hB.apply_add_one, hB'.apply_add_one]
      ring
    · refine mul_lt_mul_of_pos_left ?_ hw0
      have := hconv r hr _ _ (sub_pos.2 (hB.snd_lt t ht)) (sub_pos.2 (hB'.snd_lt t ht))
      linarith

/-- **Shrinking the lifted circle to the core.**  In a tube along a Möbius band, of width at
least `w`, the closed curve `t ↦ (2πt, w cos (πt), l sin (πt))` around the core shrinks to the
core through embedded closed curves. -/
theorem isCorePath_tube_cos {w : ℝ} (hw0 : 0 ≤ w) (hwl : w ≤ l) :
    IsCorePath I V fun r s => N (2 * Real.pi * (s / (2 * Real.pi)),
      (1 - r) * (w * Real.cos (Real.pi * (s / (2 * Real.pi)))),
      (1 - r) * (l * Real.sin (Real.pi * (s / (2 * Real.pi))))) := by
  have hl : 0 ≤ l := hw0.trans hwl
  refine isCorePath_tube hN hglide himm hinj
    (γ := fun r t => (2 * Real.pi * t, (1 - r) * (w * Real.cos (Real.pi * t))))
    (h := fun r t => (1 - r) * (l * Real.sin (Real.pi * t))) (by fun_prop) (by fun_prop)
    (fun r _ t => ?_) (fun r _ t => ?_) (fun r hr t => ?_) (fun r hr t => ?_)
    (fun r _ t => Or.inl ?_) fun r _ t t' htt' => ?_
  · ext
    · simp only
      ring
    · simp only [mul_add, mul_one, Real.cos_add_pi]
      ring
  · simp only [mul_add, mul_one, Real.sin_add_pi]
    ring
  · show |(1 - r) * (w * Real.cos (Real.pi * t))| ≤ l
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2), abs_of_nonneg hw0]
    calc (1 - r) * (w * |Real.cos (Real.pi * t)|) ≤ 1 * (w * 1) :=
          mul_le_mul (by linarith [hr.1]) (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hw0)
            (by positivity) zero_le_one
      _ ≤ l := by linarith
  · show |(1 - r) * (l * Real.sin (Real.pi * t))| ≤ l
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2), abs_of_nonneg hl]
    calc (1 - r) * (l * |Real.sin (Real.pi * t)|) ≤ 1 * (l * 1) :=
          mul_le_mul (by linarith [hr.1]) (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hl)
            (by positivity) zero_le_one
      _ = l := by ring
  · exact deriv_ne_zero_of_fst (a := 2 * Real.pi) (by fun_prop)
      (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)) (by positivity)
  · have h1 : 2 * Real.pi * t = 2 * Real.pi * t' :=
      congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) htt'
    exact mul_left_cancel₀ (by positivity) h1

end Tube

namespace IsTwistedBandFamily

variable [T2Space M] [IsManifold I ∞ M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
  {b' : Fin n' → ℝ × ℝ → M}

/-- **A Möbius band with reflected parameters.**  Reflecting one or both parameters of a Möbius
band of a family gives again a Möbius band: a smooth map which commutes with the glide, is an
immersion of the closed strip into the interior of `M` and into the band, and is injective up to
the powers of the glide. -/
theorem reflect_spec (hb : IsTwistedBandFamily I b) {i : Fin n}
    (hanti : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u)) {κ e : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (he : e = 1 ∨ e = -1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => b i (κ * p.1, e * p.2)) ∧
      (∀ s u, b i (κ * (s + 2 * Real.pi), e * u) = b i (κ * s, e * -u)) ∧
      (∀ s u, |u| ≤ 1 →
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => b i (κ * p.1, e * p.2)) (s, u)) ∧
          I.IsInteriorPoint (b i (κ * s, e * u)) ∧ b i (κ * s, e * u) ∈ band b i) ∧
      ∀ s u s' u', |u| ≤ 1 → |u'| ≤ 1 → b i (κ * s, e * u) = b i (κ * s', e * u') →
        ∃ k : ℤ, s' = s + k * (2 * Real.pi) ∧ u' = (-1) ^ k * u := by
  have hκκ : κ * κ = 1 := by rcases hκ with h1 | h1 <;> rw [h1] <;> norm_num
  have hee : e * e = 1 := by rcases he with h1 | h1 <;> rw [h1] <;> norm_num
  have he0 : e ≠ 0 := by rcases he with h1 | h1 <;> rw [h1] <;> norm_num
  have habs : ∀ u : ℝ, |u| ≤ 1 → e * u ∈ Icc (-1 : ℝ) 1 := fun u hu => by
    refine abs_le.1 ?_
    have h1 : |e * u| = |u| := by rcases he with h1 | h1 <;> rw [h1] <;> simp
    rwa [h1]
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (κ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hLapp : ∀ q : ℝ × ℝ, L q = (κ * q.1, e * q.2) := fun q => rfl
  have hLinj : Injective L := by
    intro q q' hqq
    rw [hLapp, hLapp, Prod.mk.injEq] at hqq
    refine Prod.ext ?_ ?_
    · have := congrArg (fun x => κ * x) hqq.1
      simpa [← mul_assoc, hκκ] using this
    · have := congrArg (fun x => e * x) hqq.2
      simpa [← mul_assoc, hee] using this
  refine ⟨(hb.1 i).comp L.contMDiff, fun s u => ?_, fun s u hu => ⟨?_,
    hb.2.2.2.2 i _ _ (habs u hu), ⟨_, ⟨mem_univ _, habs u hu⟩, rfl⟩⟩,
    fun s u s' u' hu hu' hss' => ?_⟩
  · rcases hκ with rfl | rfl
    · rw [one_mul, one_mul, hanti, mul_neg]
    · rw [show -1 * s = -1 * (s + 2 * Real.pi) + 2 * Real.pi by ring, hanti, mul_neg, neg_neg]
  · have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
      ((s, u) : ℝ × ℝ) (g := b i) (f := L) ((hb.1 i).mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt
    rw [show (fun p : ℝ × ℝ => b i (κ * p.1, e * p.2)) = b i ∘ L from rfl, h, mfderiv_eq_fderiv,
      L.fderiv]
    exact (hb.2.2.1 i _ _ (habs u hu)).comp hLinj
  · obtain ⟨-, k, hk1, hk2⟩ :=
      hb.eq_and_exists_int_of_apply_eq (abs_le.2 (habs u hu)) (abs_le.2 (habs u' hu')) hss'
    rw [hb.windSign_of_anti hanti] at hk2
    have hu2 : u' = (-1) ^ k * u := by
      have h1 : e * u' = e * ((-1) ^ k * u) := by
        rw [hk2]
        ring
      exact mul_left_cancel₀ he0 h1
    rcases hκ with rfl | rfl
    · exact ⟨k, by linarith, hu2⟩
    · refine ⟨-k, by push_cast; linarith, ?_⟩
      rw [hu2, zpow_neg]
      rcases Int.even_or_odd k with hk | hk <;> simp [hk.neg_one_zpow]

/-- **The cores of two parametrisations of a Möbius band.**  Let the `i`-th band of `b` be a
Möbius band in an oriented three-manifold and be, as a set, the `i'`-th band of `b'`, and let
`W` be an open set containing it.  Then the core of the first parametrisation moves to the core
of the second, run in one of its two directions, through embedded closed curves inside `W`. -/
theorem exists_isCorePath_of_anti (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i')
    (hanti : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u)) {W : Set M} (hW : IsOpen W)
    (hbW : band b i ⊆ W) :
    ∃ (κ : ℝ) (c : ℝ → ℝ → M), (κ = 1 ∨ κ = -1) ∧ IsCorePath I W c ∧
      (∀ s, c 0 s = b i (s, 0)) ∧ ∀ s, c 1 s = b' i' (κ * s, 0) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  -- the second band is a Möbius band too
  have hanti' : ∀ s u, b' i' (s + 2 * Real.pi, u) = b' i' (s, -u) := by
    rcases hb'.2.1 i' with hper' | hanti'
    · have hper := (hb.periodic_iff_of_band_eq hb' h).2 hper'
      have h1 := hb.windSign_of_anti hanti 1
      simp only [windSign, hper, implies_true, if_true] at h1
      norm_num at h1
    · exact hanti'
  -- the change of parameters, the key path and a tube along the second band
  obtain ⟨κ, e, ψ, hκ, he, hψ, hcomp, hequi⟩ := hb.exists_isStripImmersion hb' h
  have hw : windSign b i 1 = -1 := by
    rw [hb.windSign_of_anti hanti]
    norm_num
  simp only [hw, neg_one_mul] at hequi
  obtain ⟨η, δ, hη0, hη1, hδ0, hδ1, hkey1, hkey2⟩ := hψ.exists_keyPath
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hb'.reflect_spec hanti' hκ he
  have hbW' : band b' i' ⊆ W := h ▸ hbW
  obtain ⟨l, N, hl, hN, hN0, hglide, himm, hinj⟩ := MoebiusTube.exists_tube o hE hf1 hf2
    (fun s => (hf3 s 0 (by simp)).1)
    (fun s s' hss' => (hf4 s 0 s' 0 (by simp) (by simp) hss').imp fun k hk => hk.1)
    (fun s => (hf3 s 0 (by simp)).2.1) hW (fun s => hbW' (hf3 s 0 (by simp)).2.2)
  have hw0 : 0 < min l 1 := lt_min hl one_pos
  -- the four parts of the way
  have s0 := hψ.isCorePath_shrink (V := W) hf1 hf2
    (fun s u hu => ⟨(hf3 s u hu).1, (hf3 s u hu).2.1, hbW' (hf3 s u hu).2.2⟩) hf4 hequi hw0
    (min_le_right _ _)
  have s1 := hψ.isCorePath_tube_keyFamily hN hglide himm hinj hequi hη0 hη1 hδ0 hδ1 hw0
    (min_le_left _ _)
  have s2 := isCorePath_tube_of_isDescending hN hglide himm hinj
    (hψ.isDescending_keyPath hequi hη0 hη1 hδ0 hδ1 hkey1 hkey2) isDescending_cos hw0
    (min_le_left _ _)
  have s3 := isCorePath_tube_cos hN hglide himm hinj hw0.le (min_le_left _ _)
  obtain ⟨c1, hc1, hc10, hc11⟩ := s0.trans s1 (by
    funext s
    simp only [keyFamily_zero, one_mul, sub_sub_cancel, zero_mul, mul_div_cancel₀ _ hpi]
    rw [hN0])
  obtain ⟨c2, hc2, hc20, hc21⟩ := hc1.trans s2 (by
    rw [hc11]
    funext s
    simp only [keyFamily_one, sub_zero, one_mul, zero_mul, add_zero])
  obtain ⟨c3, hc3, hc30, hc31⟩ := hc2.trans s3 (by
    rw [hc21]
    funext s
    simp only [sub_self, zero_mul, zero_add, one_mul, sub_zero])
  refine ⟨κ, c3, hκ, hc3, fun s => ?_, fun s => ?_⟩
  · rw [hc30, hc20, hc10]
    simp only [zero_mul, sub_zero, one_mul]
    exact hcomp (s, 0) (by simp)
  · rw [hc31]
    simp only [sub_self, zero_mul, mul_div_cancel₀ _ hpi]
    rw [hN0, mul_zero]

end IsTwistedBandFamily

end Skein
