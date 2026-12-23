/-
The edge disc of an arc of a diagram inside a line chart.
-/
import Canon.Lemmas.MarkedSurface.Moves.LineChart
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# The edge disc of an arc in a line chart

* `MarkedSurface.axisScale m r η`: the real affine homeomorphism
  `z ↦ (re z - m) / r + i im z / η` of the plane, which preserves the real axis.
* `MarkedSurface.IsLineChart.transHomeomorph_axisScale`: a line chart followed by `axisScale`
  is a line chart.
* `MarkedSurface.IsLineChart.exists_edgeDisc`: an arc of the set inside the domain of a line
  chart is the diameter of the closed unit disc of another line chart, which may be taken
  inside any given open set round the arc.
-/

open Set

noncomputable section

namespace MarkedSurface

/-- The real affine homeomorphism `z ↦ (re z - m) / r + i im z / η` of the plane: it preserves
the real axis, on which it is `x ↦ (x - m) / r`, and divides the imaginary part by `η`. -/
def axisScale (m : ℝ) {r η : ℝ} (hr : r ≠ 0) (hη : η ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := (((z.re - m) / r : ℝ) : ℂ) + ((z.im / η : ℝ) : ℂ) * Complex.I
  invFun w := ((r * w.re + m : ℝ) : ℂ) + ((η * w.im : ℝ) : ℂ) * Complex.I
  left_inv z := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
      field_simp
  right_inv w := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
      field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {m r η : ℝ} (hr : r ≠ 0) (hη : η ≠ 0)

theorem axisScale_apply (z : ℂ) :
    axisScale m hr hη z = (((z.re - m) / r : ℝ) : ℂ) + ((z.im / η : ℝ) : ℂ) * Complex.I :=
  rfl

theorem axisScale_symm_apply (w : ℂ) :
    (axisScale m hr hη).symm w = ((r * w.re + m : ℝ) : ℂ) + ((η * w.im : ℝ) : ℂ) * Complex.I :=
  rfl

/-- On the real axis `axisScale` is the affine map `x ↦ (x - m) / r`. -/
theorem axisScale_ofReal (x : ℝ) : axisScale m hr hη (x : ℂ) = (((x - m) / r : ℝ) : ℂ) := by
  rw [axisScale_apply]
  simp

/-- The inverse of `axisScale` is `x ↦ r x + m` on the real axis. -/
theorem axisScale_symm_ofReal (x : ℝ) :
    (axisScale m hr hη).symm (x : ℂ) = ((r * x + m : ℝ) : ℂ) := by
  rw [axisScale_symm_apply]
  simp

/-- `axisScale` preserves the real axis. -/
theorem axisScale_im_eq_zero_iff (z : ℂ) : (axisScale m hr hη z).im = 0 ↔ z.im = 0 := by
  rw [axisScale_apply]
  simp [hη]

/-- The inverse of `axisScale` moves a point by `η` times its imaginary part off the real
axis. -/
theorem dist_axisScale_symm (w : ℂ) :
    dist ((axisScale m hr hη).symm w) ((r * w.re + m : ℝ) : ℂ) = |η| * |w.im| := by
  rw [axisScale_symm_apply, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]

variable {S : Type*} [TopologicalSpace S] {M L : Set S} {ψ : OpenPartialHomeomorph S ℂ}

/-- A line chart followed by `axisScale` is a line chart. -/
theorem IsLineChart.transHomeomorph_axisScale (hψ : IsLineChart M L ψ) :
    IsLineChart M L (ψ.transHomeomorph (axisScale m hr hη)) := by
  refine ⟨hψ.1, ?_⟩
  rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.transHomeomorph_apply,
    OpenPartialHomeomorph.transHomeomorph_target, image_comp, hψ.2]
  ext w
  constructor
  · rintro ⟨z, ⟨hz0, hz⟩, rfl⟩
    refine ⟨(axisScale_im_eq_zero_iff hr hη z).2 hz0, ?_⟩
    rw [mem_preimage, Homeomorph.symm_apply_apply]
    exact hz
  · rintro ⟨hw0, hw⟩
    refine ⟨(axisScale m hr hη).symm w, ⟨?_, hw⟩, Homeomorph.apply_symm_apply _ w⟩
    change ((axisScale m hr hη).symm w).im = 0
    rw [← axisScale_im_eq_zero_iff hr hη, Homeomorph.apply_symm_apply]
    exact hw0

/-- **The edge disc.**  An arc `h '' [t₀, t₁]` of `L` inside the domain of a line chart `ψ` is
the diameter of the closed unit disc of a line chart `φ`, inside any given open set `G` round
the arc: `φ` carries the ends of the arc to `-1` and `1`, the real diameter of the disc back
into the arc, and the open arc into the open disc. -/
theorem IsLineChart.exists_edgeDisc (hψ : IsLineChart M L ψ) {h : ℝ → S} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hc : ContinuousOn h (Icc t₀ t₁)) (hinj : InjOn h (Icc t₀ t₁))
    (hL : h '' Icc t₀ t₁ ⊆ L) (hsrc : h '' Icc t₀ t₁ ⊆ ψ.source) {G : Set S} (hG : IsOpen G)
    (hhG : h '' Icc t₀ t₁ ⊆ G) :
    ∃ φ : OpenPartialHomeomorph S ℂ, IsLineChart M L φ ∧ Metric.closedBall 0 1 ⊆ φ.target ∧
      φ.symm '' Metric.closedBall 0 1 ⊆ G ∧
      φ.symm '' (Metric.closedBall 0 1 ∩ {z | z.im = 0}) ⊆ h '' Icc t₀ t₁ ∧
      φ.symm (-1) = h t₀ ∧ φ.symm 1 = h t₁ ∧ h '' Ioo t₀ t₁ ⊆ φ.symm '' Metric.ball 0 1 := by
  -- the arc in the chart: a real function `g`, continuous and injective
  set g : ℝ → ℝ := fun t => (ψ (h t)).re with hg
  have hmem : ∀ t ∈ Icc t₀ t₁, h t ∈ ψ.source := fun t ht' => hsrc (mem_image_of_mem h ht')
  have hψg : ∀ t ∈ Icc t₀ t₁, ψ (h t) = (g t : ℂ) := fun t ht' =>
    Complex.ext rfl (hψ.im_eq_zero (hL (mem_image_of_mem h ht')) (hmem t ht'))
  have hgc : ContinuousOn g (Icc t₀ t₁) :=
    Complex.continuous_re.comp_continuousOn (ψ.continuousOn.comp hc hmem)
  have hginj : InjOn g (Icc t₀ t₁) := by
    intro s hs t ht' hst
    refine hinj hs ht' (ψ.injOn (hmem s hs) (hmem t ht') ?_)
    rw [hψg s hs, hψg t ht', show g s = g t from hst]
  have h₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 ht.le
  have h₁ : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 ht.le
  -- the ends `P`, `Q` of the segment, its midpoint `m` and its signed half length `r`
  set P : ℝ := g t₀ with hP
  set Q : ℝ := g t₁ with hQ
  have hPQ : P ≠ Q := fun hPQ => ht.ne (hginj h₀ h₁ hPQ)
  set m : ℝ := (P + Q) / 2 with hm
  set r : ℝ := (Q - P) / 2 with hr'
  have hr : r ≠ 0 := div_ne_zero (sub_ne_zero.2 hPQ.symm) two_ne_zero
  -- the points `r x + m`, `|x| ≤ 1`, are the values of `g`
  have hval : ∀ x : ℝ, |x| ≤ 1 → ∃ t ∈ Icc t₀ t₁, g t = r * x + m := by
    intro x hx
    have hx' := abs_le.1 hx
    have h1 : r * x + m ∈ uIcc (g t₀) (g t₁) := by
      rw [mem_uIcc]
      rcases le_total P Q with hle | hle
      · left
        constructor <;> nlinarith
      · right
        constructor <;> nlinarith
    have h2 := intermediate_value_uIcc (by rwa [uIcc_of_le ht.le]) h1
    rwa [uIcc_of_le ht.le] at h2
  -- the open arc lies strictly between the ends
  have hin : ∀ t ∈ Ioo t₀ t₁, |(g t - m) / r| < 1 := by
    intro t ht'
    have htI : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht'
    rw [abs_div, div_lt_one (abs_pos.2 hr)]
    rcases hgc.strictMonoOn_of_injOn_Icc' ht.le hginj with hmono | hanti
    · have ha : P < g t := hmono h₀ htI ht'.1
      have hb : g t < Q := hmono htI h₁ ht'.2
      rw [abs_lt, abs_of_pos (by linarith : 0 < r)]
      constructor <;> linarith
    · have ha : g t < P := hanti h₀ htI ht'.1
      have hb : Q < g t := hanti htI h₁ ht'.2
      rw [abs_lt, abs_of_neg (by linarith : r < 0)]
      constructor <;> linarith
  -- the segment is compact and lies in the open set of the points of the chart over `G`
  have hK : IsCompact ((fun x : ℝ => ((r * x + m : ℝ) : ℂ)) '' Icc (-1) 1) :=
    isCompact_Icc.image (by fun_prop)
  have hKU : (fun x : ℝ => ((r * x + m : ℝ) : ℂ)) '' Icc (-1) 1 ⊆ ψ.target ∩ ψ.symm ⁻¹' G := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht', hgt⟩ := hval x (abs_le.2 hx)
    have h3 : ((r * x + m : ℝ) : ℂ) = ψ (h t) := by rw [hψg t ht', hgt]
    change ((r * x + m : ℝ) : ℂ) ∈ ψ.target ∩ ψ.symm ⁻¹' G
    rw [h3]
    refine ⟨ψ.map_source (hmem t ht'), ?_⟩
    rw [mem_preimage, ψ.left_inv (hmem t ht')]
    exact hhG (mem_image_of_mem h ht')
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open (ψ.isOpen_inter_preimage_symm hG) hKU
  have hη : δ / 2 ≠ 0 := (half_pos hδ).ne'
  -- the inverse of the scaling maps the closed unit disc into the thickening
  have hdisc : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      (axisScale m hr hη).symm w ∈ ψ.target ∩ ψ.symm ⁻¹' G := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw
    have him : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
    refine hδU (Metric.mem_thickening_iff.2
      ⟨((r * w.re + m : ℝ) : ℂ), mem_image_of_mem _ (abs_le.1 hre), ?_⟩)
    rw [dist_axisScale_symm, abs_of_pos (half_pos hδ)]
    nlinarith [abs_nonneg w.im]
  -- the real points of the closed unit disc come from the arc
  have hreal : ∀ x : ℝ, |x| ≤ 1 → ∃ t ∈ Icc t₀ t₁,
      ψ.symm ((axisScale m hr hη).symm (x : ℂ)) = h t := by
    intro x hx
    obtain ⟨t, ht', hgt⟩ := hval x hx
    refine ⟨t, ht', ?_⟩
    rw [axisScale_symm_ofReal, ← hgt, ← hψg t ht', ψ.left_inv (hmem t ht')]
  refine ⟨ψ.transHomeomorph (axisScale m hr hη), hψ.transHomeomorph_axisScale hr hη, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro w hw
    rw [OpenPartialHomeomorph.transHomeomorph_target]
    exact (hdisc w hw).1
  · rintro _ ⟨w, hw, rfl⟩
    rw [OpenPartialHomeomorph.transHomeomorph_symm_apply]
    exact (hdisc w hw).2
  · rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    have hwr : w = (w.re : ℂ) := Complex.ext rfl hw0
    obtain ⟨t, ht', hgt⟩ := hreal w.re ((Complex.abs_re_le_norm w).trans hw)
    refine ⟨t, ht', ?_⟩
    rw [OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply, hwr, hgt]
  · rw [OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply,
      show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, axisScale_symm_ofReal,
      show r * -1 + m = g t₀ by rw [hr', hm]; ring, ← hψg t₀ h₀, ψ.left_inv (hmem t₀ h₀)]
  · rw [OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, axisScale_symm_ofReal,
      show r * 1 + m = g t₁ by rw [hr', hm]; ring, ← hψg t₁ h₁, ψ.left_inv (hmem t₁ h₁)]
  · rintro _ ⟨t, ht', rfl⟩
    have htI : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht'
    refine ⟨axisScale m hr hη (ψ (h t)), ?_, ?_⟩
    · rw [mem_ball_zero_iff, hψg t htI, axisScale_ofReal, Complex.norm_real, Real.norm_eq_abs]
      exact hin t ht'
    · rw [OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply,
        Homeomorph.symm_apply_apply, ψ.left_inv (hmem t htI)]

end MarkedSurface

end
