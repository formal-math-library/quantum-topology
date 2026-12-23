/-
A rectangle of a relative framed link read in a long flat coordinate ball.
-/
import Canon.Lemmas.Skein.AxisStrip
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.Relative.ArcSurgery
import Canon.Lemmas.Skein.Relative.IsoJunctionCollared

/-!
# A rectangle read in a coordinate ball

Tools for comparing two rectangles with the same centre line in a relative framed link
(`Canon.Lemmas.Skein.Relative.ArcUnit`).

* `Skein.ArcUnit.lengthMap`: an increasing change of the lengthwise parameter of a rectangle
  which pushes the collars `σ ≤ 1/4` and `3/4 ≤ σ` into short collars
  (`Skein.ArcUnit.isRelLinkParam_lengthMap`, `Skein.ArcUnit.arcSet_lengthMap`).
* `Skein.ArcUnit.readStrip`, `Skein.ArcUnit.IsRead`: if a smooth injective
  orientation-preserving map `φ` of `ℝ³` contains a narrowed piece of a rectangle `g` in its
  range, the centre line of the piece being the image of the first axis and its two ends
  images of the flat strip, then the preimage of the piece is a germ of a strip of the standard
  ball along the axis (`Skein.ArcUnit.IsRead.isStripOn_readStrip`), whose image is the piece
  (`Skein.ArcUnit.IsRead.apply_readStrip`).
* `Skein.ArcUnit.isArcWide_narrowArc`: a rectangle narrowed to the width of a long flat ball
  along its centre line runs through the ball as the flat strip
  (`Skein.ArcSurgery.IsArcWide`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.ArcUnit

open StripSurgery ArcSurgery KRel

/-! ### A change of the lengthwise parameter -/

/-- A smooth increasing map of the line which fixes `0` and `1`, sends `[0, 1/4]` into
`[0, η]` and `[3/4, 1]` into `[1 - η, 1]`. -/
def lengthMap (η σ : ℝ) : ℝ :=
  2 * η * σ + (1 - 2 * η) * Real.smoothTransition (2 * σ - 1 / 2)

/-- The change of the lengthwise parameter is smooth. -/
theorem contDiff_lengthMap (η : ℝ) : ContDiff ℝ ∞ (lengthMap η) := by
  unfold lengthMap
  exact (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

/-- The change of the lengthwise parameter fixes `0`. -/
theorem lengthMap_zero (η : ℝ) : lengthMap η 0 = 0 := by
  rw [lengthMap, Real.smoothTransition.zero_of_nonpos (by norm_num)]
  ring

/-- The change of the lengthwise parameter fixes `1`. -/
theorem lengthMap_one (η : ℝ) : lengthMap η 1 = 1 := by
  rw [lengthMap, Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- On `[0, 1/4]` the change of the lengthwise parameter is linear. -/
theorem lengthMap_of_le {η σ : ℝ} (h : σ ≤ 1 / 4) : lengthMap η σ = 2 * η * σ := by
  rw [lengthMap, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- On `[3/4, 1]` the change of the lengthwise parameter is affine. -/
theorem lengthMap_of_ge {η σ : ℝ} (h : 3 / 4 ≤ σ) :
    lengthMap η σ = 1 - 2 * η * (1 - σ) := by
  rw [lengthMap, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The derivative of the change of the lengthwise parameter is positive. -/
theorem deriv_lengthMap_pos {η : ℝ} (hη : 0 < η) (hη' : 2 * η ≤ 1) (σ : ℝ) :
    0 < deriv (lengthMap η) σ := by
  have hst : DifferentiableAt ℝ Real.smoothTransition (2 * σ - 1 / 2) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _
  have h1 : HasDerivAt (fun σ : ℝ => 2 * σ - 1 / 2) 2 σ := by
    simpa using ((hasDerivAt_id σ).const_mul (2 : ℝ)).sub_const (1 / 2 : ℝ)
  have h2 : HasDerivAt (Real.smoothTransition ∘ fun σ : ℝ => 2 * σ - 1 / 2)
      (deriv Real.smoothTransition (2 * σ - 1 / 2) * 2) σ :=
    hst.hasDerivAt.comp σ h1
  have h3 : HasDerivAt (lengthMap η)
      (2 * η * 1 + (1 - 2 * η) * (deriv Real.smoothTransition (2 * σ - 1 / 2) * 2)) σ :=
    ((hasDerivAt_id σ).const_mul (2 * η)).add (h2.const_mul (1 - 2 * η))
  rw [h3.deriv]
  have h4 : 0 ≤ deriv Real.smoothTransition (2 * σ - 1 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h5 : 0 ≤ (1 - 2 * η) * (deriv Real.smoothTransition (2 * σ - 1 / 2) * 2) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- The change of the lengthwise parameter is strictly increasing. -/
theorem strictMono_lengthMap {η : ℝ} (hη : 0 < η) (hη' : 2 * η ≤ 1) :
    StrictMono (lengthMap η) :=
  strictMono_of_deriv_pos (deriv_lengthMap_pos hη hη')

/-- The change of the lengthwise parameter sends `[0, 1]` into itself. -/
theorem lengthMap_mem {η : ℝ} (hη : 0 < η) (hη' : 2 * η ≤ 1) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    lengthMap η σ ∈ Icc (0 : ℝ) 1 := by
  have hm := (strictMono_lengthMap hη hη').monotone
  constructor
  · rw [← lengthMap_zero η]
    exact hm hσ.1
  · rw [← lengthMap_one η]
    exact hm hσ.2

/-- Every point of `[0, 1]` is a value of the change of the lengthwise parameter on
`[0, 1]`. -/
theorem exists_lengthMap_eq (η : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ σ ∈ Icc (0 : ℝ) 1, lengthMap η σ = x := by
  have h := intermediate_value_Icc (zero_le_one' ℝ) (contDiff_lengthMap η).continuous.continuousOn
  rw [lengthMap_zero, lengthMap_one] at h
  exact h hx

/-! ### A rectangle read in a coordinate ball -/

/-- The strip of the standard ball which the map `φ` sends to the piece of the rectangle `g`
over the window `[t₀ - 3c, t₀ + 3c]`, narrowed by the width function `v`: for `|t| < 5/2` the
point of parameter `(t, s)` is the preimage under `φ` of the point
`g (t₀ + c * t, v (t₀ + c * t) * s)` (the transverse parameter clamped, and the clamping made up
for along the second axis), and for larger `|t|` the strip is flat. -/
def readStrip {W : Type*} (φ : EuclideanSpace ℝ (Fin 3) → W) (g : ℝ × ℝ → W) (t₀ c : ℝ)
    (v : ℝ → ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if |q.1| < 5 / 2 then
    Function.invFunOn φ univ (g (t₀ + c * q.1, v (t₀ + c * q.1) * clamp q.2)) +
      !₂[0, (q.2 - clamp q.2) / 4, 0]
  else !₂[q.1, q.2 / 4, 0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

variable (I) in
/-- The coordinate ball `φ` *reads* the rectangle `g`, narrowed by the width function `v`, over
the window `[t₀ - 3c, t₀ + 3c]`: `φ` is a smooth injective orientation-preserving map of `ℝ³`
whose range contains the points `g (t₀ + c * t, v (t₀ + c * t) * s)` for `|t| ≤ 3`, `|s| ≤ 2`;
these are the points `φ (t, s / 4, 0)` of the flat strip for `2 ≤ |t|`, and the centre line of
the rectangle is the image of the first axis. -/
structure IsRead (o : Manifold.Orientation I W) (φ : EuclideanSpace ℝ (Fin 3) → W)
    (g : ℝ × ℝ → W) (t₀ c : ℝ) (v : ℝ → ℝ) : Prop where
  /-- The map `φ` is smooth. -/
  contMDiff : ContMDiff (𝓡 3) I ∞ φ
  /-- The map `φ` is injective. -/
  injective : Function.Injective φ
  /-- The map `φ` preserves the orientations. -/
  preserves : (Manifold.Orientation.euclidean 3).Preserves o φ
  /-- The rectangle is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The width function is smooth. -/
  contDiff : ContDiff ℝ ∞ v
  /-- The speed of the window is positive. -/
  pos : 0 < c
  /-- The window begins after the first end of the rectangle. -/
  left : 0 < t₀ - 3 * c
  /-- The window stops before the second end of the rectangle. -/
  right : t₀ + 3 * c < 1
  /-- Over the window the width is positive and less than `1/2`. -/
  width : ∀ t, |t| ≤ 3 → 0 < v (t₀ + c * t) ∧ 2 * v (t₀ + c * t) < 1
  /-- The narrowed rectangle over the window lies in the range of `φ`. -/
  mem : ∀ t, |t| ≤ 3 → ∀ s, |s| ≤ 2 → g (t₀ + c * t, v (t₀ + c * t) * s) ∈ range φ
  /-- Near the two ends of the window the narrowed rectangle is the image of the flat strip. -/
  flat : ∀ t, 2 ≤ |t| → |t| ≤ 3 → ∀ s, |s| ≤ 2 →
    g (t₀ + c * t, v (t₀ + c * t) * s) = φ !₂[t, s / 4, 0]
  /-- The centre line of the rectangle over the window is the image of the first axis. -/
  core : ∀ t, |t| ≤ 3 → g (t₀ + c * t, 0) = φ !₂[t, 0, 0]
  /-- The rectangle is immersed along its centre line over the window. -/
  injective_mfderivWithin : ∀ t, |t| ≤ 3 → Function.Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g (Icc 0 1 ×ˢ Icc (-1) 1) (t₀ + c * t, 0))

section Read

variable {o : Manifold.Orientation I W} {φ : EuclideanSpace ℝ (Fin 3) → W} {g : ℝ × ℝ → W}
  {t₀ c : ℝ} {v : ℝ → ℝ}

omit [IsManifold I ∞ W] [TopologicalSpace W] [ChartedSpace H W] in
/-- The strip for `|t| < 5/2`. -/
theorem readStrip_of_lt {q : ℝ × ℝ} (hq : |q.1| < 5 / 2) :
    readStrip φ g t₀ c v q =
      Function.invFunOn φ univ (g (t₀ + c * q.1, v (t₀ + c * q.1) * clamp q.2)) +
        !₂[0, (q.2 - clamp q.2) / 4, 0] :=
  if_pos hq

/-- The preimage under `φ` of a point `φ y`. -/
theorem IsRead.invFunOn_apply (hr : IsRead I o φ g t₀ c v) (y : EuclideanSpace ℝ (Fin 3)) :
    Function.invFunOn φ univ (φ y) = y :=
  hr.injective.injOn.leftInvOn_invFunOn (mem_univ y)

/-- The strip is flat for `2 ≤ |t|`. -/
theorem IsRead.readStrip_flat (hr : IsRead I o φ g t₀ c v) {t : ℝ} (ht : 2 ≤ |t|) (s : ℝ) :
    readStrip φ g t₀ c v (t, s) = !₂[t, s / 4, 0] := by
  by_cases h : |t| < 5 / 2
  · rw [readStrip_of_lt h, hr.flat t ht (by linarith) _ (abs_clamp_le s), hr.invFunOn_apply]
    ext i
    fin_cases i <;> simp
    ring
  · exact if_neg h

/-- The centre line of the strip is the first axis. -/
theorem IsRead.readStrip_axis (hr : IsRead I o φ g t₀ c v) (t : ℝ) :
    readStrip φ g t₀ c v (t, 0) = !₂[t, 0, 0] := by
  by_cases h : |t| < 5 / 2
  · have h0 : clamp 0 = 0 := clamp_of_abs_le (by norm_num)
    rw [readStrip_of_lt h]
    simp only [h0, mul_zero, sub_zero, zero_div]
    rw [hr.core t (by linarith), hr.invFunOn_apply]
    ext i
    fin_cases i <;> simp
  · have h2 : readStrip φ g t₀ c v (t, 0) = !₂[t, (0 : ℝ) / 4, 0] := if_neg h
    rw [h2, zero_div]

/-- The image of the strip under `φ` is the narrowed rectangle over the window `|t| ≤ 9/4`. -/
theorem IsRead.apply_readStrip (hr : IsRead I o φ g t₀ c v) {t s : ℝ} (ht : |t| ≤ 9 / 4)
    (hs : |s| ≤ 1) : φ (readStrip φ g t₀ c v (t, s)) = g (t₀ + c * t, v (t₀ + c * t) * s) := by
  have h0 : clamp s = s := clamp_of_abs_le (by linarith)
  have hz : (!₂[0, (s - s) / 4, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    fin_cases i <;> simp
  rw [readStrip_of_lt (by simpa using lt_of_le_of_lt ht (by norm_num))]
  simp only [h0]
  rw [hz, add_zero]
  exact Function.invFunOn_eq
    (by simpa using hr.mem t (by linarith) s (by linarith))

/-- The change of parameters of the window. -/
theorem IsRead.contDiff_param (hr : IsRead I o φ g t₀ c v) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => ((t₀ + c * q.1, v (t₀ + c * q.1) * clamp q.2) : ℝ × ℝ) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    ((hr.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_fst))).mul
      (contDiff_clamp.comp contDiff_snd))

/-- The parameters of the window lie inside the parameter rectangle. -/
theorem IsRead.param_mem_nhds (hr : IsRead I o φ g t₀ c v) {t : ℝ} (ht : |t| < 3) {s : ℝ}
    (hs : |s| ≤ 2) :
    Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((t₀ + c * t, v (t₀ + c * t) * s) : ℝ × ℝ) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  obtain ⟨h3, h4⟩ := hr.width t ht.le
  have hc := hr.pos
  have h5 : |v (t₀ + c * t) * s| ≤ v (t₀ + c * t) * 2 := by
    rw [abs_mul, abs_of_pos h3]
    exact mul_le_mul_of_nonneg_left hs h3.le
  obtain ⟨h6, h7⟩ := abs_le.1 h5
  exact prod_mem_nhds (Icc_mem_nhds (by nlinarith [hr.left]) (by nlinarith [hr.right]))
    (Icc_mem_nhds (by linarith) (by linarith))

/-- The strip is smooth. -/
theorem IsRead.contDiff_readStrip (hr : IsRead I o φ g t₀ c v) :
    ContDiff ℝ ∞ (readStrip φ g t₀ c v) := by
  have hflat : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) :=
    (isStripOn_flat fun j : Fin 0 => j.elim0).contDiff
  have hcorr : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (!₂[0, (q.2 - clamp q.2) / 4, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ))
    · simpa using ((contDiff_snd.sub (contDiff_clamp.comp contDiff_snd)).div_const 4 :
        ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 - clamp q.2) / 4)
    · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ))
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : |q.1| < 5 / 2
  · have hopen : IsOpen {q : ℝ × ℝ | |q.1| < 5 / 2} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have hev : readStrip φ g t₀ c v =ᶠ[𝓝 q] fun q =>
        Function.invFunOn φ univ (g (t₀ + c * q.1, v (t₀ + c * q.1) * clamp q.2)) +
          !₂[0, (q.2 - clamp q.2) / 4, 0] := by
      filter_upwards [hopen.mem_nhds hq] with q' hq' using readStrip_of_lt hq'
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hq3 : |q.1| < 3 := by linarith
    have hgρ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞
        (g ∘ fun q : ℝ × ℝ => ((t₀ + c * q.1, v (t₀ + c * q.1) * clamp q.2) : ℝ × ℝ)) q :=
      (hr.contMDiffOn.contMDiffAt (hr.param_mem_nhds hq3 (abs_clamp_le q.2))).comp q
        hr.contDiff_param.contMDiff.contMDiffAt
    have hκ : ContMDiffAt I (𝓡 3) ∞ (Function.invFunOn φ univ)
        (g (t₀ + c * q.1, v (t₀ + c * q.1) * clamp q.2)) :=
      (CoreTube.contMDiffOn_invFunOn_of_preserves hr.contMDiff hr.injective
        hr.preserves).contMDiffAt
        ((CoreTube.isOpen_range_of_preserves hr.contMDiff hr.preserves).mem_nhds
          (hr.mem q.1 hq3.le _ (abs_clamp_le q.2)))
    exact (contMDiffAt_iff_contDiffAt.1 (hκ.comp q hgρ)).add hcorr.contDiffAt
  · have hq2 : 2 < |q.1| := by linarith [not_lt.1 hq]
    have hopen : IsOpen {q : ℝ × ℝ | 2 < |q.1|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
    have hev : readStrip φ g t₀ c v =ᶠ[𝓝 q] fun q => !₂[q.1, q.2 / 4, 0] := by
      filter_upwards [hopen.mem_nhds hq2] with q' hq'
      exact hr.readStrip_flat (le_of_lt hq') q'.2
    exact hflat.contDiffAt.congr_of_eventuallyEq hev

/-- The strip is immersed along its centre line. -/
theorem IsRead.injective_fderiv_readStrip (hr : IsRead I o φ g t₀ c v) {t : ℝ}
    (ht : |t| ≤ 3) : Function.Injective (fderiv ℝ (readStrip φ g t₀ c v) (t, 0)) := by
  by_cases h : |t| < 5 / 2
  · -- near the centre line the strip is the rectangle read through `φ`
    set aff : ℝ × ℝ → ℝ × ℝ := fun q => (t₀ + c * q.1, q.2) with haff
    set nar : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, v q.1 * q.2) with hnar
    set f : ℝ × ℝ → W := g ∘ (nar ∘ aff) with hf
    have haffc : ContDiff ℝ ∞ aff :=
      (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
    have hnarc : ContDiff ℝ ∞ nar :=
      contDiff_fst.prodMk ((hr.contDiff.comp contDiff_fst).mul contDiff_snd)
    have hopen : IsOpen {q : ℝ × ℝ | |q.1| < 5 / 2 ∧ |q.2| < 3 / 2} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    have hev : readStrip φ g t₀ c v =ᶠ[𝓝 ((t, 0) : ℝ × ℝ)] Function.invFunOn φ univ ∘ f := by
      filter_upwards [hopen.mem_nhds (show |t| < 5 / 2 ∧ |(0 : ℝ)| < 3 / 2 from
        ⟨h, by norm_num⟩)] with q hq
      have h0 : clamp q.2 = q.2 := clamp_of_abs_le hq.2.le
      rw [readStrip_of_lt hq.1, h0]
      have hz : (!₂[0, (q.2 - q.2) / 4, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
        ext i
        fin_cases i <;> simp
      rw [hz, add_zero]
      rfl
    rw [hev.fderiv_eq]
    have hp : (nar ∘ aff) ((t, 0) : ℝ × ℝ) = (t₀ + c * t, 0) := by
      simp [hnar, haff]
    have hnhds : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((nar ∘ aff) ((t, 0) : ℝ × ℝ)) := by
      have := hr.param_mem_nhds (lt_of_lt_of_le h (by norm_num)) (s := 0) (by norm_num)
      rwa [mul_zero, ← hp] at this
    have hgat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g ((nar ∘ aff) ((t, 0) : ℝ × ℝ)) :=
      hr.contMDiffOn.contMDiffAt hnhds
    have hfat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f ((t, 0) : ℝ × ℝ) :=
      hgat.comp _ (hnarc.comp haffc).contMDiff.contMDiffAt
    have hfmem : f ((t, 0) : ℝ × ℝ) ∈ range φ := by
      have := hr.mem t ht 0 (by norm_num)
      rw [mul_zero] at this
      rw [hf, Function.comp_apply, hp]
      exact this
    -- the differential of the change of parameters
    have hdaff : HasFDerivAt aff ((c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) ((t, 0) : ℝ × ℝ) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => t₀ + c * q.1)
          (c • ContinuousLinearMap.fst ℝ ℝ ℝ) ((t, 0) : ℝ × ℝ) :=
        (hasFDerivAt_fst.const_mul c).const_add t₀
      exact h1.prodMk hasFDerivAt_snd
    have hinjaff : Function.Injective (fderiv ℝ aff ((t, 0) : ℝ × ℝ)) := by
      rw [hdaff.fderiv]
      intro u u' hu
      have h1 := congrArg Prod.fst hu
      have h2 := congrArg Prod.snd hu
      simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
      exact Prod.ext (mul_left_cancel₀ hr.pos.ne' h1) h2
    have hinjnar : Function.Injective (fderiv ℝ nar (aff ((t, 0) : ℝ × ℝ))) :=
      injective_fderiv_narrow _ ((hr.contDiff.differentiable (by simp)).differentiableAt)
        (hr.width t ht).1.ne'
    have hinjρ : Function.Injective (fderiv ℝ (nar ∘ aff) ((t, 0) : ℝ × ℝ)) := by
      rw [fderiv_comp _ ((hnarc.differentiable (by simp)).differentiableAt)
        ((haffc.differentiable (by simp)).differentiableAt)]
      exact hinjnar.comp hinjaff
    have hmf : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f ((t, 0) : ℝ × ℝ)) := by
      have h1 := mfderiv_comp ((t, 0) : ℝ × ℝ) (hgat.mdifferentiableAt (by simp))
        ((hnarc.comp haffc).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
          : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (nar ∘ aff) ((t, 0) : ℝ × ℝ))
      rw [hf, h1, mfderiv_eq_fderiv, ← mfderivWithin_of_mem_nhds hnhds, hp]
      exact (hr.injective_mfderivWithin t ht).comp hinjρ
    rw [injective_iff_map_eq_zero]
    intro u hu
    exact (injective_iff_map_eq_zero _).1 hmf u
      (CoreTube.mfderiv_eq_zero_of_fderiv_invFunOn_comp hr.contMDiff hr.injective hr.preserves
        hfat hfmem hu)
  · have ht2 : 2 < |t| := by linarith [not_lt.1 h]
    have hopen : IsOpen {q : ℝ × ℝ | 2 < |q.1|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
    have hev : readStrip φ g t₀ c v =ᶠ[𝓝 ((t, 0) : ℝ × ℝ)] fun q => !₂[q.1, q.2 / 4, 0] := by
      filter_upwards [hopen.mem_nhds (show 2 < |t| from ht2)] with q' hq'
      exact hr.readStrip_flat (le_of_lt hq') q'.2
    rw [hev.fderiv_eq]
    exact (isStripOn_flat fun j : Fin 0 => j.elim0).injective_fderiv t (abs_le.1 ht) 0
      (by norm_num)

/-- **The strip read in the ball is a germ of a strip along the axis.** -/
theorem IsRead.isStripOn_readStrip (hr : IsRead I o φ g t₀ c v)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsStripOn 0 (readStrip φ g t₀ c v) ℓ := by
  have haxis : ∀ τ : ℝ, readStrip φ g t₀ c v (τ, 0) =
      τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := fun τ => by
    rw [hr.readStrip_axis]
    ext i
    fin_cases i <;> simp
  refine isStripOn_zero_of_axis ℓ hr.contDiff_readStrip (fun t s ht => hr.readStrip_flat ht s)
    haxis fun t ht => ?_
  have hd : DifferentiableAt ℝ (readStrip φ g t₀ c v) (t, 0) :=
    (hr.contDiff_readStrip.differentiable (by simp)) _
  refine ⟨fderiv ℝ (readStrip φ g t₀ c v) (t, 0) (0, 1), hd.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ))), fun hv => ?_⟩
  -- a derivative across the axis which points along the axis contradicts the immersion
  set x : ℝ := fderiv ℝ (readStrip φ g t₀ c v) (t, 0) (0, 1) 0 with hx
  have h1 : fderiv ℝ (readStrip φ g t₀ c v) (t, 0) (0, 1) =
      fderiv ℝ (readStrip φ g t₀ c v) (t, 0) (x, 0) := by
    have h2 : ((x, 0) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [h2, map_smul, fderiv_apply_of_axis hd haxis]
    ext i
    fin_cases i
    · simp [hx]
    · simpa using hv.1
    · simpa using hv.2
  have h3 := congrArg Prod.snd (hr.injective_fderiv_readStrip (abs_le.2 ht) h1)
  exact one_ne_zero h3

end Read

/-! ### Rectangles read through maps of the parameter rectangle -/

variable [T2Space W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- Rectangles which agree, on the parameter rectangle, with the rectangles of a relative framed
link parametrise the same relative framed link. -/
theorem isRelLinkParam_congr (h : IsRelLinkParam I N ξ b a) {α : Fin m → ℝ × ℝ → W}
    (hα : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, α j p = a j p) :
    IsRelLinkParam I N ξ b α :=
  isRelLinkParam_of_rectMaps h (ρ := fun _ => id) (fun _ => contDiff_id) (fun _ _ hp => hp)
    (fun _ => injOn_id _) (fun _ p _ => by
      rw [show fderiv ℝ (id : ℝ × ℝ → ℝ × ℝ) p = ContinuousLinearMap.id ℝ (ℝ × ℝ) from fderiv_id]
      exact Function.injective_id)
    (fun _ _ _ _ => rfl) hα

/-- The rectangles of a relative framed link, run through by a change of the lengthwise
parameter, parametrise a relative framed link. -/
theorem isRelLinkParam_lengthMap (h : IsRelLinkParam I N ξ b a) {η : ℝ} (hη : 0 < η)
    (hη' : 2 * η ≤ 1) :
    IsRelLinkParam I N ξ b fun j p => a j (lengthMap η p.1, p.2) := by
  have hg := contDiff_lengthMap η
  refine isRelLinkParam_of_rectMaps h (ρ := fun _ p => (lengthMap η p.1, p.2))
    (fun _ => (hg.comp contDiff_fst).prodMk contDiff_snd)
    (fun _ p hp => ⟨lengthMap_mem hη hη' hp.1, hp.2⟩) (fun _ p _ p' _ hpp => ?_)
    (fun _ p _ => ?_) (fun _ p _ hp' => ?_) fun _ _ _ => rfl
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hpp
    exact Prod.ext ((strictMono_lengthMap hη hη').injective h1) h2
  · have hd : HasFDerivAt (fun p : ℝ × ℝ => ((lengthMap η p.1, p.2) : ℝ × ℝ))
        ((deriv (lengthMap η) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => lengthMap η p.1)
          (deriv (lengthMap η) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        ((hg.differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_fst
      exact h1.prodMk hasFDerivAt_snd
    rw [hd.fderiv]
    intro v v' hv
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
    exact Prod.ext (mul_left_cancel₀ (deriv_lengthMap_pos hη hη' p.1).ne' h1) h2
  · rcases hp' with h0 | h1
    · exact Prod.ext (by simp [h0, lengthMap_zero]) rfl
    · exact Prod.ext (by simp [h1, lengthMap_one]) rfl

omit [T2Space W] [IsManifold I ∞ W] [TopologicalSpace W] [ChartedSpace H W] in
/-- A change of the lengthwise parameter does not change the subset swept out by the
rectangles. -/
theorem arcSet_lengthMap (a : Fin m → ℝ × ℝ → W) {η : ℝ} (hη : 0 < η) (hη' : 2 * η ≤ 1) :
    arcSet (fun j p => a j (lengthMap η p.1, p.2)) = arcSet a := by
  ext x
  constructor
  · rintro ⟨j, s, t, h0, h1, ht, rfl⟩
    obtain ⟨g0, g1⟩ := lengthMap_mem hη hη' ⟨h0, h1⟩
    exact ⟨j, lengthMap η s, t, g0, g1, ht, rfl⟩
  · rintro ⟨j, s, t, h0, h1, ht, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := exists_lengthMap_eq η ⟨h0, h1⟩
    exact ⟨j, σ, t, hσ.1, hσ.2, ht, rfl⟩

/-! ### A narrowed rectangle through a long flat ball -/

omit [T2Space W] [IsManifold I ∞ W] [TopologicalSpace W] [ChartedSpace H W] in
/-- Narrowed rectangles sweep out a subset of the rectangles. -/
theorem arcSet_narrowArc_subset (a : Fin m → ℝ × ℝ → W) {w : Fin m → ℝ → ℝ}
    (hw0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < w j s) (hw1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, w j s ≤ 1) :
    arcSet (narrowArc w a) ⊆ arcSet a := by
  rintro x ⟨j, s, t, h0, h1, ht, rfl⟩
  refine ⟨j, s, w j s * t, h0, h1, ?_, rfl⟩
  rw [abs_mul, abs_of_pos (hw0 j s ⟨h0, h1⟩)]
  exact (mul_le_of_le_one_right (hw0 j s ⟨h0, h1⟩).le ht).trans (hw1 j s ⟨h0, h1⟩)

/-- **A narrowed rectangle runs through a long flat ball as the flat strip.**  Let `φ` be an
oriented coordinate ball whose plane `z = 0` is the part of width `12 ε` of the rectangle `a j₀`
over the window `[t₀ - 3c, t₀ + 3c]`, run through affinely, and which the link meets in the image
of this plane only.  If the rectangles are narrowed by width functions of which the one of
`a j₀` is `ε` on the window, the narrowed rectangle `j₀` runs through the ball as the flat
strip. -/
theorem isArcWide_narrowArc {o : Manifold.Orientation I W} (h : IsRelLinkParam I N ξ b a)
    (j₀ : Fin m) {t₀ c : ℝ} (hc : 0 < c) (h0 : 0 < t₀ - 3 * c) (h1 : t₀ + 3 * c < 1) {ε : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hε : 0 < ε) (hε' : 12 * ε ≤ 1)
    (hφ : IsOrientedBall o φ) (hφN : φ '' standardBall ⊆ interior N)
    (hflat : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3,
      φ !₂[t, y, 0] = a j₀ (t₀ + c * t, 4 * ε * y))
    (hplane : ∀ x ∈ standardBall, φ x ∈ bandSet b ∪ arcSet a → x 2 = 0) {w : Fin m → ℝ → ℝ}
    (hw : ∀ j, ContDiff ℝ ∞ (w j)) (hw0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < w j s)
    (hw1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, w j s ≤ 1) (hwe : ∀ j, w j 0 = 1 ∧ w j 1 = 1)
    (hwε : ∀ s ∈ Icc (t₀ - 3 * c) (t₀ + 3 * c), w j₀ s = ε) :
    IsArcWide I o N ξ b (narrowArc w a) φ j₀ t₀ c 1 := by
  have hwin : ∀ t ∈ Icc (-3 : ℝ) 3, t₀ + c * t ∈ Icc (t₀ - 3 * c) (t₀ + 3 * c) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hstrip : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      narrowArc w a j₀ (t₀ + c * t, 1 * s) = φ !₂[t, s / 4, 0] := by
    intro t ht s hs
    rw [one_mul, narrowArc_apply, hwε _ (hwin t ht),
      hflat t ht (s / 4) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    congr 2
    ring
  refine ⟨?_, hφ, hφN, hc.ne', abs_one, fun t ht s hs => ?_, ?_⟩
  · have h2 := h.narrow one_pos le_rfl hw hw0 hw1 hwe
    rwa [thinBand_one] at h2
  · exact ⟨by linarith [(hwin t ht).1], by linarith [(hwin t ht).2], hstrip t ht s hs⟩
  · ext x
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      have hL : φ y ∈ bandSet b ∪ arcSet a :=
        hx.imp id fun hx' => arcSet_narrowArc_subset a hw0 hw1 hx'
      have hy2 := hplane y hy hL
      have hy0 := abs_le.1 (hy 0)
      have hy1 := abs_le.1 (hy 1)
      have hyeq : y = !₂[y 0, y 1, 0] := by
        ext i
        fin_cases i <;> simp [hy2]
      have hφy : φ y = a j₀ (t₀ + c * y 0, 4 * ε * y 1) := by
        conv_lhs => rw [hyeq]
        exact hflat _ hy0 _ hy1
      have hσ := hwin _ hy0
      have hp : ((t₀ + c * y 0, 4 * ε * y 1) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, by nlinarith [hy1.1], by nlinarith [hy1.2]⟩
      rcases hx with ⟨i, τ, s, hs, hb⟩ | ⟨j, σ, s, hσ0, hσ1, hs, ha⟩
      · exact absurd (hb.trans hφy) (h.2.2.2.2.2.1 i j₀ τ s hs _ hp)
      · rw [narrowArc_apply] at ha
        have hws : |w j σ * s| ≤ 1 := by
          rw [abs_mul, abs_of_pos (hw0 j σ ⟨hσ0, hσ1⟩)]
          exact (mul_le_of_le_one_right (hw0 j σ ⟨hσ0, hσ1⟩).le hs).trans (hw1 j σ ⟨hσ0, hσ1⟩)
        obtain ⟨rfl, hpp⟩ := h.2.2.2.2.1 j j₀ (σ, w j σ * s) ⟨⟨hσ0, hσ1⟩, abs_le.1 hws⟩ _ hp
          (ha.trans hφy)
        obtain ⟨e1, e2⟩ := Prod.mk.inj hpp
        rw [e1, hwε _ hσ] at e2
        have e3 : y 1 = s / 4 := by
          have : ε * s = ε * (4 * y 1) := by rw [e2]; ring
          have := mul_left_cancel₀ hε.ne' this
          linarith
        refine ⟨_, ⟨(y 0, s), ⟨hy0, abs_le.1 hs⟩, rfl⟩, ?_⟩
        conv_rhs => rw [hyeq, e3]
    · rintro ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      refine ⟨Or.inr ⟨j₀, t₀ + c * t, s, by linarith [(hwin t ht).1], by linarith [(hwin t ht).2],
        abs_le.2 hs, ?_⟩, _, StripSurgery.flat_mem_standardBall (abs_le.2 ht) (abs_le.2 hs), rfl⟩
      have := hstrip t ht s hs
      rwa [one_mul] at this

end Skein.ArcUnit
