import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionModel
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Straightening

/-!
# Squeezing an inserted zigzag

Around a regular level the horizontal positions are pushed to their targets, so that the strands
in the band become vertical; the chosen strand keeps a multiple `ε` of a slope in its height, and
the zigzag is put on it. The pushed curves are Morse for all parameters, and the zigzag is an
allowed height in a window of each of them, as long as some slope is left.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff ComplexConjugate

namespace Canon.Kontsevich

variable {n : ℕ}

/-- The blend is `1` up to `1/2`. -/
lemma zigzagBlend_eq_one {x : ℝ} (hx : |x| ≤ 1 / 2) : zigzagBlend x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs x, abs_nonneg x])

/-- The blend is `0` from `1` on. -/
lemma zigzagBlend_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : zigzagBlend x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])

/-- The blend is smooth. -/
lemma contDiff_zigzagBlend : ContDiff ℝ ∞ zigzagBlend :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The curve with given horizontal position and height. -/
def placed (z : ℝ → ℂ) (h : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(z s).re, (z s).im, h s]

/-- The horizontal position of a placed curve. -/
@[simp] lemma horizontal_placed (z : ℝ → ℂ) (h : ℝ → ℝ) (s : ℝ) :
    horizontal (placed z h s) = z s := by
  apply Complex.ext <;> simp [horizontal, placed]

/-- The height of a placed curve. -/
@[simp] lemma height_placed (z : ℝ → ℂ) (h : ℝ → ℝ) (s : ℝ) : height (placed z h s) = h s := by
  simp [height, placed]

/-- A placed curve is smooth. -/
lemma contDiff_placed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E → ℂ} {h : E → ℝ}
    (hz : ContDiff ℝ ∞ z) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun x => (!₂[(z x).re, (z x).im, h x] : EuclideanSpace ℝ (Fin 3)) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact Complex.reCLM.contDiff.comp hz
  · exact Complex.imCLM.contDiff.comp hz
  · simpa using hh

/-- The data of an insertion: a straightening, the sign of the slope of the strand, the width
`δ` of the zigzag and the slope `v` that the strand keeps. -/
structure InsertionData (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) where
  /-- The parameter of the insertion. -/
  s₀ : ℝ
  /-- The radius of the strand. -/
  ρ : ℝ
  /-- The half-width of the straightened band. -/
  η : ℝ
  /-- The separation of the targets. -/
  sep : ℝ
  /-- The targets. -/
  T : Fin n → ℝ → ℂ
  /-- The indicator of the strand. -/
  P : Fin n → ℝ → ℝ
  /-- The sign of the slope of the height. -/
  σ : ℝ
  /-- The width of the zigzag. -/
  δ : ℝ
  /-- The slope that the strand keeps. -/
  v : ℂ
  straight : IsStraightening γ i s₀ ρ η sep T P
  morse : IsMorseCurves γ
  sign : σ = 1 ∨ σ = -1
  slope : ∀ s, |s - s₀| ≤ ρ → 0 < σ * deriv (height ∘ γ i) s
  turn : ∀ s, |s - s₀| ≤ ρ → 0 < σ * (conj v * deriv (horizontal ∘ γ i) s).re
  v_ne : v ≠ 0
  small : 0 < δ ∧ 10 * δ ≤ η ∧ ‖v‖ * (4 * δ) < sep
  ends : 4 * δ < |height (γ i (s₀ - ρ)) - height (γ i s₀)| ∧
    4 * δ < |height (γ i (s₀ + ρ)) - height (γ i s₀)|
  mem : 0 < s₀ - ρ ∧ s₀ + ρ < 1

namespace InsertionData

variable {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} (D : InsertionData γ i)

/-- The height above the level of the insertion. -/
def offset (c : Fin n) (s : ℝ) : ℝ := height (γ c s) - height (γ i D.s₀)

/-- The slope left on the strand, cut off outside the band. -/
def tilt (c : Fin n) (s : ℝ) : ℂ :=
  ((D.P c s * zigzagBlend (D.offset c s / (4 * D.δ)) * D.offset c s : ℝ) : ℂ) * D.v

/-- How far a point is pushed. -/
def weight (c : Fin n) (s : ℝ) : ℝ := zigzagBlend (D.offset c s / D.η)

/-- The pushed horizontal position. -/
def pushPos (u ε : ℝ) (c : Fin n) (s : ℝ) : ℂ :=
  horizontal (γ c s) + ((u * D.weight c s : ℝ) : ℂ) *
    (D.T c s + (ε : ℂ) * D.tilt c s - horizontal (γ c s))

/-- The pushed curves. -/
def push (u ε : ℝ) (c : Fin n) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  placed (D.pushPos u ε c) (height ∘ γ c)

/-- The height with the zigzag put in. -/
def newHeight (s : ℝ) : ℝ :=
  height (γ i s) + D.P i s * (D.σ * D.δ * zigzag (D.σ * D.offset i s / D.δ) - D.offset i s)

/-- The heights are unchanged. -/
@[simp] lemma height_push (u ε : ℝ) (c : Fin n) (s : ℝ) :
    height (D.push u ε c s) = height (γ c s) := by simp [push]

/-- The height function is unchanged. -/
lemma height_comp_push (u ε : ℝ) (c : Fin n) : height ∘ D.push u ε c = height ∘ γ c :=
  funext fun s => D.height_push u ε c s

/-- The horizontal positions are the pushed ones. -/
@[simp] lemma horizontal_push (u ε : ℝ) (c : Fin n) (s : ℝ) :
    horizontal (D.push u ε c s) = D.pushPos u ε c s := by simp [push]

include D in
lemma contDiff_height_comp (c : Fin n) : ContDiff ℝ ∞ (height ∘ γ c) :=
  contDiff_euclidean.1 (D.morse.smooth c) 2

include D in
lemma contDiff_horizontal (c : Fin n) : ContDiff ℝ ∞ (fun s => horizontal (γ c s)) := by
  have := horizontalCLM.contDiff.comp (D.morse.smooth c)
  rwa [show horizontalCLM ∘ γ c = fun s => horizontal (γ c s) from
    funext fun s => horizontalCLM_apply _] at this

lemma contDiff_offset (c : Fin n) : ContDiff ℝ ∞ (D.offset c) :=
  (D.contDiff_height_comp c).sub contDiff_const

lemma periodic_offset (c : Fin n) : Periodic (D.offset c) 1 := fun s => by
  simp [offset, D.morse.periodic c s]

lemma eta_pos : 0 < D.η := D.straight.pos.2.1

lemma delta_pos : 0 < D.δ := D.small.1

lemma contDiff_tilt (c : Fin n) : ContDiff ℝ ∞ (D.tilt c) :=
  (Complex.ofRealCLM.contDiff.comp ((((D.straight.smooth c).2).mul
    (contDiff_zigzagBlend.comp ((D.contDiff_offset c).div_const _))).mul
      (D.contDiff_offset c))).mul contDiff_const

/-- The pushed position is smooth in both parameters. -/
lemma contDiff_pushPos (ε : ℝ) (c : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => D.pushPos p.1 ε c p.2 := by
  have hz := (D.contDiff_horizontal c).comp (contDiff_snd (E := ℝ) (F := ℝ))
  have hw : ContDiff ℝ ∞ (D.weight c) :=
    contDiff_zigzagBlend.comp ((D.contDiff_offset c).div_const _)
  exact hz.add ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (hw.comp contDiff_snd))).mul
    ((((D.straight.smooth c).1.comp contDiff_snd).add
      (contDiff_const.mul ((D.contDiff_tilt c).comp contDiff_snd))).sub hz))

/-- The pushed curves are closed. -/
lemma periodic_push (u ε : ℝ) (c : Fin n) : Periodic (D.push u ε c) 1 := fun s => by
  simp [push, placed, pushPos, weight, tilt, D.periodic_offset c s, D.morse.periodic c s,
    (D.straight.periodic c).1 s, (D.straight.periodic c).2 s]

/-- Away from the band nothing is pushed. -/
lemma weight_eq_zero {c : Fin n} {s : ℝ} (h : D.η ≤ |D.offset c s|) : D.weight c s = 0 :=
  zigzagBlend_eq_zero (by rw [abs_div, abs_of_pos D.eta_pos, one_le_div D.eta_pos]; exact h)

/-- In the inner half of the band everything is pushed all the way. -/
lemma weight_eq_one {c : Fin n} {s : ℝ} (h : |D.offset c s| ≤ D.η / 2) : D.weight c s = 1 :=
  zigzagBlend_eq_one (by
    rw [abs_div, abs_of_pos D.eta_pos, div_le_iff₀ D.eta_pos]; linarith)

/-- The weight lies between `0` and `1`. -/
lemma weight_mem (c : Fin n) (s : ℝ) : D.weight c s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The tilt is smaller than the separation. -/
lemma norm_tilt_lt {c : Fin n} {s : ℝ} (h : |D.offset c s| ≤ D.η) : ‖D.tilt c s‖ < D.sep := by
  by_cases hx : 4 * D.δ ≤ |D.offset c s|
  · have : zigzagBlend (D.offset c s / (4 * D.δ)) = 0 := zigzagBlend_eq_zero (by
      rw [abs_div, abs_of_pos (by linarith [D.delta_pos] : (0 : ℝ) < 4 * D.δ),
        one_le_div (by linarith [D.delta_pos])]
      exact hx)
    simp [tilt, this, D.straight.pos.2.2]
  · have hP : |D.P c s| ≤ 1 := by
      rcases D.straight.ind c s h with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]
    have hB : |zigzagBlend (D.offset c s / (4 * D.δ))| ≤ 1 := abs_le.2
      ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (Real.smoothTransition.nonneg _),
        Real.smoothTransition.le_one _⟩
    simp only [tilt, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |D.P c s| * |zigzagBlend (D.offset c s / (4 * D.δ))| * |D.offset c s| * ‖D.v‖
        ≤ 1 * 1 * |D.offset c s| * ‖D.v‖ := by gcongr
      _ ≤ ‖D.v‖ * (4 * D.δ) := by nlinarith [norm_nonneg D.v]
      _ < D.sep := D.small.2.2

/-- In the band a pushed position stays within the separation of its target or of its origin. -/
lemma norm_pushPos_sub_lt {u ε : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hε : ε ∈ Icc (0 : ℝ) 1) {c : Fin n}
    {s : ℝ} (h : |D.offset c s| ≤ D.η) : ‖D.pushPos u ε c s - D.T c s‖ < D.sep := by
  set w := u * D.weight c s
  have hw : w ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hu.1 (D.weight_mem c s).1, mul_le_one₀ hu.2 (D.weight_mem c s).1
        (D.weight_mem c s).2⟩
  have key : D.pushPos u ε c s - D.T c s =
      (1 - w) • (horizontal (γ c s) - D.T c s) + w • ((ε : ℂ) * D.tilt c s) := by
    simp only [pushPos, Complex.real_smul, w]; push_cast; ring
  rw [key, ← mem_ball_zero_iff]
  refine convex_ball (0 : ℂ) D.sep ?_ ?_ (sub_nonneg.2 hw.2) hw.1 (by ring)
  · rw [mem_ball_zero_iff]; exact D.straight.close c s h
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hε.2).trans_lt (D.norm_tilt_lt h)

/-- The pushed curves are the curves of a Morse link. -/
theorem isMorseCurves_push {u ε : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hε : ε ∈ Icc (0 : ℝ) 1) :
    IsMorseCurves (D.push u ε) := by
  have hsm : ∀ c, ContDiff ℝ ∞ (D.push u ε c) := fun c =>
    contDiff_placed ((D.contDiff_pushPos ε c).comp (contDiff_const.prodMk contDiff_id))
      (D.contDiff_height_comp c)
  refine ⟨⟨hsm, D.periodic_push u ε, fun c s h0 => ?_, fun c c' s s' he => ?_⟩, fun c s => ?_⟩
  · have hd := ((hsm c).differentiable (by simp) s).hasDerivAt
    rw [h0] at hd
    by_cases hb : |D.offset c s| ≤ D.η
    · refine D.straight.slope c s hb ?_
      rw [← D.height_comp_push u ε c]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
          hd).deriv.trans
        (map_zero _)
    · have he : D.push u ε c =ᶠ[𝓝 s] γ c := by
        filter_upwards [((D.contDiff_offset c).continuous.abs.continuousAt).eventually
          (lt_mem_nhds (not_le.1 hb))] with y hy
        ext j
        fin_cases j <;>
          simp [push, placed, pushPos, D.weight_eq_zero hy.le, horizontal, height]
      exact D.morse.deriv_ne_zero c s (he.deriv_eq ▸ h0)
  · have eh : height (γ c s) = height (γ c' s') := by
      simpa using congrArg height he
    have ez : D.pushPos u ε c s = D.pushPos u ε c' s' := by
      simpa using congrArg horizontal he
    by_cases hb : |D.offset c s| ≤ D.η
    · have hb' : |D.offset c' s'| ≤ D.η := by simpa [offset, eh] using hb
      refine D.straight.apart c s c' s' hb hb' eh ?_
      have h1 := D.norm_pushPos_sub_lt hu hε hb
      have h2 := D.norm_pushPos_sub_lt hu hε hb'
      rw [← ez] at h2
      have h3 := norm_sub_le_norm_sub_add_norm_sub (D.T c s) (D.pushPos u ε c s) (D.T c' s')
      rw [← norm_neg (D.pushPos u ε c s - D.T c s), neg_sub] at h1
      linarith [D.straight.pos.2.2]
    · have hw : D.weight c s = 0 := D.weight_eq_zero (not_le.1 hb).le
      have hw' : D.weight c' s' = 0 := D.weight_eq_zero (by
        simpa [offset, eh] using (not_le.1 hb).le)
      refine D.morse.eq_imp c c' s s' ?_
      simp only [pushPos, hw, hw', mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
        horizontal, Complex.mk.injEq] at ez
      simp only [height] at eh
      ext j; fin_cases j
      exacts [ez.1, ez.2, eh]
  · rw [D.height_comp_push]
    exact D.morse.morse c s

/-- On the strand, within a multiple `k δ` of its level, the parameters form an interval. -/
lemma exists_interval {k : ℝ} (hk : k ∈ Ioc (0 : ℝ) 4) :
    ∃ a b, D.s₀ - D.ρ < a ∧ a < D.s₀ ∧ D.s₀ < b ∧ b < D.s₀ + D.ρ ∧
      (∀ s, |s - D.s₀| ≤ D.ρ → (|D.offset i s| ≤ k * D.δ ↔ s ∈ Icc a b) ∧
        (|D.offset i s| < k * D.δ ↔ s ∈ Ioo a b)) ∧
      D.σ * D.offset i a = -(k * D.δ) ∧ D.σ * D.offset i b = k * D.δ := by
  set F := fun s => D.σ * D.offset i s with hF
  have hρ : 0 < D.ρ := D.straight.pos.1
  have hkδ : 0 < k * D.δ ∧ k * D.δ ≤ 4 * D.δ :=
    ⟨mul_pos hk.1 D.delta_pos, mul_le_mul_of_nonneg_right hk.2 D.delta_pos.le⟩
  have hd : ∀ s, HasDerivAt F (D.σ * deriv (height ∘ γ i) s) s := fun s =>
    ((((D.contDiff_height_comp i).differentiable (by simp) s).hasDerivAt).sub_const _).const_mul _
  have hc : Continuous F := continuous_const.mul (D.contDiff_offset i).continuous
  have hmono : StrictMonoOn F (Icc (D.s₀ - D.ρ) (D.s₀ + D.ρ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun s hs => by
      rw [interior_Icc] at hs
      rw [(hd s).deriv]
      exact D.slope s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have h0 : F D.s₀ = 0 := by simp [F, offset]
  have habs : ∀ s, |F s| = |D.offset i s| := fun s => by
    rcases D.sign with h | h <;> simp [F, h]
  have hL : F (D.s₀ - D.ρ) < -(k * D.δ) := by
    have h1 := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (sub_lt_self D.s₀ hρ)
    have h2 := (habs (D.s₀ - D.ρ)).trans rfl
    rw [abs_of_neg (h0 ▸ h1)] at h2
    have := D.ends.1
    simp only [offset] at h2
    linarith
  have hR : k * D.δ < F (D.s₀ + D.ρ) := by
    have h1 := hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (lt_add_of_pos_right D.s₀ hρ)
    have h2 := (habs (D.s₀ + D.ρ)).trans rfl
    rw [abs_of_pos (h0 ▸ h1)] at h2
    have := D.ends.2
    simp only [offset] at h2
    linarith
  obtain ⟨a, ha, hFa⟩ := intermediate_value_Ioo (sub_le_self D.s₀ hρ.le) hc.continuousOn
    (show -(k * D.δ) ∈ Ioo (F (D.s₀ - D.ρ)) (F D.s₀) from ⟨hL, by rw [h0]; linarith⟩)
  obtain ⟨b, hb, hFb⟩ := intermediate_value_Ioo (le_add_of_nonneg_right hρ.le) hc.continuousOn
    (show k * D.δ ∈ Ioo (F D.s₀) (F (D.s₀ + D.ρ)) from ⟨by rw [h0]; linarith, hR⟩)
  have ma : a ∈ Icc (D.s₀ - D.ρ) (D.s₀ + D.ρ) := ⟨ha.1.le, by linarith [ha.2]⟩
  have mb : b ∈ Icc (D.s₀ - D.ρ) (D.s₀ + D.ρ) := ⟨by linarith [hb.1], hb.2.le⟩
  refine ⟨a, b, ha.1, ha.2, hb.1, hb.2, fun s hs => ?_, hFa, hFb⟩
  have ms : s ∈ Icc (D.s₀ - D.ρ) (D.s₀ + D.ρ) :=
    ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
  rw [← habs, abs_le, abs_lt]
  exact ⟨and_congr (by rw [← hFa]; exact hmono.le_iff_le ma ms)
    (by rw [← hFb]; exact hmono.le_iff_le ms mb),
    and_congr (by rw [← hFa]; exact hmono.lt_iff_lt ma ms)
      (by rw [← hFb]; exact hmono.lt_iff_lt ms mb)⟩

/-- Near a point of the strand within `2 δ` of its level the pushed position is explicit. -/
lemma pushPos_eq_strand (u ε : ℝ) {s : ℝ} (hs : |s - D.s₀| < D.ρ)
    (hx : |D.offset i s| < 2 * D.δ) :
    D.pushPos u ε i =ᶠ[𝓝 s] fun y => ((1 - u : ℝ) : ℂ) * horizontal (γ i y) +
      (u : ℂ) * (horizontal (γ i D.s₀) + ((ε * D.offset i y : ℝ) : ℂ) * D.v) := by
  have hρ : ∀ᶠ y in 𝓝 s, |y - D.s₀| < D.ρ :=
    ((continuous_id.sub continuous_const).abs.continuousAt).eventually (gt_mem_nhds hs)
  have hxe : ∀ᶠ y in 𝓝 s, |D.offset i y| < 2 * D.δ :=
    ((D.contDiff_offset i).continuous.abs.continuousAt).eventually (gt_mem_nhds hx)
  filter_upwards [hρ, hxe] with y hy hy'
  have hη : |D.offset i y| ≤ D.η := by linarith [D.small.2.1, D.delta_pos]
  have hP : D.P i y = 1 := D.straight.strand y hy.le hη
  have hT : D.T i y = horizontal (γ i D.s₀) := by
    rcases D.straight.ind i y hη with ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [hP] at h; exact absurd h one_ne_zero
  have hB : zigzagBlend (D.offset i y / (4 * D.δ)) = 1 := zigzagBlend_eq_one (by
    have h4 : (0 : ℝ) < 4 * D.δ := by linarith [D.delta_pos]
    rw [abs_div, abs_of_pos h4, div_le_iff₀ h4]; linarith)
  have hW : D.weight i y = 1 := D.weight_eq_one (by linarith [D.small.2.1, D.delta_pos])
  simp only [pushPos, tilt, hT, hP, hB, hW]
  push_cast; ring

/-- The zigzag is an allowed height in a window of every pushed family that keeps some slope, and
it has exactly two critical points there, both non-degenerate. -/
theorem exists_window {u ε : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hslope : u < 1 ∨ 0 < ε) {a b : ℝ} (ha : D.s₀ - D.ρ < a) (hab : a < D.s₀) (hb : D.s₀ < b)
    (hb' : b < D.s₀ + D.ρ)
    (hchar : ∀ s, |s - D.s₀| ≤ D.ρ → (|D.offset i s| ≤ D.δ ↔ s ∈ Icc a b)) :
    IsWindow (D.push u ε) i a b
      (Icc (height (γ i D.s₀) - D.δ) (height (γ i D.s₀) + D.δ)) := by
  have hnear : ∀ s ∈ Icc a b, |s - D.s₀| < D.ρ ∧ |D.offset i s| ≤ D.δ := fun s hs => by
    have h : |s - D.s₀| < D.ρ := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨h, (hchar s h.le).2 hs⟩
  have hder : ∀ s ∈ Icc a b, HasDerivAt (D.pushPos u ε i)
      (((1 - u : ℝ) : ℂ) * deriv (horizontal ∘ γ i) s +
        (u : ℂ) * (((ε * deriv (height ∘ γ i) s : ℝ) : ℂ) * D.v)) s := fun s hs => by
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (D.pushPos_eq_strand u ε (hnear s hs).1 ((hnear s hs).2.trans_lt (by linarith [D.delta_pos])))
    refine (((D.contDiff_horizontal i).differentiable (by simp) s).hasDerivAt.const_mul _).fun_add
      ((HasDerivAt.const_add _ ?_).const_mul _)
    exact (((((D.contDiff_height_comp i).differentiable (by simp) s).hasDerivAt).sub_const _
      |>.const_mul ε).ofReal_comp).mul_const D.v
  have hpos : ∀ s ∈ Icc a b, 0 < D.σ * (conj D.v * deriv (D.pushPos u ε i) s).re := fun s hs => by
    have h1 := D.turn s (hnear s hs).1.le
    have h2 := D.slope s (hnear s hs).1.le
    have h3 : 0 < Complex.normSq D.v := Complex.normSq_pos.2 D.v_ne
    rw [(hder s hs).deriv]
    have key : D.σ * (conj D.v * (((1 - u : ℝ) : ℂ) * deriv (horizontal ∘ γ i) s +
        (u : ℂ) * (((ε * deriv (height ∘ γ i) s : ℝ) : ℂ) * D.v))).re =
        (1 - u) * (D.σ * (conj D.v * deriv (horizontal ∘ γ i) s).re) +
          u * ε * (D.σ * deriv (height ∘ γ i) s) * Complex.normSq D.v := by
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [key]
    rcases hslope with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) h1)
        (mul_nonneg (mul_nonneg (mul_nonneg hu.1 hε.1) h2.le) h3.le)
    · rcases eq_or_lt_of_le hu.2 with rfl | hu'
      · simpa using mul_pos (mul_pos h h2) h3
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hu') h1)
          (mul_nonneg (mul_nonneg (mul_nonneg hu.1 hε.1) h2.le) h3.le)
  refine ⟨hab.trans hb, by linarith [D.mem.1, D.mem.2], convex_Icc _ _, fun s hs => ?_,
    fun s hs h0 => ?_, fun j t s hs he hJ => ?_⟩
  · have h := abs_le.1 (hnear s hs).2
    simp only [offset] at h
    rw [D.height_push]
    exact ⟨by linarith, by linarith⟩
  · have := hpos s hs
    rw [show horizontal ∘ D.push u ε i = D.pushPos u ε i from
      funext fun y => D.horizontal_push u ε i y] at h0
    rw [h0] at this
    simp at this
  · rw [D.height_push] at hJ
    rw [D.horizontal_push, D.horizontal_push] at he
    have hbs : |D.offset i s| ≤ D.η := by linarith [(hnear s hs).2, D.small.2.1, D.delta_pos]
    have hjt : |D.offset j t| ≤ D.δ := by
      rw [offset, abs_le]; exact ⟨by linarith [hJ.1], by linarith [hJ.2]⟩
    have hbt : |D.offset j t| ≤ D.η := by linarith [D.small.2.1, D.delta_pos]
    have hPs : D.P i s = 1 := D.straight.strand s (hnear s hs).1.le hbs
    have hTs : D.T i s = horizontal (γ i D.s₀) := by
      rcases D.straight.ind i s hbs with ⟨-, h, -⟩ | ⟨h, -⟩
      · exact h
      · rw [hPs] at h; exact absurd h one_ne_zero
    obtain ⟨-, -, rfl, k, hk⟩ := (D.straight.ind j t hbt).resolve_right fun h' => by
      have hfar := h'.2
      have h1 := D.norm_pushPos_sub_lt hu hε hbt
      have h2 := D.norm_pushPos_sub_lt hu hε hbs
      rw [he, hTs] at *
      have h3 := norm_sub_le_norm_sub_add_norm_sub (D.T j t) (D.pushPos u ε i s)
        (horizontal (γ i D.s₀))
      rw [← norm_neg (D.pushPos u ε i s - D.T j t), neg_sub] at h1
      linarith [D.straight.pos.2.2]
    refine ⟨rfl, -k, ?_⟩
    have hper : D.pushPos u ε j (t + k) = D.pushPos u ε j t := by
      rw [← D.horizontal_push u ε, ← D.horizontal_push u ε,
        show t + (k : ℝ) = t + (k : ℝ) * 1 by rw [mul_one], (D.periodic_push u ε j).int_mul k t]
    have htk : t + k ∈ Icc a b := (hchar _ hk.le).1 (by
      rwa [show t + (k : ℝ) = t + (k : ℝ) * 1 by rw [mul_one],
        (D.periodic_offset j).int_mul k t])
    have hmono : StrictMonoOn (fun y => D.σ * (conj D.v * D.pushPos u ε j y).re) (Icc a b) := by
      have hd : ∀ y ∈ Icc a b, HasDerivAt (fun y => D.σ * (conj D.v * D.pushPos u ε j y).re)
          (D.σ * (conj D.v * deriv (D.pushPos u ε j) y).re) y := fun y hy => by
        rw [(hder y hy).deriv]
        exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
          ((hder y hy).const_mul (conj D.v))).const_mul D.σ
      refine strictMonoOn_of_deriv_pos (convex_Icc a b)
        (fun y hy => (hd y hy).continuousAt.continuousWithinAt) fun y hy => ?_
      rw [(hd y (interior_subset hy)).deriv]
      exact hpos y (interior_subset hy)
    have := hmono.injOn htk hs (show D.σ * (conj D.v * D.pushPos u ε j (t + k)).re =
      D.σ * (conj D.v * D.pushPos u ε j s).re by rw [hper, he])
    push_cast; linarith

/-- Near a point of the strand in the band the new height is the zigzag in the old one. -/
lemma newHeight_eq_strand {s : ℝ} (hs : |s - D.s₀| < D.ρ) (hx : |D.offset i s| < D.η) :
    D.newHeight =ᶠ[𝓝 s] fun y => height (γ i D.s₀) +
      D.σ * D.δ * zigzag (D.σ * D.offset i y / D.δ) := by
  have hρ : ∀ᶠ y in 𝓝 s, |y - D.s₀| < D.ρ :=
    ((continuous_id.sub continuous_const).abs.continuousAt).eventually (gt_mem_nhds hs)
  have hxe : ∀ᶠ y in 𝓝 s, |D.offset i y| < D.η :=
    ((D.contDiff_offset i).continuous.abs.continuousAt).eventually (gt_mem_nhds hx)
  filter_upwards [hρ, hxe] with y hy hy'
  simp only [newHeight, D.straight.strand y hy.le hy'.le, offset]
  ring

/-- Away from the strand within `δ` of its level the height is unchanged. -/
lemma newHeight_eq_self {s : ℝ} (h : D.δ ≤ |D.offset i s| ∨ D.P i s = 0) :
    D.newHeight s = height (γ i s) := by
  rcases h with h | h
  · have hσ : D.σ * D.σ = 1 := by rcases D.sign with e | e <;> simp [e]
    have habs : |D.σ * D.offset i s / D.δ| = |D.offset i s| / D.δ := by
      rcases D.sign with e | e <;> simp [e, abs_div, abs_of_pos D.delta_pos]
    rw [newHeight, zigzag_eq_self (by rw [habs, one_le_div D.delta_pos]; exact h),
      show D.σ * D.δ * (D.σ * D.offset i s / D.δ) = D.σ * D.σ * D.offset i s by
        field_simp [D.delta_pos.ne'], hσ]
    ring
  · simp [newHeight, h]

/-- The new height is smooth and periodic. -/
lemma contDiff_newHeight : ContDiff ℝ ∞ D.newHeight ∧ Periodic D.newHeight 1 :=
  ⟨(D.contDiff_height_comp i).add ((D.straight.smooth i).2.mul
    ((contDiff_const.mul (contDiff_zigzag.comp
      ((contDiff_const.mul (D.contDiff_offset i)).div_const _))).sub (D.contDiff_offset i))),
    fun s => by
      simp [newHeight, D.periodic_offset i s, D.morse.periodic i s, (D.straight.periodic i).2 s]⟩

end InsertionData

end Canon.Kontsevich
