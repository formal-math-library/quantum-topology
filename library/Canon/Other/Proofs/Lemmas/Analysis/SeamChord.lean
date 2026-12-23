import Canon.Other.Proofs.Lemmas.Analysis.SeamNormalForm

/-!
# Moving the points of a seam along itself

An increasing diffeomorphism of the interval `(-1, 1)` extends to a diffeomorphism of the open disc
which is the identity on the circle and moves every point along its horizontal chord.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

open Classical in
/-- A map of the interval as a map of the closed interval fixing its ends, extended by the
identity. -/
def intervalExtend (χ : ℝ → ℝ) (x : ℝ) : ℝ := if x ∈ Ioo (-1 : ℝ) 1 then χ x else x

/-- Inside the interval the extension is the map. -/
lemma intervalExtend_of_mem {χ : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    intervalExtend χ x = χ x := if_pos hx

/-- An increasing bijection of the open interval extends continuously by the identity. -/
lemma continuous_intervalExtend {χ : ℝ → ℝ} (hm : StrictMonoOn χ (Ioo (-1) 1))
    (hb : BijOn χ (Ioo (-1) 1) (Ioo (-1) 1)) : Continuous (intervalExtend χ) := by
  have hmono : StrictMono (intervalExtend χ) := fun x y hxy => by
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1 <;> by_cases hy : y ∈ Ioo (-1 : ℝ) 1 <;>
      simp only [intervalExtend, hx, hy, if_true, if_false]
    · exact hm hx hy hxy
    · obtain ⟨-, h⟩ := hb.mapsTo hx
      exact h.trans_le (le_of_not_gt fun h' => hy ⟨hx.1.trans hxy, h'⟩)
    · obtain ⟨h, -⟩ := hb.mapsTo hy
      exact (le_of_not_gt fun h' => hx ⟨h', hxy.trans hy.2⟩).trans_lt h
    · exact hxy
  refine hmono.monotone.continuous_of_surjective fun y => ?_
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
    exact ⟨x, intervalExtend_of_mem hx⟩
  · exact ⟨y, if_neg hy⟩

/-- The half length of the horizontal chord of the disc at a height. -/
def seamChordHalf (p : ℝ × ℝ) : ℝ := √(1 - p.2 ^ 2)

/-- The half length of a chord is continuous. -/
lemma continuous_seamChordHalf : Continuous seamChordHalf := by unfold seamChordHalf; fun_prop

/-- Chords through points of the open disc have positive length. -/
lemma seamChordHalf_pos {p : ℝ × ℝ} (hp : p ∈ seamDisc) : 0 < seamChordHalf p :=
  Real.sqrt_pos.2 (by have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp; nlinarith [sq_nonneg p.1])

/-- The disc in the relative position along a chord. -/
lemma mem_seamDisc_iff {p : ℝ × ℝ} (hs : 0 < seamChordHalf p) :
    p ∈ seamDisc ↔ p.1 / seamChordHalf p ∈ Ioo (-1 : ℝ) 1 := by
  have hsq : seamChordHalf p ^ 2 = 1 - p.2 ^ 2 := Real.sq_sqrt (Real.sqrt_pos.1 hs).le
  rw [mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one, div_pow, div_lt_one (by positivity), hsq]
  exact (lt_sub_iff_add_lt (α := ℝ)).symm

open Classical in
/-- An increasing diffeomorphism `χ` of the interval carried to every horizontal chord of the
disc. -/
def chordShift (χ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p ∈ seamDisc then (seamChordHalf p * χ (p.1 / seamChordHalf p), p.2) else p

variable {χ : ℝ → ℝ}

/-- The horizontal shift on the seam. -/
lemma chordShift_apply_seam (χ : ℝ → ℝ) {X : ℝ} (hX : X ∈ Ioo (-1 : ℝ) 1) :
    chordShift χ (X, 0) = (χ X, 0) := by
  have h : ((X, 0) : ℝ × ℝ) ∈ seamDisc := by
    show X ^ 2 + (0 : ℝ) ^ 2 < 1
    nlinarith [hX.1, hX.2]
  simp [chordShift, h, seamChordHalf]

/-- The horizontal shift keeps the height. -/
lemma chordShift_snd (χ : ℝ → ℝ) (p : ℝ × ℝ) : (chordShift χ p).2 = p.2 := by
  unfold chordShift; split_ifs <;> rfl

/-- The horizontal shift is continuous. -/
theorem continuous_chordShift (hm : StrictMonoOn χ (Ioo (-1) 1))
    (hb : BijOn χ (Ioo (-1) 1) (Ioo (-1) 1)) : Continuous (chordShift χ) := by
  have hχ := continuous_intervalExtend hm hb
  have hw : ∀ p, (chordShift χ p).1 = seamChordHalf p * intervalExtend χ (p.1 / seamChordHalf p) ∨
      (seamChordHalf p = 0 ∧ (chordShift χ p).1 = p.1) := by
    intro p
    by_cases hs : 0 < seamChordHalf p
    · left
      by_cases hp : p ∈ seamDisc
      · rw [intervalExtend_of_mem ((mem_seamDisc_iff hs).1 hp)]
        simp [chordShift, hp]
      · rw [intervalExtend, if_neg (mt (mem_seamDisc_iff hs).2 hp), mul_div_cancel₀ _ hs.ne']
        simp [chordShift, hp]
    · exact .inr ⟨le_antisymm (le_of_not_gt hs) (Real.sqrt_nonneg _), by
        rw [chordShift, if_neg fun hp => hs (seamChordHalf_pos hp)]⟩
  suffices h : Continuous fun p => (chordShift χ p).1 from
    (h.prodMk continuous_snd).congr fun p => Prod.ext rfl (chordShift_snd χ p).symm
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases (show 0 ≤ seamChordHalf p from Real.sqrt_nonneg _).lt_or_eq with hs | hs
  · refine ((continuous_seamChordHalf.continuousAt.mul (hχ.continuousAt.comp
      (continuous_fst.continuousAt.div continuous_seamChordHalf.continuousAt hs.ne')))).congr ?_
    filter_upwards [(continuous_seamChordHalf.tendsto p).eventually
      (eventually_gt_nhds hs)] with q hq
    exact ((hw q).resolve_right fun h => hq.ne' h.1).symm
  · have hbound : ∀ q, |(chordShift χ q).1 - q.1| ≤ 2 * seamChordHalf q := fun q => by
      by_cases hq : q ∈ seamDisc
      · have hsq := seamChordHalf_pos hq
        have hu := (mem_seamDisc_iff hsq).1 hq
        have hv := hb.mapsTo hu
        simp only [chordShift, hq, if_true]
        have e : seamChordHalf q * (q.1 / seamChordHalf q) = q.1 := mul_div_cancel₀ _ hsq.ne'
        rw [abs_le]
        constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]
      · simp only [chordShift, hq, if_false, sub_self, abs_zero]
        linarith [show 0 ≤ seamChordHalf q from Real.sqrt_nonneg _]
    have hp : (chordShift χ p).1 = p.1 := by
      have := hbound p
      rw [← hs, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
      exact this
    have h₀ : Tendsto (fun q => (chordShift χ q).1 - q.1) (𝓝 p) (𝓝 0) := by
      refine squeeze_zero_norm hbound ?_
      simpa [← hs] using (continuous_seamChordHalf.tendsto p).const_mul 2
    show Tendsto (fun q => (chordShift χ q).1) (𝓝 p) (𝓝 (chordShift χ p).1)
    rw [hp]
    simpa using h₀.add (continuous_fst.tendsto p)

/-- The horizontal shift is a bijection of the disc. -/
theorem bijOn_chordShift (hb : BijOn χ (Ioo (-1) 1) (Ioo (-1) 1)) :
    BijOn (chordShift χ) seamDisc seamDisc := by
  have key : ∀ p ∈ seamDisc, chordShift χ p = (seamChordHalf p * χ (p.1 / seamChordHalf p), p.2) :=
    fun p hp => if_pos hp
  have hs : ∀ (a : ℝ) (p : ℝ × ℝ), seamChordHalf (a, p.2) = seamChordHalf p := fun _ _ => rfl
  refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun q hq => ?_⟩
  · have h := seamChordHalf_pos hp
    rw [key p hp, mem_seamDisc_iff (by rwa [hs])]
    simp only [hs, mul_div_cancel_left₀ _ h.ne']
    exact hb.mapsTo ((mem_seamDisc_iff h).1 hp)
  · rw [key p hp, key q hq, Prod.ext_iff] at h
    obtain ⟨h₁, h₂ : p.2 = q.2⟩ := h
    have hpq : seamChordHalf q = seamChordHalf p := by rw [← hs q.1 p, h₂]
    have hpos := seamChordHalf_pos hp
    simp only [hpq] at h₁
    have hq' := (mem_seamDisc_iff (seamChordHalf_pos hq)).1 hq
    rw [hpq] at hq'
    have := hb.injOn ((mem_seamDisc_iff hpos).1 hp) hq' (mul_left_cancel₀ hpos.ne' h₁)
    exact Prod.ext ((div_left_inj' hpos.ne').1 this) h₂
  · have h := seamChordHalf_pos hq
    obtain ⟨u, hu, hu'⟩ := hb.surjOn ((mem_seamDisc_iff h).1 hq)
    have hp : (seamChordHalf q * u, q.2) ∈ seamDisc :=
      (mem_seamDisc_iff (by rwa [hs])).2 (by simpa only [hs, mul_div_cancel_left₀ _ h.ne'] using hu)
    refine ⟨_, hp, ?_⟩
    rw [key _ hp]
    simp only [hs, mul_div_cancel_left₀ _ h.ne', hu', mul_div_cancel₀ _ h.ne']

/-- The horizontal shift is smooth on the disc, with positive Jacobian. -/
theorem contDiffOn_chordShift_and_det_pos (hχ : ContDiffOn ℝ ∞ χ (Ioo (-1) 1))
    (hd : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < deriv χ X) :
    ContDiffOn ℝ ∞ (chordShift χ) seamDisc ∧
      ∀ p ∈ seamDisc, 0 < (fderiv ℝ (chordShift χ) p).det := by
  have hsm : ∀ p ∈ seamDisc, ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ => (seamChordHalf q * χ (q.1 / seamChordHalf q), q.2)) p := fun p hp => by
    have hs := seamChordHalf_pos hp
    have h₁ : ContDiffAt ℝ ∞ seamChordHalf p :=
      (contDiffAt_const.sub (contDiffAt_snd.pow 2)).sqrt (Real.sqrt_pos.1 hs).ne'
    exact (h₁.mul ((hχ.contDiffAt (Ioo_mem_nhds ((mem_seamDisc_iff hs).1 hp).1
      ((mem_seamDisc_iff hs).1 hp).2)).comp p (contDiffAt_fst.div h₁ hs.ne'))).prodMk
        contDiffAt_snd
  have heq : ∀ p ∈ seamDisc, chordShift χ =ᶠ[𝓝 p]
      fun q => (seamChordHalf q * χ (q.1 / seamChordHalf q), q.2) := fun p hp => by
    filter_upwards [isOpen_seamDisc.mem_nhds hp] with q hq
    exact if_pos hq
  refine ⟨fun p hp => ((hsm p hp).congr_of_eventuallyEq (heq p hp)).contDiffWithinAt,
    fun p hp => ?_⟩
  have hs := seamChordHalf_pos hp
  have hu := (mem_seamDisc_iff hs).1 hp
  rw [(heq p hp).fderiv_eq]
  have hF := ((hsm p hp).differentiableAt (by simp)).hasFDerivAt
  have hsnd : ∀ v, (fderiv ℝ (fun q : ℝ × ℝ => (seamChordHalf q * χ (q.1 / seamChordHalf q),
    q.2)) p v).2
      = v.2 := fun v => congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v)
    (hF.snd.unique (hasFDerivAt_snd (p := p)))
  have hfst : (fderiv ℝ (fun q : ℝ × ℝ => (seamChordHalf q * χ (q.1 / seamChordHalf q), q.2)) p
    (1, 0)).1
      = deriv χ (p.1 / seamChordHalf p) := by
    have hline : HasDerivAt (fun t : ℝ => ((t, p.2) : ℝ × ℝ)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hF).comp_hasDerivAt p.1 hline
    have h₂ : HasDerivAt (fun t : ℝ => seamChordHalf p * χ (t / seamChordHalf p))
        (seamChordHalf p * (deriv χ (p.1 / seamChordHalf p) * (1 / seamChordHalf p))) p.1 :=
      ((((hχ.differentiableOn (by simp)).differentiableAt
        (Ioo_mem_nhds hu.1 hu.2)).hasDerivAt).comp p.1
          ((hasDerivAt_id p.1).div_const (seamChordHalf p))).const_mul _
    have := h₁.unique h₂
    rw [show seamChordHalf p * (deriv χ (p.1 / seamChordHalf p) * (1 / seamChordHalf p)) =
      deriv χ (p.1 / seamChordHalf p) by field_simp] at this
    exact this
  rw [det_prod_eq, hsnd, hsnd, hfst]
  simpa using hd _ hu

end Canon
