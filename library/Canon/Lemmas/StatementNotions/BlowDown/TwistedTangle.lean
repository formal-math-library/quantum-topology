/-
Framed tangles with a round circle, and their images under a twist.
-/
import Canon.Lemmas.StatementNotions.BlowDown.RingTwist

/-!
# Twisted tangles

A horizontal round circle gets a framing that turns round it, and a framed tangle is carried along
by a map of space together with its framing.  A twist turns vertical strands through a disc into a
turned cable and keeps everything beside, above and below the disc.

## Main definitions

* `StatementNotions.BlowDown.ringPoint`, `StatementNotions.BlowDown.ringField`: the circle and its
  framing.
* `StatementNotions.BlowDown.IsImageUnder f R R'`: the tangle `R'` is the image of `R` under `f`.
* `StatementNotions.BlowDown.dropCircle S j`: the tangle `S` without the circle `j`.

## Main results

* `StatementNotions.BlowDown.IsImageUnder.mem_orientedCarrier_iff`: the points of an image.
* `StatementNotions.BlowDown.twist_cable_point`: the image of a strand through the disc.
-/

open Set Filter Topology Function Real
open scoped ContDiff

noncomputable section

namespace StatementNotions.BlowDown

open TangleB (Curve.spunPath)

variable {a k : ℕ} {x₀ r z₀ h : ℝ}

/-! ### The round circle -/

/-- The horizontal circle of radius `r` about `(x₀, 0, z₀)`, run anticlockwise. -/
def ringPoint (x₀ r z₀ t : ℝ) : ℝ × ℝ × ℝ :=
  (x₀ + r * cos (2 * π * t), r * sin (2 * π * t), z₀)

/-- The framing of the circle that makes `ε` turns from the inner normal upwards. -/
def ringField (r h : ℝ) (ε : ℤ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (-(r * cos (ε * (2 * π * t)) * cos (2 * π * t)),
    -(r * cos (ε * (2 * π * t)) * sin (2 * π * t)), h * sin (ε * (2 * π * t)))

/-- The points of the circle with the vectors along it in the sense `s`. -/
def ringRays (x₀ r z₀ : ℝ) (s : ℤ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ t k : ℝ, 0 < k ∧
    q = (ringPoint x₀ r z₀ t, (k * s) • (-sin (2 * π * t), cos (2 * π * t), (0 : ℝ)))}

/-- The points of the circle with its framing. -/
def ringFrames (x₀ r z₀ h : ℝ) (ε : ℤ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ t, q = (ringPoint x₀ r z₀ t, ringField r h ε t)}

/-- The velocity of the circle. -/
theorem hasDerivAt_ringPoint (x₀ r z₀ t : ℝ) :
    HasDerivAt (ringPoint x₀ r z₀)
      ((2 * π * r) • (-sin (2 * π * t), cos (2 * π * t), (0 : ℝ))) t := by
  have h := (hasDerivAt_id' t).const_mul (2 * π)
  refine (((h.cos.const_mul r).const_add x₀).prodMk
    ((h.sin.const_mul r).prodMk (hasDerivAt_const t z₀))).congr_deriv ?_
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
  ext <;> simp <;> ring

/-- The points of the circle with its velocities, run forwards or backwards. -/
theorem mem_ringRays_iff {x₀ r z₀ : ℝ} (hr : 0 < r) (b : Bool) {s : ℤ}
    (hs : s = if b then -1 else 1) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (∃ t c : ℝ, 0 < c ∧ q = (ringPoint x₀ r z₀ (TangleB.negParam b t),
      c • deriv (fun t => ringPoint x₀ r z₀ (TangleB.negParam b t)) t)) ↔
      q ∈ ringRays x₀ r z₀ s := by
  have hp : 0 < 2 * π * r := by positivity
  have hd : ∀ t, deriv (fun t => ringPoint x₀ r z₀ (TangleB.negParam b t)) t =
      ((s : ℝ) * (2 * π * r)) • (-sin (2 * π * TangleB.negParam b t),
        cos (2 * π * TangleB.negParam b t), (0 : ℝ)) := by
    intro t
    subst hs
    cases b
    · simpa [TangleB.negParam] using (hasDerivAt_ringPoint x₀ r z₀ t).deriv
    · have e : deriv (fun t => ringPoint x₀ r z₀ (-t)) t = -deriv (ringPoint x₀ r z₀) (-t) :=
        deriv_comp_neg _ _
      simp only [TangleB.negParam, if_true, Int.cast_neg, Int.cast_one, neg_one_mul, neg_smul]
      rw [e, (hasDerivAt_ringPoint x₀ r z₀ (-t)).deriv]
  constructor
  · rintro ⟨t, c, hc, rfl⟩
    refine ⟨TangleB.negParam b t, c * (2 * π * r), mul_pos hc hp, ?_⟩
    rw [hd, smul_smul]
    congr 2
    ring
  · rintro ⟨t, c, hc, rfl⟩
    refine ⟨TangleB.negParam b t, c / (2 * π * r), div_pos hc hp, ?_⟩
    rw [hd, TangleB.negParam_negParam, smul_smul]
    congr 2
    field_simp

/-- The circle has no point of velocity zero. -/
theorem deriv_ringPoint_ne_zero (hr : r ≠ 0) (t : ℝ) : deriv (ringPoint x₀ r z₀) t ≠ 0 := by
  rw [(hasDerivAt_ringPoint x₀ r z₀ t).deriv]
  intro e
  have h1 := sin_sq_add_cos_sq (2 * π * t)
  simp [hr, pi_ne_zero] at e
  rw [e.1, e.2] at h1
  norm_num at h1

/-- The framing of the circle is never tangent to it. -/
theorem ringField_ne_smul (hr : r ≠ 0) (hh : h ≠ 0) (ε : ℤ) (t c : ℝ) :
    ringField r h ε t ≠ c • deriv (ringPoint x₀ r z₀) t := by
  rw [(hasDerivAt_ringPoint x₀ r z₀ t).deriv]
  intro e
  simp only [ringField, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_zero, mul_eq_zero, hh,
    false_or] at e
  obtain ⟨e1, e2, e3⟩ := e
  have h1 := sin_sq_add_cos_sq (2 * π * t)
  have h2 := sin_sq_add_cos_sq (ε * (2 * π * t))
  rw [e3] at h2
  have h3 : r * cos (ε * (2 * π * t)) = 0 := by
    linear_combination (-cos (2 * π * t)) * e1 + (-sin (2 * π * t)) * e2 -
      r * cos (ε * (2 * π * t)) * h1
  rw [mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · exact hr h3
  · rw [h3] at h2
    norm_num at h2

/-! ### Images of tangles -/

/-- The framed tangle without one of its closed components. -/
def dropCircle (S : FramedTangleB a (k + 1)) (j : Fin (k + 1)) : FramedTangleB a k where
  width := S.width
  height := S.height
  width_pos := S.width_pos
  height_pos := S.height_pos
  arc := S.arc
  circle l := S.circle (j.succAbove l)
  arc_contDiff := S.arc_contDiff
  circle_contDiff _ := S.circle_contDiff _
  circle_periodic _ := S.circle_periodic _
  arc_deriv_ne_zero := S.arc_deriv_ne_zero
  circle_deriv_ne_zero _ := S.circle_deriv_ne_zero _
  arc_injective := S.arc_injective
  circle_injective _ _ t ht t' ht' h :=
    (S.circle_injective _ _ t ht t' ht' h).imp (fun h => Fin.succAbove_right_injective h) id
  arc_ne_circle i _ := S.arc_ne_circle i _
  arc_mem_openBox := S.arc_mem_openBox
  circle_mem_openBox _ := S.circle_mem_openBox _
  arc_zero_mem := S.arc_zero_mem
  arc_one_mem := S.arc_one_mem
  arcFrame := S.arcFrame
  circleFrame l := S.circleFrame (j.succAbove l)
  arcFrame_not_tangent := S.arcFrame_not_tangent
  arcFrame_zero := S.arcFrame_zero
  arcFrame_one := S.arcFrame_one
  arcFrame_contDiff := S.arcFrame_contDiff
  circleFrame_not_tangent _ := S.circleFrame_not_tangent _
  circleFrame_periodic _ := S.circleFrame_periodic _
  circleFrame_contDiff _ := S.circleFrame_contDiff _

/-- `R'` is the image of `R` under `f`, the framing carried by the differential. -/
structure IsImageUnder (f : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) (R R' : FramedTangleB a k) : Prop where
  size_eq : R'.width = R.width ∧ R'.height = R.height
  arc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, R'.arc i t = f (R.arc i t) ∧
    R'.arcFrame i t = fderiv ℝ f (R.arc i t) (R.arcFrame i t)
  circle : ∀ j t, R'.circle j t = f (R.circle j t) ∧
    R'.circleFrame j t = fderiv ℝ f (R.circle j t) (R.circleFrame j t)

section Sets

variable {R R' : FramedTangleB a k} {f : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)}

/-- The velocities of an image. -/
theorem IsImageUnder.deriv_arc (h : IsImageUnder f R R')
    (hf : ∀ p ∈ R.carrier, DifferentiableAt ℝ f p) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (R'.arc i) t = fderiv ℝ f (R.arc i t) (deriv (R.arc i) t) := by
  have hR := (R.arc_contDiff i).differentiable (by simp) t
  have hfd := hf _ (R.toTangleB.arc_mem_carrier i ht)
  rw [TangleB.Curve.deriv_eq_of_eqOn_Icc (g := f ∘ R.arc i) zero_lt_one ht
    ((R'.arc_contDiff i).differentiable (by simp) t) (hfd.comp t hR) (fun x hx => (h.arc i x hx).1),
    fderiv_comp_deriv t hfd hR]

/-- The velocities of an image of a closed component. -/
theorem IsImageUnder.deriv_circle (h : IsImageUnder f R R')
    (hf : ∀ p ∈ R.carrier, DifferentiableAt ℝ f p) (j : Fin k) (t : ℝ) :
    deriv (R'.circle j) t = fderiv ℝ f (R.circle j t) (deriv (R.circle j) t) := by
  rw [show R'.circle j = f ∘ R.circle j from funext fun t => (h.circle j t).1,
    fderiv_comp_deriv t (hf _ (R.toTangleB.circle_mem_carrier j t))
      ((R.circle_contDiff j).differentiable (by simp) t)]

/-- The oriented points of an image. -/
theorem IsImageUnder.mem_orientedCarrier_iff (h : IsImageUnder f R R')
    (hf : ∀ p ∈ R.carrier, DifferentiableAt ℝ f p) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ R'.toTangleB.orientedCarrier ↔
      ∃ q₀ ∈ R.toTangleB.orientedCarrier, q = (f q₀.1, fderiv ℝ f q₀.1 q₀.2) := by
  constructor
  · rintro (⟨i, t, ht, c, hc, rfl⟩ | ⟨j, t, c, hc, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, ht, c, hc, rfl⟩,
        Prod.ext (h.arc i t ht).1 (by rw [h.deriv_arc hf i ht, map_smul])⟩
    · exact ⟨_, Or.inr ⟨j, t, c, hc, rfl⟩,
        Prod.ext (h.circle j t).1 (by rw [h.deriv_circle hf, map_smul])⟩
  · rintro ⟨_, ⟨i, t, ht, c, hc, rfl⟩ | ⟨j, t, c, hc, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, c, hc,
        Prod.ext (h.arc i t ht).1.symm (by rw [h.deriv_arc hf i ht, map_smul])⟩
    · exact Or.inr ⟨j, t, c, hc,
        Prod.ext (h.circle j t).1.symm (by rw [h.deriv_circle hf, map_smul])⟩

/-- The framing of an image. -/
theorem IsImageUnder.mem_framing_iff (h : IsImageUnder f R R') {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ R'.framing ↔ ∃ q₀ ∈ R.framing, q = (f q₀.1, fderiv ℝ f q₀.1 q₀.2) := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, Prod.ext (h.arc i t ht).1 (h.arc i t ht).2⟩
    · exact ⟨_, Or.inr ⟨j, t, rfl⟩, Prod.ext (h.circle j t).1 (h.circle j t).2⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, Prod.ext (h.arc i t ht).1.symm (h.arc i t ht).2.symm⟩
    · exact Or.inr ⟨j, t, Prod.ext (h.circle j t).1.symm (h.circle j t).2.symm⟩

end Sets

/-- Reversing a circle changes the oriented image only on this circle. -/
theorem mem_orientedCarrier_reverse_iff (T : FramedTangleB a k) {j : Fin k} {rv : Fin k → Bool}
    (hrv : ∀ l, l ≠ j → rv l = false) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    q ∈ (T.reverse (fun _ => false) rv).toTangleB.orientedCarrier ↔
      (∃ t c : ℝ, 0 < c ∧ q = (T.circle j (TangleB.negParam (rv j) t),
        c • deriv (fun t => T.circle j (TangleB.negParam (rv j) t)) t)) ∨
      (q ∈ T.toTangleB.orientedCarrier ∧ q.1 ∉ range (T.circle j)) := by
  have he : ∀ l, l ≠ j → (fun t => T.circle l (TangleB.negParam (rv l) t)) = T.circle l :=
    fun l hl => by
      funext t
      rw [hrv l hl]
      rfl
  constructor
  · rintro (⟨i, t, ht, c, hc, rfl⟩ | ⟨l, t, c, hc, rfl⟩)
    · refine Or.inr ⟨Or.inl ⟨i, t, ht, c, hc, rfl⟩, ?_⟩
      rintro ⟨u, hu⟩
      exact T.arc_ne_circle i j t ht u hu.symm
    · by_cases hl : l = j
      · subst hl
        exact Or.inl ⟨t, c, hc, rfl⟩
      · refine Or.inr ⟨Or.inr ⟨l, t, c, hc, ?_⟩, ?_⟩
        · show ((fun t => T.circle l (TangleB.negParam (rv l) t)) t,
            c • deriv (fun t => T.circle l (TangleB.negParam (rv l) t)) t) = _
          rw [he l hl]
        · rintro ⟨u, hu⟩
          have hu' : T.circle j u = T.circle l t :=
            hu.trans (congrFun (he l hl) t)
          exact hl (T.toTangleB.circle_eq_imp hu').1.symm
  · rintro (⟨t, c, hc, rfl⟩ | ⟨⟨i, t, ht, c, hc, rfl⟩ | ⟨l, t, c, hc, rfl⟩, hn⟩)
    · exact Or.inr ⟨j, t, c, hc, rfl⟩
    · exact Or.inl ⟨i, t, ht, c, hc, rfl⟩
    · have hl : l ≠ j := by
        rintro rfl
        exact hn ⟨t, rfl⟩
      refine Or.inr ⟨l, t, c, hc, ?_⟩
      show _ = ((fun t => T.circle l (TangleB.negParam (rv l) t)) t,
        c • deriv (fun t => T.circle l (TangleB.negParam (rv l) t)) t)
      rw [he l hl]

/-! ### Twisted strands -/

/-- If a map takes a curve through `p` to a curve of velocity `w`, its differential takes the
velocity of the curve to `w`. -/
theorem fderiv_apply_eq_of_curve {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ g : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    {v w : ℝ × ℝ × ℝ} (hf : DifferentiableAt ℝ f (γ s)) (hγ : HasDerivAt γ v s)
    (hg : HasDerivAt g w s) (h : (f ∘ γ) =ᶠ[𝓝 s] g) : fderiv ℝ f (γ s) v = w :=
  (hf.hasFDerivAt.comp_hasDerivAt s hγ).unique (hg.congr_of_eventuallyEq h)

/-- A vertical vector of a strand through the disc goes to a vector along the turned strand. -/
theorem twist_cable_point (hh : 0 < h) (n : ℤ) {X : ℝ} (hX : |X - x₀| < r) (z : ℝ) :
    ringTwist x₀ r z₀ h n (X, 0, z) =
        ((Curve.spunPath x₀ X (twistPhase n z₀ h) z).1,
          (Curve.spunPath x₀ X (twistPhase n z₀ h) z).2, z) ∧
      fderiv ℝ (ringTwist x₀ r z₀ h n) (X, 0, z) (0, 0, 1) =
        ((deriv (Curve.spunPath x₀ X (twistPhase n z₀ h)) z).1,
          (deriv (Curve.spunPath x₀ X (twistPhase n z₀ h)) z).2, 1) ∧
      fderiv ℝ (ringTwist x₀ r z₀ h n) (X, 0, z) (0, -1, 0) =
        (sin (twistPhase n z₀ h z), -cos (twistPhase n z₀ h z), 0) := by
  set φ := twistPhase n z₀ h
  have hin : (X - x₀) ^ 2 + (0 : ℝ) ^ 2 < r ^ 2 := by
    simpa using sq_lt_sq' (abs_lt.1 hX).1 (abs_lt.1 hX).2
  have hval : ∀ z, ringTwist x₀ r z₀ h n (X, 0, z) =
      ((Curve.spunPath x₀ X φ z).1, (Curve.spunPath x₀ X φ z).2, z) := fun z => by
    rw [ringTwist_of_inside n hin]
    simp [Curve.spunPath, turnAbout, φ]
  have hf : DifferentiableAt ℝ (ringTwist x₀ r z₀ h n) (X, 0, z) :=
    (contDiffAt_ringTwist hh n fun h => hin.ne h.1).differentiableAt (by simp)
  refine ⟨hval z, ?_, ?_⟩
  · have hs : DifferentiableAt ℝ φ z := (contDiff_twistPhase n z₀ h).differentiable (by simp) z
    have hsp := TangleB.Curve.hasDerivAt_spunPath x₀ X hs
    rw [hsp.deriv]
    exact fderiv_apply_eq_of_curve (γ := fun s => (X, 0, s)) hf
      ((hasDerivAt_const z X).prodMk ((hasDerivAt_const z (0 : ℝ)).prodMk (hasDerivAt_id z)))
      (((hasFDerivAt_fst.comp_hasDerivAt z hsp)).prodMk
        ((hasFDerivAt_snd.comp_hasDerivAt z hsp).prodMk (hasDerivAt_id z)))
      (Eventually.of_forall hval)
  · have hγ : HasDerivAt (fun s : ℝ => (X, -s, z)) ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_const 0 X).prodMk ((hasDerivAt_neg 0).prodMk (hasDerivAt_const 0 z))
    have hg : HasDerivAt (fun s : ℝ =>
        (x₀ + ((X - x₀) * cos (φ z) + s * sin (φ z)),
          (X - x₀) * sin (φ z) + s * -cos (φ z), z))
        (sin (φ z), -cos (φ z), (0 : ℝ)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).mul_const (sin (φ z))).const_add _).const_add x₀ |>.congr_deriv
        (one_mul _)).prodMk ((((hasDerivAt_id (0 : ℝ)).mul_const (-cos (φ z))).const_add _
          |>.congr_deriv (one_mul _)).prodMk (hasDerivAt_const 0 z))
    have hev : (ringTwist x₀ r z₀ h n ∘ fun s : ℝ => (X, -s, z)) =ᶠ[𝓝 0]
        fun s : ℝ => (x₀ + ((X - x₀) * cos (φ z) + s * sin (φ z)),
          (X - x₀) * sin (φ z) + s * -cos (φ z), z) := by
      filter_upwards [(by fun_prop : Continuous fun s : ℝ => (X - x₀) ^ 2 + (-s) ^ 2).continuousAt
        |>.eventually_lt continuousAt_const (show (X - x₀) ^ 2 + (-(0 : ℝ)) ^ 2 < r ^ 2 by
          simpa using hin)] with s hs
      show ringTwist x₀ r z₀ h n (X, -s, z) = _
      rw [ringTwist_of_inside n hs]
      simp only [turnAbout, φ, Prod.mk.injEq, and_true]
      constructor <;> ring
    have := fderiv_apply_eq_of_curve (γ := fun s : ℝ => (X, -s, z)) (by simpa using hf) hγ hg hev
    simpa using this

/-- Beside the cylinder the twist changes nothing. -/
theorem twist_side_point (hr : 0 < r) (n : ℤ) {p : ℝ × ℝ × ℝ} (hp : x₀ + r < p.1) :
    ringTwist x₀ r z₀ h n p = p ∧
      fderiv ℝ (ringTwist x₀ r z₀ h n) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  have hev : ringTwist x₀ r z₀ h n =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    exact ringTwist_of_le_radius n (by nlinarith [show x₀ + r < q.1 from hq, sq_nonneg q.2.1])
  exact ⟨hev.self_of_nhds, hev.fderiv_eq.trans fderiv_id⟩

/-- Above and below the turns the twist changes nothing. -/
theorem twist_off_point (hh : 0 < h) (n : ℤ) {p : ℝ × ℝ × ℝ} (hp : p ∉ ringWall x₀ r z₀ h)
    (hz : h ≤ |p.2.2 - z₀|) : ringTwist x₀ r z₀ h n p = p ∧
      fderiv ℝ (ringTwist x₀ r z₀ h n) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  set f := ringTwist x₀ r z₀ h n
  have heq : ∀ q : ℝ × ℝ × ℝ, h ≤ |q.2.2 - z₀| → f q = id q := fun q hq =>
    ringTwist_of_le_height hh n hq
  have hf : DifferentiableAt ℝ f p := (contDiffAt_ringTwist hh n hp).differentiableAt (by simp)
  refine ⟨heq p hz, ?_⟩
  suffices hs : ∀ t : Set (ℝ × ℝ × ℝ), Convex ℝ t → (interior t).Nonempty → p ∈ t →
      (∀ q ∈ t, h ≤ |q.2.2 - z₀|) → fderiv ℝ f p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) by
    rcases le_abs'.1 hz with h' | h'
    · refine hs {q | q.2.2 ≤ z₀ - h} ?_ ⟨(0, 0, z₀ - h - 1), ?_⟩ (show p.2.2 ≤ _ by linarith)
        fun q (hq : q.2.2 ≤ _) => (by linarith : h ≤ -(q.2.2 - z₀)).trans (neg_le_abs _)
      · exact convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
      · refine interior_maximal (t := {q : ℝ × ℝ × ℝ | q.2.2 < z₀ - h})
          (fun q (hq : q.2.2 < z₀ - h) => (le_of_lt hq : q.2.2 ≤ z₀ - h))
          (isOpen_lt continuous_snd.snd continuous_const) ?_
        show z₀ - h - 1 < z₀ - h
        linarith
    · refine hs {q | z₀ + h ≤ q.2.2} ?_ ⟨(0, 0, z₀ + h + 1), ?_⟩ (show _ ≤ p.2.2 by linarith)
        fun q (hq : _ ≤ q.2.2) => (by linarith : h ≤ q.2.2 - z₀).trans (le_abs_self _)
      · exact convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
      · refine interior_maximal (t := {q : ℝ × ℝ × ℝ | z₀ + h < q.2.2})
          (fun q (hq : z₀ + h < q.2.2) => (le_of_lt hq : z₀ + h ≤ q.2.2))
          (isOpen_lt continuous_const continuous_snd.snd) ?_
        show z₀ + h < z₀ + h + 1
        linarith
  intro t ht hne hpt heqt
  have hu := uniqueDiffOn_convex ht hne p hpt
  rw [← hf.fderivWithin hu, fderivWithin_congr (fun q hq => heq q (heqt q hq)) (heq p hz),
    fderivWithin_id hu]

end StatementNotions.BlowDown

end
