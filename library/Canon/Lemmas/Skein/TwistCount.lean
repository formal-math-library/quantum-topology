/-
Strips turning several times about their axis: a function of framed links which a positive twist
of the framing multiplies by `u` takes, on the surgery along a strip with `k` full turns, `u ^ k`
times its value on the surgery along the flat strip.
-/
import Canon.Lemmas.Skein.FramingTwist
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# Strips with several full turns

The angle strip `Skein.StripSurgery.angleStrip θ` is the band of half-width `1/4` along the first
axis of `ℝ³` whose cross-section at the point `t` of the axis is turned by the angle `θ t`.  If
`θ` vanishes for `t ≤ -2` and is `2πk` for `2 ≤ t`, the strip is flat at both ends and makes `k`
full turns in between.  A function of framed links which is constant on isotopy classes and
which a positive twist of the framing multiplies by a unit `u` takes, on the surgery
(`Canon.Lemmas.Skein.StripSurgery`) along such a strip, `u ^ k` times its value on the surgery
along the flat strip; in the Kauffman bracket skein module the class of the surgery is `(-A³)^k`
times the class of the surgery along the flat strip.

Two angle strips with the same number of turns are joined by the family of strips with the
linearly interpolated angles.  For the model angles `Skein.StripSurgery.turnAngle k`, with all
turns made before `t = 0`, and `Skein.StripSurgery.turnAngleSucc k`, with one more turn made
between `t = 2/3` and `t = 4/3`, the two strips are the flat and the twisted strip in the
coordinates `Skein.StripSurgery.turnChart` of the part `0 ≤ x ≤ 2` of the standard ball, so the
two surgeries differ by one positive twist of the framing
(`Skein.StripSurgery.isFramingTwist_turnAngleSucc`).

## Main definitions and results

* `Skein.StripSurgery.isFramingTwist_surgery`: two surgeries whose strips are, in a smaller ball
  of `ℝ³`, the flat strip and the twisted strip, and agree outside it, differ by a positive
  twist of the framing.
* `Skein.StripSurgery.angleStrip`, `Skein.StripSurgery.isStripOn_angleStrip`: the angle strip,
  an embedded band of the standard ball.
* `Skein.StripSurgery.stripIsotopic_angleStrip`: angle strips with the same number of turns are
  joined by a family of germs of strips.
* `Skein.StripSurgery.apply_surgeryLink_angleStrip`: a function of framed links which a positive
  twist of the framing multiplies by `u` takes, on the surgery along an angle strip with `k` full
  turns, `u ^ k` times its value on the surgery along the flat strip.
* `Skein.StripSurgery.mk_surgeryLink_angleStrip`: in the Kauffman bracket skein module the
  surgery along an angle strip with `k` full turns has the class `(-A³)^k` times the class of the
  surgery along the flat strip.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n m m' : ℕ} {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {t₀ c e : ℝ}

/-- **Framing twists by surgery.**  Let `S`, `S'` (with loops) be pairwise disjoint embedded
bands of the standard ball which, in a smaller oriented ball `α`, are the flat strip and the
twisted strip, agree outside it, and such that the flat strip is a piece of the strip `S` run
through lengthwise.  Then the surgery along `S'` is obtained from the surgery along `S` by one
positive twist of the framing. -/
theorem isFramingTwist_surgery [T2Space M] (h : IsWide I o b φ i₀ t₀ c e)
    {S S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ' : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : IsStripOn 1 S ℓ) (hS' : IsStripOn 1 S' ℓ')
    {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hα : IsOrientedBall o fun p => φ (α p)) (hsub : α '' standardBall ⊆ standardBall)
    (hflat : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ S (t₁ + c₁ * t, e₁ * s) = α (flatStrip (t, s)))
    (hin : stripSet S ℓ ∩ α '' standardBall = α '' (flatStrip '' stripDomain ∩ standardBall))
    (hin' : stripSet S' ℓ' ∩ α '' standardBall =
      α '' (twistedStrip '' stripDomain ∩ standardBall))
    (hout : stripSet S ℓ \ α '' standardBall = stripSet S' ℓ' \ α '' standardBall) :
    IsFramingTwist o (surgeryLink h hS) (surgeryLink h hS') := by
  have hcross : IsCrossStrip (surgery b φ i₀ t₀ c e S ℓ) (fun p => φ (α p)) flatStrip := by
    obtain ⟨t₁, c₁, e₁, hc₁, he₁, hov⟩ := hflat
    refine ⟨Fin.castAdd m i₀, t₀ + c * t₁, c * c₁, e * e₁, mul_ne_zero h.c_ne hc₁, ?_,
      fun t ht s hs => ?_⟩
    · rw [abs_mul, h.abs_e, he₁, one_mul]
    · obtain ⟨hmem, heq⟩ := hov t ht s hs
      have hes : e₁ * s ∈ Icc (-1 : ℝ) 1 := by
        apply abs_le.1
        rw [abs_mul, he₁, one_mul]
        exact abs_le.2 hs
      have key := surgery_strip_apply h hS.flat (ℓ := ℓ) hmem hes
      change _ = φ (α (flatStrip (t, s)))
      rw [← heq, ← key]
      congr 2 <;> ring
  have hinter : ∀ {k : ℕ} {T : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      {ℓT : Fin k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hT : IsStripOn 1 T ℓT)
      {P : Set (EuclideanSpace ℝ (Fin 3))},
      stripSet T ℓT ∩ α '' standardBall = α '' P →
      (surgeryLink h hT : Set M) ∩ (fun p => φ (α p)) '' standardBall =
        (fun p => φ (α p)) '' P := by
    intro k T ℓT hT P hP
    rw [← image_image φ α, ← image_image φ α, ← hP]
    exact bandSet_surgery_inter h hT hsub
  have hdiff : ∀ {k : ℕ} {T : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      {ℓT : Fin k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hT : IsStripOn 1 T ℓT),
      (surgeryLink h hT : Set M) \ (fun p => φ (α p)) '' standardBall =
        (bandSet b \ φ '' standardBall) ∪ φ '' (stripSet T ℓT \ α '' standardBall) := by
    intro k T ℓT hT
    rw [← image_image φ α]
    exact bandSet_surgery_diff h hT hsub
  refine ⟨fun p => φ (α p), hα, ⟨n + m, surgery b φ i₀ t₀ c e S ℓ, isBandFamily_surgery h hS,
    rfl, hcross⟩, hinter hS hin, hinter hS' hin', ?_⟩
  rw [hdiff hS, hdiff hS', hout]

/-! ### Strips turning about their axis -/

/-- The strip of half-width `1/4` along the `x`-axis whose cross-section at the point `t` of the
axis is the segment of the flat strip turned about the `x`-axis by the angle `θ t`, from the
`y`-axis towards the `z`-axis. -/
def angleStrip (θ : ℝ → ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1, q.2 / 4 * Real.cos (θ q.1), q.2 / 4 * Real.sin (θ q.1)]

/-- The strip with the angle `0` is the flat strip. -/
theorem angleStrip_zero : angleStrip (fun _ => 0) = flatStrip := by
  funext q
  simp [angleStrip, flatStrip]

/-- The angle of the twisted strip vanishes up to `-1`. -/
theorem twistAngle_of_le {t : ℝ} (h : t ≤ -1) : twistAngle t = 0 := by
  unfold twistAngle
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The angle of the twisted strip is a full turn from `1` on. -/
theorem twistAngle_of_ge {t : ℝ} (h : 1 ≤ t) : twistAngle t = 2 * Real.pi := by
  unfold twistAngle
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- A strip whose angle depends smoothly on a parameter is jointly smooth: for a smooth
function `Θ` of the parameter `u` and the point `t` of the axis, the map
`(u, t, s) ↦ angleStrip (Θ (u, ·)) (t, s)` is smooth. -/
theorem contDiff_angleStrip_uncurry {Θ : ℝ × ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => angleStrip (fun t => Θ (p.1, t)) p.2 := by
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Θ (p.1, p.2.1) :=
    hΘ.comp (contDiff_fst.prodMk contDiff_snd.fst)
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 / 4 := contDiff_snd.snd.div_const 4
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [angleStrip] using (contDiff_snd.fst : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1)
  · simpa [angleStrip] using (hs.mul hθ.cos :
      ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 / 4 * Real.cos (Θ (p.1, p.2.1)))
  · simpa [angleStrip] using (hs.mul hθ.sin :
      ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 / 4 * Real.sin (Θ (p.1, p.2.1)))

/-- The strip with a smooth angle is smooth. -/
theorem contDiff_angleStrip {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (angleStrip θ) :=
  (contDiff_angleStrip_uncurry (Θ := fun p => θ p.2) (hθ.comp contDiff_snd)).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- The differential of a strip with a smooth angle is injective everywhere. -/
theorem injective_fderiv_angleStrip {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (angleStrip θ) q) := by
  set G : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun v =>
    (v 0, 4 * (v 1 * Real.cos (θ (v 0)) + v 2 * Real.sin (θ (v 0)))) with hG
  have hGd : Differentiable ℝ G := by
    have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 1 :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 2 :=
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    have hθ' : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => θ (v 0) := hθ.comp h0
    have : ContDiff ℝ ∞ G :=
      h0.prodMk (contDiff_const.mul ((h1.mul (hθ'.cos)).add (h2.mul (hθ'.sin))))
    exact this.differentiable (by simp)
  have hGF : ∀ q, G (angleStrip θ q) = q := by
    intro q
    have hcs := Real.cos_sq_add_sin_sq (θ q.1)
    simp only [hG, angleStrip, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine Prod.ext rfl ?_
    simp only
    linear_combination q.2 * hcs
  have key := injective_mfderiv_of_leftInverse (I := 𝓘(ℝ, ℝ × ℝ))
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (f := angleStrip θ) (g := G) (x := q)
    (((contDiff_angleStrip hθ).differentiable (by simp)).differentiableAt.mdifferentiableAt)
    (hGd.differentiableAt.mdifferentiableAt) hGF
  rwa [mfderiv_eq_fderiv] at key

/-- The strip with a smooth angle which is a multiple of a full turn for `2 ≤ |t|`, without
loops, is an embedded band of the standard ball. -/
theorem isStripOn_angleStrip_of_cos_sin {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hflat : ∀ t, 2 ≤ |t| → Real.cos (θ t) = 1 ∧ Real.sin (θ t) = 0)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : IsStripOn 1 (angleStrip θ) ℓ where
  contDiff := contDiff_angleStrip hθ
  flat t s ht := by
    simp [angleStrip, (hflat t ht).1, (hflat t ht).2]
  contDiff_loop j := j.elim0
  loop_add_one j := j.elim0
  mem t ht s hs k := by
    have hs4 : |s / 4| ≤ 1 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith
    have hc : |s / 4 * Real.cos (θ t)| ≤ 3 := by
      rw [abs_mul]
      have := Real.abs_cos_le_one (θ t)
      nlinarith [abs_nonneg (s / 4), abs_nonneg (Real.cos (θ t))]
    have hsn : |s / 4 * Real.sin (θ t)| ≤ 3 := by
      rw [abs_mul]
      have := Real.abs_sin_le_one (θ t)
      nlinarith [abs_nonneg (s / 4), abs_nonneg (Real.sin (θ t))]
    fin_cases k
    · simpa [angleStrip] using abs_le.2 ht
    · simpa [angleStrip] using hc
    · simpa [angleStrip] using hsn
  inj t _ t' _ s s' _ _ heq := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
    simp only [angleStrip, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    subst h0
    refine ⟨rfl, ?_⟩
    have hcs := Real.cos_sq_add_sin_sq (θ t)
    linear_combination 4 * Real.cos (θ t) * h1 + 4 * Real.sin (θ t) * h2 - (s - s') * hcs
  injective_fderiv t _ s _ := injective_fderiv_angleStrip hθ (t, s)
  loop_mem j := j.elim0
  loop_inj j := j.elim0
  loop_injective_fderiv j := j.elim0
  loop_ne j := j.elim0

/-- An angle which vanishes up to `-2` and is `k` full turns from `2` on is a multiple of a full
turn for `2 ≤ |t|`. -/
theorem cos_sin_of_turns {θ : ℝ → ℝ} {k : ℤ} (h0 : ∀ t, t ≤ -2 → θ t = 0)
    (h1 : ∀ t, 2 ≤ t → θ t = k * (2 * Real.pi)) (t : ℝ) (ht : 2 ≤ |t|) :
    Real.cos (θ t) = 1 ∧ Real.sin (θ t) = 0 := by
  rcases le_abs'.1 ht with h | h
  · rw [h0 t h]
    simp
  · rw [h1 t h]
    refine ⟨Real.cos_int_mul_two_pi k, ?_⟩
    have h2 := Real.sin_int_mul_pi (2 * k)
    rwa [show ((2 * k : ℤ) : ℝ) * Real.pi = k * (2 * Real.pi) by push_cast; ring] at h2

/-- The strip whose smooth angle vanishes up to `-2` and is `k` full turns from `2` on, without
loops, is an embedded band of the standard ball. -/
theorem isStripOn_angleStrip {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℤ}
    (h0 : ∀ t, t ≤ -2 → θ t = 0) (h1 : ∀ t, 2 ≤ t → θ t = k * (2 * Real.pi))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : IsStripOn 1 (angleStrip θ) ℓ :=
  isStripOn_angleStrip_of_cos_sin hθ (cos_sin_of_turns h0 h1) ℓ

/-- Two strips whose smooth angles vanish up to `-2` and are the same number `k` of full turns
from `2` on are joined by a family of germs of strips: the angles are interpolated linearly. -/
theorem stripIsotopic_angleStrip {θ θ' : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ')
    {k : ℤ} (h0 : ∀ t, t ≤ -2 → θ t = 0) (h1 : ∀ t, 2 ≤ t → θ t = k * (2 * Real.pi))
    (h0' : ∀ t, t ≤ -2 → θ' t = 0) (h1' : ∀ t, 2 ≤ t → θ' t = k * (2 * Real.pi))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripIsotopic (angleStrip θ) ℓ (angleStrip θ') ℓ := by
  have hΘ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * θ p.2 + p.1 * θ' p.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hθ.comp contDiff_snd)).add
      (contDiff_fst.mul (hθ'.comp contDiff_snd))
  have hu : ∀ u : ℝ, ContDiff ℝ ∞ fun t => (1 - u) * θ t + u * θ' t := fun u =>
    (contDiff_const.mul hθ).add (contDiff_const.mul hθ')
  have hu0 : ∀ u t : ℝ, t ≤ -2 → (1 - u) * θ t + u * θ' t = 0 := by
    intro u t ht
    rw [h0 t ht, h0' t ht]
    ring
  have hu1 : ∀ u t : ℝ, 2 ≤ t → (1 - u) * θ t + u * θ' t = k * (2 * Real.pi) := by
    intro u t ht
    rw [h1 t ht, h1' t ht]
    ring
  refine ⟨fun u => angleStrip fun t => (1 - u) * θ t + u * θ' t, fun _ => ℓ,
    contDiff_angleStrip_uncurry (Θ := fun p => (1 - p.1) * θ p.2 + p.1 * θ' p.2) hΘ,
    fun u t s ht => ?_, fun j => j.elim0, fun u _ => ?_,
    ?_, rfl, ?_, rfl⟩
  · exact (isStripOn_angleStrip (hu u) (hu0 u) (hu1 u) ℓ).flat t s ht
  · exact (isStripOn_angleStrip (hu u) (hu0 u) (hu1 u) ℓ).mono zero_le_one
  · simp
  · simp

/-- The cross-section of an angle strip depends only on the cosine and the sine of the angle. -/
theorem angleStrip_congr {θ θ' : ℝ → ℝ} {t : ℝ} (hc : Real.cos (θ t) = Real.cos (θ' t))
    (hs : Real.sin (θ t) = Real.sin (θ' t)) (s : ℝ) :
    angleStrip θ (t, s) = angleStrip θ' (t, s) := by
  simp only [angleStrip, hc, hs]

/-- The second and third coordinates of the points of an angle strip are small. -/
theorem abs_angleStrip_le (θ : ℝ → ℝ) (t : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |angleStrip θ (t, s) 1| ≤ 3 ∧ |angleStrip θ (t, s) 2| ≤ 3 := by
  have hs4 : |s / 4| ≤ 1 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  constructor
  · have := Real.abs_cos_le_one (θ t)
    simp only [angleStrip, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_mul]
    nlinarith [abs_nonneg (s / 4), abs_nonneg (Real.cos (θ t))]
  · have := Real.abs_sin_le_one (θ t)
    simp only [angleStrip, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [abs_mul]
    nlinarith [abs_nonneg (s / 4), abs_nonneg (Real.sin (θ t))]

/-! ### The chart of the part `0 ≤ x ≤ 2` of the standard ball -/

/-- The coordinates of the part `0 ≤ x ≤ 2` of the standard ball: the standard ball compressed
by the factor `3` along the first axis, about the point `(1, 0, 0)`. -/
def turnChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 + p 0 / 3, p 1, p 2]

/-- The coordinates of the image of a point under the chart. -/
theorem turnChart_apply (p : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    turnChart p k = ![1, 0, 0] k + ![1 / 3, 1, 1] k * p k := by
  fin_cases k
  · simp [turnChart]
    ring
  · simp [turnChart]
  · simp [turnChart]

/-- The chart is smooth. -/
theorem contDiff_turnChart : ContDiff ℝ ∞ turnChart := by
  rw [contDiff_euclidean]
  intro k
  have h : (fun p : EuclideanSpace ℝ (Fin 3) => turnChart p k) =
      fun p => ![1, 0, 0] k + ![1 / 3, 1, 1] k * p k := funext fun p => turnChart_apply p k
  rw [h]
  exact contDiff_const.add (contDiff_const.mul (contDiff_euclidean.1 contDiff_id k))

/-- The derivative of the chart is diagonal. -/
theorem fderiv_turnChart_apply (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    fderiv ℝ turnChart x v k = ![1 / 3, 1, 1] k * v k := by
  have hd : DifferentiableAt ℝ turnChart x := contDiff_turnChart.differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => turnChart y k)
      ((![1 / 3, 1, 1] k : ℝ) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
    have h : (fun p : EuclideanSpace ℝ (Fin 3) => turnChart p k) =
        fun p => ![1, 0, 0] k + ![1 / 3, 1, 1] k * p k := funext fun p => turnChart_apply p k
    rw [h]
    exact (hp.const_mul _).const_add _
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h3
  simpa using h4

/-- The chart is injective. -/
theorem injective_turnChart : Function.Injective turnChart := by
  intro p q hpq
  ext k
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) hpq
  simp only [turnChart_apply] at h
  fin_cases k <;> simp at h ⊢ <;> linarith

/-- The chart is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_turnChart :
    IsOrientedBall (Manifold.Orientation.euclidean 3) turnChart := by
  refine ⟨contDiff_turnChart.contMDiff, fun x => ?_, injective_turnChart.injOn⟩
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ turnChart x (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal ![1 / 3, 1, 1] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [fderiv_turnChart_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

/-- The image of the standard ball under the chart is its part `0 ≤ x ≤ 2`. -/
theorem mem_turnChart_image {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ turnChart '' standardBall ↔ (0 ≤ x 0 ∧ x 0 ≤ 2) ∧ |x 1| ≤ 3 ∧ |x 2| ≤ 3 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h0 := abs_le.1 (hp 0)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [turnChart_apply]
      simp
      linarith [h0.1]
    · simp only [turnChart_apply]
      simp
      linarith [h0.2]
    · simpa [turnChart] using hp 1
    · simpa [turnChart] using hp 2
  · rintro ⟨⟨h0, h0'⟩, h1, h2⟩
    refine ⟨!₂[3 * (x 0 - 1), x 1, x 2], fun k => ?_, ?_⟩
    · fin_cases k
      · simp
        rw [abs_le]
        constructor <;> linarith
      · simpa using h1
      · simpa using h2
    · ext k
      fin_cases k <;> simp [turnChart]

/-- The image of the standard ball under the chart lies in the standard ball. -/
theorem turnChart_image_subset : turnChart '' standardBall ⊆ standardBall := by
  intro x hx k
  obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := mem_turnChart_image.1 hx
  fin_cases k
  · simp
    rw [abs_le]
    constructor <;> linarith
  · exact h1
  · exact h2

/-- The part in the chart of an angle strip which, seen in the chart, is the strip `σ`. -/
theorem stripSet_angleStrip_inter_turnChart {θ : ℝ → ℝ}
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s, angleStrip θ (1 + 1 / 3 * t, s) = turnChart (σ (t, s)))
    (hmem : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, σ (t, s) ∈ standardBall) :
    stripSet (angleStrip θ) ℓ ∩ turnChart '' standardBall =
      turnChart '' (σ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  rw [stripSet, iUnion_of_empty, union_empty]
  ext x
  constructor
  · rintro ⟨⟨⟨τ, s⟩, ⟨hτ, hs⟩, rfl⟩, hx⟩
    obtain ⟨⟨h0, h2⟩, -, -⟩ := mem_turnChart_image.1 hx
    have e0 : angleStrip θ (τ, s) 0 = τ := by simp [angleStrip]
    rw [e0] at h0 h2
    have ht : 3 * (τ - 1) ∈ Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
    refine ⟨σ (3 * (τ - 1), s), ⟨(3 * (τ - 1), s), ⟨ht, hs⟩, rfl⟩, ?_⟩
    rw [← hσ _ ht s]
    congr 2
    ring
  · rintro ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
    refine ⟨⟨(1 + 1 / 3 * t, s), ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hs⟩, hσ t ht s⟩,
      _, hmem t ht s hs, rfl⟩

/-- Two angle strips whose angles have the same cosine and sine outside the chart sweep out the
same subset outside the chart. -/
theorem stripSet_angleStrip_diff_turnChart {θ θ' : ℝ → ℝ}
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (h : ∀ t, t ∉ Icc (0 : ℝ) 2 →
      Real.cos (θ t) = Real.cos (θ' t) ∧ Real.sin (θ t) = Real.sin (θ' t)) :
    stripSet (angleStrip θ) ℓ \ turnChart '' standardBall =
      stripSet (angleStrip θ') ℓ \ turnChart '' standardBall := by
  have key : ∀ {θ θ' : ℝ → ℝ}, (∀ t, t ∉ Icc (0 : ℝ) 2 →
      Real.cos (θ t) = Real.cos (θ' t) ∧ Real.sin (θ t) = Real.sin (θ' t)) →
      stripSet (angleStrip θ) ℓ \ turnChart '' standardBall ⊆
        stripSet (angleStrip θ') ℓ \ turnChart '' standardBall := by
    intro θ θ' h
    simp only [stripSet, iUnion_of_empty, union_empty]
    rintro x ⟨⟨⟨τ, s⟩, ⟨hτ, hs⟩, rfl⟩, hx⟩
    have hτ' : τ ∉ Icc (0 : ℝ) 2 := by
      intro hmem
      apply hx
      have e0 : angleStrip θ (τ, s) 0 = τ := by simp [angleStrip]
      exact mem_turnChart_image.2 ⟨by rw [e0]; exact hmem, abs_angleStrip_le θ τ (abs_le.2 hs)⟩
    have e := angleStrip_congr (h τ hτ').1 (h τ hτ').2 s
    rw [e] at hx ⊢
    exact ⟨⟨(τ, s), ⟨hτ, hs⟩, rfl⟩, hx⟩
  exact Subset.antisymm (key h) (key fun t ht => ⟨(h t ht).1.symm, (h t ht).2.symm⟩)

/-! ### The model angles -/

/-- The model angle with `k` full turns: it vanishes up to `-2` and is `k` full turns from `0`
on. -/
def turnAngle (k : ℤ) (t : ℝ) : ℝ :=
  k * twistAngle (t + 1)

/-- The model angle with `k` full turns followed by one more full turn, made between `2/3` and
`4/3`. -/
def turnAngleSucc (k : ℤ) (t : ℝ) : ℝ :=
  turnAngle k t + twistAngle (3 * (t - 1))

/-- The model angle is smooth. -/
theorem contDiff_turnAngle (k : ℤ) : ContDiff ℝ ∞ (turnAngle k) :=
  contDiff_const.mul (contDiff_twistAngle.comp (contDiff_id.add contDiff_const))

/-- The model angle with one more turn is smooth. -/
theorem contDiff_turnAngleSucc (k : ℤ) : ContDiff ℝ ∞ (turnAngleSucc k) :=
  (contDiff_turnAngle k).add
    (contDiff_twistAngle.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

/-- The model angle vanishes up to `-2`. -/
theorem turnAngle_of_le (k : ℤ) {t : ℝ} (h : t ≤ -2) : turnAngle k t = 0 := by
  rw [turnAngle, twistAngle_of_le (by linarith), mul_zero]

/-- The model angle is `k` full turns from `0` on. -/
theorem turnAngle_of_nonneg (k : ℤ) {t : ℝ} (h : 0 ≤ t) : turnAngle k t = k * (2 * Real.pi) := by
  rw [turnAngle, twistAngle_of_ge (by linarith)]

/-- Up to `2/3` the model angle with one more turn is the model angle. -/
theorem turnAngleSucc_of_le (k : ℤ) {t : ℝ} (h : t ≤ 2 / 3) :
    turnAngleSucc k t = turnAngle k t := by
  rw [turnAngleSucc, twistAngle_of_le (by linarith), add_zero]

/-- From `4/3` on the model angle with one more turn is `k + 1` full turns. -/
theorem turnAngleSucc_of_ge (k : ℤ) {t : ℝ} (h : 4 / 3 ≤ t) :
    turnAngleSucc k t = (k + 1 : ℤ) * (2 * Real.pi) := by
  rw [turnAngleSucc, twistAngle_of_ge (by linarith), turnAngle_of_nonneg k (by linarith)]
  push_cast
  ring

/-- The model strip with `k` full turns is an embedded band of the standard ball. -/
theorem isStripOn_turnAngle (k : ℤ) (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsStripOn 1 (angleStrip (turnAngle k)) ℓ :=
  isStripOn_angleStrip (contDiff_turnAngle k) (fun _ ht => turnAngle_of_le k ht)
    (fun _ ht => turnAngle_of_nonneg k (by linarith)) ℓ

/-- The model strip with `k` full turns and one more is an embedded band of the standard
ball. -/
theorem isStripOn_turnAngleSucc (k : ℤ) (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsStripOn 1 (angleStrip (turnAngleSucc k)) ℓ :=
  isStripOn_angleStrip (k := k + 1) (contDiff_turnAngleSucc k)
    (fun t ht => by rw [turnAngleSucc_of_le k (by linarith), turnAngle_of_le k ht])
    (fun _ ht => turnAngleSucc_of_ge k (by linarith)) ℓ

/-- Seen in the chart, the model strip is the flat strip. -/
theorem angleStrip_turnAngle_eq (k : ℤ) {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (s : ℝ) :
    angleStrip (turnAngle k) (1 + 1 / 3 * t, s) = turnChart (flatStrip (t, s)) := by
  have hc : Real.cos (turnAngle k (1 + 1 / 3 * t)) = 1 := by
    rw [turnAngle_of_nonneg k (by linarith [ht.1])]
    exact Real.cos_int_mul_two_pi k
  have hs : Real.sin (turnAngle k (1 + 1 / 3 * t)) = 0 := by
    rw [turnAngle_of_nonneg k (by linarith [ht.1])]
    have := Real.sin_add_int_mul_two_pi 0 k
    rwa [zero_add, Real.sin_zero] at this
  have e1 : turnChart (flatStrip (t, s)) = !₂[1 + t / 3, s / 4, 0] := by
    simp [turnChart, flatStrip]
  rw [e1]
  simp only [angleStrip, hc, hs, mul_one, mul_zero]
  rw [show (1 + 1 / 3 * t : ℝ) = 1 + t / 3 by ring]

/-- Seen in the chart, the model strip with one more turn is the twisted strip. -/
theorem angleStrip_turnAngleSucc_eq (k : ℤ) {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (s : ℝ) :
    angleStrip (turnAngleSucc k) (1 + 1 / 3 * t, s) = turnChart (twistedStrip (t, s)) := by
  have e : turnAngleSucc k (1 + 1 / 3 * t) = twistAngle t + k * (2 * Real.pi) := by
    rw [turnAngleSucc, turnAngle_of_nonneg k (by linarith [ht.1]),
      show 3 * (1 + 1 / 3 * t - 1) = t by ring]
    ring
  have hc : Real.cos (turnAngleSucc k (1 + 1 / 3 * t)) = Real.cos (twistAngle t) := by
    rw [e, Real.cos_add_int_mul_two_pi]
  have hs : Real.sin (turnAngleSucc k (1 + 1 / 3 * t)) = Real.sin (twistAngle t) := by
    rw [e, Real.sin_add_int_mul_two_pi]
  have e1 : turnChart (twistedStrip (t, s)) =
      !₂[1 + t / 3, s / 4 * Real.cos (twistAngle t), s / 4 * Real.sin (twistAngle t)] := by
    simp [turnChart, twistedStrip]
  rw [e1]
  simp only [angleStrip, hc, hs]
  rw [show (1 + 1 / 3 * t : ℝ) = 1 + t / 3 by ring]

/-! ### Counting the turns -/

/-- The surgery along the model strip with `k` full turns and one more is obtained from the
surgery along the model strip with `k` full turns by one positive twist of the framing. -/
theorem isFramingTwist_turnAngleSucc [T2Space M] (h : IsWide I o b φ i₀ t₀ c e)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    IsFramingTwist o (surgeryLink h (isStripOn_turnAngle k ℓ))
      (surgeryLink h (isStripOn_turnAngleSucc k ℓ)) := by
  refine isFramingTwist_surgery h (isStripOn_turnAngle k ℓ) (isStripOn_turnAngleSucc k ℓ)
    (h.isOrientedBall.comp_euclidean isOrientedBall_turnChart turnChart_image_subset)
    turnChart_image_subset ?_ ?_ ?_ ?_
  · refine ⟨1, 1 / 3, 1, by norm_num, by simp, fun t ht s _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · linarith [ht.1]
    · linarith [ht.2]
    · rw [one_mul]
      exact angleStrip_turnAngle_eq k ht s
  · rw [flatStrip_image_inter]
    exact stripSet_angleStrip_inter_turnChart ℓ (fun t ht s => angleStrip_turnAngle_eq k ht s)
      fun t ht s hs => flat_mem_standardBall (abs_le.2 ht) (abs_le.2 hs)
  · rw [twistedStrip_image_inter]
    exact stripSet_angleStrip_inter_turnChart ℓ
      (fun t ht s => angleStrip_turnAngleSucc_eq k ht s)
      fun t ht s hs => (isStripOn_twistedStrip ℓ).mem t ht s (abs_le.2 hs)
  · refine stripSet_angleStrip_diff_turnChart ℓ fun t ht => ?_
    rcases lt_or_ge t 0 with h0 | h0
    · rw [turnAngleSucc_of_le k (by linarith)]
      exact ⟨rfl, rfl⟩
    · have h2 : 2 < t := by
        by_contra hcon
        exact ht ⟨h0, not_lt.1 hcon⟩
      have h1 := cos_sin_of_turns (θ := turnAngle k) (fun _ ht => turnAngle_of_le k ht)
        (fun _ ht => turnAngle_of_nonneg k (by linarith)) t
        (le_trans h2.le (le_abs_self t))
      have h1' := cos_sin_of_turns (θ := turnAngleSucc k) (k := k + 1)
        (fun t ht => by rw [turnAngleSucc_of_le k (by linarith), turnAngle_of_le k ht])
        (fun _ ht => turnAngleSucc_of_ge k (by linarith)) t (le_trans h2.le (le_abs_self t))
      exact ⟨h1.1.trans h1'.1.symm, h1.2.trans h1'.2.symm⟩

section Apply

variable [T2Space M] {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {f : FramedLink I M → N} {u : Rˣ}

/-- Let `f` be a function of framed links with values in a module which is constant on isotopy
classes and which a positive twist of the framing multiplies by the unit `u`.  Then the value of
`f` on the surgery along the model strip with `k` full turns is `u ^ k` times its value on the
surgery along the flat strip. -/
theorem apply_surgeryLink_turnAngle (h : IsWide I o b φ i₀ t₀ c e)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (htw : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (u : R) • f L)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    f (surgeryLink h (isStripOn_turnAngle k ℓ)) =
      ((u ^ k : Rˣ) : R) • f (surgeryLink h (isStripOn_flat ℓ)) := by
  have hstep : ∀ j : ℤ, f (surgeryLink h (isStripOn_turnAngle (j + 1) ℓ)) =
      (u : R) • f (surgeryLink h (isStripOn_turnAngle j ℓ)) := by
    intro j
    rw [← htw _ _ (isFramingTwist_turnAngleSucc h ℓ j)]
    exact hiso _ _
      ((stripIsotopic_angleStrip (k := j + 1) (contDiff_turnAngle (j + 1))
        (contDiff_turnAngleSucc j) (fun _ ht => turnAngle_of_le (j + 1) ht)
        (fun _ ht => turnAngle_of_nonneg (j + 1) (by linarith))
        (fun t ht => by rw [turnAngleSucc_of_le j (by linarith), turnAngle_of_le j ht])
        (fun _ ht => turnAngleSucc_of_ge j (by linarith)) ℓ).isotopic h
        (isStripOn_turnAngle (j + 1) ℓ) (isStripOn_turnAngleSucc j ℓ))
  induction k using Int.induction_on with
  | zero =>
    have e : angleStrip (turnAngle 0) =
        fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) := by
      funext q
      simp [angleStrip, turnAngle]
    rw [surgeryLink_congr h (isStripOn_turnAngle 0 ℓ) (isStripOn_flat ℓ) (by rw [e])]
    simp
  | succ i ih =>
    rw [hstep, ih, zpow_add_one, Units.val_mul, smul_smul, mul_comm]
  | pred i ih =>
    have h1 := hstep (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h1
    have h2 : f (surgeryLink h (isStripOn_turnAngle (-(i : ℤ) - 1) ℓ)) =
        ((u⁻¹ : Rˣ) : R) • (u : R) • f (surgeryLink h (isStripOn_turnAngle (-(i : ℤ) - 1) ℓ)) := by
      rw [smul_smul, Units.inv_mul, one_smul]
    rw [h2, ← h1, smul_smul, zpow_sub_one, Units.val_mul, mul_comm]

/-- **Counting the turns.**  Let `f` be a function of framed links with values in a module which
is constant on isotopy classes and which a positive twist of the framing multiplies by the unit
`u`.  Then the value of `f` on the surgery along a strip which makes `k` full turns about its
axis is `u ^ k` times its value on the surgery along the flat strip. -/
theorem apply_surgeryLink_angleStrip (h : IsWide I o b φ i₀ t₀ c e)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (htw : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (u : R) • f L)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (h0 : ∀ t, t ≤ -2 → θ t = 0)
    (h1 : ∀ t, 2 ≤ t → θ t = k * (2 * Real.pi)) :
    f (surgeryLink h (isStripOn_angleStrip hθ h0 h1 ℓ)) =
      ((u ^ k : Rˣ) : R) • f (surgeryLink h (isStripOn_flat ℓ)) := by
  rw [← apply_surgeryLink_turnAngle h hiso htw ℓ k]
  exact hiso _ _
    ((stripIsotopic_angleStrip hθ (contDiff_turnAngle k) h0 h1
      (fun _ ht => turnAngle_of_le k ht) (fun _ ht => turnAngle_of_nonneg k (by linarith))
      ℓ).isotopic h (isStripOn_angleStrip hθ h0 h1 ℓ) (isStripOn_turnAngle k ℓ))

end Apply

/-- **Counting the turns in the Kauffman bracket skein module.**  The surgery along a strip which
makes `k` full turns about its axis has the class `(-A³)^k` times the class of the surgery along
the flat strip. -/
theorem mk_surgeryLink_angleStrip [T2Space M] (h : IsWide I o b φ i₀ t₀ c e) (R : Type*)
    [CommRing R] (A : Rˣ) (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (h0 : ∀ t, t ≤ -2 → θ t = 0)
    (h1 : ∀ t, 2 ≤ t → θ t = k * (2 * Real.pi)) :
    SkeinModule.mk o R A (surgeryLink h (isStripOn_angleStrip hθ h0 h1 ℓ)) =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A (surgeryLink h (isStripOn_flat ℓ)) :=
  apply_surgeryLink_angleStrip h (fun _ _ hL => SkeinModule.mk_eq_of_isotopic o R A hL)
    (fun _ _ hL => by
      rw [SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist o R A hL, Units.val_neg,
        Units.val_pow_eq_pow_val, neg_smul])
    ℓ hθ h0 h1

end Skein.StripSurgery
