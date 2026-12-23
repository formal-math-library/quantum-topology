/-
The two loops of the plumbing of two bands in polar form.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Common
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.PolarPair

/-!
# The two loops of the plumbing in polar form

The images in the plane of the lifts `Skein.TwicePuncturedDisc.Plumbing.loopY` and
`Skein.TwicePuncturedDisc.Plumbing.loopX` are star-shaped about the centres `(2, 0)` and `(-2, 0)`
of the two holes of the twice-punctured disc.  They are moved along the rays from these centres to
two circles.

## Main definitions and results

* `Skein.TwicePuncturedDisc.Plumbing.IsLoopPolar`,
  `Skein.TwicePuncturedDisc.Plumbing.exists_isLoopPolar`: the polar forms of the two images.
* `Skein.TwicePuncturedDisc.segment_mem_interior_twicePuncturedDisc`: radial segments in the
  interior of the twice-punctured disc.
-/

open scoped Manifold ContDiff
open Real Set TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- **Radial segments.**  Let `(a, 0)` be the centre of one of the two holes of the twice-punctured
disc and let `(a + ρ c, ρ s)` and `(a + ρ' c, ρ' s)`, with `(c, s)` a unit vector and `ρ`, `ρ'`
positive, be points of the interior of the disc.  If the second is at distance less than `3` from
`(a, 0)`, and the first at distance at most `3` or in a direction with `16 s² > 1`, the segment
between the two points lies in the interior of the twice-punctured disc. -/
theorem segment_mem_interior_twicePuncturedDisc {a ρ ρ' c s u : ℝ} (ha : a = 2 ∨ a = -2)
    (hcs : c ^ 2 + s ^ 2 = 1) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hu : u ∈ Icc (0 : ℝ) 1)
    (hmem : !₂[a + ρ * c, ρ * s] ∈ Opens.interior twicePuncturedDisc)
    (hmem' : !₂[a + ρ' * c, ρ' * s] ∈ Opens.interior twicePuncturedDisc) (h3 : ρ' < 3)
    (hfar : ρ ≤ 3 ∨ 1 < 16 * s ^ 2) :
    !₂[a + ((1 - u) * ρ + u * ρ') * c, ((1 - u) * ρ + u * ρ') * s] ∈
      Opens.interior twicePuncturedDisc := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simpa using hmem
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hmem
  obtain ⟨h16', h1', h2'⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hmem'
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hsq : ∀ τ : ℝ, (τ * c) ^ 2 + (τ * s) ^ 2 = τ ^ 2 := fun τ => by
    linear_combination τ ^ 2 * hcs
  have hρ1 : 1 < ρ := by
    refine lt_of_pow_lt_pow_left₀ 2 hρ.le ?_
    rcases ha with rfl | rfl <;> linarith [hsq ρ]
  have hρ1' : 1 < ρ' := by
    refine lt_of_pow_lt_pow_left₀ 2 hρ'.le ?_
    rcases ha with rfl | rfl <;> linarith [hsq ρ']
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (1 - u) * ρ + u * ρ' := ⟨_, rfl⟩
  rw [← hσ]
  have hσ1 : 1 < σ := by
    rw [hσ]
    linarith [mul_nonneg hu1 (sub_nonneg.2 hρ1.le), mul_pos hu0 (sub_pos.2 hρ1')]
  have hσ3 : σ < 3 ∨ 1 < 16 * s ^ 2 := by
    refine hfar.imp_left fun hf => ?_
    rw [hσ]
    linarith [mul_nonneg hu1 (sub_nonneg.2 hf), mul_pos hu0 (sub_pos.2 h3)]
  have hconv : σ ^ 2 = (1 - u) * ρ ^ 2 + u * ρ' ^ 2 - u * (1 - u) * (ρ - ρ') ^ 2 := by
    rw [hσ]
    ring
  have hconv' := mul_nonneg (mul_nonneg hu0.le hu1) (sq_nonneg (ρ - ρ'))
  have hσc : σ * c = (1 - u) * (ρ * c) + u * (ρ' * c) := by
    rw [hσ]
    ring
  have hc1 : c ≤ 1 := by linarith [sq_nonneg s, sq_nonneg (c - 1)]
  have hc2 : -1 ≤ c := by linarith [sq_nonneg s, sq_nonneg (c + 1)]
  have hin : (a + σ * c) ^ 2 + (σ * s) ^ 2 < 16 := by
    have e : ∀ τ : ℝ, (a + τ * c) ^ 2 + (τ * s) ^ 2 = 4 + 2 * a * (τ * c) + τ ^ 2 := fun τ => by
      rcases ha with rfl | rfl <;> linear_combination τ ^ 2 * hcs
    rw [e] at h16 h16' ⊢
    rw [hσc, hconv]
    linarith [mul_nonneg hu1 (sub_nonneg.2 h16.le), mul_pos hu0 (sub_pos.2 h16')]
  have hout : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → 1 < 16 + 8 * ε * (σ * c) + σ ^ 2 := by
    intro ε hε
    rcases hσ3 with h | h
    · have h35 := mul_pos (sub_pos.2 h) (by linarith : 0 < 5 - σ)
      rcases hε with rfl | rfl
      · linarith [mul_nonneg (by linarith : 0 ≤ σ) (by linarith : 0 ≤ 1 + c)]
      · linarith [mul_nonneg (by linarith : 0 ≤ σ) (by linarith : 0 ≤ 1 - c)]
    · have hc : 16 * c ^ 2 < 15 := by linarith
      rcases hε with rfl | rfl
      · linarith [sq_nonneg (σ + 4 * c)]
      · linarith [sq_nonneg (σ - 4 * c)]
  have hσ2 : 1 < σ ^ 2 := one_lt_pow₀ hσ1 two_ne_zero
  refine mk_mem_interior_twicePuncturedDisc hin ?_ ?_
  · rcases ha with rfl | rfl
    · linarith [hsq σ, hout 1 (Or.inl rfl)]
    · linarith [hsq σ]
  · rcases ha with rfl | rfl
    · linarith [hsq σ]
    · linarith [hsq σ, hout (-1) (Or.inr rfl)]

end Skein.TwicePuncturedDisc

namespace Skein.TwicePuncturedDisc.Plumbing

/-- The radii `ρ` and the angles `φ`, with derivatives `φ'`, are polar forms of the images in the
plane of the lifts `Skein.TwicePuncturedDisc.Plumbing.loopY` and
`Skein.TwicePuncturedDisc.Plumbing.loopX` about the centres `(2, 0)` and `(-2, 0)` of the holes. -/
structure IsLoopPolar (ρ φ φ' : Fin 2 → ℝ → ℝ) : Prop where
  /-- The radii are smooth. -/
  contDiff_radius : ∀ i, ContDiff ℝ ∞ (ρ i)
  /-- The angles are smooth. -/
  contDiff_angle : ∀ i, ContDiff ℝ ∞ (φ i)
  /-- The radii have period `1`. -/
  radius_add_one : ∀ i t, ρ i (t + 1) = ρ i t
  /-- The angles gain `2π` in a period. -/
  angle_add_one : ∀ i t, φ i (t + 1) = φ i t + 2 * π
  /-- The derivatives of the angles. -/
  hasDerivAt_angle : ∀ i t, HasDerivAt (φ i) (φ' i t) t
  /-- The angles are increasing. -/
  deriv_angle_pos : ∀ i t, 0 < φ' i t
  /-- The radii are positive. -/
  radius_pos : ∀ i t, 0 < ρ i t
  /-- Each point is at distance at most `3` from the centre, or in a direction which misses the
  other hole. -/
  far : ∀ i t, ρ i t ≤ 3 ∨ 1 < 16 * sin (φ i t) ^ 2
  /-- The points of the images. -/
  planeMap_eq : ∀ i t, planeMap (![loopY, loopX] i t) =
    !₂[![2, -2] i + ρ i t * cos (φ i t), ρ i t * sin (φ i t)]

/-- **The two loops in polar form.**  The images of the two lifts are closed curves with positive
radii and increasing angles about the centres of the holes. -/
theorem exists_isLoopPolar : ∃ ρ φ φ' : Fin 2 → ℝ → ℝ, IsLoopPolar ρ φ φ' := by
  obtain ⟨t₀, hray⟩ := exists_ray_loopY
  have hsm : ContDiff ℝ ∞ fun s => planeMap (loopY s) :=
    contDiff_iff_contDiffAt.2 fun s =>
      (contDiffAt_planeMap (loopY_mem s)).comp s contDiff_loopY.contDiffAt
  have hx : ContDiff ℝ ∞ fun s => planeMap (loopY s) 0 := contDiff_euclidean.1 hsm 0
  have hy : ContDiff ℝ ∞ fun s => planeMap (loopY s) 1 := contDiff_euclidean.1 hsm 1
  have hN : ∀ t, 0 < (planeMap (loopY t) 0 - 2) ^ 2 + planeMap (loopY t) 1 ^ 2 := fun t => by
    have hmem := planeMap_mem_interior (loopY_mem t)
    rw [planeMap_eq_mk] at hmem
    linarith [(sq_lt_of_mk_mem_interior_twicePuncturedDisc hmem).2.2]
  obtain ⟨φ, φ', hφs, hφd, hφpos, hφp, hpol⟩ := exists_angle_of_ray
    (X := fun t => planeMap (loopY t) 0 - 2) (Y := fun t => planeMap (loopY t) 1) (t₀ := t₀)
    (hx.sub contDiff_const) hy (fun t => by simp only [planeMap_loopY_add_one])
    (fun t => by simp only [planeMap_loopY_add_one]) hN
    (fun t => by
      simp only [deriv_sub_const]
      exact star_loopY t) hray
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ,
      ρ = fun t => √((planeMap (loopY t) 0 - 2) ^ 2 + planeMap (loopY t) 1 ^ 2) := ⟨_, rfl⟩
  have hρs : ContDiff ℝ ∞ ρ := by
    rw [hρ]
    exact (((hx.sub contDiff_const).pow 2).add (hy.pow 2)).sqrt fun t => (hN t).ne'
  have hρp : ∀ t, ρ (t + 1) = ρ t := fun t => by simp only [hρ, planeMap_loopY_add_one]
  have hρ0 : ∀ t, 0 < ρ t := fun t => by
    rw [hρ]
    exact Real.sqrt_pos.2 (hN t)
  have hY : ∀ t, planeMap (loopY t) = !₂[2 + ρ t * cos (φ t), ρ t * sin (φ t)] := fun t => by
    rw [planeMap_eq_mk, euclidean_two_eq_iff, hρ]
    exact ⟨by linarith [(hpol t).1], (hpol t).2⟩
  have hfar : ∀ t, ρ t ≤ 3 ∨ 1 < 16 * sin (φ t) ^ 2 := fun t => by
    have h := far_loopY t
    have hcs := sin_sq_add_cos_sq (φ t)
    rw [hY] at h
    have e : (2 + ρ t * cos (φ t) - 2) ^ 2 + (ρ t * sin (φ t)) ^ 2 = ρ t ^ 2 := by
      linear_combination ρ t ^ 2 * hcs
    change (2 + ρ t * cos (φ t) - 2) ^ 2 + (ρ t * sin (φ t)) ^ 2 ≤ 9 ∨
      (2 + ρ t * cos (φ t) - 2) ^ 2 + (ρ t * sin (φ t)) ^ 2 < 16 * (ρ t * sin (φ t)) ^ 2 at h
    rw [e] at h
    rcases h with h | h
    · exact Or.inl (by nlinarith [hρ0 t])
    · refine Or.inr (lt_of_mul_lt_mul_left (a := ρ t ^ 2) ?_ (sq_nonneg _))
      linarith
  refine ⟨![ρ, fun t => ρ (-t)], ![φ, fun t => π - φ (-t)], ![φ', fun t => φ' (-t)],
    fun i => ?_, fun i => ?_, fun i t => ?_, fun i t => ?_, fun i t => ?_, fun i t => ?_,
    fun i t => ?_, fun i t => ?_, fun i t => ?_⟩ <;> fin_cases i
  · exact hρs
  · exact hρs.comp contDiff_neg
  · exact hφs
  · exact contDiff_const.sub (hφs.comp contDiff_neg)
  · exact hρp t
  · change ρ (-(t + 1)) = ρ (-t)
    rw [← hρp (-(t + 1))]
    congr 1
    ring
  · exact hφp t
  · change π - φ (-(t + 1)) = π - φ (-t) + 2 * π
    have := hφp (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at this
    linarith
  · exact hφd t
  · change HasDerivAt (fun t => π - φ (-t)) (φ' (-t)) t
    have := ((hφd (-t)).scomp t (hasDerivAt_neg t)).const_sub π
    simpa using this
  · exact hφpos t
  · exact hφpos (-t)
  · exact hρ0 t
  · exact hρ0 (-t)
  · exact hfar t
  · change ρ (-t) ≤ 3 ∨ 1 < 16 * sin (π - φ (-t)) ^ 2
    rw [sin_pi_sub]
    exact hfar (-t)
  · exact hY t
  · change planeMap (loopX t) = !₂[-2 + ρ (-t) * cos (π - φ (-t)), ρ (-t) * sin (π - φ (-t))]
    rw [planeMap_loopX, hY, cos_pi_sub, sin_pi_sub, euclidean_two_eq_iff]
    refine ⟨?_, rfl⟩
    change -(2 + ρ (-t) * cos (φ (-t))) = _
    ring

namespace IsLoopPolar

variable {ρ φ φ' : Fin 2 → ℝ → ℝ}

/-- The points of the two loops lie in the interior of the twice-punctured disc. -/
theorem mem_interior (h : IsLoopPolar ρ φ φ') (i : Fin 2) (t : ℝ) :
    !₂[![2, -2] i + ρ i t * cos (φ i t), ρ i t * sin (φ i t)] ∈
      Opens.interior twicePuncturedDisc := by
  rw [← h.planeMap_eq]
  fin_cases i
  exacts [planeMap_mem_interior (loopY_mem t), planeMap_mem_interior (loopX_mem t)]

/-- The coordinates of the points of the first loop. -/
theorem right (h : IsLoopPolar ρ φ φ') (t : ℝ) : planeMap (loopY t) 0 = 2 + ρ 0 t * cos (φ 0 t) ∧
    planeMap (loopY t) 1 = ρ 0 t * sin (φ 0 t) := by
  have e : planeMap (loopY t) = !₂[2 + ρ 0 t * cos (φ 0 t), ρ 0 t * sin (φ 0 t)] :=
    h.planeMap_eq 0 t
  rw [e]
  exact ⟨rfl, rfl⟩

/-- The coordinates of the points of the second loop. -/
theorem left (h : IsLoopPolar ρ φ φ') (t : ℝ) : planeMap (loopX t) 0 = -2 + ρ 1 t * cos (φ 1 t) ∧
    planeMap (loopX t) 1 = ρ 1 t * sin (φ 1 t) := by
  have e : planeMap (loopX t) = !₂[-2 + ρ 1 t * cos (φ 1 t), ρ 1 t * sin (φ 1 t)] :=
    h.planeMap_eq 1 t
  rw [e]
  exact ⟨rfl, rfl⟩

/-- The low points of the first loop. -/
theorem right_low (h : IsLoopPolar ρ φ φ') (t : ℝ) (h2 : 2 + ρ 0 t * cos (φ 0 t) ≤ 2)
    (h0 : 0 < ρ 0 t * sin (φ 0 t)) (h1 : ρ 0 t * sin (φ 0 t) ≤ 4 / 5) :
    2 + ρ 0 t * cos (φ 0 t) + 3 / 4 * (ρ 0 t * sin (φ 0 t)) < 1 / 8 := by
  obtain ⟨e0, e1⟩ := h.right t
  rw [← e0] at h2 ⊢
  rw [← e1] at h0 h1 ⊢
  exact low_loopY h2 h0 h1

/-- The low points of the second loop. -/
theorem left_low (h : IsLoopPolar ρ φ φ') (t : ℝ) (h2 : -2 ≤ -2 + ρ 1 t * cos (φ 1 t))
    (h0 : 0 < ρ 1 t * sin (φ 1 t)) (h1 : ρ 1 t * sin (φ 1 t) ≤ 4 / 5) :
    -(-2 + ρ 1 t * cos (φ 1 t)) + 3 / 4 * (ρ 1 t * sin (φ 1 t)) < 1 / 8 := by
  obtain ⟨e0, e1⟩ := h.left t
  rw [← e0, planeMap_loopX_zero] at h2 ⊢
  rw [← e1, planeMap_loopX_one] at h0 h1 ⊢
  rw [neg_neg]
  exact low_loopY (by linarith) h0 h1

/-- The first loop lies to the right of the line `x = -2`. -/
theorem right_gt (h : IsLoopPolar ρ φ φ') (t : ℝ) : -2 < 2 + ρ 0 t * cos (φ 0 t) := by
  rw [← (h.right t).1]
  exact neg_two_lt_loopY t

/-- The second loop lies to the left of the line `x = 2`. -/
theorem left_lt (h : IsLoopPolar ρ φ φ') (t : ℝ) : -2 + ρ 1 t * cos (φ 1 t) < 2 := by
  rw [← (h.left t).1, planeMap_loopX_zero]
  linarith [neg_two_lt_loopY (-t)]

end IsLoopPolar

end Skein.TwicePuncturedDisc.Plumbing
