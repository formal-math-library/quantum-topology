/-
A half twist of the standard pair of pants with sloping ends, and its isotopy to any planar
half twist.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.Lemmas.PlanarDomain.Diffeo.Isotopy
import Canon.Lemmas.ShortProofs.TuraevViro.TwistArcs.PlaneTwist

/-!
# A half twist with sloping ends

The half twist of `Surface.PlanarHalfTwist` is flat at the three circles of the standard pair of
pants, so an arc and its images leave a circle in one direction.  Here the angles are ramps, of
nonzero slope at the circles.  On the pair of pants the map is isotopic, by maps of the pair of
pants which fix the three circles, to every clockwise planar half twist.

## Main definitions

* `ShortProofs.TuraevViroExtended.slopingHalfTwist`: the half twist with sloping ends.

## Main results

* `ShortProofs.TuraevViroExtended.slopingHalfTwist_mem_iff`: it keeps the pair of pants.
* `ShortProofs.TuraevViroExtended.exists_pants_isotopy`: the isotopy to a planar half twist.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The closed unit disc without the open discs of radius `1 / 12` about `-c` and `c`. -/
def pantsAt (c : ℂ) : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + c‖ ∧ 1 / 12 ≤ ‖z - c‖}

/-- The angle about the origin: `-π` up to the radius `13 / 32` and sloping to `0` at `1`. -/
def waistSlope (t : ℝ) : ℝ := -Real.pi * (1 - ramp ((13 / 32) ^ 2) 1 t)

/-- The angle about a leg: `0` from the radius `3 / 16` on and sloping to `π` at `1 / 12`. -/
def legSlope (t : ℝ) : ℝ := Real.pi * ramp (9 / 256) (1 / 144) t

/-- Up to the radius `13 / 32` the waist angle is `-π`. -/
theorem waistSlope_of_le {t : ℝ} (h : t ≤ (13 / 32) ^ 2) : waistSlope t = -Real.pi := by
  rw [waistSlope, ramp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

/-- At the radius `1` the waist angle is `0`. -/
theorem waistSlope_one : waistSlope 1 = 0 := by
  rw [waistSlope, ramp_right (by norm_num), sub_self, mul_zero]

/-- From the radius `3 / 16` on the leg angle is `0`. -/
theorem legSlope_of_ge {t : ℝ} (h : 9 / 256 ≤ t) : legSlope t = 0 := by
  rw [legSlope, ramp_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by linarith) (by norm_num)),
    mul_zero]

/-- At the radius `1 / 12` the leg angle is `π`. -/
theorem legSlope_inner : legSlope (1 / 144) = Real.pi := by
  rw [legSlope, ramp_right (by norm_num), mul_one]

/-- The waist angle is smooth. -/
theorem contDiff_waistSlope : ContDiff ℝ ∞ waistSlope :=
  contDiff_const.mul (contDiff_const.sub (contDiff_ramp _ _))

/-- The leg angle is smooth. -/
theorem contDiff_legSlope : ContDiff ℝ ∞ legSlope :=
  contDiff_const.mul (contDiff_ramp _ _)

/-- The half twist with sloping ends in the course of its time. -/
def slopingPath (p : ℝ × ℂ) : ℂ :=
  planeTwist 0 (p.1 • waistSlope)
    (planeTwist (1 / 4) (p.1 • legSlope) (planeTwist (-(1 / 4)) (p.1 • legSlope) p.2))

/-- The inverse of `slopingPath`, time by time. -/
def slopingPathInv (p : ℝ × ℂ) : ℂ :=
  planeTwist (-(1 / 4)) ((-p.1) • legSlope)
    (planeTwist (1 / 4) ((-p.1) • legSlope) (planeTwist 0 ((-p.1) • waistSlope) p.2))

/-- The two families are inverse at every time. -/
theorem slopingPath_inverse (s : ℝ) (z : ℂ) :
    slopingPathInv (s, slopingPath (s, z)) = z ∧ slopingPath (s, slopingPathInv (s, z)) = z := by
  constructor <;> simp only [slopingPath, slopingPathInv, neg_smul] <;>
    simp only [planeTwist_neg, planeTwist_neg']

/-- The half twist with sloping ends starts at the identity. -/
theorem slopingPath_zero (z : ℂ) : slopingPath (0, z) = z := by
  simp [slopingPath, planeTwist]

/-- The family is smooth. -/
theorem contDiff_slopingPath : ContDiff ℝ ∞ slopingPath :=
  (contDiff_planeTwist_smul 0 contDiff_waistSlope).comp (contDiff_fst.prodMk
    ((contDiff_planeTwist_smul _ contDiff_legSlope).comp (contDiff_fst.prodMk
      (contDiff_planeTwist_smul _ contDiff_legSlope))))

/-- The inverse family is smooth. -/
theorem contDiff_slopingPathInv : ContDiff ℝ ∞ slopingPathInv :=
  (contDiff_planeTwist_smul _ contDiff_legSlope).comp (contDiff_fst.neg.prodMk
    ((contDiff_planeTwist_smul _ contDiff_legSlope).comp (contDiff_fst.neg.prodMk
      ((contDiff_planeTwist_smul 0 contDiff_waistSlope).comp
        (contDiff_fst.neg.prodMk contDiff_snd)))))

/-- A leg twist moves only the points at distance below `3 / 16` from its centre. -/
theorem legTwist_of_le {c z : ℂ} (s : ℝ) (h : 3 / 16 ≤ ‖z - c‖) :
    planeTwist c (s • legSlope) z = z :=
  planeTwist_of_eq_zero (by
    rw [Pi.smul_apply, legSlope_of_ge (by nlinarith [norm_nonneg (z - c)]), smul_zero])

/-- A leg twist keeps the outer circle and the two inner ones. -/
theorem legTwist_le_iff {c : ℂ} (hc : ‖c‖ = 1 / 4) (s : ℝ) (z : ℂ) :
    (‖planeTwist c (s • legSlope) z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
    (1 / 12 ≤ ‖planeTwist c (s • legSlope) z + c‖ ↔ 1 / 12 ≤ ‖z + c‖) ∧
    ‖planeTwist c (s • legSlope) z - c‖ = ‖z - c‖ := by
  have hd := norm_planeTwist_sub c (s • legSlope) z
  rcases le_or_gt (3 / 16) ‖z - c‖ with h | h
  · rw [legTwist_of_le s h]
    exact ⟨Iff.rfl, Iff.rfl, rfl⟩
  · have key : ∀ w : ℂ, ‖w - c‖ < 3 / 16 → ‖w‖ ≤ 1 ∧ 1 / 12 ≤ ‖w + c‖ := fun w hw => by
      have h1 := norm_le_norm_add_norm_sub' w c
      have h2 : ‖c + c‖ ≤ ‖w + c‖ + ‖w - c‖ := by
        simpa using norm_sub_le (w + c) (w - c)
      have h3 : ‖c + c‖ = 1 / 2 := by rw [← two_mul, norm_mul, hc]; norm_num
      constructor <;> linarith
    exact ⟨iff_of_true (key _ (hd.trans_lt h)).1 (key z h).1,
      iff_of_true (key _ (hd.trans_lt h)).2 (key z h).2, hd⟩

/-- The place of the leg that starts at `1 / 4`, turned clockwise by `πs`. -/
def movingLeg (s : ℝ) : ℂ := Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * s * Complex.I) / 4

/-- The moving leg keeps the distance `1 / 4` from the origin. -/
theorem norm_movingLeg (s : ℝ) : ‖movingLeg s‖ = 1 / 4 := by
  rw [movingLeg, norm_div, show ((-1 : ℝ) : ℂ) * Real.pi * s * Complex.I =
    ((-(Real.pi * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The waist twist keeps the outer circle and carries the inner ones to the turned legs. -/
theorem waistTwist_le_iff (s : ℝ) {c d : ℂ} (hc : ‖c‖ = 1 / 4)
    (hd : d = Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * s * Complex.I) * c) (z : ℂ) :
    1 / 12 ≤ ‖planeTwist 0 (s • waistSlope) z - d‖ ↔ 1 / 12 ≤ ‖z - c‖ := by
  have hn : ‖planeTwist 0 (s • waistSlope) z‖ = ‖z‖ := by
    simpa using norm_planeTwist_sub 0 (s • waistSlope) z
  have hd' : ‖d‖ = 1 / 4 := by
    rw [hd, norm_mul, hc, show ((-1 : ℝ) : ℂ) * Real.pi * s * Complex.I =
      ((-(Real.pi * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      one_mul]
  rcases le_or_gt ‖z‖ (13 / 32) with h | h
  · have e : (s • waistSlope) (‖z - 0‖ ^ 2) = -(Real.pi * s) := by
      rw [Pi.smul_apply, sub_zero, waistSlope_of_le (by nlinarith [norm_nonneg z]), smul_eq_mul]
      ring
    rw [planeTwist_of_eq e, hd, show ((-1 : ℝ) : ℂ) * Real.pi * s * Complex.I =
      ((-(Real.pi * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, sub_zero, zero_add, ← mul_sub,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · have h1 := norm_le_norm_add_norm_sub' z c
    have h2 := norm_le_norm_add_norm_sub' (planeTwist 0 (s • waistSlope) z) d
    exact iff_of_true (by linarith) (by linarith)

/-- The half twist with sloping ends maps the standard pair of pants onto the turned one. -/
theorem slopingPath_mem_iff (s : ℝ) (z : ℂ) :
    slopingPath (s, z) ∈ pantsAt (movingLeg s) ↔ z ∈ pantsAt (1 / 4) := by
  have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hq' : ‖(-(1 / 4) : ℂ)‖ = 1 / 4 := by norm_num
  set w := planeTwist (-(1 / 4)) (s • legSlope) z with hw
  set v := planeTwist (1 / 4) (s • legSlope) w with hv
  obtain ⟨a1, a2, a3⟩ := legTwist_le_iff hq' s z
  obtain ⟨b1, b2, b3⟩ := legTwist_le_iff hq s w
  rw [← hw] at a1 a2 a3
  rw [← hv] at b1 b2 b3
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at a2
  simp only [sub_neg_eq_add] at a3
  have hT : slopingPath (s, z) = planeTwist 0 (s • waistSlope) v := rfl
  have hn : ‖planeTwist 0 (s • waistSlope) v‖ = ‖v‖ := by
    simpa using norm_planeTwist_sub 0 (s • waistSlope) v
  have e1 := waistTwist_le_iff s hq (d := movingLeg s) (by rw [movingLeg]; ring) v
  have e2 := waistTwist_le_iff s hq' (d := -movingLeg s) (by rw [movingLeg]; ring) v
  simp only [sub_neg_eq_add] at e2
  simp only [pantsAt, mem_ofPred_eq, hT, hn, e1, e2, b1, b2, b3, a1, a2, a3]

/-- A point of the outer circle is fixed at all times. -/
theorem slopingPath_outer (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : slopingPath (s, z) = z := by
  have h : ∀ c : ℂ, ‖c‖ = 1 / 4 → planeTwist c (s • legSlope) z = z := fun c hc =>
    legTwist_of_le s (by linarith [norm_le_norm_add_norm_sub' z c])
  simp only [slopingPath]
  rw [h _ (by norm_num), h _ (by norm_num)]
  exact planeTwist_of_eq_zero (by simp [hz, waistSlope_one])

/-- The inner circles are translated with the moving legs. -/
theorem slopingPath_inner (s : ℝ) {u : ℂ} (hu : ‖u‖ = 1 / 12) :
    slopingPath (s, -(1 / 4) + u) = -movingLeg s + u ∧
      slopingPath (s, 1 / 4 + u) = movingLeg s + u := by
  set e := Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I) with he
  have leg : ∀ c : ℂ, planeTwist c (s • legSlope) (c + u) = c + e * u := fun c => by
    rw [planeTwist_of_eq (θ := Real.pi * s) (by
      rw [add_sub_cancel_left, hu, Pi.smul_apply, smul_eq_mul,
        show ((1 : ℝ) / 12) ^ 2 = 1 / 144 by norm_num, legSlope_inner, mul_comm]),
      add_sub_cancel_left]
  have hne : ‖e * u‖ = 1 / 12 := by
    rw [norm_mul, hu, he, Complex.norm_exp_ofReal_mul_I, one_mul]
  have other : ∀ c v : ℂ, ‖c‖ = 1 / 4 → ‖v‖ = 1 / 12 →
      planeTwist c (s • legSlope) (-c + v) = -c + v := fun c v hc hv => by
    refine legTwist_of_le s ?_
    have h2 : ‖c + c‖ = 1 / 2 := by rw [← two_mul, norm_mul, hc]; norm_num
    have h3 : ‖v - (-c + v - c)‖ ≤ ‖v‖ + ‖-c + v - c‖ := norm_sub_le _ _
    rw [show v - (-c + v - c) = c + c by ring] at h3
    linarith
  have waist : ∀ c : ℂ, ‖c‖ = 1 / 4 → planeTwist 0 (s • waistSlope) (c + e * u) =
      Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * s * Complex.I) * c + u := fun c hc => by
    have hle := norm_add_le c (e * u)
    rw [planeTwist_of_eq (θ := -(Real.pi * s)) (by
      rw [sub_zero, Pi.smul_apply, waistSlope_of_le (by nlinarith [norm_nonneg (c + e * u)]),
        smul_eq_mul]; ring), sub_zero, zero_add,
      show ((-1 : ℝ) : ℂ) * Real.pi * s * Complex.I =
        ((-(Real.pi * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_add, he, ← mul_assoc,
      ← Complex.exp_add]
    simp
  constructor <;> simp only [slopingPath]
  · have o := other (1 / 4) (e * u) (by norm_num) hne
    rw [leg, o, waist _ (by norm_num), movingLeg]
    ring
  · have o := other (-(1 / 4)) u (by norm_num) hu
    rw [neg_neg] at o
    rw [o, leg, waist _ (by norm_num), movingLeg]
    ring

/-- The half twist with sloping ends. -/
def slopingHalfTwist : ℂ ≃ₜ ℂ where
  toFun z := slopingPath (1, z)
  invFun z := slopingPathInv (1, z)
  left_inv z := (slopingPath_inverse 1 z).1
  right_inv z := (slopingPath_inverse 1 z).2
  continuous_toFun := contDiff_slopingPath.continuous.comp (Continuous.prodMk_right 1)
  continuous_invFun := contDiff_slopingPathInv.continuous.comp (Continuous.prodMk_right 1)

/-- The half twist with sloping ends is an orientation-preserving diffeomorphism. -/
theorem isOrientedDiffeo_slopingHalfTwist :
    PlaneDiffeo.IsOrientedDiffeo slopingHalfTwist := by
  obtain ⟨F, hF, hFe⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy contDiff_slopingPath
    contDiff_slopingPathInv slopingPath_inverse slopingPath_zero
  rwa [show slopingHalfTwist = F from Homeomorph.ext fun z => (hFe z).symm]

/-- The moving leg ends at `-1 / 4`. -/
theorem movingLeg_one : movingLeg 1 = -(1 / 4) := by
  simp [movingLeg, Complex.exp_neg]
  norm_num

/-- The pairs of pants about `-c` and about `c` are the same set. -/
theorem pantsAt_neg (c : ℂ) : pantsAt (-c) = pantsAt c := by
  ext z
  simp only [pantsAt, mem_ofPred_eq, sub_neg_eq_add, ← sub_eq_add_neg]
  tauto

/-- The half twist with sloping ends keeps the standard pair of pants. -/
theorem slopingHalfTwist_mem_iff (z : ℂ) :
    slopingHalfTwist z ∈ pantsAt (1 / 4) ↔ z ∈ pantsAt (1 / 4) := by
  rw [← slopingPath_mem_iff 1 z, movingLeg_one, pantsAt_neg]
  rfl

/-- **The half twist with sloping ends differs from a planar half twist by an isotopy of the
pair of pants** which fixes the three circles pointwise. -/
theorem exists_pants_isotopy {h : ℂ → ℂ} (hh : BordismB.IsPlanarHalfTwist (-1) h) :
    ∃ K : ℝ × ℂ → ℂ, ContDiff ℝ ∞ K ∧ (∀ z, K (0, z) = z) ∧
      (∀ z, h (K (1, z)) = slopingHalfTwist z) ∧
      (∀ s, BijOn (fun z => K (s, z)) (pantsAt (1 / 4)) (pantsAt (1 / 4))) ∧
      ∀ s z, ‖z‖ = 1 ∨ ‖z + 1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12 → K (s, z) = z := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, hdisc⟩ := hh
  have hΨfix : ∀ s z, 1 / 2 ≤ ‖z‖ → Ψ (s, z) = z := fun s z hz => by
    conv_lhs => rw [← hfix s z hz]
    exact (hinv s z).1
  have hΨleg : ∀ s u, ‖u‖ ≤ 1 / 8 → Ψ (s, -movingLeg s + u) = -1 / 4 + u ∧
      Ψ (s, movingLeg s + u) = 1 / 4 + u := fun s u hu => by
    refine ⟨?_, ?_⟩
    · rw [show -movingLeg s + u = Φ (s, -1 / 4 + u) from (hdisc s u hu).1.symm]
      exact (hinv s _).1
    · rw [show movingLeg s + u = Φ (s, 1 / 4 + u) from (hdisc s u hu).2.symm]
      exact (hinv s _).1
  -- the inverse of the half twist at time `s` carries the turned pair of pants to the standard one
  have hmem : ∀ s z, Ψ (s, z) ∈ pantsAt (1 / 4) ↔ z ∈ pantsAt (movingLeg s) := fun s z => by
    have side : ∀ c d : ℂ, (∀ u, ‖u‖ ≤ 1 / 8 → Φ (s, c + u) = d + u) →
        (1 / 12 ≤ ‖Ψ (s, z) - c‖ ↔ 1 / 12 ≤ ‖z - d‖) := fun c d hcd => by
      rw [← not_lt, ← not_lt, not_iff_not]
      constructor <;> intro hlt
      · have := hcd (Ψ (s, z) - c) (by linarith)
        rw [add_sub_cancel, (hinv s z).2] at this
        rwa [this, add_sub_cancel_left]
      · have := hcd (z - d) (by linarith)
        rw [add_sub_cancel] at this
        rw [← this, (hinv s _).1, add_sub_cancel_left]
        exact hlt
    have outer : ‖Ψ (s, z)‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
      rcases le_or_gt (1 / 2) ‖z‖ with hz | hz
      · rw [hΨfix s z hz]
      · refine iff_of_true (le_of_lt ?_) (by linarith)
        by_contra hΨz
        have := hfix s _ ((one_half_lt_one.le).trans (not_lt.1 hΨz))
        rw [(hinv s z).2] at this
        rw [← this] at hΨz
        linarith [not_lt.1 hΨz]
    have l := side (-1 / 4) (-movingLeg s) fun u hu => (hdisc s u hu).1
    have r := side (1 / 4) (movingLeg s) fun u hu => (hdisc s u hu).2
    rw [show Ψ (s, z) - -1 / 4 = Ψ (s, z) + 1 / 4 by ring, sub_neg_eq_add] at l
    simp only [pantsAt, mem_ofPred_eq, outer, l, r]
  refine ⟨fun p => Ψ (p.1, slopingPath p), hΨ.comp (contDiff_fst.prodMk contDiff_slopingPath),
    fun z => ?_, fun z => ?_, fun s => ?_, fun s z hz => ?_⟩
  · simp only [slopingPath_zero]
    conv_lhs => rw [← h0 z]
    exact (hinv 0 z).1
  · rw [← h1, (hinv 1 _).2]
    rfl
  · refine ⟨fun z hz => (hmem s _).2 ((slopingPath_mem_iff s z).2 hz), fun a _ b _ hab => ?_,
      fun z hz => ⟨slopingPathInv (s, Φ (s, z)), ?_, ?_⟩⟩
    · have := congrArg (fun w => slopingPathInv (s, Φ (s, w))) hab
      simpa only [(hinv s _).2, (slopingPath_inverse s _).1] using this
    · rw [← slopingPath_mem_iff s, (slopingPath_inverse s _).2, ← hmem s, (hinv s z).1]
      exact hz
    · simp only [(slopingPath_inverse s _).2, (hinv s z).1]
  · rcases hz with hz | hz | hz
    · simp only [slopingPath_outer s hz]
      exact hΨfix s z (by linarith)
    · obtain ⟨u, rfl⟩ : ∃ u, z = -(1 / 4) + u := ⟨z + 1 / 4, by ring⟩
      rw [show -(1 / 4) + u + 1 / 4 = u by ring] at hz
      simp only [(slopingPath_inner s hz).1, (hΨleg s u (by linarith)).1]
      ring
    · obtain ⟨u, rfl⟩ : ∃ u, z = 1 / 4 + u := ⟨z - 1 / 4, by ring⟩
      rw [add_sub_cancel_left] at hz
      simp only [(slopingPath_inner s hz).2, (hΨleg s u (by linarith)).2]

end ShortProofs.TuraevViroExtended
