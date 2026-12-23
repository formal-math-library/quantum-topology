/-
Diffeomorphisms of the plane moving round discs along the real axis.
-/
import Canon.Lemmas.PlanarDomain.Diffeo.Swap

/-!
# Moving discs along the real axis

A round disc of the plane centred on the real axis can be moved along the axis by an
orientation-preserving diffeomorphism supported near the strip that it sweeps.  Composing three
such moves shifts three small discs, keeping their order, from the positions where they sit when
two pairs of pants are glued along the first leg to the positions where they sit when the
gluing is along the second leg.

## Main results

* `PlaneDiffeo.exists_isOrientedDiffeo_translate_re`: moving one disc along the real axis.
* `PlaneDiffeo.exists_isOrientedDiffeo_shift`: the shift of three discs.
* `PlaneDiffeo.image_ball_of_translate`, `PlaneDiffeo.image_closedBall_of_fix`: the images of
  discs under such diffeomorphisms.
-/

open Set
open scoped ContDiff

noncomputable section

namespace PlaneDiffeo

/-- **Moving a disc along the real axis.**  For real `a`, `v` and `0 < r < R` there is an
orientation-preserving diffeomorphism of the plane which is the translation by `v` on the closed
disc of radius `r` about `a` and the identity at every point at distance at least `R` from the
horizontal strip of the points whose real part lies between `lo` and `hi`, where `lo` and `hi`
bound `a` and `a + v`: to the left, to the right, above and below, and far from the origin. -/
theorem exists_isOrientedDiffeo_translate_re (a v : ℂ) (ha : a.im = 0) (hv : v.im = 0)
    {r R lo hi : ℝ} (hr : 0 < r) (hrR : r < R) (hlo : lo ≤ a.re) (hlo' : lo ≤ a.re + v.re)
    (hhi : a.re ≤ hi) (hhi' : a.re + v.re ≤ hi) :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧ (∀ z : ℂ, ‖z - a‖ ≤ r → F z = z + v) ∧
      (∀ z : ℂ, z.re + R ≤ lo → F z = z) ∧ (∀ z : ℂ, hi + R ≤ z.re → F z = z) ∧
      (∀ z : ℂ, R ≤ |z.im| → F z = z) ∧ ∀ z : ℂ, R + max (-lo) hi ≤ ‖z‖ → F z = z := by
  obtain ⟨F, hF, hFt, hFi⟩ := exists_isOrientedDiffeo_translate a v hr hrR
  have q : ∀ t ∈ Icc (0 : ℝ) 1, lo ≤ (a + t • v).re ∧ (a + t • v).re ≤ hi ∧
      (a + t • v).im = 0 := fun t ht => by
    have e1 : (a + t • v).re = a.re + t * v.re := by simp
    have e2 : (a + t • v).im = 0 := by simp [ha, hv]
    rw [e1]
    refine ⟨?_, ?_, e2⟩
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]
  refine ⟨F, hF, fun z hz => hFt z (by rw [dist_eq_norm]; exact hz), fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine hFi z fun t ht => le_dist_of_le_abs_re ?_
    rw [le_abs]
    right
    linarith [(q t ht).1]
  · refine hFi z fun t ht => le_dist_of_le_abs_re ?_
    rw [le_abs]
    left
    linarith [(q t ht).2.1]
  · refine hFi z fun t ht => le_dist_of_le_abs_im ?_
    rw [(q t ht).2.2, sub_zero]
    exact hz
  · refine hFi z fun t ht => le_dist_of_norm (x := max (-lo) hi) (y := 0) (by linarith) ?_ ?_
    · rw [abs_le]
      constructor
      · linarith [(q t ht).1, le_max_left (-lo) hi]
      · linarith [(q t ht).2.1, le_max_right (-lo) hi]
    · rw [(q t ht).2.2]
      simp

/-- **Shifting three discs.**  There is an orientation-preserving diffeomorphism of the plane
which translates the closed discs of radius `1 / 96` about `-13 / 48`, `-11 / 48` and `1 / 4`
onto the ones about `-1 / 4`, `11 / 48` and `13 / 48`, and is the identity outside the disc of
radius `1 / 2` about the origin. -/
theorem exists_isOrientedDiffeo_shift :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧ (∀ z : ℂ, ‖z - (-13 / 48)‖ ≤ 1 / 96 → F z = z + 1 / 48) ∧
      (∀ z : ℂ, ‖z - (-11 / 48)‖ ≤ 1 / 96 → F z = z + 11 / 24) ∧
      (∀ z : ℂ, ‖z - 1 / 4‖ ≤ 1 / 96 → F z = z + 1 / 48) ∧ ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → F z = z := by
  obtain ⟨F₁, h₁, h₁t, h₁l, h₁r, -, h₁o⟩ := exists_isOrientedDiffeo_translate_re (1 / 4 : ℂ)
    (1 / 48 : ℂ) (by norm_num) (by norm_num) (r := 1 / 96) (R := 1 / 64) (lo := 1 / 4)
    (hi := 13 / 48) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨F₂, h₂, h₂t, h₂l, h₂r, -, h₂o⟩ := exists_isOrientedDiffeo_translate_re (-11 / 48 : ℂ)
    (11 / 24 : ℂ) (by norm_num) (by norm_num) (r := 1 / 96) (R := 1 / 64) (lo := -11 / 48)
    (hi := 11 / 48) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨F₃, h₃, h₃t, h₃l, h₃r, -, h₃o⟩ := exists_isOrientedDiffeo_translate_re (-13 / 48 : ℂ)
    (1 / 48 : ℂ) (by norm_num) (by norm_num) (r := 1 / 96) (R := 1 / 64) (lo := -13 / 48)
    (hi := -1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hre : ∀ (z c : ℂ) (ρ : ℝ), ‖z - c‖ ≤ ρ → c.re - ρ ≤ z.re ∧ z.re ≤ c.re + ρ :=
    fun z c ρ hz => by
      have h := abs_le.1 ((Complex.abs_re_le_norm (z - c)).trans hz)
      rw [Complex.sub_re] at h
      constructor <;> linarith [h.1, h.2]
  refine ⟨F₁.trans (F₂.trans F₃), h₁.trans (h₂.trans h₃), ?_, ?_, ?_, ?_⟩
  · intro z hz'
    have hb := hre z _ _ hz'
    norm_num at hb
    have e1 : F₁ z = z := h₁l z (by linarith [hb.2])
    have e2 : F₂ z = z := h₂l z (by linarith [hb.2])
    have e3 : F₃ z = z + 1 / 48 := h₃t z hz'
    change F₃ (F₂ (F₁ z)) = _
    rw [e1, e2, e3]
  · intro z hz'
    have hb := hre z _ _ hz'
    norm_num at hb
    have e1 : F₁ z = z := h₁l z (by linarith [hb.2])
    have e2 : F₂ z = z + 11 / 24 := h₂t z hz'
    have e3 : F₃ (z + 11 / 24) = z + 11 / 24 := h₃r _ (by
      simp only [Complex.add_re]
      norm_num
      linarith [hb.1])
    change F₃ (F₂ (F₁ z)) = _
    rw [e1, e2, e3]
  · intro z hz
    have hb := hre z _ _ hz
    norm_num at hb
    have e1 : F₁ z = z + 1 / 48 := h₁t z hz
    have e2 : F₂ (z + 1 / 48) = z + 1 / 48 := h₂r _ (by
      simp only [Complex.add_re]
      norm_num
      linarith [hb.1])
    have e3 : F₃ (z + 1 / 48) = z + 1 / 48 := h₃r _ (by
      simp only [Complex.add_re]
      norm_num
      linarith [hb.1])
    change F₃ (F₂ (F₁ z)) = _
    rw [e1, e2, e3]
  · intro z hz
    have e1 : F₁ z = z := h₁o z (by
      have : max (-(1 / 4 : ℝ)) (13 / 48) = 13 / 48 := max_eq_right (by norm_num)
      rw [this]
      linarith)
    have e2 : F₂ z = z := h₂o z (by
      have : max (-(-11 / 48 : ℝ)) (11 / 48) = 11 / 48 := max_eq_right (by norm_num)
      rw [this]
      linarith)
    have e3 : F₃ z = z := h₃o z (by
      have : max (-(-13 / 48 : ℝ)) (-1 / 4) = 13 / 48 := by
        rw [max_eq_left (by norm_num)]
        norm_num
      rw [this]
      linarith)
    change F₃ (F₂ (F₁ z)) = _
    rw [e1, e2, e3]

/-- A homeomorphism of the plane which is the translation by `v` on the closed disc of radius
`r` about `c` carries the open disc of radius `ρ ≤ r` about `c` onto the one about `c + v`. -/
theorem image_ball_of_translate {F : ℂ ≃ₜ ℂ} {c v : ℂ} {r ρ : ℝ}
    (hF : ∀ z : ℂ, ‖z - c‖ ≤ r → F z = z + v) (hρ : ρ ≤ r) :
    F '' Metric.ball c ρ = Metric.ball (c + v) ρ := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [hF w (hw.le.trans hρ), Metric.mem_ball, dist_eq_norm]
    have e : w + v - (c + v) = w - c := by ring
    rwa [e]
  · intro hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have e : z - v - c = z - (c + v) := by ring
    refine ⟨z - v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, e]
      exact hz
    · rw [hF (z - v) (by rw [e]; exact hz.le.trans hρ)]
      ring

/-- A homeomorphism of the plane which is the identity outside the open disc of radius
`R ≤ 1` about the origin carries the closed unit disc onto itself. -/
theorem image_closedBall_of_fix {F : ℂ ≃ₜ ℂ} {R : ℝ} (hR : R ≤ 1)
    (hF : ∀ z : ℂ, R ≤ ‖z‖ → F z = z) :
    F '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
  ext z
  simp only [mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    by_contra hcon
    have h1 : F (F w) = F w := hF _ (by linarith [not_le.1 hcon])
    rw [F.injective h1] at hcon
    exact hcon hw
  · intro hz
    refine ⟨F.symm z, ?_, F.apply_symm_apply z⟩
    by_contra hcon
    have h1 := hF (F.symm z) (by linarith [not_le.1 hcon])
    rw [F.apply_symm_apply] at h1
    rw [← h1] at hcon
    exact hcon hz

end PlaneDiffeo
