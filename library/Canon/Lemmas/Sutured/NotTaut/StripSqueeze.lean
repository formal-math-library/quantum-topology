/-
A squeeze of the rectangle of a finger into a band without given points.
-/
import Canon.Lemmas.Sutured.NotTaut.FingerProfile

/-!
# Squeezing a finger into a band

A continuous injective map of the plane keeps every vertical, is the identity off a compact part
of a smaller rectangle, and carries the rectangle that holds the closed finger into a band so
thin that it misses finitely many given points.

## Main definitions

* `Sutured.squeezeBox`: the smaller rectangle.
* `Sutured.squeezeCore`: the rectangle that holds the closed finger.
* `Sutured.squeezeHeight`: the change of the height.
* `Sutured.bandSqueeze`: the map.

## Main results

* `Sutured.exists_bandSqueeze`: the squeeze.
-/

open Set Function Filter Topology

noncomputable section

namespace Sutured

/-- The rectangle in which a finger is squeezed. -/
def squeezeBox : Set ℂ :=
  Ioo (-2 : ℝ) 4 ×ℂ Ioo (-(19 / 20) : ℝ) (19 / 20)

/-- The rectangle that is squeezed into the band. -/
def squeezeCore : Set ℂ :=
  Icc (0 : ℝ) 2 ×ℂ Icc (-(1 / 2) : ℝ) (1 / 2)

/-- The change of height: of slope `ε` about the height `y₀` in the middle, the identity outside. -/
def squeezeHeight (y₀ ε y : ℝ) : ℝ :=
  max (min (y₀ + ε * y) (max (4 * y + 27 / 10) y)) (min (4 * y - 27 / 10) y)

/-- The squeeze: the height is changed, the more so the nearer the real part is to `[0, 2]`. -/
def bandSqueeze (y₀ ε : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re, z.im + max 0 (min 1 (min (z.re + 1) (3 - z.re))) * (squeezeHeight y₀ ε z.im - z.im)⟩

/-- The smaller rectangle is open. -/
theorem isOpen_squeezeBox : IsOpen squeezeBox :=
  isOpen_Ioo.reProdIm isOpen_Ioo

/-- The closure of the smaller rectangle is a compact part of the rectangle of a finger. -/
theorem exists_compact_squeezeBox :
    ∃ K : Set ℂ, IsCompact K ∧ squeezeBox ⊆ K ∧ K ⊆ fingerBox := by
  refine ⟨Icc (-2 : ℝ) 4 ×ℂ Icc (-(19 / 20) : ℝ) (19 / 20), isCompact_Icc.reProdIm isCompact_Icc,
    fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩, ?_⟩
  rintro z ⟨⟨a, b⟩, c, d⟩
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The closure of the smaller rectangle is compact. -/
theorem isCompact_closure_squeezeBox : IsCompact (closure squeezeBox) :=
  let ⟨_, hK, hsub, _⟩ := exists_compact_squeezeBox
  hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

/-- The closure of the smaller rectangle lies in the rectangle of a finger. -/
theorem closure_squeezeBox_subset : closure squeezeBox ⊆ fingerBox :=
  let ⟨_, hK, hsub, hbox⟩ := exists_compact_squeezeBox
  (closure_minimal hsub hK.isClosed).trans hbox

/-- The smaller rectangle lies in the rectangle of a finger. -/
theorem squeezeBox_subset : squeezeBox ⊆ fingerBox := fun _ hz =>
  exists_compact_squeezeBox.choose_spec.2.2 (exists_compact_squeezeBox.choose_spec.2.1 hz)

/-- The core lies in the smaller rectangle. -/
theorem squeezeCore_subset : squeezeCore ⊆ squeezeBox := by
  rintro z ⟨⟨a, b⟩, c, d⟩
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The core holds the closed finger. -/
theorem closedFingerStrip_subset_squeezeCore : closedFingerStrip ⊆ squeezeCore := by
  rintro z ⟨h0, h1, h2⟩
  have := fingerProfile_le z.im
  exact ⟨⟨h0, by linarith⟩, abs_le.1 h2⟩

variable {y₀ ε : ℝ}

/-- The change of height increases. -/
theorem strictMono_squeezeHeight (hε : 0 < ε) : StrictMono (squeezeHeight y₀ ε) := fun a b h =>
  max_lt_max (min_lt_min (by nlinarith) (max_lt_max (by linarith) h))
    (min_lt_min (by linarith) h)

/-- The change of height is continuous. -/
theorem continuous_squeezeHeight : Continuous (squeezeHeight y₀ ε) := by
  unfold squeezeHeight
  fun_prop

variable (hy : |y₀| ≤ 1 / 10) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)

include hy hε hε' in
/-- Beyond `9 / 10` the height is kept. -/
theorem squeezeHeight_of_le {y : ℝ} (h : 9 / 10 ≤ |y|) : squeezeHeight y₀ ε y = y := by
  obtain ⟨ha, hb⟩ := abs_le.1 hy
  unfold squeezeHeight
  rcases le_abs.1 h with h | h
  · rw [min_eq_right (by linarith : y ≤ 4 * y - 27 / 10)]
    exact max_eq_right ((min_le_left _ _).trans (by nlinarith))
  · rw [max_eq_right (by linarith : 4 * y + 27 / 10 ≤ y),
      min_eq_right (by nlinarith : y ≤ y₀ + ε * y)]
    exact max_eq_left (min_le_right _ _)

include hy hε hε' in
/-- Up to `1 / 2` the height is linear. -/
theorem squeezeHeight_of_abs_le {y : ℝ} (h : |y| ≤ 1 / 2) :
    squeezeHeight y₀ ε y = y₀ + ε * y := by
  obtain ⟨ha, hb⟩ := abs_le.1 hy
  obtain ⟨hc, hd⟩ := abs_le.1 h
  unfold squeezeHeight
  rw [min_eq_left ((show y₀ + ε * y ≤ 4 * y + 27 / 10 by nlinarith).trans (le_max_left _ _))]
  exact max_eq_left ((min_le_left _ _).trans (by nlinarith))

/-- The squeeze keeps the real part. -/
theorem re_bandSqueeze (z : ℂ) : (bandSqueeze y₀ ε z).re = z.re :=
  rfl

/-- The squeeze is continuous. -/
theorem continuous_bandSqueeze : Continuous (bandSqueeze y₀ ε) := by
  have h : Continuous fun z : ℂ => z.im +
      max 0 (min 1 (min (z.re + 1) (3 - z.re))) * (squeezeHeight y₀ ε z.im - z.im) :=
    Complex.continuous_im.add ((Continuous.max continuous_const (continuous_const.min
      ((Complex.continuous_re.add continuous_const).min
        (continuous_const.sub Complex.continuous_re)))).mul
      ((continuous_squeezeHeight.comp Complex.continuous_im).sub Complex.continuous_im))
  exact Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk h)

include hε in
/-- The squeeze is injective. -/
theorem injective_bandSqueeze : Injective (bandSqueeze y₀ ε) := by
  intro z w e
  have hr : z.re = w.re := (congrArg Complex.re e : _)
  refine Complex.ext hr ?_
  have hi := congrArg Complex.im e
  simp only [bandSqueeze, hr] at hi
  set t := max 0 (min 1 (min (w.re + 1) (3 - w.re))) with ht
  have h0 : 0 ≤ t := le_max_left _ _
  have h1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h <;>
    have h' := strictMono_squeezeHeight (y₀ := y₀) hε h <;>
      rcases h0.eq_or_lt with h2 | h2
  all_goals first
    | (rw [← h2] at hi; simp only [zero_mul, add_zero] at hi; exact hne hi)
    | nlinarith [mul_lt_mul_of_pos_left h' h2]

include hy hε hε' in
/-- The squeeze is the identity off a compact part of the smaller rectangle. -/
theorem bandSqueeze_of_notMem {z : ℂ}
    (hz : z ∉ Icc (-1 : ℝ) 3 ×ℂ Icc (-(9 / 10) : ℝ) (9 / 10)) : bandSqueeze y₀ ε z = z := by
  refine Complex.ext rfl ?_
  show z.im + _ * _ = z.im
  by_cases h : 9 / 10 ≤ |z.im|
  · rw [squeezeHeight_of_le hy hε hε' h, sub_self, mul_zero, add_zero]
  · have him : z.im ∈ Icc (-(9 / 10) : ℝ) (9 / 10) := abs_le.1 (not_le.1 h).le
    have hre : z.re < -1 ∨ 3 < z.re := by
      by_contra h'
      push Not at h'
      exact hz ⟨h', him⟩
    rw [max_eq_left ((min_le_right _ _).trans ?_), zero_mul, add_zero]
    rcases hre with h' | h'
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

include hy hε hε' in
/-- The squeeze maps the smaller rectangle into itself. -/
theorem mapsTo_bandSqueeze : MapsTo (bandSqueeze y₀ ε) squeezeBox squeezeBox := by
  rintro z ⟨hre, h1, h2⟩
  refine ⟨hre, ?_⟩
  have hm := strictMono_squeezeHeight (y₀ := y₀) hε
  have e1 := hm h1
  rw [squeezeHeight_of_le hy hε hε' (y := -(19 / 20)) (by norm_num)] at e1
  have e2 := hm h2
  rw [squeezeHeight_of_le hy hε hε' (y := 19 / 20) (by norm_num)] at e2
  set t := max 0 (min 1 (min (z.re + 1) (3 - z.re))) with ht
  have h0 : 0 ≤ t := le_max_left _ _
  have h1' : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  show z.im + t * _ ∈ Ioo (-(19 / 20) : ℝ) (19 / 20)
  rcases h0.eq_or_lt with h3 | h3
  · rw [← h3, zero_mul, add_zero]
    exact ⟨h1, h2⟩
  · constructor <;>
      nlinarith [mul_lt_mul_of_pos_left e1 h3, mul_lt_mul_of_pos_left e2 h3]

omit hy hε hε' in
/-- **The squeeze.**  It carries the core off any finitely many points. -/
theorem exists_bandSqueeze {Z : Set ℂ} (hZ : Z.Finite) :
    ∃ Θ : ℂ → ℂ, Continuous Θ ∧ Injective Θ ∧ (∀ z, (Θ z).re = z.re) ∧
      MapsTo Θ squeezeBox squeezeBox ∧
      (∃ Q : Set ℂ, IsCompact Q ∧ Q ⊆ squeezeBox ∧ ∀ z ∉ Q, Θ z = z) ∧
      Disjoint (Θ '' squeezeCore) Z := by
  obtain ⟨y₀, hy₀, hyZ⟩ := (Ioo_infinite (show (-(1 / 10) : ℝ) < 1 / 10 by norm_num)).exists_notMem_finset
    (hZ.image Complex.im).toFinset
  rw [Finite.mem_toFinset] at hyZ
  have hy : |y₀| ≤ 1 / 10 := abs_le.2 ⟨hy₀.1.le, hy₀.2.le⟩
  obtain ⟨ε, hεI, hεZ⟩ : ∃ ε ∈ Ioc (0 : ℝ) (1 / 10), ∀ w ∈ Z, ε < |w.im - y₀| := by
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0 : ℝ) (1 / 10) ∧ ∀ w ∈ Z, ε < |w.im - y₀| :=
      (eventually_mem_set.2 (Ioc_mem_nhdsGT (by norm_num))).and
        ((eventually_all_finite hZ).2 fun w hw => nhdsWithin_le_nhds (eventually_lt_nhds
          (abs_pos.2 (sub_ne_zero.2 fun e => hyZ ⟨w, hw, e⟩))))
    exact hev.exists
  obtain ⟨hε, hε'⟩ := hεI
  refine ⟨bandSqueeze y₀ ε, continuous_bandSqueeze, injective_bandSqueeze hε, re_bandSqueeze,
    mapsTo_bandSqueeze hy hε hε', ⟨_, isCompact_Icc.reProdIm isCompact_Icc, ?_,
      fun z => bandSqueeze_of_notMem hy hε hε'⟩, ?_⟩
  · rintro z ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, ⟨⟨hz1, hz2⟩, hz⟩, rfl⟩ hw
    have habs : |z.im| ≤ 1 / 2 := abs_le.2 hz
    have him : (bandSqueeze y₀ ε z).im = y₀ + ε * z.im := by
      show z.im + _ * _ = _
      rw [squeezeHeight_of_abs_le hy hε hε' habs,
        min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
      ring
    have := hεZ _ hw
    rw [him, add_sub_cancel_left, abs_mul, abs_of_pos hε] at this
    nlinarith

end Sutured

end
