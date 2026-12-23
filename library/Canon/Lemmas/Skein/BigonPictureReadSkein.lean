/-
The slab of a skein triple in a picture chart reads a crossing, nothing, and a cap below a cup.
-/
import Canon.Lemmas.Skein.BigonPictureColumn
import Canon.Lemmas.Skein.BigonPictureClean
import Canon.Lemmas.Skein.BigonPictureReframe
import Canon.Lemmas.Skein.BigonPictureScaleProfile
import Canon.Lemmas.Skein.Biangle.RibbonModel
import Canon.Lemmas.Tangle.BandEvent
import Canon.Lemmas.Tangle.CuspBand
import Canon.Lemmas.Tangle.GraphVelocity
import Canon.Lemmas.Tangle.VerticalWindow
import Canon.Lemmas.Tangle.GraphWindow
import Canon.Lemmas.Tangle.TurnWindow

/-!
# The slab of a skein triple

Three framed tangles of the box are the crossing and its two smoothings at a scale `u` in the
small column of a picture chart, are clean outside this column in a slab round the picture, and
are the same framed set off a smaller column.  This file reads the diagrams of the three in the
slab `|z - Z₁| ≤ 3 κ r / 4`.

The picture is known as a set of points with framing vectors.  In the window `|ξ| ≤ 1 / 16` of
the chart the crossing is two graphs over the height which cross once, the `A`-smoothing is two
disjoint graphs over the height, and the `B`-smoothing is two graphs over the abscissa, with a
nondegenerate maximum below a nondegenerate minimum; the windows are read by
`TangleB.exists_isWordIn_cross_of_graphPair`, `TangleB.isWordIn_nil_of_graphPair`,
`TangleB.exists_isWordIn_cap_of_graph` and `TangleB.exists_isWordIn_cup_of_graph`.  On the two
sides of the window the tangles are vertical (`TangleB.exists_isLevelWord_of_vertical`), and the
framing is pushed to `(0, -1, 0)` in the slab by one rule (`Skein.Bigon.slabReframe`).

## Main statements

* `Skein.Bigon.exists_isWordIn_crossCore`, `Skein.Bigon.isWordIn_throughCore`,
  `Skein.Bigon.exists_isWordIn_turnCore`: the words of the three windows.
* `Skein.Bigon.exists_isCleanSlab_of_window`: a clean slab from the word of the window.
* `Skein.Bigon.exists_isCleanSlab_skein`: the slab of a skein triple.
-/

open scoped Manifold ContDiff Topology
open Set Filter Autonomous.WordCat

noncomputable section

namespace Skein.Bigon

/-! ### The rounding of the absolute value -/

section Round

variable {m : ℝ → ℝ}

/-- The value at `0` of a rounding of the absolute value is its least value. -/
theorem IsRoundAbs.apply_zero_le (hm : IsRoundAbs m) (v : ℝ) : m 0 ≤ m v := by
  rw [← hm.apply_abs v]
  exact hm.strictMonoOn.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 (abs_nonneg v)) (abs_nonneg v)

/-- A rounding of the absolute value is `1` at `1`. -/
theorem IsRoundAbs.apply_one (hm : IsRoundAbs m) : m 1 = 1 := by
  rw [hm.2.2.1 1 (by simp), abs_one]

/-- A rounding of the absolute value is at most the larger one of `1` and the absolute value. -/
theorem IsRoundAbs.apply_le_max (hm : IsRoundAbs m) (v : ℝ) : m v ≤ max 1 |v| := by
  by_cases h : 1 ≤ |v|
  · rw [hm.2.2.1 v h]
    exact le_max_right _ _
  · rw [← hm.apply_abs v, ← hm.apply_one]
    refine le_trans ?_ (le_max_left _ _)
    exact hm.strictMonoOn.monotoneOn (mem_Ici.2 (abs_nonneg v)) (mem_Ici.2 zero_le_one)
      (not_le.1 h).le

/-- The least value of a rounding of the absolute value is less than `1`. -/
theorem IsRoundAbs.apply_zero_lt_one (hm : IsRoundAbs m) : m 0 < 1 := by
  rw [← hm.apply_one]
  exact hm.strictMonoOn (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one

/-- The derivative of a rounding of the absolute value is odd. -/
theorem IsRoundAbs.deriv_neg_eq (hm : IsRoundAbs m) (v : ℝ) : deriv m (-v) = -deriv m v := by
  have h := deriv_comp_neg m (-v)
  rw [neg_neg, show (fun x => m (-x)) = m from funext hm.2.1] at h
  exact h

/-- The derivative of a rounding of the absolute value vanishes at `0`. -/
theorem IsRoundAbs.deriv_zero (hm : IsRoundAbs m) : deriv m 0 = 0 := by
  have h := hm.deriv_neg_eq 0
  rw [neg_zero] at h
  linarith

/-- A rounding of the absolute value decreases on the negative numbers. -/
theorem IsRoundAbs.deriv_neg (hm : IsRoundAbs m) {v : ℝ} (hv : v < 0) : deriv m v < 0 := by
  have h := hm.deriv_neg_eq (-v)
  rw [neg_neg] at h
  rw [h]
  exact neg_neg_of_pos (hm.2.2.2.1 (-v) (neg_pos.2 hv))

/-- The derivative of the level `Z + c u m (ξ / u)` of a smoothing at the scale `u`. -/
theorem IsRoundAbs.hasDerivAt_level (hm : IsRoundAbs m) {u : ℝ} (hu : u ≠ 0) (Z c ξ : ℝ) :
    HasDerivAt (fun ξ => Z + c * (u * m (ξ / u))) (c * deriv m (ξ / u)) ξ := by
  have h1 : HasDerivAt (fun ξ : ℝ => ξ / u) (1 / u) ξ := (hasDerivAt_id ξ).div_const u
  have h2 : HasDerivAt m (deriv m (ξ / u)) (ξ / u) :=
    (hm.1.differentiable (by simp) _).hasDerivAt
  have h3 := (((h2.comp ξ h1).const_mul u).const_mul c).const_add Z
  have e : c * (u * (deriv m (ξ / u) * (1 / u))) = c * deriv m (ξ / u) := by
    field_simp
  rw [e] at h3
  exact h3

/-- The level `Z + c u m (ξ / u)` of a smoothing is smooth. -/
theorem IsRoundAbs.contDiff_level (hm : IsRoundAbs m) (u Z c : ℝ) :
    ContDiff ℝ ∞ fun ξ => Z + c * (u * m (ξ / u)) :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.mul (hm.1.comp (contDiff_id.div_const u))))

/-- The second derivative at `0` of the level `Z + c u m (ξ / u)` of a smoothing. -/
theorem IsRoundAbs.iteratedDeriv_two_level (hm : IsRoundAbs m) {u : ℝ} (hu : u ≠ 0) (Z c : ℝ) :
    iteratedDeriv 2 (fun ξ => Z + c * (u * m (ξ / u))) 0 = c * (iteratedDeriv 2 m 0 / u) := by
  have h2 : ∀ F : ℝ → ℝ, iteratedDeriv 2 F = deriv (deriv F) := fun F => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have e : deriv (fun ξ => Z + c * (u * m (ξ / u))) = fun ξ => c * deriv m (ξ / u) :=
    funext fun ξ => (hm.hasDerivAt_level hu Z c ξ).deriv
  have h1 : HasDerivAt (fun ξ : ℝ => ξ / u) (1 / u) 0 := (hasDerivAt_id 0).div_const u
  have h3 : HasDerivAt (deriv m) (deriv (deriv m) (0 / u)) (0 / u) :=
    (((contDiff_infty_iff_deriv.1 hm.1).2).differentiable (by simp) _).hasDerivAt
  have h4 := (h3.comp 0 h1).const_mul c
  have h5 : HasDerivAt (fun ξ => c * deriv m (ξ / u))
      (c * (deriv (deriv m) (0 / u) * (1 / u))) 0 := h4
  rw [h2, h2, e, h5.deriv, zero_div]
  ring

/-- The smoothing at the scale `u` is at most the larger one of `u` and the absolute value. -/
theorem IsRoundAbs.scaled_le (hm : IsRoundAbs m) {u : ℝ} (hu : 0 < u) (ξ : ℝ) :
    u * m (ξ / u) ≤ max u |ξ| := by
  by_cases h : u ≤ |ξ|
  · rw [hm.mul_div hu h]
    exact le_max_right _ _
  · have h1 : |ξ / u| < 1 := by
      rw [abs_div, abs_of_pos hu, div_lt_one hu]
      exact not_le.1 h
    have h2 := hm.apply_le_max (ξ / u)
    rw [max_eq_left h1.le] at h2
    exact le_trans (by nlinarith) (le_max_left _ _)

/-- The smoothing at the scale `u` is at least `u m 0`, which is positive. -/
theorem IsRoundAbs.scaled_pos (hm : IsRoundAbs m) {u : ℝ} (hu : 0 < u) (ξ : ℝ) :
    0 < u * m (ξ / u) :=
  mul_pos hu (hm.pos _)

end Round

/-! ### A picture in the small column -/

section Picture

variable {a c : ℕ} {f g : ℝ → ℝ} {Z₁ κ : ℝ} {T : FramedTangleB a c} {P : Set (ℝ × ℝ × ℝ)}

/-- A point of the tangle in the column of a picture is a point of the picture. -/
theorem IsPictureOn.exists_of_mem_carrier {ρ : ℝ} (hP : IsPictureOn f g Z₁ κ ρ P T)
    {P₀ : ℝ × ℝ × ℝ} (h : P₀ ∈ T.carrier) (hcol : P₀ ∈ pictureColumn f Z₁ κ ρ) :
    ∃ q ∈ P, P₀ = pictureChart f g Z₁ κ q := by
  rw [TangleB.carrier_eq_image_jets] at h
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨x, hx, hxj⟩ := T.exists_mem_framing_of_mem_jets hj
  obtain ⟨q, hq, e, -⟩ := hP.2 x hx (by rw [hxj]; exact hcol)
  exact ⟨q, hq, by rw [← hxj]; exact e⟩

/-- The points of a picture over the square are points of the tangle. -/
theorem IsPictureOn.mem_carrier {ρ : ℝ} (hP : IsPictureOn f g Z₁ κ ρ P T) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ P) (h1 : |q.1| ≤ ρ) (h2 : |q.2.2| ≤ ρ) : pictureChart f g Z₁ κ q ∈ T.carrier := by
  obtain ⟨l, -, hl⟩ := hP.1 q hq h1 h2
  obtain ⟨j, hj, e, -, -⟩ := T.exists_mem_jets_of_mem_framing hl
  rw [TangleB.carrier_eq_image_jets]
  exact ⟨j, hj, e⟩

/-- The diagram of a picture is immersed in the column. -/
theorem IsPictureOn.proj_snd_ne_zero {ρ : ℝ} (hP : IsPictureOn f g Z₁ κ ρ P T)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (hcol : j.1 ∈ pictureColumn f Z₁ κ ρ) :
    TangleB.proj j.2 ≠ 0 := by
  obtain ⟨x, hx, hxj⟩ := T.exists_mem_framing_of_mem_jets hj
  obtain ⟨q, -, -, l, -, hl⟩ := hP.2 x hx (by rw [hxj]; exact hcol)
  refine T.proj_snd_ne_zero_of_mem_framing hj (l := l) ?_
  have e : x = (j.1, l • ((0, -1, 0) : ℝ × ℝ × ℝ)) := Prod.ext hxj hl
  rw [← e]
  exact hx

/-- In the slab the framing vectors of a picture which is clean outside the small column are
positive multiples of `(0, -1, 0)`. -/
theorem IsPictureOn.exists_pos_smul {r : ℝ} (hP : IsPictureOn f g Z₁ κ (1 / 8) P T)
    (ho : IsCleanOutside f Z₁ κ r T) {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hx : x ∈ T.framing)
    (hz : |x.1.2.2 - Z₁| ≤ κ * r) :
    ∃ l : ℝ, 0 < l ∧ x.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  by_cases hcol : x.1 ∈ pictureColumn f Z₁ κ (1 / 8)
  · obtain ⟨q, -, -, l, hl, e⟩ := hP.2 x hx hcol
    exact ⟨l, hl, e⟩
  · exact ⟨1, one_pos, by rw [one_smul]; exact (ho.1 x hx hz hcol).2⟩

/-- A point over the rectangle of the small column lies in the small column. -/
theorem IsPictureChart.mem_pictureColumn_of_rect {w h : ℝ} (hc : IsPictureChart w h f g Z₁ κ)
    {r : ℝ} (hr : r ≤ 1 / 8) {P₀ : ℝ × ℝ × ℝ} (h1 : P₀.1 ∈ Icc (f (-(1 / 8))) (f (1 / 8)))
    (h2 : P₀.2.2 ∈ Icc (Z₁ - κ * r) (Z₁ + κ * r)) : P₀ ∈ pictureColumn f Z₁ κ (1 / 8) := by
  have hκ : 0 < κ := hc.2.2.2.2.1
  have h3 : κ * r ≤ κ * (1 / 8) := mul_le_mul_of_nonneg_left hr hκ.le
  exact hc.mem_pictureColumn_of_mem_Icc (by norm_num) h1
    (abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩)

/-- The third coordinate of the chart of a point at a height of the slab. -/
theorem abs_le_of_pictureChart_mem {q : ℝ × ℝ × ℝ} {s : ℝ} (hκ : 0 < κ)
    (h : (pictureChart f g Z₁ κ q).2.2 ∈ Icc (Z₁ - κ * s) (Z₁ + κ * s)) : |q.2.2| ≤ s := by
  have h1 : Z₁ - κ * s ≤ Z₁ + κ * q.2.2 := h.1
  have h2 : Z₁ + κ * q.2.2 ≤ Z₁ + κ * s := h.2
  rw [abs_le]
  constructor
  · by_contra hlt
    nlinarith [not_le.1 hlt]
  · by_contra hlt
    nlinarith [not_le.1 hlt]

/-- **The sides of the window.**  A picture which is clean outside the small column, and whose
points at the heights of the slab `|ζ| ≤ 3 r / 4` lie over the window `|ξ| < 1 / 16`: on the two
sides of the window all levels of the slab read one word. -/
theorem exists_isLevelWord_sides (hc : IsPictureChart T.width T.height f g Z₁ κ) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 16) (hP : IsPictureOn f g Z₁ κ (1 / 8) P T)
    (ho : IsCleanOutside f Z₁ κ r T) (hcore : ∀ q ∈ P, |q.2.2| ≤ 3 / 4 * r → |q.1| < 1 / 16) :
    ∃ L R : List Bool, ∀ z ∈ Icc (Z₁ - κ * (3 / 4 * r)) (Z₁ + κ * (3 / 4 * r)),
      T.toTangleB.IsLevelWord 0 (f (-(1 / 16))) z L ∧
        T.toTangleB.IsLevelWord (f (1 / 16)) T.width z R := by
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hmono : StrictMono f := hc.strictMono
  have hsub : Icc (Z₁ - κ * (3 / 4 * r)) (Z₁ + κ * (3 / 4 * r)) ⊆
      Icc (Z₁ - κ * r) (Z₁ + κ * r) := by
    refine Icc_subset_Icc ?_ ?_ <;> nlinarith
  -- the points of the slab in the small column lie over the window
  have hCB : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc (Z₁ - κ * (3 / 4 * r)) (Z₁ + κ * (3 / 4 * r)) →
      j.1 ∈ pictureColumn f Z₁ κ (1 / 8) → f (-(1 / 16)) < j.1.1 ∧ j.1.1 < f (1 / 16) := by
    intro j hj hz hcol
    have hjc : j.1 ∈ T.carrier := by
      rw [TangleB.carrier_eq_image_jets]
      exact ⟨j, hj, rfl⟩
    obtain ⟨q, hq, e⟩ := hP.exists_of_mem_carrier hjc hcol
    rw [e] at hz ⊢
    have h1 := abs_lt.1 (hcore q hq (abs_le_of_pictureChart_mem hκ hz))
    exact ⟨hmono h1.1, hmono h1.2⟩
  -- the other points of the slab are clean
  have hclean : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc (Z₁ - κ * (3 / 4 * r)) (Z₁ + κ * (3 / 4 * r)) →
      (j.1.1 ≤ f (-(1 / 16)) ∨ f (1 / 16) ≤ j.1.1) →
      j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 := by
    intro j hj hz hside
    have hcol : j.1 ∉ pictureColumn f Z₁ κ (1 / 8) := by
      intro hcol
      obtain ⟨h1, h2⟩ := hCB j hj hz hcol
      rcases hside with h | h
      · exact absurd h1 (not_lt.2 h)
      · exact absurd h2 (not_lt.2 h)
    have hz' : |j.1.2.2 - Z₁| ≤ κ * r := by
      have := hsub hz
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    obtain ⟨x, hx, hxj⟩ := T.exists_mem_framing_of_mem_jets hj
    have h1 := (ho.1 x hx (by rw [hxj]; exact hz') (by rw [hxj]; exact hcol)).1
    rw [hxj] at h1
    exact ⟨h1, ho.2 j hj hz' hcol⟩
  have hrect : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc (Z₁ - κ * (3 / 4 * r)) (Z₁ + κ * (3 / 4 * r)) →
      j.1.1 ∈ Icc (f (-(1 / 8))) (f (1 / 8)) → j.1 ∈ pictureColumn f Z₁ κ (1 / 8) :=
    fun j _ hz hx => hc.mem_pictureColumn_of_rect (by linarith) hx (hsub hz)
  have h8 : f (-(1 / 8)) < f (-(1 / 16)) := hmono (by norm_num)
  have h8' : f (1 / 16) < f (1 / 8) := hmono (by norm_num)
  have h16 : f (-(1 / 16)) < f (1 / 16) := hmono (by norm_num)
  have hp : 0 ≤ Z₁ - κ * (3 / 4 * r) := by
    have := (hc.height_mem_Ioo (ζ := -(3 / 4 * r)) (by rw [abs_neg, abs_of_pos] <;> linarith)).1
    linarith
  have hq : Z₁ + κ * (3 / 4 * r) ≤ T.height :=
    (hc.height_mem_Ioo (ζ := 3 / 4 * r) (by rw [abs_of_pos] <;> linarith)).2.le
  obtain ⟨L, hL⟩ := TangleB.exists_isLevelWord_of_vertical (T := T.toTangleB) (x₀ := 0)
    (x₁ := f (-(1 / 16))) hp hq
    (fun z hz j hj hjz => ⟨(T.toTangleB.fst_mem_Ioo_of_mem_jets hj).1.ne', fun hx =>
      (hCB j hj (hjz ▸ hz) (hrect j hj (hjz ▸ hz) ⟨by rw [hx]; exact h8.le,
        by rw [hx]; exact (h16.trans h8').le⟩)).1.ne' hx⟩)
    (fun j hj hz _ h1 => hclean j hj hz (Or.inl h1.le))
  obtain ⟨R, hR⟩ := TangleB.exists_isLevelWord_of_vertical (T := T.toTangleB) (x₀ := f (1 / 16))
    (x₁ := T.width) hp hq
    (fun z hz j hj hjz => ⟨fun hx =>
      (hCB j hj (hjz ▸ hz) (hrect j hj (hjz ▸ hz) ⟨by rw [hx]; exact (h8.trans h16).le,
        by rw [hx]; exact h8'.le⟩)).2.ne hx, (T.toTangleB.fst_mem_Ioo_of_mem_jets hj).2.ne⟩)
    (fun j hj hz h0 _ => hclean j hj hz (Or.inr h0.le))
  exact ⟨L, R, fun z hz => ⟨hL z hz, hR z hz⟩⟩

/-- The third coordinate of the chart, read back. -/
theorem pictureChart_height_sub_div (hκ : 0 < κ) (q : ℝ × ℝ × ℝ) :
    ((pictureChart f g Z₁ κ q).2.2 - Z₁) / κ = q.2.2 := by
  show (Z₁ + κ * q.2.2 - Z₁) / κ = q.2.2
  field_simp
  ring

/-- **A clean slab from the word of the window.**  A picture which is clean outside the small
column, whose points at the heights of the slab `|ζ| ≤ 3 r / 4` lie over the window
`|ξ| < 1 / 16` and whose window reads the word `w` in the slab: after the reframing of a cut-off
of the slab the framed tangle has a clean slab which reads `w` between the words `L`, `R` of
the two sides. -/
theorem exists_isCleanSlab_of_window (hc : IsPictureChart T.width T.height f g Z₁ κ) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 16) (hP : IsPictureOn f g Z₁ κ (1 / 8) P T)
    (ho : IsCleanOutside f Z₁ κ r T) (hcore : ∀ q ∈ P, |q.2.2| ≤ 3 / 4 * r → |q.1| < 1 / 16)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ z, β z ∈ Icc (0 : ℝ) 1)
    (hβ1 : ∀ z ∈ Icc (Z₁ - κ * (3 / 4 * r)) (Z₁ + κ * (3 / 4 * r)), β z = 1)
    (hβ0 : ∀ z, z ∉ Ioo (Z₁ - κ * r) (Z₁ + κ * r) → β z = 0)
    {w : List (Slab TangleB.RibbonCat.sig)}
    (hw : T.toTangleB.IsWordIn (f (-(1 / 16))) (f (1 / 16)) (Z₁ - κ * (3 / 4 * r))
      (Z₁ + κ * (3 / 4 * r)) [] w) :
    ∃ (T' : FramedTangleB a c) (L R : List Bool), T'.toTangleB = T.toTangleB ∧
      IsMoveOf (slabReframe β) T T' ∧
      T.toTangleB.IsLevelWord 0 (f (-(1 / 16))) (Z₁ - κ * (3 / 4 * r)) L ∧
      IsCleanSlab T' (Z₁ - κ * (3 / 4 * r)) (Z₁ + κ * (3 / 4 * r))
        (w.map (Slab.addLeft L ∘ Slab.addRight R)) := by
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hκr : 0 < κ * r := mul_pos hκ hr0
  obtain ⟨L, R, hside⟩ := exists_isLevelWord_sides hc hr0 hr hP ho hcore
  have hlo := (hc.height_mem_Ioo (ζ := -r) (by rw [abs_neg, abs_of_pos] <;> linarith)).1
  have hhi := (hc.height_mem_Ioo (ζ := r) (by rw [abs_of_pos] <;> linarith)).2
  obtain ⟨T', hT', hmove⟩ := exists_isMoveOf_slabReframe T hβ hβ01 hβ0
    (show 0 < Z₁ - κ * r by linarith) hhi fun x hx hz =>
      hP.exists_pos_smul ho hx (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hpq : Z₁ - κ * (3 / 4 * r) < Z₁ + κ * (3 / 4 * r) := by nlinarith
  have hp : 0 < Z₁ - κ * (3 / 4 * r) := by nlinarith
  have hq : Z₁ + κ * (3 / 4 * r) < T.height := by nlinarith
  have hfull : T.toTangleB.IsWordIn 0 T.width (Z₁ - κ * (3 / 4 * r)) (Z₁ + κ * (3 / 4 * r)) []
      (w.map (Slab.addLeft L ∘ Slab.addRight R)) :=
    hw.frame (hc.apply_mem_Ioo (by rw [abs_neg, abs_of_pos] <;> norm_num)).1
      (hc.strictMono (by norm_num)) (hc.apply_mem_Ioo (by rw [abs_of_pos] <;> norm_num)).2
      hpq.le hp.le hq.le hside fun m hm => absurd hm List.not_mem_nil
  have hlev : ∀ z, z = Z₁ - κ * (3 / 4 * r) ∨ z = Z₁ + κ * (3 / 4 * r) →
      ∃ l, T.toTangleB.IsLevelWord 0 T.width z l := by
    intro z hz
    have hzI : z ∈ Icc (Z₁ - κ * (3 / 4 * r)) (Z₁ + κ * (3 / 4 * r)) := by
      rcases hz with rfl | rfl
      · exact left_mem_Icc.2 hpq.le
      · exact right_mem_Icc.2 hpq.le
    rcases hfull.isLevelWord_or_isLayerAt hzI with h | ⟨s, -, ⟨h1, h2⟩, -⟩
    · exact h
    · rcases hz with rfl | rfl
      · exact absurd h1 (lt_irrefl _)
      · exact absurd h2 (lt_irrefl _)
  refine ⟨T', L, R, hT', hmove, (hside _ (left_mem_Icc.2 hpq.le)).1, hp, hpq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show T'.height = T.height from congrArg TangleB.height hT']
    exact hq
  · rw [hT']
    exact hlev _ (Or.inl rfl)
  · rw [hT']
    exact hlev _ (Or.inr rfl)
  · intro x hx hz
    rw [hmove.2] at hx
    obtain ⟨y, -, rfl⟩ := hx
    have h1 : β y.1.2.2 = 1 := hβ1 _ hz
    show (1 - β y.1.2.2) • y.2 + β y.1.2.2 • ((0, -1, 0) : ℝ × ℝ × ℝ) = (0, -1, 0)
    rw [h1, sub_self, zero_smul, one_smul, zero_add]
  · rw [hT']
    exact hfull

end Picture

/-! ### The three windows -/

section Windows

variable {a c : ℕ} {f g : ℝ → ℝ} {Z₁ κ r : ℝ} {T : FramedTangleB a c}

/-- The levels of the slab lie strictly between those of the large slab, in the box. -/
theorem IsPictureChart.slab_bounds (hc : IsPictureChart T.width T.height f g Z₁ κ) (hr0 : 0 < r)
    (hr : r ≤ 1 / 16) :
    0 ≤ Z₁ - κ * r ∧ Z₁ + κ * r ≤ T.height ∧ Z₁ - κ * r < Z₁ - κ * (3 / 4 * r) ∧
      Z₁ + κ * (3 / 4 * r) < Z₁ + κ * r := by
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hκr : 0 < κ * r := mul_pos hκ hr0
  have hlo := (hc.height_mem_Ioo (ζ := -r) (by rw [abs_neg, abs_of_pos] <;> linarith)).1
  have hhi := (hc.height_mem_Ioo (ζ := r) (by rw [abs_of_pos] <;> linarith)).2
  exact ⟨by linarith, hhi.le, by nlinarith, by nlinarith⟩

/-- The height of a point of the slab, in the coordinate of the chart. -/
theorem abs_sub_div_le {z s : ℝ} (hκ : 0 < κ) (hz : z ∈ Icc (Z₁ - κ * s) (Z₁ + κ * s)) :
    |(z - Z₁) / κ| ≤ s := by
  rw [abs_div, abs_of_pos hκ, div_le_iff₀ hκ, abs_le]
  constructor <;> nlinarith [hz.1, hz.2]

/-- **The window of the crossing.**  The window `|ξ| ≤ 1 / 16` of the picture of the crossing
reads, in the slab, one crossing `(false, s, t)`: the branch of the larger slope is the lower
ribbon, which lies behind. -/
theorem exists_isWordIn_crossCore (hc : IsPictureChart T.width T.height f g Z₁ κ) (hr0 : 0 < r)
    (hr : r ≤ 1 / 16) (hP : IsPictureOn f g Z₁ κ (1 / 8) crossCore T) :
    ∃ s t, T.toTangleB.IsWordIn (f (-(1 / 16))) (f (1 / 16)) (Z₁ - κ * (3 / 4 * r))
      (Z₁ + κ * (3 / 4 * r)) [] [⟨[], .box (false, s, t), []⟩] := by
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hκr : 0 < κ * r := mul_pos hκ hr0
  have hmono : StrictMono f := hc.strictMono
  have hdf : Differentiable ℝ f := hc.1.differentiable (by simp)
  have hcg : Continuous g := hc.2.1.continuous
  have hch : Continuous hill := contDiff_hill.continuous
  have hanti : StrictAnti g := strictAnti_of_deriv_neg hc.2.2.2.1
  obtain ⟨hb₀, hb₁, hp, hq⟩ := hc.slab_bounds hr0 hr
  have hζ : ∀ z ∈ Icc (Z₁ - κ * (3 / 4 * r)) (Z₁ + κ * (3 / 4 * r)),
      -(1 / 16) < (z - Z₁) / κ ∧ (z - Z₁) / κ < 1 / 16 := by
    intro z hz
    have := abs_le.1 (abs_sub_div_le hκ hz)
    constructor <;> linarith [this.1, this.2]
  refine TangleB.exists_isWordIn_cross_of_graphPair (T := T.toTangleB) (a₀ := f (-(1 / 8)))
    (a₁ := f (1 / 8)) (z₀ := Z₁) (X₁ := fun z => f ((z - Z₁) / κ))
    (X₂ := fun z => f (-((z - Z₁) / κ))) (Y₁ := fun z => g (-hill ((z - Z₁) / κ)))
    (Y₂ := fun z => g (hill ((z - Z₁) / κ))) hb₀ hb₁ (hmono (by norm_num)) (hmono (by norm_num))
    hp hq ⟨by linarith, by linarith⟩ (fun z _ => by fun_prop) (fun z _ => by fun_prop)
    (by fun_prop) (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the two branches
    intro P₀ hP₀ h1 h2
    obtain ⟨q, hq, rfl⟩ := hP.exists_of_mem_carrier hP₀
      (hc.mem_pictureColumn_of_rect (by linarith) h1 h2)
    rw [pictureChart_height_sub_div hκ]
    rcases hq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right
      show f q.1 = f (-q.2.2) ∧ g q.2.1 = g (hill q.2.2)
      rw [e1, e2]
      exact ⟨rfl, rfl⟩
    · left
      show f q.1 = f q.2.2 ∧ g q.2.1 = g (-hill q.2.2)
      rw [e1, e2]
      exact ⟨rfl, rfl⟩
  · -- the diagram is immersed
    exact fun j hj h1 h2 => hP.proj_snd_ne_zero hj
      (hc.mem_pictureColumn_of_rect (by linarith) h1 h2)
  · -- the lower point of the crossing
    have e : (f ((Z₁ - Z₁) / κ), g (-hill ((Z₁ - Z₁) / κ)), Z₁) =
        pictureChart f g Z₁ κ (0, -hill 0, 0) := by
      simp [pictureChart]
    show (f ((Z₁ - Z₁) / κ), g (-hill ((Z₁ - Z₁) / κ)), Z₁) ∈ T.carrier
    rw [e]
    exact hP.mem_carrier (q := (0, -hill 0, 0)) (Or.inr ⟨rfl, rfl⟩) (by norm_num) (by norm_num)
  · -- the upper point of the crossing
    have e : (f (-((Z₁ - Z₁) / κ)), g (hill ((Z₁ - Z₁) / κ)), Z₁) =
        pictureChart f g Z₁ κ (0, hill 0, 0) := by
      simp [pictureChart]
    show (f (-((Z₁ - Z₁) / κ)), g (hill ((Z₁ - Z₁) / κ)), Z₁) ∈ T.carrier
    rw [e]
    exact hP.mem_carrier (q := (0, hill 0, 0)) (Or.inl ⟨by simp, rfl⟩) (by norm_num)
      (by norm_num)
  · exact fun z hz => ⟨hmono (hζ z hz).1, hmono (hζ z hz).2⟩
  · exact fun z hz => ⟨hmono (by linarith [(hζ z hz).2]), hmono (by linarith [(hζ z hz).1])⟩
  · intro z _ hne e
    have h1 : (z - Z₁) / κ = -((z - Z₁) / κ) := hmono.injective e
    have h2 : (z - Z₁) / κ = 0 := by linarith
    rcases div_eq_zero_iff.1 h2 with h3 | h3
    · exact hne (by linarith)
    · exact hκ.ne' h3
  · show f ((Z₁ - Z₁) / κ) = f (-((Z₁ - Z₁) / κ))
    simp
  · show g (hill ((Z₁ - Z₁) / κ)) < g (-hill ((Z₁ - Z₁) / κ))
    rw [sub_self, zero_div, hill_zero]
    exact hanti (by norm_num)
  · -- the slopes
    have h1 : HasDerivAt (fun z : ℝ => (z - Z₁) / κ) (1 / κ) Z₁ :=
      ((hasDerivAt_id Z₁).sub_const Z₁).div_const κ
    have h2 := (hdf ((Z₁ - Z₁) / κ)).hasDerivAt.comp Z₁ h1
    have h3 := (hdf (-((Z₁ - Z₁) / κ))).hasDerivAt.comp Z₁ h1.neg
    have h2' : HasDerivAt (fun z => f ((z - Z₁) / κ)) (deriv f ((Z₁ - Z₁) / κ) * (1 / κ)) Z₁ := h2
    have h3' : HasDerivAt (fun z => f (-((z - Z₁) / κ)))
        (deriv f (-((Z₁ - Z₁) / κ)) * -(1 / κ)) Z₁ := h3
    rw [h2'.deriv, h3'.deriv, sub_self, zero_div, neg_zero]
    have h4 : 0 < deriv f 0 * (1 / κ) := mul_pos (hc.2.2.1 0) (by positivity)
    linarith

/-- **The window of the `A`-smoothing.**  The window `|ξ| ≤ 1 / 16` of the picture of the
`A`-smoothing at a scale `u ≤ r / 4` reads, in the slab, the empty word: two strands. -/
theorem isWordIn_throughCore {m : ℝ → ℝ} {u : ℝ} {d : ℝ × ℝ → ℝ}
    (hc : IsPictureChart T.width T.height f g Z₁ κ) (hm : IsRoundAbs m) (hu : 0 < u)
    (hur : 4 * u ≤ r) (hr : r ≤ 1 / 16)
    (hP : IsPictureOn f g Z₁ κ (1 / 8) (throughCore m u d) T) :
    T.toTangleB.IsWordIn (f (-(1 / 16))) (f (1 / 16)) (Z₁ - κ * (3 / 4 * r))
      (Z₁ + κ * (3 / 4 * r)) [] [] := by
  have hr0 : 0 < r := by linarith
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hmono : StrictMono f := hc.strictMono
  have hdf : Differentiable ℝ f := hc.1.differentiable (by simp)
  have hdm : Differentiable ℝ m := hm.1.differentiable (by simp)
  obtain ⟨hb₀, hb₁, hp, hq⟩ := hc.slab_bounds hr0 hr
  have hsc : ∀ z ∈ Icc (Z₁ - κ * (3 / 4 * r)) (Z₁ + κ * (3 / 4 * r)),
      0 < u * m ((z - Z₁) / κ / u) ∧ u * m ((z - Z₁) / κ / u) < 1 / 16 := by
    intro z hz
    refine ⟨hm.scaled_pos hu _, lt_of_le_of_lt (hm.scaled_le hu _) (max_lt ?_ ?_)⟩
    · linarith
    · exact lt_of_le_of_lt (abs_sub_div_le hκ hz) (by linarith)
  refine TangleB.isWordIn_nil_of_graphPair (T := T.toTangleB) (a₀ := f (-(1 / 8)))
    (a₁ := f (1 / 8)) (X₁ := fun z => f (-(u * m ((z - Z₁) / κ / u))))
    (X₂ := fun z => f (u * m ((z - Z₁) / κ / u)))
    (Y₁ := fun z => g (d (-(u * m ((z - Z₁) / κ / u)), (z - Z₁) / κ)))
    (Y₂ := fun z => g (d (u * m ((z - Z₁) / κ / u), (z - Z₁) / κ)))
    hb₀ hb₁ (hmono (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num)).le hp hq
    (fun z _ => by fun_prop) (fun z _ => by fun_prop) ?_ ?_ ?_ ?_ ?_
  · intro P₀ hP₀ h1 h2
    obtain ⟨q, hq, rfl⟩ := hP.exists_of_mem_carrier hP₀
      (hc.mem_pictureColumn_of_rect (by linarith) h1 h2)
    rw [pictureChart_height_sub_div hκ]
    obtain ⟨e1, e2⟩ := hq
    rcases (abs_eq (hm.scaled_pos hu _).le).1 e1 with h | h
    · right
      show f q.1 = f (u * m (q.2.2 / u)) ∧ g q.2.1 = g (d (u * m (q.2.2 / u), q.2.2))
      rw [e2, ← h]
      exact ⟨rfl, rfl⟩
    · left
      show f q.1 = f (-(u * m (q.2.2 / u))) ∧ g q.2.1 = g (d (-(u * m (q.2.2 / u)), q.2.2))
      rw [e2, ← h]
      exact ⟨rfl, rfl⟩
  · exact fun j hj h1 h2 => hP.proj_snd_ne_zero hj
      (hc.mem_pictureColumn_of_rect (by linarith) h1 h2)
  · exact fun z hz => ⟨(hmono (by linarith [(hsc z hz).2])).ne',
      (hmono (by linarith [(hsc z hz).1])).ne⟩
  · exact fun z hz => ⟨(hmono (by linarith [(hsc z hz).1])).ne',
      (hmono (hsc z hz).2).ne⟩
  · exact fun z hz => (hmono (by linarith [(hsc z hz).1])).ne

/-- The level `Z₁ + c u m (ξ / u)` of an arc of the `B`-smoothing, as a function of the
abscissa of the box through a left inverse `G` of the chart: it is twice continuously
differentiable at the abscissas of the chart, its derivative has the sign of `c m'`, and its
second derivative at the centre has the sign of `c`. -/
theorem IsRoundAbs.turn_level {w h : ℝ} {m : ℝ → ℝ} {u : ℝ} {G : ℝ → ℝ}
    (hc : IsPictureChart w h f g Z₁ κ) (hm : IsRoundAbs m) (hu : 0 < u)
    (hG : ∀ x, G (f x) = x) (hGs : ∀ x, ContDiffAt ℝ ∞ G (f x)) (c : ℝ) :
    (∀ ξ, ContDiffAt ℝ 2 (fun x => Z₁ + c * (u * m (G x / u))) (f ξ)) ∧
    (∀ ξ, ∃ D : ℝ, 0 < D ∧
      deriv (fun x => Z₁ + c * (u * m (G x / u))) (f ξ) = c * deriv m (ξ / u) * D) ∧
    ∃ D : ℝ, 0 < D ∧ iteratedDeriv 2 (fun x => Z₁ + c * (u * m (G x / u))) (f 0) =
      c * (iteratedDeriv 2 m 0 / u) * D := by
  have hdf : Differentiable ℝ f := hc.1.differentiable (by simp)
  have hGd : ∀ ξ, HasDerivAt G (deriv G (f ξ)) (f ξ) := fun ξ =>
    ((hGs ξ).differentiableAt (by simp)).hasDerivAt
  have hGpos : ∀ ξ, 0 < deriv G (f ξ) := by
    intro ξ
    have h1 := (hGd ξ).comp ξ (hdf ξ).hasDerivAt
    have e : G ∘ f = id := funext hG
    rw [e] at h1
    have h2 := h1.unique (hasDerivAt_id ξ)
    have h3 := hc.2.2.1 ξ
    by_contra hneg
    nlinarith [not_lt.1 hneg]
  have hN : ∀ ξ, ContDiffAt ℝ 2 (fun x => Z₁ + c * (u * m (G x / u))) (f ξ) := fun ξ =>
    (((hm.contDiff_level u Z₁ c).contDiffAt (x := G (f ξ))).comp (f ξ) (hGs ξ)).of_le
      ENat.LEInfty.out
  refine ⟨hN, fun ξ => ⟨deriv G (f ξ), hGpos ξ, ?_⟩, deriv G (f 0) ^ 2, pow_pos (hGpos 0) 2, ?_⟩
  · have h1 := (hm.hasDerivAt_level hu.ne' Z₁ c (G (f ξ))).comp (f ξ) (hGd ξ)
    have h2 : HasDerivAt (fun x => Z₁ + c * (u * m (G x / u)))
        (c * deriv m (G (f ξ) / u) * deriv G (f ξ)) (f ξ) := h1
    rw [h2.deriv, hG]
  · have h1 := iteratedDeriv_two_comp_of_contDiffAt (g := fun ξ => Z₁ + c * (u * m (ξ / u)))
      (h := G) (t := f 0) ((hm.contDiff_level u Z₁ c).contDiffAt.of_le ENat.LEInfty.out)
      ((hGs 0).of_le ENat.LEInfty.out)
    rw [h1, hG, hm.iteratedDeriv_two_level hu.ne', (hm.hasDerivAt_level hu.ne' Z₁ c 0).deriv,
      zero_div, hm.deriv_zero]
    ring

/-- **The window of the upper arc of the `B`-smoothing.**  The window `|ξ| ≤ 1 / 16` of the
picture of the `B`-smoothing at a scale `u ≤ r / 4` reads, in the upper half of the slab, one
cup. -/
theorem exists_isWordIn_cup_turnCore {m : ℝ → ℝ} {u : ℝ} {d : ℝ × ℝ → ℝ}
    (hc : IsPictureChart T.width T.height f g Z₁ κ) (hm : IsRoundAbs m) (hu : 0 < u)
    (hur : 4 * u ≤ r) (hr : r ≤ 1 / 16)
    (hP : IsPictureOn f g Z₁ κ (1 / 8) (turnCore m u d) T) :
    ∃ s, T.toTangleB.IsWordIn (f (-(1 / 16))) (f (1 / 16)) Z₁ (Z₁ + κ * (3 / 4 * r)) []
      [⟨[], .cup s, []⟩] := by
  have hr0 : 0 < r := by linarith
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hκr : 0 < κ * r := mul_pos hκ hr0
  have hmono : StrictMono f := hc.strictMono
  obtain ⟨hb₀, hb₁, hp, hq⟩ := hc.slab_bounds hr0 hr
  obtain ⟨G, hG, hGs⟩ := exists_leftInverse_of_deriv_pos hc.1 hc.2.2.1
  obtain ⟨hN, hD, D₂, hD₂, hN₂⟩ := hm.turn_level hc hu hG hGs κ
  have hμ : 0 < u * m 0 := mul_pos hu hm.2.2.2.2.1
  have hμu : u * m 0 < u := by nlinarith [hm.apply_zero_lt_one]
  have hκμ : 0 < κ * (u * m 0) := mul_pos hκ hμ
  have hκμ' : κ * (u * m 0) < κ * r := by nlinarith
  have h16 : u * m (-(1 / 16) / u) = 1 / 16 ∧ u * m (1 / 16 / u) = 1 / 16 := by
    constructor
    · rw [hm.mul_div hu (by rw [abs_neg, abs_of_pos] <;> linarith), abs_neg, abs_of_pos]
      norm_num
    · rw [hm.mul_div hu (by rw [abs_of_pos] <;> linarith), abs_of_pos]
      norm_num
  refine TangleB.exists_isWordIn_cup_of_graph (T := T.toTangleB) (a₀ := f (-(1 / 8)))
    (a₁ := f (1 / 8)) (b₀ := Z₁ - κ * (u * m 0 / 2)) (b₁ := Z₁ + κ * r) (xm := f 0)
    (M := fun x => Z₁ + κ * (u * m (G x / u))) (Y := fun x => g (d (G x, u * m (G x / u))))
    (by nlinarith) hb₁ (hmono (by norm_num)) (hmono (by norm_num)) (by nlinarith) hq
    ⟨hmono (by norm_num), hmono (by norm_num)⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨ξ, -, rfl⟩ := intermediate_value_Icc (by norm_num : -(1 / 16 : ℝ) ≤ 1 / 16)
      hc.continuous.continuousOn hx
    exact hN ξ
  · intro P₀ hP₀ h1 h2
    obtain ⟨q, hq, rfl⟩ := hP.exists_of_mem_carrier hP₀
      (hc.mem_pictureColumn_of_rect (by linarith) h1 ⟨by nlinarith [h2.1], h2.2⟩)
    obtain ⟨e1, e2⟩ := hq
    have h3 : Z₁ - κ * (u * m 0 / 2) ≤ Z₁ + κ * q.2.2 := h2.1
    have h4 : u * m 0 ≤ |q.2.2| := by
      rw [e1]
      exact mul_le_mul_of_nonneg_left (hm.apply_zero_le _) hu.le
    have h5 : 0 ≤ q.2.2 := by
      by_contra hneg
      rw [abs_of_neg (not_le.1 hneg)] at h4
      nlinarith
    rw [abs_of_nonneg h5] at e1
    show Z₁ + κ * q.2.2 = Z₁ + κ * (u * m (G (f q.1) / u)) ∧
      g q.2.1 = g (d (G (f q.1), u * m (G (f q.1) / u)))
    rw [hG, ← e1]
    exact ⟨rfl, congrArg g e2⟩
  · exact fun j hj h1 h2 => hP.proj_snd_ne_zero hj
      (hc.mem_pictureColumn_of_rect (by linarith) h1 ⟨by nlinarith [h2.1], h2.2⟩)
  · show (f 0, g (d (G (f 0), u * m (G (f 0) / u))), Z₁ + κ * (u * m (G (f 0) / u))) ∈ T.carrier
    rw [hG]
    refine hP.mem_carrier (q := (0, d (0, u * m (0 / u)), u * m (0 / u)))
      ⟨abs_of_pos (hm.scaled_pos hu 0), rfl⟩ (by norm_num) ?_
    show |u * m (0 / u)| ≤ 1 / 8
    rw [abs_of_pos (hm.scaled_pos hu 0), zero_div]
    linarith
  · obtain ⟨D, -, e⟩ := hD 0
    rw [e, zero_div, hm.deriv_zero]
    ring
  · rw [hN₂]
    have := hm.2.2.2.2.2
    positivity
  · intro x hx
    obtain ⟨ξ, hξ, rfl⟩ := intermediate_value_Icc (by norm_num : -(1 / 16 : ℝ) ≤ 0)
      hc.continuous.continuousOn ⟨hx.1, hx.2.le⟩
    have hξ0 : ξ < 0 := hmono.lt_iff_lt.1 hx.2
    obtain ⟨D, hD0, e⟩ := hD ξ
    rw [e]
    have h1 := hm.deriv_neg (div_neg_of_neg_of_pos hξ0 hu)
    nlinarith [mul_pos hκ hD0]
  · intro x hx
    obtain ⟨ξ, hξ, rfl⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 16)
      hc.continuous.continuousOn ⟨hx.1.le, hx.2⟩
    have hξ0 : 0 < ξ := hmono.lt_iff_lt.1 hx.1
    obtain ⟨D, hD0, e⟩ := hD ξ
    rw [e]
    have h1 := hm.2.2.2.1 _ (div_pos hξ0 hu)
    positivity
  · show Z₁ + κ * (u * m (G (f 0) / u)) ∈ Ioo Z₁ (Z₁ + κ * (3 / 4 * r))
    rw [hG, zero_div]
    exact ⟨by linarith, by nlinarith⟩
  · show Z₁ + κ * (3 / 4 * r) < Z₁ + κ * (u * m (G (f (-(1 / 16))) / u))
    rw [hG, h16.1]
    nlinarith
  · show Z₁ + κ * (3 / 4 * r) < Z₁ + κ * (u * m (G (f (1 / 16)) / u))
    rw [hG, h16.2]
    nlinarith

/-- **The window of the lower arc of the `B`-smoothing.**  The window `|ξ| ≤ 1 / 16` of the
picture of the `B`-smoothing at a scale `u ≤ r / 4` reads, in the lower half of the slab, one
cap. -/
theorem exists_isWordIn_cap_turnCore {m : ℝ → ℝ} {u : ℝ} {d : ℝ × ℝ → ℝ}
    (hc : IsPictureChart T.width T.height f g Z₁ κ) (hm : IsRoundAbs m) (hu : 0 < u)
    (hur : 4 * u ≤ r) (hr : r ≤ 1 / 16)
    (hP : IsPictureOn f g Z₁ κ (1 / 8) (turnCore m u d) T) :
    ∃ s, T.toTangleB.IsWordIn (f (-(1 / 16))) (f (1 / 16)) (Z₁ - κ * (3 / 4 * r)) Z₁ []
      [⟨[], .cap s, []⟩] := by
  have hr0 : 0 < r := by linarith
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hκr : 0 < κ * r := mul_pos hκ hr0
  have hmono : StrictMono f := hc.strictMono
  obtain ⟨hb₀, hb₁, hp, hq⟩ := hc.slab_bounds hr0 hr
  obtain ⟨G, hG, hGs⟩ := exists_leftInverse_of_deriv_pos hc.1 hc.2.2.1
  obtain ⟨hN, hD, D₂, hD₂, hN₂⟩ := hm.turn_level hc hu hG hGs (-κ)
  have hμ : 0 < u * m 0 := mul_pos hu hm.2.2.2.2.1
  have hμu : u * m 0 < u := by nlinarith [hm.apply_zero_lt_one]
  have hκμ : 0 < κ * (u * m 0) := mul_pos hκ hμ
  have hκμ' : κ * (u * m 0) < κ * r := by nlinarith
  have h16 : u * m (-(1 / 16) / u) = 1 / 16 ∧ u * m (1 / 16 / u) = 1 / 16 := by
    constructor
    · rw [hm.mul_div hu (by rw [abs_neg, abs_of_pos] <;> linarith), abs_neg, abs_of_pos]
      norm_num
    · rw [hm.mul_div hu (by rw [abs_of_pos] <;> linarith), abs_of_pos]
      norm_num
  refine TangleB.exists_isWordIn_cap_of_graph (T := T.toTangleB) (a₀ := f (-(1 / 8)))
    (a₁ := f (1 / 8)) (b₀ := Z₁ - κ * r) (b₁ := Z₁ + κ * (u * m 0 / 2)) (xm := f 0)
    (M := fun x => Z₁ + -κ * (u * m (G x / u)))
    (Y := fun x => g (d (G x, -(u * m (G x / u)))))
    hb₀ (by nlinarith) (hmono (by norm_num)) (hmono (by norm_num)) hp (by nlinarith)
    ⟨hmono (by norm_num), hmono (by norm_num)⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨ξ, -, rfl⟩ := intermediate_value_Icc (by norm_num : -(1 / 16 : ℝ) ≤ 1 / 16)
      hc.continuous.continuousOn hx
    exact hN ξ
  · intro P₀ hP₀ h1 h2
    obtain ⟨q, hq, rfl⟩ := hP.exists_of_mem_carrier hP₀
      (hc.mem_pictureColumn_of_rect (by linarith) h1 ⟨h2.1, by nlinarith [h2.2]⟩)
    obtain ⟨e1, e2⟩ := hq
    have h3 : Z₁ + κ * q.2.2 ≤ Z₁ + κ * (u * m 0 / 2) := h2.2
    have h4 : u * m 0 ≤ |q.2.2| := by
      rw [e1]
      exact mul_le_mul_of_nonneg_left (hm.apply_zero_le _) hu.le
    have h5 : q.2.2 ≤ 0 := by
      by_contra hpos
      rw [abs_of_pos (not_le.1 hpos)] at h4
      nlinarith
    rw [abs_of_nonpos h5] at e1
    have e3 : q.2.2 = -(u * m (q.1 / u)) := by linarith
    show Z₁ + κ * q.2.2 = Z₁ + -κ * (u * m (G (f q.1) / u)) ∧
      g q.2.1 = g (d (G (f q.1), -(u * m (G (f q.1) / u))))
    rw [hG, ← e3]
    exact ⟨by rw [e3]; ring, congrArg g e2⟩
  · exact fun j hj h1 h2 => hP.proj_snd_ne_zero hj
      (hc.mem_pictureColumn_of_rect (by linarith) h1 ⟨h2.1, by nlinarith [h2.2]⟩)
  · show (f 0, g (d (G (f 0), -(u * m (G (f 0) / u)))), Z₁ + -κ * (u * m (G (f 0) / u))) ∈
      T.carrier
    rw [hG]
    have e : (f 0, g (d (0, -(u * m (0 / u)))), Z₁ + -κ * (u * m (0 / u))) =
        pictureChart f g Z₁ κ (0, d (0, -(u * m (0 / u))), -(u * m (0 / u))) := by
      show _ = (f 0, g (d (0, -(u * m (0 / u)))), Z₁ + κ * -(u * m (0 / u)))
      rw [neg_mul, mul_neg]
    rw [e]
    refine hP.mem_carrier (q := (0, d (0, -(u * m (0 / u))), -(u * m (0 / u))))
      ⟨by show |-(u * m (0 / u))| = u * m (0 / u); rw [abs_neg, abs_of_pos (hm.scaled_pos hu 0)],
        rfl⟩ (by norm_num) ?_
    show |-(u * m (0 / u))| ≤ 1 / 8
    rw [abs_neg, abs_of_pos (hm.scaled_pos hu 0), zero_div]
    linarith
  · obtain ⟨D, -, e⟩ := hD 0
    rw [e, zero_div, hm.deriv_zero]
    ring
  · rw [hN₂]
    have h1 : 0 < κ * (iteratedDeriv 2 m 0 / u) * D₂ :=
      mul_pos (mul_pos hκ (div_pos hm.2.2.2.2.2 hu)) hD₂
    linarith
  · intro x hx
    obtain ⟨ξ, hξ, rfl⟩ := intermediate_value_Icc (by norm_num : -(1 / 16 : ℝ) ≤ 0)
      hc.continuous.continuousOn ⟨hx.1, hx.2.le⟩
    have hξ0 : ξ < 0 := hmono.lt_iff_lt.1 hx.2
    obtain ⟨D, hD0, e⟩ := hD ξ
    rw [e]
    have h1 := hm.deriv_neg (div_neg_of_neg_of_pos hξ0 hu)
    nlinarith [mul_pos hκ hD0]
  · intro x hx
    obtain ⟨ξ, hξ, rfl⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 16)
      hc.continuous.continuousOn ⟨hx.1.le, hx.2⟩
    have hξ0 : 0 < ξ := hmono.lt_iff_lt.1 hx.1
    obtain ⟨D, hD0, e⟩ := hD ξ
    rw [e]
    have h1 := hm.2.2.2.1 _ (div_pos hξ0 hu)
    nlinarith [mul_pos (mul_pos hκ h1) hD0]
  · show Z₁ + -κ * (u * m (G (f 0) / u)) ∈ Ioo (Z₁ - κ * (3 / 4 * r)) Z₁
    rw [hG, zero_div]
    exact ⟨by nlinarith, by linarith⟩
  · show Z₁ + -κ * (u * m (G (f (-(1 / 16))) / u)) < Z₁ - κ * (3 / 4 * r)
    rw [hG, h16.1]
    nlinarith
  · show Z₁ + -κ * (u * m (G (f (1 / 16)) / u)) < Z₁ - κ * (3 / 4 * r)
    rw [hG, h16.2]
    nlinarith

/-- **The window of the `B`-smoothing.**  The window `|ξ| ≤ 1 / 16` of the picture of the
`B`-smoothing at a scale `u ≤ r / 4` reads, in the slab, a cap below a cup. -/
theorem exists_isWordIn_turnCore {m : ℝ → ℝ} {u : ℝ} {d : ℝ × ℝ → ℝ}
    (hc : IsPictureChart T.width T.height f g Z₁ κ) (hm : IsRoundAbs m) (hu : 0 < u)
    (hur : 4 * u ≤ r) (hr : r ≤ 1 / 16)
    (hP : IsPictureOn f g Z₁ κ (1 / 8) (turnCore m u d) T) :
    ∃ s s', T.toTangleB.IsWordIn (f (-(1 / 16))) (f (1 / 16)) (Z₁ - κ * (3 / 4 * r))
      (Z₁ + κ * (3 / 4 * r)) [] [⟨[], .cap s, []⟩, ⟨[], .cup s', []⟩] := by
  have hκr : 0 < κ * r := mul_pos hc.2.2.2.2.1 (by linarith)
  obtain ⟨s, hs⟩ := exists_isWordIn_cap_turnCore hc hm hu hur hr hP
  obtain ⟨s', hs'⟩ := exists_isWordIn_cup_turnCore hc hm hu hur hr hP
  exact ⟨s, s', TangleB.IsWordIn.append (by nlinarith) (by nlinarith) hs hs'⟩

end Windows

/-! ### The slab of a skein triple -/

section Skein

variable {f g : ℝ → ℝ} {κ : ℝ}

/-- **The slab of a skein triple.**  Three framed tangles which are clean outside the small
column in the slab `|z - Z₁| ≤ κ r`, are the crossing and its two smoothings at a scale
`u ≤ r / 4` in the small column and are the same framed set off the column over the square of
half side `2 u`: after one reframing (towards `(0, -1, 0)` in the slab, the same rule for the
three) they have a clean slab which reads one crossing, nothing, and a cap below a cup, on the
strands `k`, `k + 1`. -/
theorem exists_isCleanSlab_skein {ap cp aA cA aB cB : ℕ} {Tp : FramedTangleB ap cp}
    {TA : FramedTangleB aA cA} {TB : FramedTangleB aB cB} {Z₁ r u : ℝ} {m : ℝ → ℝ}
    {dA dB : ℝ × ℝ → ℝ} (hc : IsPictureChart Tp.width Tp.height f g Z₁ κ) (hm : IsRoundAbs m)
    (hu : 0 < u) (hur : 4 * u ≤ r) (hr : r ≤ 1 / 16) (ho : IsCleanOutside f Z₁ κ r Tp)
    (hp : IsPictureOn f g Z₁ κ (1 / 8) crossCore Tp)
    (hA : IsPictureOn f g Z₁ κ (1 / 8) (throughCore m u dA) TA)
    (hB : IsPictureOn f g Z₁ κ (1 / 8) (turnCore m u dB) TB)
    (eA : EqOff Tp TA (pictureColumn f Z₁ κ (2 * u)))
    (eB : EqOff Tp TB (pictureColumn f Z₁ κ (2 * u))) :
    ∃ (Tp' : FramedTangleB ap cp) (TA' : FramedTangleB aA cA) (TB' : FramedTangleB aB cB)
      (p q p' q' : ℝ) (Wp WA WB : List (Slab TangleB.RibbonCat.sig)) (k : ℕ) (l : List Bool),
      Tp.FixedEndIsotopic Tp' ∧ TA.FixedEndIsotopic TA' ∧ TB.FixedEndIsotopic TB' ∧
      p < p' ∧ p' < q' ∧ q' < q ∧
      IsCleanSlab Tp' p q Wp ∧ IsCleanSlab TA' p q WA ∧ IsCleanSlab TB' p q WB ∧
      EqOff Tp' TA' {x | p' ≤ x.2.2 ∧ x.2.2 ≤ q'} ∧ EqOff Tp' TB' {x | p' ≤ x.2.2 ∧ x.2.2 ≤ q'} ∧
      Tp'.toTangleB.IsLevelWord 0 Tp'.width p l ∧ k + 2 ≤ l.length ∧
      Biangle.ofSlabs false Wp = [⟨k, .cross⟩] ∧ Biangle.ofSlabs false WA = [] ∧
      Biangle.ofSlabs false WB = [⟨k, .returnLeft⟩, ⟨k, .returnRight⟩] := by
  have hr0 : 0 < r := by linarith
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hκu : 0 < κ * u := mul_pos hκ hu
  have hκr : 0 < κ * r := mul_pos hκ hr0
  have hmono : StrictMono f := hc.strictMono
  -- the charts and the cleanness of the two smoothings
  have hcA : IsPictureChart TA.width TA.height f g Z₁ κ := by
    rw [← eA.1, ← eA.2.1]
    exact hc
  have hcB : IsPictureChart TB.width TB.height f g Z₁ κ := by
    rw [← eB.1, ← eB.2.1]
    exact hc
  have hoA : IsCleanOutside f Z₁ κ r TA :=
    ho.of_eqOff hc (by linarith) (by linarith) (by linarith) eA
  have hoB : IsCleanOutside f Z₁ κ r TB :=
    ho.of_eqOff hc (by linarith) (by linarith) (by linarith) eB
  -- the three pictures lie over the window at the heights of the slab
  have coreP : ∀ q ∈ crossCore, |q.2.2| ≤ 3 / 4 * r → |q.1| < 1 / 16 := by
    rintro q (⟨e1, -⟩ | ⟨e1, -⟩) hq
    · rw [e1, abs_neg]
      linarith
    · rw [e1]
      linarith
  have coreA : ∀ q ∈ throughCore m u dA, |q.2.2| ≤ 3 / 4 * r → |q.1| < 1 / 16 := by
    rintro q ⟨e1, -⟩ hq
    rw [e1]
    exact lt_of_le_of_lt (hm.scaled_le hu _) (max_lt (by linarith) (by linarith))
  have coreB : ∀ q ∈ turnCore m u dB, |q.2.2| ≤ 3 / 4 * r → |q.1| < 1 / 16 := by
    rintro q ⟨e1, -⟩ hq
    by_contra hge
    rw [hm.mul_div hu (by linarith [not_lt.1 hge])] at e1
    linarith [not_lt.1 hge]
  -- the cut-off of the slab and the three windows
  obtain ⟨-, -, hlp, hqh⟩ := hc.slab_bounds hr0 hr
  obtain ⟨β, hβ, hβ01, hβ1, hβ0⟩ := exists_slabCutoff hlp hqh
  obtain ⟨s, t, hwp⟩ := exists_isWordIn_crossCore hc hr0 hr hp
  have hwA := isWordIn_throughCore hcA hm hu hur hr hA
  obtain ⟨s₁, s₂, hwB⟩ := exists_isWordIn_turnCore hcB hm hu hur hr hB
  obtain ⟨Tp', Lp, Rp, hTp', hmp, hLp, hsp⟩ :=
    exists_isCleanSlab_of_window hc hr0 hr hp ho coreP hβ hβ01 hβ1 hβ0 hwp
  obtain ⟨TA', LA, RA, hTA', hmA, -, hsA⟩ :=
    exists_isCleanSlab_of_window hcA hr0 hr hA hoA coreA hβ hβ01 hβ1 hβ0 hwA
  obtain ⟨TB', LB, RB, hTB', hmB, hLB, hsB⟩ :=
    exists_isCleanSlab_of_window hcB hr0 hr hB hoB coreB hβ hβ01 hβ1 hβ0 hwB
  -- the points on the left of the window are not in the column of the smoothings
  have hleft : ∀ P : ℝ × ℝ × ℝ, P.1 < f (-(1 / 16)) → P ∉ pictureColumn f Z₁ κ (2 * u) := by
    intro P hP hcol
    have h1 := (hc.fst_mem_Icc_of_mem_pictureColumn hcol).1
    have h2 : f (-(1 / 16)) < f (-(2 * u)) := hmono (by linarith)
    linarith
  have hlen : LB.length = Lp.length :=
    hLB.2.length_eq_of_carrier hLp.2 fun P _ h1 _ =>
      ⟨eB.symm.mem_carrier (hleft P h1), eB.mem_carrier (hleft P h1)⟩
  -- the images of the framed sets under the rule are the same off the inner slab
  have hoff : ∀ {a' c' : ℕ} {T : FramedTangleB a' c'} {T' : FramedTangleB a' c'},
      EqOff Tp T (pictureColumn f Z₁ κ (2 * u)) → T'.toTangleB = T.toTangleB →
      IsMoveOf (slabReframe β) T T' →
      EqOff Tp' T' {x | Z₁ - κ * (2 * u) ≤ x.2.2 ∧ x.2.2 ≤ Z₁ + κ * (2 * u)} := by
    intro a' c' T T' e hT' hmT
    have hK : ∀ y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        (slabReframe β y).1 ∉
          {x : ℝ × ℝ × ℝ | Z₁ - κ * (2 * u) ≤ x.2.2 ∧ x.2.2 ≤ Z₁ + κ * (2 * u)} →
        y.1 ∉ pictureColumn f Z₁ κ (2 * u) := by
      intro y hy hcol
      have h1 := abs_le.1 ((mem_pictureColumn_iff hκ).1 hcol).2
      exact hy (show Z₁ - κ * (2 * u) ≤ y.1.2.2 ∧ y.1.2.2 ≤ Z₁ + κ * (2 * u) from
        ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [show Tp'.width = Tp.width from congrArg TangleB.width hTp',
        show T'.width = T.width from congrArg TangleB.width hT']
      exact e.1
    · rw [show Tp'.height = Tp.height from congrArg TangleB.height hTp',
        show T'.height = T.height from congrArg TangleB.height hT']
      exact e.2.1
    · rw [hmp.2, hmT.2]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, (e.2.2 y (hK y hx)).1 hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, (e.2.2 y (hK y hx)).2 hy, rfl⟩
  -- the word of the bottom level of the slab of the crossing
  obtain ⟨hp0, hpq, hqh', ⟨l, hl⟩, ⟨l', hl'⟩, hfr, hWp⟩ := hsp
  have hpath := hWp.isPath hpq.le hp0.le hqh'.le hl hl'
  have hl2 : Lp.length + 2 ≤ l.length := by
    have h1 := hpath.1
    rw [h1]
    simp [Slab.src, Slab.addLeft, Slab.addRight, Gen.dom]
  refine ⟨Tp', TA', TB', Z₁ - κ * (3 / 4 * r), Z₁ + κ * (3 / 4 * r), Z₁ - κ * (2 * u),
    Z₁ + κ * (2 * u), _, _, _, Lp.length, l, hmp.1, hmA.1, hmB.1, by nlinarith, by linarith,
    by nlinarith, ⟨hp0, hpq, hqh', ⟨l, hl⟩, ⟨l', hl'⟩, hfr, hWp⟩, hsA, hsB,
    hoff eA hTA' hmA, hoff eB hTB' hmB, hl, hl2, ?_, ?_, ?_⟩
  · simp [Biangle.ofSlabs, Biangle.ofSlab, Biangle.ofGen, Slab.addLeft, Slab.addRight]
  · simp [Biangle.ofSlabs]
  · simp [Biangle.ofSlabs, Biangle.ofSlab, Biangle.ofGen, Slab.addLeft, Slab.addRight, hlen]

end Skein

end Skein.Bigon
