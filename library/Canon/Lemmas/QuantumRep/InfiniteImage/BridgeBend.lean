/-
The bend of the central box of the standard handlebody, in sheet coordinates.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.SheetChart
import Canon.Lemmas.QuantumRep.InfiniteImage.Twists

/-!
# The bend of the central box

In the plus chart of the standard handlebody (`Surface.StandardModel.plusChart`) the surface is
the round sphere of radius `2`, and over the *central box* `|x - x₀| < 1/(3g)`, `|y| ≤ 1/(6g)`
the chart does not move the points of the plane: the point at the sheet level `ℓ` over `(x, y)`
has the chart coordinates `(x - x₀, y, ℓ √(4 - (x - x₀)² - y²))`.  A picture drawn at constant
levels is therefore curved in the chart, whereas the local relations of the skein module are
applied to straight pictures in the chart.

This file straightens the chart.  `Surface.StandardModel.boxBend g κ u` is a one-parameter family
of diffeomorphisms of the space `ℂ × ℝ` of sheet coordinates which move every point along its
vertical line, by an increasing affine map of the level; it starts at the identity, is the
identity off the box `|x - x₀| < 1/(4g)`, `|y| < 1/(9g)`, and at time `1` it carries the level
`ℓ` over a point of the *straight box* `|x - x₀| ≤ 1/(5g)`, `|y| ≤ 1/(10g)` to the height
`κ (ℓ - 1)` of the chart.  Hence every picture in sheet coordinates is isotopic to its bend, and
the bend of a picture is read in the chart by an affine dictionary: the chart point `(X, Y, W)`
of the straight box is the bend of the point at the level `1 + W / κ` over `(x₀ + X, Y)`.

## Main definitions and statements

* `Surface.StandardModel.boxBend`, `Surface.StandardModel.boxBendSymm`: the bend and its
  inverse; `Surface.StandardModel.contDiff_boxBend`: smoothness in the time and the point.
* `Surface.StandardModel.isBandFamily_boxBend`, `Surface.StandardModel.bandIsotopic_boxBend`:
  the bend of a picture is a picture, isotopic to the original one.
* `Surface.StandardModel.plusChart_sheetChart_of_mem_centre`: the plus chart over the central
  box; `Surface.StandardModel.plusChart_sheetChart_boxBend`: the bend in the plus chart.
* `Surface.StandardModel.plusChartSymm_mem_image_boxBend_iff`,
  `Surface.StandardModel.bridgeChartSymm_mem_image_boxBend_iff`: the dictionary.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein

variable {g n : ℕ} {κ : ℝ}

/-! ### The weight of the bend -/

/-- The constants of the bend in terms of `1 / g`. -/
theorem bend_consts (hg : 2 ≤ g) :
    0 < 1 / (g : ℝ) ∧ 1 / (g : ℝ) ≤ 1 / 2 ∧ 1 / (5 * (g : ℝ)) = 1 / (g : ℝ) / 5 ∧
      1 / (4 * (g : ℝ)) = 1 / (g : ℝ) / 4 ∧ 1 / (10 * (g : ℝ)) = 1 / (g : ℝ) / 10 ∧
      1 / (9 * (g : ℝ)) = 1 / (g : ℝ) / 9 ∧ 1 / (3 * (g : ℝ)) = 1 / (g : ℝ) / 3 ∧
      1 / (6 * (g : ℝ)) = 1 / (g : ℝ) / 6 := by
  obtain ⟨h0, h2, -, -, -⟩ := twist_consts hg
  refine ⟨h0, h2, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- The weight of the bend: a smooth function of the plane with values in `[0, 1]`, equal to `1`
on the straight box `|x - x₀| ≤ 1/(5g)`, `|y| ≤ 1/(10g)` and to `0` off the box
`|x - x₀| < 1/(4g)`, `|y| < 1/(9g)`. -/
def bendWeight (g : ℕ) (w : ℂ) : ℝ :=
  twistCutoff (1 / (5 * g)) (1 / (4 * g)) (w.re - neckCentre g) *
    twistCutoff (1 / (10 * g)) (1 / (9 * g)) w.im

/-- The weight of the bend is smooth. -/
theorem contDiff_bendWeight (g : ℕ) : ContDiff ℝ ∞ (bendWeight g) := by
  have hre : ContDiff ℝ ∞ fun w : ℂ => w.re - neckCentre g :=
    Complex.reCLM.contDiff.sub contDiff_const
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  exact ((contDiff_twistCutoff _ _).comp hre).mul ((contDiff_twistCutoff _ _).comp him)

/-- The weight of the bend is not negative. -/
theorem bendWeight_nonneg (g : ℕ) (w : ℂ) : 0 ≤ bendWeight g w :=
  mul_nonneg (twistCutoff_nonneg _ _ _) (twistCutoff_nonneg _ _ _)

/-- The weight of the bend is at most `1`. -/
theorem bendWeight_le_one (g : ℕ) (w : ℂ) : bendWeight g w ≤ 1 :=
  mul_le_one₀ (twistCutoff_le_one _ _ _) (twistCutoff_nonneg _ _ _) (twistCutoff_le_one _ _ _)

/-- The weight of the bend is `1` on the straight box. -/
theorem bendWeight_of_abs_le (hg : 2 ≤ g) {w : ℂ} (h1 : |w.re - neckCentre g| ≤ 1 / (5 * g))
    (h2 : |w.im| ≤ 1 / (10 * g)) : bendWeight g w = 1 := by
  obtain ⟨h0, -, e5, e4, e10, e9, -, -⟩ := bend_consts hg
  unfold bendWeight
  rw [twistCutoff_of_abs_le (by rw [e5]; positivity) (by rw [e5, e4]; linarith) h1,
    twistCutoff_of_abs_le (by rw [e10]; positivity) (by rw [e10, e9]; linarith) h2, mul_one]

/-- Where the weight of the bend does not vanish, the point lies in the box
`|x - x₀| < 1/(4g)`, `|y| < 1/(9g)`. -/
theorem abs_lt_of_bendWeight_ne_zero (hg : 2 ≤ g) {w : ℂ} (h : bendWeight g w ≠ 0) :
    |w.re - neckCentre g| < 1 / (4 * g) ∧ |w.im| < 1 / (9 * g) := by
  obtain ⟨h0, -, e5, e4, e10, e9, -, -⟩ := bend_consts hg
  constructor
  · by_contra hcon
    refine h ?_
    unfold bendWeight
    rw [twistCutoff_of_le_abs (by rw [e5]; positivity) (by rw [e5, e4]; linarith)
      (not_lt.1 hcon), zero_mul]
  · by_contra hcon
    refine h ?_
    unfold bendWeight
    rw [twistCutoff_of_le_abs (by rw [e10]; positivity) (by rw [e10, e9]; linarith)
      (not_lt.1 hcon), mul_zero]

/-! ### The bend -/

/-- The denominator of the bend: a smooth function of the plane, at least `1`, equal to
`√(4 - (x - x₀)² - y²)` on the straight box. -/
def bendRoot (g : ℕ) (w : ℂ) : ℝ :=
  √(4 - bendWeight g w * ((w.re - neckCentre g) ^ 2 + w.im ^ 2))

/-- The function under the root of the denominator of the bend is at least `2`. -/
theorem two_le_bendRoot_sq (hg : 2 ≤ g) (w : ℂ) :
    2 ≤ 4 - bendWeight g w * ((w.re - neckCentre g) ^ 2 + w.im ^ 2) := by
  obtain ⟨h0, hhalf, -, e4, -, e9, -, -⟩ := bend_consts hg
  by_cases h : bendWeight g w = 0
  · rw [h, zero_mul]
    norm_num
  · obtain ⟨h1, h2⟩ := abs_lt_of_bendWeight_ne_zero hg h
    rw [e4] at h1
    rw [e9] at h2
    have h1' := abs_lt.1 h1
    have h2' := abs_lt.1 h2
    have hm1 := bendWeight_le_one g w
    have hsq : (w.re - neckCentre g) ^ 2 + w.im ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hm1)
      (add_nonneg (sq_nonneg (w.re - neckCentre g)) (sq_nonneg w.im))]

/-- The denominator of the bend is at least `1`. -/
theorem one_le_bendRoot (hg : 2 ≤ g) (w : ℂ) : 1 ≤ bendRoot g w := by
  unfold bendRoot
  rw [Real.le_sqrt' one_pos]
  have := two_le_bendRoot_sq hg w
  linarith

/-- The denominator of the bend is smooth. -/
theorem contDiff_bendRoot (hg : 2 ≤ g) : ContDiff ℝ ∞ (bendRoot g) := by
  have hre : ContDiff ℝ ∞ fun w : ℂ => w.re - neckCentre g :=
    Complex.reCLM.contDiff.sub contDiff_const
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  refine (contDiff_const.sub ((contDiff_bendWeight g).mul ((hre.pow 2).add (him.pow 2)))).sqrt
    fun w => ?_
  have := two_le_bendRoot_sq hg w
  exact (by linarith : (0 : ℝ) < _).ne'

/-- On the straight box the denominator of the bend is `√(4 - (x - x₀)² - y²)`. -/
theorem bendRoot_of_abs_le (hg : 2 ≤ g) {w : ℂ} (h1 : |w.re - neckCentre g| ≤ 1 / (5 * g))
    (h2 : |w.im| ≤ 1 / (10 * g)) :
    bendRoot g w = √(4 - (w.re - neckCentre g) ^ 2 - w.im ^ 2) := by
  unfold bendRoot
  rw [bendWeight_of_abs_le hg h1 h2, one_mul]
  congr 1
  ring

/-- The amount by which the bend at time `u` lowers the level `1` over the point `w`. -/
def bendGain (g : ℕ) (κ u : ℝ) (w : ℂ) : ℝ :=
  Real.smoothTransition u * bendWeight g w * (κ / bendRoot g w)

/-- The factor by which the bend at time `u` scales the levels over the point `w`. -/
def bendSlope (g : ℕ) (κ u : ℝ) (w : ℂ) : ℝ :=
  1 - Real.smoothTransition u * bendWeight g w + bendGain g κ u w

/-- **The bend of the central box** at time `u`, in sheet coordinates: the level `ℓ` over the
point `w` of the plane goes to the level `ℓ + s (κ (ℓ - 1) / R - ℓ)`, where `s` is the time,
smoothed, multiplied by the weight of the bend at `w` and `R` is the denominator of the bend. -/
def boxBend (g : ℕ) (κ u : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (p.1, bendSlope g κ u p.1 * p.2 - bendGain g κ u p.1)

/-- The inverse of the bend of the central box at time `u`. -/
def boxBendSymm (g : ℕ) (κ u : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (p.1, (p.2 + bendGain g κ u p.1) / bendSlope g κ u p.1)

/-- The bend does not move the points of the plane. -/
@[simp]
theorem boxBend_fst (g : ℕ) (κ u : ℝ) (p : ℂ × ℝ) : (boxBend g κ u p).1 = p.1 :=
  rfl

/-- The gain of the bend is smooth in the time and the point. -/
theorem contDiff_bendGain (hg : 2 ≤ g) (κ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => bendGain g κ q.1 q.2 := by
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℂ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hm : ContDiff ℝ ∞ fun q : ℝ × ℂ => bendWeight g q.2 :=
    (contDiff_bendWeight g).comp contDiff_snd
  have hR : ContDiff ℝ ∞ fun q : ℝ × ℂ => bendRoot g q.2 :=
    (contDiff_bendRoot hg).comp contDiff_snd
  exact (hu.mul hm).mul (contDiff_const.div hR fun q =>
    (lt_of_lt_of_le one_pos (one_le_bendRoot hg q.2)).ne')

/-- The slope of the bend is smooth in the time and the point. -/
theorem contDiff_bendSlope (hg : 2 ≤ g) (κ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => bendSlope g κ q.1 q.2 := by
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℂ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hm : ContDiff ℝ ∞ fun q : ℝ × ℂ => bendWeight g q.2 :=
    (contDiff_bendWeight g).comp contDiff_snd
  exact (contDiff_const.sub (hu.mul hm)).add (contDiff_bendGain hg κ)

/-- The slope of the bend is positive: the bend increases the levels. -/
theorem bendSlope_pos (hg : 2 ≤ g) (hκ : 0 < κ) (u : ℝ) (w : ℂ) : 0 < bendSlope g κ u w := by
  have hR := one_le_bendRoot hg w
  have hc : 0 < κ / bendRoot g w := div_pos hκ (by linarith)
  have hs0 : 0 ≤ Real.smoothTransition u * bendWeight g w :=
    mul_nonneg (Real.smoothTransition.nonneg u) (bendWeight_nonneg g w)
  have hs1 : Real.smoothTransition u * bendWeight g w ≤ 1 :=
    mul_le_one₀ (Real.smoothTransition.le_one u) (bendWeight_nonneg g w) (bendWeight_le_one g w)
  unfold bendSlope bendGain
  rcases le_or_gt (Real.smoothTransition u * bendWeight g w) (1 / 2) with h | h
  · nlinarith [mul_nonneg hs0 hc.le]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < Real.smoothTransition u * bendWeight g w) hc]

/-- **The bend is smooth** in the time and the point. -/
theorem contDiff_boxBend (hg : 2 ≤ g) (κ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => boxBend g κ q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => (q.1, q.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  exact (contDiff_fst.comp contDiff_snd).prodMk
    ((((contDiff_bendSlope hg κ).comp h1).mul h2).sub ((contDiff_bendGain hg κ).comp h1))

/-- The inverse of the bend is smooth in the time and the point. -/
theorem contDiff_boxBendSymm (hg : 2 ≤ g) (hκ : 0 < κ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => boxBendSymm g κ q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => (q.1, q.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  exact (contDiff_fst.comp contDiff_snd).prodMk
    ((h2.add ((contDiff_bendGain hg κ).comp h1)).div ((contDiff_bendSlope hg κ).comp h1)
      fun q => (bendSlope_pos hg hκ q.1 q.2.1).ne')

/-- The inverse of the bend undoes the bend. -/
theorem boxBendSymm_boxBend (hg : 2 ≤ g) (hκ : 0 < κ) (u : ℝ) (p : ℂ × ℝ) :
    boxBendSymm g κ u (boxBend g κ u p) = p := by
  have h := (bendSlope_pos hg hκ u p.1).ne'
  refine Prod.ext rfl ?_
  show (bendSlope g κ u p.1 * p.2 - bendGain g κ u p.1 + bendGain g κ u p.1) /
    bendSlope g κ u p.1 = p.2
  rw [sub_add_cancel, mul_div_cancel_left₀ _ h]

/-- The bend is injective. -/
theorem injective_boxBend (hg : 2 ≤ g) (hκ : 0 < κ) (u : ℝ) : Injective (boxBend g κ u) :=
  LeftInverse.injective (boxBendSymm_boxBend hg hκ u)

/-- At time `0` the bend is the identity. -/
theorem boxBend_zero (g : ℕ) (κ : ℝ) (p : ℂ × ℝ) : boxBend g κ 0 p = p := by
  simp [boxBend, bendSlope, bendGain, Real.smoothTransition.zero]

/-- Where the weight of the bend vanishes, the bend is the identity. -/
theorem boxBend_of_bendWeight_eq_zero {u : ℝ} {p : ℂ × ℝ} (h : bendWeight g p.1 = 0) :
    boxBend g κ u p = p := by
  simp [boxBend, bendSlope, bendGain, h]

/-- **The bend on the straight box.**  At time `1` the level `ℓ` over a point of the straight box
goes to the level `κ (ℓ - 1) / √(4 - (x - x₀)² - y²)`. -/
theorem boxBend_one_of_abs_le (hg : 2 ≤ g) {w : ℂ} (h1 : |w.re - neckCentre g| ≤ 1 / (5 * g))
    (h2 : |w.im| ≤ 1 / (10 * g)) (ℓ : ℝ) :
    boxBend g κ 1 (w, ℓ) = (w, κ * (ℓ - 1) / √(4 - (w.re - neckCentre g) ^ 2 - w.im ^ 2)) := by
  refine Prod.ext rfl ?_
  show bendSlope g κ 1 w * ℓ - bendGain g κ 1 w = _
  unfold bendSlope bendGain
  rw [Real.smoothTransition.one, bendWeight_of_abs_le hg h1 h2, bendRoot_of_abs_le hg h1 h2]
  ring

/-- The bend keeps the levels between `-1` and `1` between `-1` and `1`: it maps the closed
handlebody into itself. -/
theorem abs_boxBend_snd_le_one (hg : 2 ≤ g) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) (u : ℝ) {p : ℂ × ℝ}
    (h : |p.2| ≤ 1) : |(boxBend g κ u p).2| ≤ 1 := by
  have hR := one_le_bendRoot hg p.1
  have hc : 0 ≤ κ / bendRoot g p.1 := (div_pos hκ (by linarith)).le
  have hc' : κ / bendRoot g p.1 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hs0 : 0 ≤ Real.smoothTransition u * bendWeight g p.1 :=
    mul_nonneg (Real.smoothTransition.nonneg u) (bendWeight_nonneg g p.1)
  have hs1 : Real.smoothTransition u * bendWeight g p.1 ≤ 1 :=
    mul_le_one₀ (Real.smoothTransition.le_one u) (bendWeight_nonneg g p.1)
      (bendWeight_le_one g p.1)
  obtain ⟨hl, hr⟩ := abs_le.1 h
  show |bendSlope g κ u p.1 * p.2 - bendGain g κ u p.1| ≤ 1
  unfold bendSlope bendGain
  set s := Real.smoothTransition u * bendWeight g p.1
  set c := κ / bendRoot g p.1
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (by linarith : (0 : ℝ) ≤ p.2 + 1),
      mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 1 - 2 * c),
      mul_nonneg (mul_nonneg hs0 hc) (by linarith : (0 : ℝ) ≤ p.2 + 1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (by linarith : (0 : ℝ) ≤ 1 - p.2),
      mul_nonneg (mul_nonneg hs0 hc) (by linarith : (0 : ℝ) ≤ 1 - p.2)]

/-! ### Pictures and their bends -/

/-- The bend of a family of bands of the space of sheet coordinates is a family of bands. -/
theorem isBandFamily_boxBend (hg : 2 ≤ g) (hκ : 0 < κ) {b : Fin n → ℝ × ℝ → ℂ × ℝ}
    (hb : IsBandFamily 𝓘(ℝ, ℂ × ℝ) b) (u : ℝ) :
    IsBandFamily 𝓘(ℝ, ℂ × ℝ) fun i p => boxBend g κ u (b i p) := by
  have hsm : ContDiff ℝ ∞ (boxBend g κ u) :=
    (contDiff_boxBend hg κ).comp (contDiff_const.prodMk contDiff_id)
  have hsm' : ContDiff ℝ ∞ (boxBendSymm g κ u) :=
    (contDiff_boxBendSymm hg hκ).comp (contDiff_const.prodMk contDiff_id)
  refine hb.comp_of_injOn hsm.contMDiff (injective_boxBend hg hκ u).injOn (fun x _ => ?_)
    fun _ _ => BoundarylessManifold.isInteriorPoint
  exact injective_mfderiv_of_leftInverse (hsm.contMDiff.mdifferentiableAt (by simp))
    (hsm'.contMDiff.mdifferentiableAt (by simp)) (boxBendSymm_boxBend hg hκ u)

/-- **A picture is isotopic to its bend.**  Let `b` be a family of bands of the region of sheet
coordinates at levels between `-1` and `1`, and `U` an open subset of `ℝ³` containing the closed
handlebody.  The framed link of `U` drawn by `b` and the framed link drawn by the bend of `b`
are joined by an isotopy of bands. -/
theorem bandIsotopic_boxBend (hg : 2 ≤ g) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    {b : Fin n → ℝ × ℝ → ℂ × ℝ} (hb : IsBandFamily 𝓘(ℝ, ℂ × ℝ) b)
    (hΩ : ∀ i p, b i p ∈ sheetDomain g) (hlev : ∀ i p, |(b i p).2| ≤ 1)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N₀ N₁ : FramedLink (𝓡 3) U}
    (h0 : Subtype.val '' (N₀ : Set U) = sheetChart g '' bandSet b)
    (h1 : Subtype.val '' (N₁ : Set U) = sheetChart g '' (boxBend g κ 1 '' bandSet b)) :
    N₀.BandIsotopic N₁ := by
  refine bandIsotopic_sheetChart (B := fun u i p => boxBend g κ u (b i p)) (fun i => ?_)
    (fun u _ => isBandFamily_boxBend hg hκ hb u) (fun u i p => hΩ i p) (fun u i p => ?_) ?_ ?_
  · have hbi : ContDiff ℝ ∞ (b i) := contMDiff_iff_contDiff.1 (hb.1 i)
    exact (contDiff_boxBend hg κ).comp (contDiff_fst.prodMk (hbi.comp contDiff_snd))
  · exact sheetChart_mem_of_abs_le_one hU (hΩ i p) (abs_boxBend_snd_le_one hg hκ hκ' u (hlev i p))
  · rw [h0]
    congr 2
    funext i p
    exact (boxBend_zero g κ (b i p)).symm
  · rw [h1, bandSet_comp]

/-! ### The charts over the central box -/

/-- Over the central box the plus chart keeps the coordinates of the plane and divides the
height by the square root of the weight. -/
theorem plusChart_of_mem_centre (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (h1 : |q 0 - neckCentre g| < 1 / (3 * g)) (h2 : |q 1| ≤ 1 / (6 * g)) :
    plusChart g q = !₂[q 0 - neckCentre g, q 1, q 2 / √(plusWeight g q)] := by
  have hq : q ∈ neckSlab g := h1
  ext i
  fin_cases i
  · exact plusChart_apply_zero_of_mem_neckSlab hg hq
  · exact plusChart_apply_one_of_abs_le hg hq h2
  · exact plusChart_apply_two hg (Or.inl hq)

/-- Over the central box the profile is the weight of the plus chart times
`4 - (x - x₀)² - y²`. -/
theorem profile_eq_plusWeight_mul (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (h1 : |q 0 - neckCentre g| < 1 / (3 * g)) (h2 : |q 1| ≤ 1 / (6 * g)) :
    profile g (q 0) (q 1) = plusWeight g q * (4 - (q 0 - neckCentre g) ^ 2 - q 1 ^ 2) := by
  have hq : q ∈ neckSlab g := h1
  have hW := plusWeight_pos hg (Or.inl hq)
  have h := defect_eq_plusWeight_mul hg (Or.inl hq)
  rw [plusChart_of_mem_centre hg h1 h2] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h
  have h3 : (q 2 / √(plusWeight g q)) ^ 2 = q 2 ^ 2 / plusWeight g q := by
    rw [div_pow, Real.sq_sqrt hW.le]
  rw [h3] at h
  have h4 : plusWeight g q * (q 2 ^ 2 / plusWeight g q) = q 2 ^ 2 := by
    field_simp
  unfold defect at h
  linarith [h, h4]

/-- The bounds of the coordinates of the plane over the central box. -/
theorem sq_add_sq_le_one_of_mem_centre (hg : 2 ≤ g) {t y : ℝ} (h1 : |t| < 1 / (3 * g))
    (h2 : |y| ≤ 1 / (6 * g)) : t ^ 2 + y ^ 2 ≤ 1 := by
  obtain ⟨h0, hhalf, -, -, -, -, e3, e6⟩ := bend_consts hg
  rw [e3] at h1
  rw [e6] at h2
  have h1' := abs_lt.1 h1
  have h2' := abs_le.1 h2
  nlinarith

/-- The profile is positive over the central box. -/
theorem profile_pos_of_mem_centre (hg : 2 ≤ g) {x y : ℝ} (h1 : |x - neckCentre g| < 1 / (3 * g))
    (h2 : |y| ≤ 1 / (6 * g)) : 0 < profile g x y := by
  have h := profile_eq_plusWeight_mul hg (q := !₂[x, y, 0]) h1 h2
  have hW := plusWeight_pos hg (q := !₂[x, y, 0]) (Or.inl h1)
  have hsq := sq_add_sq_le_one_of_mem_centre hg h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h]
  exact mul_pos hW (by linarith)

/-- **The plus chart over the central box, in sheet coordinates.**  The point at the level `ℓ`
over a point of the central box has the chart coordinates
`(x - x₀, y, ℓ √(4 - (x - x₀)² - y²))`. -/
theorem plusChart_sheetChart_of_mem_centre (hg : 2 ≤ g) {w : ℂ}
    (h1 : |w.re - neckCentre g| < 1 / (3 * g)) (h2 : |w.im| ≤ 1 / (6 * g)) (ℓ : ℝ) :
    plusChart g (sheetChart g (w, ℓ)) =
      !₂[w.re - neckCentre g, w.im, ℓ * √(4 - (w.re - neckCentre g) ^ 2 - w.im ^ 2)] := by
  set q := sheetChart g (w, ℓ) with hq
  have hq0 : q 0 = w.re := rfl
  have hq1 : q 1 = w.im := rfl
  have hq2 : q 2 = ℓ * √(profile g w.re w.im) := rfl
  have h1' : |q 0 - neckCentre g| < 1 / (3 * g) := h1
  have h2' : |q 1| ≤ 1 / (6 * g) := h2
  have hW := plusWeight_pos hg (q := q) (Or.inl h1')
  have hprof := profile_eq_plusWeight_mul hg h1' h2'
  rw [hq0, hq1] at hprof
  rw [plusChart_of_mem_centre hg h1' h2', hq0, hq1, hq2, hprof, Real.sqrt_mul hW.le]
  congr 1
  have hne : √(plusWeight g q) ≠ 0 := (Real.sqrt_pos.2 hW).ne'
  ext i
  fin_cases i
  · rfl
  · rfl
  · show ℓ * (√(plusWeight g q) * √(4 - (w.re - neckCentre g) ^ 2 - w.im ^ 2)) /
      √(plusWeight g q) = ℓ * √(4 - (w.re - neckCentre g) ^ 2 - w.im ^ 2)
    field_simp

/-- **The bend in the plus chart.**  At time `1` the bend of the point at the level `ℓ` over a
point of the straight box has the chart coordinates `(x - x₀, y, κ (ℓ - 1))`. -/
theorem plusChart_sheetChart_boxBend (hg : 2 ≤ g) {w : ℂ}
    (h1 : |w.re - neckCentre g| ≤ 1 / (5 * g)) (h2 : |w.im| ≤ 1 / (10 * g)) (ℓ : ℝ) :
    plusChart g (sheetChart g (boxBend g κ 1 (w, ℓ))) =
      !₂[w.re - neckCentre g, w.im, κ * (ℓ - 1)] := by
  obtain ⟨h0, hhalf, e5, -, e10, -, e3, e6⟩ := bend_consts hg
  have h1' : |w.re - neckCentre g| < 1 / (3 * g) := by
    rw [e3]
    rw [e5] at h1
    linarith
  have h2' : |w.im| ≤ 1 / (6 * g) := by
    rw [e6]
    rw [e10] at h2
    linarith
  have hsq := sq_add_sq_le_one_of_mem_centre hg h1' h2'
  have hpos : 0 < √(4 - (w.re - neckCentre g) ^ 2 - w.im ^ 2) := Real.sqrt_pos.2 (by linarith)
  rw [boxBend_one_of_abs_le hg h1 h2, plusChart_sheetChart_of_mem_centre hg h1' h2',
    div_mul_cancel₀ _ hpos.ne']

/-! ### The dictionary -/

/-- The amount by which the plus chart widens the neck is not negative on the neck slab. -/
theorem neckGap_nonneg (hg : 2 ≤ g) {u : ℝ} (hu : |u - neckCentre g| < 1 / (3 * g)) :
    0 ≤ neckGap g u := by
  obtain ⟨h0, hhalf, -, -, -, -, e3, -⟩ := bend_consts hg
  rw [e3] at hu
  have hu' := abs_lt.1 hu
  unfold neckGap
  rw [sub_nonneg]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_nonneg u]

/-- On the neck slab the plus chart does not bring the second coordinate into the interval
`[-1/(6g), 1/(6g)]` from outside. -/
theorem abs_le_of_abs_plusChart_apply_one_le (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g) (h : |plusChart g q 1| ≤ 1 / (6 * g)) : |q 1| ≤ 1 / (6 * g) := by
  obtain ⟨h6, h63, -⟩ := step_constants hg
  have hgap := neckGap_nonneg hg (u := q 0) hq
  have hzero : ∀ v : ℝ, |v| ≤ 1 / (6 * (g : ℝ)) →
      armStep (1 / (6 * (g : ℝ))) (1 / (3 * (g : ℝ))) v = 0 := fun v hv =>
    armStep_of_abs_le h63 hv
  have hmono := monotone_armStep h63
  rw [plusChart_apply_one_of_mem_neckSlab hg hq] at h
  by_contra hcon
  rw [not_le, lt_abs] at hcon
  obtain ⟨hl, hr⟩ := abs_le.1 h
  rcases hcon with hc | hc
  · have h1 : 0 ≤ armStep (1 / (6 * (g : ℝ))) (1 / (3 * (g : ℝ))) (q 1) := by
      rw [← hzero (1 / (6 * (g : ℝ))) (by rw [abs_of_pos h6])]
      exact hmono hc.le
    nlinarith [mul_nonneg hgap h1]
  · have h1 : armStep (1 / (6 * (g : ℝ))) (1 / (3 * (g : ℝ))) (q 1) ≤ 0 := by
      rw [← hzero (-(1 / (6 * (g : ℝ)))) (by rw [abs_neg, abs_of_pos h6])]
      exact hmono (by linarith)
    nlinarith [mul_nonneg hgap (neg_nonneg.2 h1)]

/-- **The dictionary of the bend in the plus chart.**  A point `P = (X, Y, W)` of chart space
over the straight box, `|X| ≤ 1/(5g)` and `|Y| ≤ 1/(10g)`, lies in the image of the bend of a
set `S` of sheet coordinates exactly when `S` contains the point at the level `1 + W / κ` over
the point `(x₀ + X, Y)` of the plane. -/
theorem plusChartSymm_mem_image_boxBend_iff (hg : 2 ≤ g) (hκ : 0 < κ) {S : Set (ℂ × ℝ)}
    {P : EuclideanSpace ℝ (Fin 3)} (hX : |P 0| ≤ 1 / (5 * g)) (hY : |P 1| ≤ 1 / (10 * g)) :
    plusChartSymm g P ∈ sheetChart g '' (boxBend g κ 1 '' S) ↔
      ((⟨neckCentre g + P 0, P 1⟩ : ℂ), 1 + P 2 / κ) ∈ S := by
  obtain ⟨h0, hhalf, e5, -, e10, -, e3, e6⟩ := bend_consts hg
  have hX3 : |P 0| < 1 / (3 * (g : ℝ)) := by
    rw [e3]
    rw [e5] at hX
    linarith
  have hY6 : |P 1| ≤ 1 / (6 * (g : ℝ)) := by
    rw [e6]
    rw [e10] at hY
    linarith
  constructor
  · rintro ⟨_, ⟨⟨w, ℓ⟩, hS, rfl⟩, hq⟩
    have hP : P ∈ neckImage g := hX3
    have hqs : sheetChart g (boxBend g κ 1 (w, ℓ)) ∈ neckSlab g := by
      rw [hq]
      exact plusChartSymm_mem_neckSlab hg hP
    have hchart : plusChart g (sheetChart g (boxBend g κ 1 (w, ℓ))) = P := by
      rw [hq]
      exact plusChart_plusChartSymm hg (Or.inl hP)
    have hre : w.re - neckCentre g = P 0 := by
      rw [← hchart]
      exact (plusChart_apply_zero_of_mem_neckSlab hg hqs).symm
    have him6 : |w.im| ≤ 1 / (6 * (g : ℝ)) := by
      refine abs_le_of_abs_plusChart_apply_one_le hg hqs ?_
      rw [hchart]
      exact hY6
    have him : w.im = P 1 := by
      rw [← hchart]
      exact (plusChart_apply_one_of_abs_le hg hqs him6).symm
    have h1 : |w.re - neckCentre g| ≤ 1 / (5 * (g : ℝ)) := by
      rw [hre]
      exact hX
    have h2 : |w.im| ≤ 1 / (10 * (g : ℝ)) := by
      rw [him]
      exact hY
    have hlev : κ * (ℓ - 1) = P 2 := by
      have h := plusChart_sheetChart_boxBend (κ := κ) hg h1 h2 ℓ
      rw [hchart] at h
      rw [h]
      rfl
    have hw : (⟨neckCentre g + P 0, P 1⟩ : ℂ) = w := by
      apply Complex.ext
      · show neckCentre g + P 0 = w.re
        linarith
      · exact him.symm
    have hℓ : 1 + P 2 / κ = ℓ := by
      rw [← hlev]
      field_simp
      ring
    rw [hw, hℓ]
    exact hS
  · intro hS
    set w : ℂ := ⟨neckCentre g + P 0, P 1⟩ with hw
    have hre : w.re - neckCentre g = P 0 := by
      show neckCentre g + P 0 - neckCentre g = P 0
      ring
    have him : w.im = P 1 := rfl
    have h1 : |w.re - neckCentre g| ≤ 1 / (5 * (g : ℝ)) := by
      rw [hre]
      exact hX
    have h2 : |w.im| ≤ 1 / (10 * (g : ℝ)) := hY
    have hchart : plusChart g (sheetChart g (boxBend g κ 1 (w, 1 + P 2 / κ))) = P := by
      rw [plusChart_sheetChart_boxBend hg h1 h2, hre, him]
      ext i
      fin_cases i
      · rfl
      · rfl
      · show κ * (1 + P 2 / κ - 1) = P 2
        field_simp
        ring
    have hqs : sheetChart g (boxBend g κ 1 (w, 1 + P 2 / κ)) ∈ neckSlab g := by
      show |w.re - neckCentre g| < 1 / (3 * (g : ℝ))
      rw [hre]
      exact hX3
    exact ⟨_, ⟨_, hS, rfl⟩, (plusChartSymm_plusChart hg (Or.inl hqs)).symm.trans
      (congrArg (plusChartSymm g) hchart)⟩

/-- The coordinates of the inverse cyclic permutation. -/
theorem coordCycle_symm_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    coordCycle.symm p 0 = p 2 := by
  rw [coordCycle_symm_apply]
  rfl

/-- The coordinates of the inverse cyclic permutation. -/
theorem coordCycle_symm_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    coordCycle.symm p 2 = p 1 := by
  rw [coordCycle_symm_apply]
  rfl

/-- **The dictionary of the bend in the chart of the bridge arm.**  A point `p = (Y, W, X)` of
chart space over the straight box, `|Y| ≤ 1/(10g)` and `|X| ≤ 1/(5g)`, lies in the image of the
bend of a set `S` of sheet coordinates exactly when `S` contains the point at the level
`1 + W / κ` over the point `(x₀ + X, Y)` of the plane. -/
theorem bridgeChartSymm_mem_image_boxBend_iff (hg : 2 ≤ g) (hκ : 0 < κ) {S : Set (ℂ × ℝ)}
    {p : EuclideanSpace ℝ (Fin 3)} (hY : |p 0| ≤ 1 / (10 * g)) (hX : |p 2| ≤ 1 / (5 * g)) :
    bridgeChartSymm g p ∈ sheetChart g '' (boxBend g κ 1 '' S) ↔
      ((⟨neckCentre g + p 2, p 0⟩ : ℂ), 1 + p 1 / κ) ∈ S := by
  unfold bridgeChartSymm
  rw [plusChartSymm_mem_image_boxBend_iff hg hκ
    (by rw [coordCycle_symm_apply_zero]; exact hX)
    (by rw [coordCycle_symm_apply_one]; exact hY),
    coordCycle_symm_apply_zero, coordCycle_symm_apply_one, coordCycle_symm_apply_two]

/-- **Only the straight box meets the bridge arm.**  Let `S` be a set of sheet coordinates whose
points over the rectangle `|y| ≤ 1/(10g)`, `|x - x₀| < 1/g` lie over the straight box.  A point
`p = (Y, W, X)` of the chart of the bridge arm with `|Y| ≤ 1/(10g)` in the image of the bend of
`S` has `|X| ≤ 1/(5g)`. -/
theorem abs_le_of_bridgeChartSymm_mem_image {ε : ℝ} (hg : 2 ≤ g) (hε : 0 < ε)
    (hε' : ε ≤ 1 / (3 * g)) {S : Set (ℂ × ℝ)}
    (hS : ∀ q ∈ S, |q.1.im| ≤ 1 / (10 * g) → |q.1.re - neckCentre g| < 1 / g →
      |q.1.re - neckCentre g| ≤ 1 / (5 * g))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall (1 / (9 * g)) (4 + ε))
    (hY : |p 0| ≤ 1 / (10 * g))
    (h : bridgeChartSymm g p ∈ sheetChart g '' (boxBend g κ 1 '' S)) : |p 2| ≤ 1 / (5 * g) := by
  obtain ⟨h0, hhalf, e5, -, e10, -, e3, e6⟩ := bend_consts hg
  obtain ⟨_, ⟨⟨w, ℓ⟩, hwS, rfl⟩, hq⟩ := h
  have harm := isTwistArm_bridge hg hε hε'
  have hcore := harm.mapsTo_symm hp
  have hslab := bridgeCore_subset_bridgeSlab hg ε hcore
  have hchart : bridgeChart g (bridgeChartSymm g p) = p := harm.rightInvOn hp
  rw [← hq] at hslab hchart
  have him : w.im = p 0 := by
    rw [← hchart]
    exact (plusChart_apply_one_of_mem_bridgeSlab hg hslab).symm
  have h1 : |w.re - neckCentre g| ≤ 1 / (5 * (g : ℝ)) := hS _ hwS (by
    show |w.im| ≤ 1 / (10 * (g : ℝ))
    rw [him]
    exact hY) hslab.2
  have hneck : sheetChart g (boxBend g κ 1 (w, ℓ)) ∈ neckSlab g := by
    show |w.re - neckCentre g| < 1 / (3 * (g : ℝ))
    rw [e3]
    rw [e5] at h1
    linarith
  have hre : w.re - neckCentre g = p 2 := by
    rw [← hchart]
    exact (plusChart_apply_zero_of_mem_neckSlab hg hneck).symm
  rw [← hre]
  exact h1

end Surface.StandardModel
