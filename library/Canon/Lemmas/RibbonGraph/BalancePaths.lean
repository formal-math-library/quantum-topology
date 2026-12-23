/-
Homotopy between the path of two blocks that carries the twist of a tensor product of ribbon
diagrams over the square and the path that carries the double braiding followed by the twists
of the two factors.
-/
import Canon.Lemmas.RibbonGraph.BraidPaths

/-!
# The full turn of a tensor product

The twist of a tensor product of two objects of the category of ribbon diagrams over the square
is carried by the full turn of the square, followed on its two halves. This file shows that
this path of two blocks is homotopic to the path along which the two halves cross twice and
then make a full turn each (`RibbonGraphB.Block.fullTurn_tensor_homotopic`); this is the path
behind the compatibility of the twist with the braiding and the tensor product.

The homotopy has three steps.

* `RibbonGraphB.Block.fullTurn_halves_step_midRect`: the two halves are shrunk, away from the
  ends of the time interval, to small squares about their centres.
* `RibbonGraphB.Block.fullTurn_midRect_step_ringPath`: the two small squares are opposite points
  of a circle about the centre of the square. Such pairs (`RibbonGraphB.Block.ringPair`) form
  block configurations whatever their angle on the circle, the radius of the circle and the
  angle by which the squares themselves are turned
  (`RibbonGraphB.Block.isConfig_ringPair_of_le`), so the three functions of time can be
  deformed freely: the pair first goes once round the circle of full radius, at the pace of two
  crossings, and the squares turn afterwards (`RibbonGraphB.Block.ringPath`).
* `RibbonGraphB.Block.ringPath_step_cross_cross_fullTurn`: during each of the six phases of the
  two crossings the two small squares are separated in the same way as the two crossing
  halves, and during the turns they have the same centres and the same angle as the turning
  halves, so the straight homotopy runs through block configurations.

Blocks that are not rectangles are handled as turned blocks (`RibbonGraphB.Block.turned`): a
centre, two scaling factors and an angle, with the criterion
`RibbonGraphB.Block.isConfig_turned_pair` for two of them to form a block configuration.
-/

open Set
open scoped ContDiff

namespace RibbonGraphB

namespace Block

/-! ### Blocks inside blocks -/

/-- Moving all blocks of a block configuration by one block that preserves orientation and maps
the open unit square into itself gives a block configuration. -/
theorem IsConfig.comp_block {ι : Type*} {c : ι → Block} (hc : IsConfig c) {m : Block}
    (hm : 0 < m.det) (hm' : ∀ p ∈ openSquare, m.app p ∈ openSquare) :
    IsConfig fun i => m.comp (c i) := by
  refine ⟨fun i => ?_, fun i p hp => ?_, fun i j hij p hp q hq h => ?_⟩
  · rw [det_comp]
    exact mul_pos hm (hc.1 i)
  · rw [app_comp]
    exact hm' _ (hc.2.1 i p hp)
  · rw [app_comp, app_comp] at h
    exact hc.2.2 i j hij p hp q hq (app_injective hm.ne' h)

/-- Replacing every block of a block configuration by a block inside it gives a block
configuration. -/
theorem IsConfig.comp_inner {ι : Type*} {c : ι → Block} (hc : IsConfig c) {d : ι → Block}
    (hd : ∀ i, 0 < (d i).det) (hd' : ∀ i, ∀ p ∈ openSquare, (d i).app p ∈ openSquare) :
    IsConfig fun i => (c i).comp (d i) := by
  refine ⟨fun i => ?_, fun i p hp => ?_, fun i j hij p hp q hq h => ?_⟩
  · rw [det_comp]
    exact mul_pos (hc.1 i) (hd i)
  · rw [app_comp]
    exact hc.2.1 i _ (hd' i p hp)
  · rw [app_comp, app_comp] at h
    exact hc.2.2 i j hij _ (hd' i p hp) _ (hd' j q hq) h

/-! ### Turned blocks -/

/-- The block with centre `z` whose linear part is the rotation by the angle `ψ` followed by
the scaling by `p` in the first coordinate and by `q` in the second. -/
noncomputable def turned (z : ℝ × ℝ) (p q ψ : ℝ) : Block :=
  ((z.1 - p * (Real.cos ψ - Real.sin ψ) / 2, z.2 - q * (Real.sin ψ + Real.cos ψ) / 2),
    (p * Real.cos ψ, q * Real.sin ψ), (-(p * Real.sin ψ), q * Real.cos ψ))

/-- The determinant of a turned block is the product of its two scaling factors. -/
theorem det_turned (z : ℝ × ℝ) (p q ψ : ℝ) : (turned z p q ψ).det = p * q := by
  simp only [det, turned]
  linear_combination p * q * Real.cos_sq_add_sin_sq ψ

/-- The first coordinate of the image of a point under a turned block. -/
theorem app_turned_fst (z : ℝ × ℝ) (p q ψ : ℝ) (x : ℝ × ℝ) :
    ((turned z p q ψ).app x).1 =
      z.1 + p * ((x.1 - 1 / 2) * Real.cos ψ - (x.2 - 1 / 2) * Real.sin ψ) := by
  simp only [app_fst, turned]
  ring

/-- The second coordinate of the image of a point under a turned block. -/
theorem app_turned_snd (z : ℝ × ℝ) (p q ψ : ℝ) (x : ℝ × ℝ) :
    ((turned z p q ψ).app x).2 =
      z.2 + q * ((x.1 - 1 / 2) * Real.sin ψ + (x.2 - 1 / 2) * Real.cos ψ) := by
  simp only [app_snd, turned]
  ring

/-- The sum of the absolute values of the cosine and the sine of an angle is at least `1`. -/
theorem one_le_abs_cos_add_abs_sin (ψ : ℝ) : 1 ≤ |Real.cos ψ| + |Real.sin ψ| := by
  have h := Real.cos_sq_add_sin_sq ψ
  rw [← sq_abs (Real.cos ψ), ← sq_abs (Real.sin ψ)] at h
  nlinarith [abs_nonneg (Real.cos ψ), abs_nonneg (Real.sin ψ)]

/-- The sum of the absolute values of the cosine and the sine of an angle is at most `2`. -/
theorem abs_cos_add_abs_sin_le (ψ : ℝ) : |Real.cos ψ| + |Real.sin ψ| ≤ 2 := by
  linarith [Real.abs_cos_le_one ψ, Real.abs_sin_le_one ψ]

/-- A combination `a * k - b * l` with `|a|, |b| < 1 / 2` is less than `(|k| + |l|) / 2` in
absolute value, as soon as `|k| + |l|` is positive. -/
theorem abs_mul_sub_mul_lt {a b k l : ℝ} (ha : |a| < 1 / 2) (hb : |b| < 1 / 2)
    (hkl : 0 < |k| + |l|) : |a * k - b * l| < (|k| + |l|) / 2 := by
  have h1 : |a * k - b * l| ≤ |a| * |k| + |b| * |l| := by
    calc |a * k - b * l| ≤ |a * k| + |b * l| := abs_sub _ _
      _ = |a| * |k| + |b| * |l| := by rw [abs_mul, abs_mul]
  rcases (abs_nonneg k).eq_or_lt with hk | hk
  · have hl : 0 < |l| := by linarith
    nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg k), mul_pos (sub_pos.2 hb) hl]
  · nlinarith [mul_pos (sub_pos.2 ha) hk, mul_nonneg (sub_nonneg.2 hb.le) (abs_nonneg l)]

/-- A point of the open unit square is mapped by a turned block with positive scaling factors
into the open axis-parallel box about the centre `z` with half-sides
`p * (|cos ψ| + |sin ψ|) / 2` and `q * (|cos ψ| + |sin ψ|) / 2`. -/
theorem abs_app_turned_sub_lt {z : ℝ × ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (ψ : ℝ)
    {x : ℝ × ℝ} (hx : x ∈ openSquare) :
    |((turned z p q ψ).app x).1 - z.1| < p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ∧
      |((turned z p q ψ).app x).2 - z.2| < q * (|Real.cos ψ| + |Real.sin ψ|) / 2 := by
  simp only [openSquare, mem_prod, mem_Ioo] at hx
  obtain ⟨⟨x1, x2⟩, x3, x4⟩ := hx
  have ha : |x.1 - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hb : |x.2 - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hT : 0 < |Real.cos ψ| + |Real.sin ψ| := by linarith [one_le_abs_cos_add_abs_sin ψ]
  have hT' : 0 < |Real.sin ψ| + |Real.cos ψ| := by linarith
  have h1 := abs_mul_sub_mul_lt (k := Real.cos ψ) (l := Real.sin ψ) ha hb hT
  have h2 := abs_mul_sub_mul_lt (a := x.1 - 1 / 2) (b := -(x.2 - 1 / 2)) (k := Real.sin ψ)
    (l := Real.cos ψ) ha (by rwa [abs_neg]) hT'
  refine ⟨?_, ?_⟩
  · rw [app_turned_fst, add_sub_cancel_left, abs_mul, abs_of_pos hp]
    calc p * |(x.1 - 1 / 2) * Real.cos ψ - (x.2 - 1 / 2) * Real.sin ψ|
        < p * ((|Real.cos ψ| + |Real.sin ψ|) / 2) := mul_lt_mul_of_pos_left h1 hp
      _ = p * (|Real.cos ψ| + |Real.sin ψ|) / 2 := by ring
  · rw [app_turned_snd, add_sub_cancel_left, abs_mul, abs_of_pos hq]
    have e : (x.1 - 1 / 2) * Real.sin ψ + (x.2 - 1 / 2) * Real.cos ψ =
        (x.1 - 1 / 2) * Real.sin ψ - -(x.2 - 1 / 2) * Real.cos ψ := by ring
    rw [e]
    calc q * |(x.1 - 1 / 2) * Real.sin ψ - -(x.2 - 1 / 2) * Real.cos ψ|
        < q * ((|Real.sin ψ| + |Real.cos ψ|) / 2) := mul_lt_mul_of_pos_left h2 hq
      _ = q * (|Real.cos ψ| + |Real.sin ψ|) / 2 := by ring

/-- Two turned blocks with positive scaling factors form a block configuration as soon as
their boxes lie in the unit square and are separated in one of the two coordinates. -/
theorem isConfig_turned_pair {z z' : ℝ × ℝ} {p q p' q' ψ ψ' : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp' : 0 < p') (hq' : 0 < q')
    (h1 : p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ min z.1 (1 - z.1))
    (h2 : q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ min z.2 (1 - z.2))
    (h1' : p' * (|Real.cos ψ'| + |Real.sin ψ'|) / 2 ≤ min z'.1 (1 - z'.1))
    (h2' : q' * (|Real.cos ψ'| + |Real.sin ψ'|) / 2 ≤ min z'.2 (1 - z'.2))
    (hs : p * (|Real.cos ψ| + |Real.sin ψ|) / 2 + p' * (|Real.cos ψ'| + |Real.sin ψ'|) / 2 ≤
        |z.1 - z'.1| ∨
      q * (|Real.cos ψ| + |Real.sin ψ|) / 2 + q' * (|Real.cos ψ'| + |Real.sin ψ'|) / 2 ≤
        |z.2 - z'.2|) :
    IsConfig ![turned z p q ψ, turned z' p' q' ψ'] := by
  have hin : ∀ {w : ℝ × ℝ} {a b θ : ℝ}, 0 < a → 0 < b →
      a * (|Real.cos θ| + |Real.sin θ|) / 2 ≤ min w.1 (1 - w.1) →
      b * (|Real.cos θ| + |Real.sin θ|) / 2 ≤ min w.2 (1 - w.2) →
      ∀ x ∈ openSquare, (turned w a b θ).app x ∈ openSquare := by
    intro w a b θ ha hb k1 k2 x hx
    obtain ⟨e1, e2⟩ := abs_app_turned_sub_lt (z := w) ha hb θ hx
    rw [abs_lt] at e1 e2
    have m1 := min_le_left w.1 (1 - w.1)
    have m2 := min_le_right w.1 (1 - w.1)
    have m3 := min_le_left w.2 (1 - w.2)
    have m4 := min_le_right w.2 (1 - w.2)
    simp only [openSquare, mem_prod, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hne : ∀ x ∈ openSquare, ∀ y ∈ openSquare,
      (turned z p q ψ).app x ≠ (turned z' p' q' ψ').app y := by
    intro x hx y hy h
    obtain ⟨e1, e2⟩ := abs_app_turned_sub_lt (z := z) hp hq ψ hx
    obtain ⟨f1, f2⟩ := abs_app_turned_sub_lt (z := z') hp' hq' ψ' hy
    rw [h] at e1 e2
    rcases hs with hs | hs
    · have : |z.1 - z'.1| ≤ |((turned z' p' q' ψ').app y).1 - z.1| +
          |((turned z' p' q' ψ').app y).1 - z'.1| := by
        have := abs_sub_le z.1 ((turned z' p' q' ψ').app y).1 z'.1
        rwa [abs_sub_comm z.1 ((turned z' p' q' ψ').app y).1] at this
      linarith
    · have : |z.2 - z'.2| ≤ |((turned z' p' q' ψ').app y).2 - z.2| +
          |((turned z' p' q' ψ').app y).2 - z'.2| := by
        have := abs_sub_le z.2 ((turned z' p' q' ψ').app y).2 z'.2
        rwa [abs_sub_comm z.2 ((turned z' p' q' ψ').app y).2] at this
      linarith
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · show 0 < (turned z p q ψ).det
      rw [det_turned]
      exact mul_pos hp hq
    · show 0 < (turned z' p' q' ψ').det
      rw [det_turned]
      exact mul_pos hp' hq'
  · fin_cases i
    · exact hin hp hq h1 h2
    · exact hin hp' hq' h1' h2'
  · fin_cases i <;> fin_cases j <;> simp at hij
    · exact hne
    · exact fun x hx y hy h => hne y hy x hx h.symm

/-- A turned block depends smoothly on its centre, its scaling factors and its angle. -/
theorem contDiff_turned {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z₁ z₂ p q ψ : E → ℝ}
    (hz₁ : ContDiff ℝ ∞ z₁) (hz₂ : ContDiff ℝ ∞ z₂) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ fun x => turned (z₁ x, z₂ x) (p x) (q x) (ψ x) := by
  have hcos := Real.contDiff_cos.comp hψ
  have hsin := Real.contDiff_sin.comp hψ
  unfold turned
  exact ((hz₁.sub ((hp.mul (hcos.sub hsin)).div_const 2)).prodMk
    (hz₂.sub ((hq.mul (hsin.add hcos)).div_const 2))).prodMk
      (((hp.mul hcos).prodMk (hq.mul hsin)).prodMk ((hp.mul hsin).neg.prodMk (hq.mul hcos)))

/-- A turned block whose angle has cosine `1` and sine `0` is a rectangular block. -/
theorem turned_eq_rect (z : ℝ × ℝ) (p q : ℝ) {ψ : ℝ} (hc : Real.cos ψ = 1)
    (hs : Real.sin ψ = 0) : turned z p q ψ = rect (z.1 - p / 2) p (z.2 - q / 2) q := by
  simp only [turned, rect, hc, hs]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;> simp

/-- Convex combinations of two turned blocks with the same centre and the same angle are
turned blocks. -/
theorem turned_combo (u : ℝ) (z : ℝ × ℝ) (p q p' q' ψ : ℝ) :
    (1 - u) • turned z p q ψ + u • turned z p' q' ψ =
      turned z ((1 - u) * p + u * p') ((1 - u) * q + u * q') ψ := by
  simp only [turned]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
    simp <;> ring

/-- The scaled and rotated square, squeezed into the half `y < 1 / 2`, is a turned block. -/
theorem lHalf_comp_spin (c φ : ℝ) :
    lHalf.comp (spin c φ) = turned (1 / 2, 1 / 4) c (c / 2) φ := by
  simp only [Block.comp, lHalf, spin, turned, app_rect, lin_rect]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;> simp <;> ring

/-- The scaled and rotated square, squeezed into the half `y > 1 / 2`, is a turned block. -/
theorem rHalf_comp_spin (c φ : ℝ) :
    rHalf.comp (spin c φ) = turned (1 / 2, 3 / 4) c (c / 2) φ := by
  simp only [Block.comp, rHalf, spin, turned, app_rect, lin_rect]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;> simp <;> ring

/-! ### Two blocks on a circle about the centre of the square -/

/-- Two turned blocks of the same shape, centred at the points `(1 / 2, 1 / 4)` and
`(1 / 2, 3 / 4)`, form a block configuration as soon as their boxes fit into the two halves of
the square. -/
theorem isConfig_turned_halves {p q ψ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h1 : p * (|Real.cos ψ| + |Real.sin ψ|) ≤ 1)
    (h2 : q * (|Real.cos ψ| + |Real.sin ψ|) ≤ 1 / 2) :
    IsConfig ![turned (1 / 2, 1 / 4) p q ψ, turned (1 / 2, 3 / 4) p q ψ] := by
  refine isConfig_turned_pair hp hq hp hq (le_min ?_ ?_) (le_min ?_ ?_) (le_min ?_ ?_)
    (le_min ?_ ?_) (Or.inr ?_)
  · show p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 / 2
    linarith
  · show p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 - 1 / 2
    linarith
  · show q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 / 4
    linarith
  · show q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 - 1 / 4
    linarith
  · show p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 / 2
    linarith
  · show p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 - 1 / 2
    linarith
  · show q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 3 / 4
    linarith
  · show q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 - 3 / 4
    linarith
  · show q * (|Real.cos ψ| + |Real.sin ψ|) / 2 + q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤
      |(1 / 4 : ℝ) - 3 / 4|
    have e : |(1 / 4 : ℝ) - 3 / 4| = 1 / 2 := by norm_num [abs_of_neg]
    rw [e]
    linarith

/-- The pair of turned blocks of the same shape whose centres are the two opposite points, at
the angle `α`, of the circle of radius `r / 4` about the centre of the square. At the angle `0`
the first block is centred in the half `y < 1 / 2` and the second in the half `y > 1 / 2`. -/
noncomputable def ringPair (r α p q ψ : ℝ) : Fin 2 → Block :=
  ![turned (1 / 2 + r * Real.sin α / 4, 1 / 2 - r * Real.cos α / 4) p q ψ,
    turned (1 / 2 - r * Real.sin α / 4, 1 / 2 + r * Real.cos α / 4) p q ψ]

/-- Two opposite turned blocks on a circle of radius between `1 / 8` and `1 / 4` with scaling
factors at most `1 / 16` form a block configuration. -/
theorem isConfig_ringPair_of_le {r p q : ℝ} (hr : 1 / 2 ≤ r) (hr' : r ≤ 1) (hp : 0 < p)
    (hp' : p ≤ 1 / 16) (hq : 0 < q) (hq' : q ≤ 1 / 16) (α ψ : ℝ) :
    IsConfig (ringPair r α p q ψ) := by
  have hT := abs_cos_add_abs_sin_le ψ
  have hT0 : 0 ≤ |Real.cos ψ| + |Real.sin ψ| := by positivity
  have hpT : p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 / 16 := by nlinarith
  have hqT : q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 / 16 := by nlinarith
  have hs := abs_le.1 (Real.abs_sin_le_one α)
  have hc := abs_le.1 (Real.abs_cos_le_one α)
  have hrs : |r * Real.sin α| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < r)]
    nlinarith [Real.abs_sin_le_one α, abs_nonneg (Real.sin α)]
  have hrc : |r * Real.cos α| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < r)]
    nlinarith [Real.abs_cos_le_one α, abs_nonneg (Real.cos α)]
  rw [abs_le] at hrs hrc
  refine isConfig_turned_pair hp hq hp hq (le_min ?_ ?_) (le_min ?_ ?_) (le_min ?_ ?_)
    (le_min ?_ ?_) ?_
  · show p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 / 2 + r * Real.sin α / 4
    linarith
  · show p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 - (1 / 2 + r * Real.sin α / 4)
    linarith
  · show q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 / 2 - r * Real.cos α / 4
    linarith
  · show q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 - (1 / 2 - r * Real.cos α / 4)
    linarith
  · show p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 / 2 - r * Real.sin α / 4
    linarith
  · show p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 - (1 / 2 - r * Real.sin α / 4)
    linarith
  · show q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 / 2 + r * Real.cos α / 4
    linarith
  · show q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤ 1 - (1 / 2 + r * Real.cos α / 4)
    linarith
  · show p * (|Real.cos ψ| + |Real.sin ψ|) / 2 + p * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤
        |1 / 2 + r * Real.sin α / 4 - (1 / 2 - r * Real.sin α / 4)| ∨
      q * (|Real.cos ψ| + |Real.sin ψ|) / 2 + q * (|Real.cos ψ| + |Real.sin ψ|) / 2 ≤
        |1 / 2 - r * Real.cos α / 4 - (1 / 2 + r * Real.cos α / 4)|
    have e1 : |1 / 2 + r * Real.sin α / 4 - (1 / 2 - r * Real.sin α / 4)| =
        r * |Real.sin α| / 2 := by
      have : 1 / 2 + r * Real.sin α / 4 - (1 / 2 - r * Real.sin α / 4) =
          r * Real.sin α / 2 := by ring
      rw [this, abs_div, abs_mul, abs_of_pos (by linarith : 0 < r), abs_two]
    have e2 : |1 / 2 - r * Real.cos α / 4 - (1 / 2 + r * Real.cos α / 4)| =
        r * |Real.cos α| / 2 := by
      have : 1 / 2 - r * Real.cos α / 4 - (1 / 2 + r * Real.cos α / 4) =
          -(r * Real.cos α / 2) := by ring
      rw [this, abs_neg, abs_div, abs_mul, abs_of_pos (by linarith : 0 < r), abs_two]
    rw [e1, e2]
    have h := Real.cos_sq_add_sin_sq α
    rw [← sq_abs (Real.cos α), ← sq_abs (Real.sin α)] at h
    rcases le_or_gt (1 / 2) |Real.sin α| with k | k
    · left
      nlinarith
    · right
      have k' : 1 / 2 ≤ |Real.cos α| := by
        by_contra hk
        rw [not_le] at hk
        nlinarith [abs_nonneg (Real.cos α), abs_nonneg (Real.sin α)]
      nlinarith

/-- At an angle with cosine `1` and sine `0`, the two opposite blocks on the circle of radius
`1 / 4` are centred in the two halves of the square. -/
theorem ringPair_of_cos_eq_one {α : ℝ} (hc : Real.cos α = 1) (hs : Real.sin α = 0)
    (p q ψ : ℝ) :
    ringPair 1 α p q ψ = ![turned (1 / 2, 1 / 4) p q ψ, turned (1 / 2, 3 / 4) p q ψ] := by
  rw [ringPair, hc, hs]
  norm_num

/-- The cosine of an angle of absolute value at most `π / 3` is at least `1 / 2`. -/
theorem half_le_cos_of_abs_le {x : ℝ} (h : |x| ≤ Real.pi / 3) : 1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos]) h

/-! ### The time functions of the homotopy -/

/-- The scaling factor of the full turn at the time `t`. -/
noncomputable def turnScale (t : ℝ) : ℝ :=
  1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2

/-- The angle of the full turn at the time `t`. -/
noncomputable def turnAngle (t : ℝ) : ℝ :=
  2 * Real.pi * smoothStep (4 / 9) (5 / 9) t

/-- The full turn is the square scaled by `turnScale` and rotated by `turnAngle`. -/
theorem fullTurn_eq_spin (t : ℝ) : fullTurn t = spin (turnScale t) (turnAngle t) := rfl

/-- The scaling factor of the full turn is smooth. -/
theorem contDiff_turnScale : ContDiff ℝ ∞ turnScale :=
  contDiff_const.sub (((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).div_const 2)

/-- The angle of the full turn is smooth. -/
theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle :=
  contDiff_const.mul (contDiff_smoothStep _ _)

/-- The full turn does not scale up to the time `1 / 9`. -/
theorem turnScale_of_le {t : ℝ} (ht : t ≤ 1 / 9) : turnScale t = 1 := by
  have e1 : smoothStep (1 / 9) (2 / 9) t = 0 := smoothStep_of_le (by norm_num) ht
  have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) (by linarith)
  rw [turnScale, e1, e3]
  norm_num

/-- The full turn does not scale from the time `8 / 9` on. -/
theorem turnScale_of_ge {t : ℝ} (ht : 8 / 9 ≤ t) : turnScale t = 1 := by
  have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) (by linarith)
  have e3 : smoothStep (7 / 9) (8 / 9) t = 1 := smoothStep_of_ge (by norm_num) ht
  rw [turnScale, e1, e3]
  norm_num

/-- The full turn scales by `1 / 2` between the times `2 / 9` and `7 / 9`. -/
theorem turnScale_of_mem {t : ℝ} (h1 : 2 / 9 ≤ t) (h2 : t ≤ 7 / 9) : turnScale t = 1 / 2 := by
  have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) h1
  have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) h2
  rw [turnScale, e1, e3]
  norm_num

/-- The scaling factor of the full turn lies between `1 / 2` and `1`. -/
theorem turnScale_mem (t : ℝ) : turnScale t ∈ Icc (1 / 2 : ℝ) 1 := by
  have a1 := smoothStep_le_one (1 / 9) (2 / 9) t
  have a2 := smoothStep_nonneg (1 / 9) (2 / 9) t
  have a3 := smoothStep_nonneg (7 / 9) (8 / 9) t
  refine ⟨by unfold turnScale; linarith, ?_⟩
  rcases le_total t (7 / 9) with ht | ht
  · have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) ht
    rw [turnScale, e3]
    linarith
  · have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) (by linarith)
    have a4 := smoothStep_le_one (7 / 9) (8 / 9) t
    rw [turnScale, e1]
    linarith

/-- The full turn has not turned up to the time `4 / 9`. -/
theorem turnAngle_of_le {t : ℝ} (ht : t ≤ 4 / 9) : turnAngle t = 0 := by
  rw [turnAngle, smoothStep_of_le (by norm_num) ht, mul_zero]

/-- The full turn has turned once from the time `5 / 9` on. -/
theorem turnAngle_of_ge {t : ℝ} (ht : 5 / 9 ≤ t) : turnAngle t = 2 * Real.pi := by
  rw [turnAngle, smoothStep_of_ge (by norm_num) ht, mul_one]

/-- The cut-off of the shrinking of the two blocks: `0` up to the time `1 / 54` and from the
time `107 / 108` on, and `1` between the times `1 / 27` and `53 / 54`. -/
noncomputable def shrinkCut (t : ℝ) : ℝ :=
  smoothStep (1 / 54) (1 / 27) t * (1 - smoothStep (53 / 54) (107 / 108) t)

/-- The cut-off of the shrinking is smooth. -/
theorem contDiff_shrinkCut : ContDiff ℝ ∞ shrinkCut :=
  (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))

/-- The cut-off of the shrinking takes its values between `0` and `1`. -/
theorem shrinkCut_mem (t : ℝ) : shrinkCut t ∈ Icc (0 : ℝ) 1 := by
  have a1 := smoothStep_nonneg (1 / 54) (1 / 27) t
  have a2 := smoothStep_le_one (1 / 54) (1 / 27) t
  have a3 := smoothStep_nonneg (53 / 54) (107 / 108) t
  have a4 := smoothStep_le_one (53 / 54) (107 / 108) t
  refine ⟨mul_nonneg a1 (by linarith), ?_⟩
  calc shrinkCut t ≤ 1 * 1 := mul_le_mul a2 (by linarith) (by linarith) (by norm_num)
    _ = 1 := by norm_num

/-- The cut-off of the shrinking vanishes up to the time `1 / 54`. -/
theorem shrinkCut_of_le {t : ℝ} (ht : t ≤ 1 / 54) : shrinkCut t = 0 := by
  rw [shrinkCut, smoothStep_of_le (by norm_num) ht, zero_mul]

/-- The cut-off of the shrinking vanishes from the time `107 / 108` on. -/
theorem shrinkCut_of_ge {t : ℝ} (ht : 107 / 108 ≤ t) : shrinkCut t = 0 := by
  have e : smoothStep (53 / 54) (107 / 108) t = 1 := smoothStep_of_ge (by norm_num) ht
  rw [shrinkCut, e, sub_self, mul_zero]

/-- The cut-off of the shrinking is `1` between the times `1 / 27` and `53 / 54`. -/
theorem shrinkCut_of_mem {t : ℝ} (h1 : 1 / 27 ≤ t) (h2 : t ≤ 53 / 54) : shrinkCut t = 1 := by
  have e1 : smoothStep (1 / 54) (1 / 27) t = 1 := smoothStep_of_ge (by norm_num) h1
  have e2 : smoothStep (53 / 54) (107 / 108) t = 0 := smoothStep_of_le (by norm_num) h2
  rw [shrinkCut, e1, e2]
  norm_num

/-- The number of quarter turns made at the time `t` by a block on its way through a crossing:
one between the times `1 / 9` and `2 / 9`, two between the times `4 / 9` and `5 / 9`, and one
between the times `7 / 9` and `8 / 9`. -/
noncomputable def quarterTurns (t : ℝ) : ℝ :=
  smoothStep (1 / 9) (2 / 9) t + 2 * smoothStep (4 / 9) (5 / 9) t + smoothStep (7 / 9) (8 / 9) t

/-- The number of quarter turns is smooth. -/
theorem contDiff_quarterTurns : ContDiff ℝ ∞ quarterTurns :=
  ((contDiff_smoothStep _ _).add (contDiff_const.mul (contDiff_smoothStep _ _))).add
    (contDiff_smoothStep _ _)

/-- No quarter turn is made up to the time `1 / 9`. -/
theorem quarterTurns_of_le {t : ℝ} (ht : t ≤ 1 / 9) : quarterTurns t = 0 := by
  have e1 : smoothStep (1 / 9) (2 / 9) t = 0 := smoothStep_of_le (by norm_num) ht
  have e2 : smoothStep (4 / 9) (5 / 9) t = 0 := smoothStep_of_le (by norm_num) (by linarith)
  have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) (by linarith)
  rw [quarterTurns, e1, e2, e3]
  norm_num

/-- Four quarter turns are made from the time `8 / 9` on. -/
theorem quarterTurns_of_ge {t : ℝ} (ht : 8 / 9 ≤ t) : quarterTurns t = 4 := by
  have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) (by linarith)
  have e2 : smoothStep (4 / 9) (5 / 9) t = 1 := smoothStep_of_ge (by norm_num) (by linarith)
  have e3 : smoothStep (7 / 9) (8 / 9) t = 1 := smoothStep_of_ge (by norm_num) ht
  rw [quarterTurns, e1, e2, e3]
  norm_num

/-- At most one quarter turn is made up to the time `4 / 9`. -/
theorem quarterTurns_mem_of_le {t : ℝ} (ht : t ≤ 4 / 9) : quarterTurns t ∈ Icc (0 : ℝ) 1 := by
  have a1 := smoothStep_nonneg (1 / 9) (2 / 9) t
  have a2 := smoothStep_le_one (1 / 9) (2 / 9) t
  have e2 : smoothStep (4 / 9) (5 / 9) t = 0 := smoothStep_of_le (by norm_num) ht
  have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) (by linarith)
  rw [quarterTurns, e2, e3]
  constructor <;> linarith

/-- Between one and three quarter turns are made between the times `2 / 9` and `7 / 9`. -/
theorem quarterTurns_mem {t : ℝ} (h1 : 2 / 9 ≤ t) (h2 : t ≤ 7 / 9) :
    quarterTurns t ∈ Icc (1 : ℝ) 3 := by
  have a1 := smoothStep_nonneg (4 / 9) (5 / 9) t
  have a2 := smoothStep_le_one (4 / 9) (5 / 9) t
  have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) h1
  have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) h2
  rw [quarterTurns, e1, e3]
  constructor <;> linarith

/-- At least three quarter turns are made from the time `5 / 9` on. -/
theorem quarterTurns_mem_of_ge {t : ℝ} (ht : 5 / 9 ≤ t) : quarterTurns t ∈ Icc (3 : ℝ) 4 := by
  have a1 := smoothStep_nonneg (7 / 9) (8 / 9) t
  have a2 := smoothStep_le_one (7 / 9) (8 / 9) t
  have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) (by linarith)
  have e2 : smoothStep (4 / 9) (5 / 9) t = 1 := smoothStep_of_ge (by norm_num) ht
  rw [quarterTurns, e1, e2]
  constructor <;> linarith

/-- The angle at which two blocks stand on their circle at the time `t` when they cross twice
during the first three quarters of the time interval: a half turn up to the time `1 / 2`, and
another half turn between the times `1 / 2` and `3 / 4`. -/
noncomputable def crossAngle (t : ℝ) : ℝ :=
  Real.pi / 4 * (quarterTurns (2 * t) + quarterTurns (4 * t - 2))

/-- The angle of the two crossings is smooth. -/
theorem contDiff_crossAngle : ContDiff ℝ ∞ crossAngle :=
  contDiff_const.mul ((contDiff_quarterTurns.comp (contDiff_const.mul contDiff_id)).add
    (contDiff_quarterTurns.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The angle of the two crossings is `0` up to the time `1 / 18`. -/
theorem crossAngle_of_le {t : ℝ} (ht : t ≤ 1 / 18) : crossAngle t = 0 := by
  rw [crossAngle, quarterTurns_of_le (by linarith), quarterTurns_of_le (by linarith)]
  norm_num

/-- The angle of the two crossings is a full turn from the time `3 / 4` on. -/
theorem crossAngle_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : crossAngle t = 2 * Real.pi := by
  rw [crossAngle, quarterTurns_of_ge (by linarith), quarterTurns_of_ge (by linarith)]
  ring

/-- Up to the time `1 / 6` the two blocks stand within `π / 4` of the angle `0`, so the cosine
of their angle is at least `1 / 2`. -/
theorem half_le_cos_crossAngle_of_le {t : ℝ} (ht : t ≤ 1 / 6) :
    1 / 2 ≤ Real.cos (crossAngle t) := by
  obtain ⟨a1, a2⟩ := quarterTurns_mem_of_le (by linarith : 2 * t ≤ 4 / 9)
  apply half_le_cos_of_abs_le
  rw [crossAngle, quarterTurns_of_le (by linarith : 4 * t - 2 ≤ 1 / 9), abs_le]
  constructor <;> nlinarith [Real.pi_pos]

/-- Between the times `1 / 6` and `1 / 3` the two blocks stand within `π / 4` of the angle
`π / 2`, so the sine of their angle is at least `1 / 2`. -/
theorem half_le_sin_crossAngle {t : ℝ} (h1 : 1 / 6 ≤ t) (h2 : t ≤ 1 / 3) :
    1 / 2 ≤ Real.sin (crossAngle t) := by
  obtain ⟨a1, a2⟩ := quarterTurns_mem (by linarith : 2 / 9 ≤ 2 * t) (by linarith : 2 * t ≤ 7 / 9)
  rw [← Real.cos_pi_div_two_sub]
  apply half_le_cos_of_abs_le
  rw [crossAngle, quarterTurns_of_le (by linarith : 4 * t - 2 ≤ 1 / 9), abs_le]
  constructor <;> nlinarith [Real.pi_pos]

/-- Between the times `1 / 3` and `7 / 12` the two blocks stand within `π / 4` of the angle
`π`, so the cosine of their angle is at most `-1 / 2`. -/
theorem cos_crossAngle_le {t : ℝ} (h1 : 1 / 3 ≤ t) (h2 : t ≤ 7 / 12) :
    Real.cos (crossAngle t) ≤ -(1 / 2) := by
  obtain ⟨a1, a2⟩ := quarterTurns_mem_of_ge (by linarith : 5 / 9 ≤ 2 * t)
  obtain ⟨a3, a4⟩ := quarterTurns_mem_of_le (by linarith : 4 * t - 2 ≤ 4 / 9)
  have h : 1 / 2 ≤ Real.cos (crossAngle t - Real.pi) := by
    apply half_le_cos_of_abs_le
    rw [crossAngle, abs_le]
    constructor <;> nlinarith [Real.pi_pos]
  rw [Real.cos_sub_pi] at h
  linarith

/-- Between the times `7 / 12` and `2 / 3` the two blocks stand within `π / 4` of the angle
`3 * π / 2`, so the sine of their angle is at most `-1 / 2`. -/
theorem sin_crossAngle_le {t : ℝ} (h1 : 7 / 12 ≤ t) (h2 : t ≤ 2 / 3) :
    Real.sin (crossAngle t) ≤ -(1 / 2) := by
  obtain ⟨a3, a4⟩ := quarterTurns_mem (by linarith : 2 / 9 ≤ 4 * t - 2)
    (by linarith : 4 * t - 2 ≤ 7 / 9)
  have h : 1 / 2 ≤ Real.cos (crossAngle t - Real.pi - Real.pi / 2) := by
    apply half_le_cos_of_abs_le
    rw [crossAngle, quarterTurns_of_ge (by linarith : 8 / 9 ≤ 2 * t), abs_le]
    constructor <;> nlinarith [Real.pi_pos]
  rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi] at h
  linarith

/-- From the time `2 / 3` on the two blocks stand within `π / 4` of the angle `2 * π`, so the
cosine of their angle is at least `1 / 2`. -/
theorem half_le_cos_crossAngle_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) :
    1 / 2 ≤ Real.cos (crossAngle t) := by
  obtain ⟨a3, a4⟩ := quarterTurns_mem_of_ge (by linarith : 5 / 9 ≤ 4 * t - 2)
  rw [← Real.cos_sub_two_pi]
  apply half_le_cos_of_abs_le
  rw [crossAngle, quarterTurns_of_ge (by linarith : 8 / 9 ≤ 2 * t), abs_le]
  constructor <;> nlinarith [Real.pi_pos]

/-! ### Shrinking the two halves of the turning square -/

/-- The centred rectangle of width `1 - 15 * l / 16` and height `1 - 7 * l / 8` in the square:
the whole square for `l = 0`, and for `l = 1` a rectangle that either half of the square
squeezes to a square of side `1 / 16`. -/
noncomputable def midRect (l : ℝ) : Block :=
  rect (l * (15 / 32)) (1 - l * (15 / 16)) (l * (7 / 16)) (1 - l * (7 / 8))

/-- The centred rectangle for `l = 0` is the whole square. -/
theorem midRect_zero : midRect 0 = one := by
  simp [midRect, one_eq_rect]

/-- The centred rectangles for `l` between `0` and `1` are rectangles. -/
theorem isRect_midRect {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) : IsRect (midRect l) :=
  isRect_rect (by linarith [hl.2]) (by linarith [hl.2]) (by linarith [hl.1])
    (by linarith [hl.1]) (by linarith [hl.1]) (by linarith [hl.1])

/-- The centred rectangle depends smoothly on its parameter. -/
theorem contDiff_midRect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : E → ℝ}
    (hl : ContDiff ℝ ∞ l) : ContDiff ℝ ∞ fun x => midRect (l x) := by
  unfold midRect rect
  exact ((hl.mul contDiff_const).prodMk (hl.mul contDiff_const)).prodMk
    (((contDiff_const.sub (hl.mul contDiff_const)).prodMk contDiff_const).prodMk
      (contDiff_const.prodMk (contDiff_const.sub (hl.mul contDiff_const))))

/-- A centred rectangle inside the half `y < 1 / 2` of the scaled and rotated square is a
turned block, if the square is not rotated or the rectangle is squeezed to a square. -/
theorem spin_comp_lHalf_comp_midRect (c φ l : ℝ) (h : Real.sin φ * (1 - l) = 0) :
    ((spin c φ).comp lHalf).comp (midRect l) =
      turned (1 / 2 + c * Real.sin φ / 4, 1 / 2 - c * Real.cos φ / 4) (c * (1 - l * (15 / 16)))
        (c * (1 - l * (7 / 8)) / 2) φ := by
  rw [comp_assoc, lHalf, midRect, comp_rect]
  simp only [Block.comp, spin, turned, rect, app, lin]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  all_goals simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination (-c / 4) * h
  · linear_combination (-c / 4) * h
  · ring
  · linear_combination (c / 2) * h
  · linear_combination (c / 2) * h
  · ring

/-- A centred rectangle inside the half `y > 1 / 2` of the scaled and rotated square is a
turned block, if the square is not rotated or the rectangle is squeezed to a square. -/
theorem spin_comp_rHalf_comp_midRect (c φ l : ℝ) (h : Real.sin φ * (1 - l) = 0) :
    ((spin c φ).comp rHalf).comp (midRect l) =
      turned (1 / 2 - c * Real.sin φ / 4, 1 / 2 + c * Real.cos φ / 4) (c * (1 - l * (15 / 16)))
        (c * (1 - l * (7 / 8)) / 2) φ := by
  rw [comp_assoc, rHalf, midRect, comp_rect]
  simp only [Block.comp, spin, turned, rect, app, lin]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  all_goals simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination (-c / 4) * h
  · linear_combination (-c / 4) * h
  · ring
  · linear_combination (c / 2) * h
  · linear_combination (c / 2) * h
  · ring

/-- The centred rectangles inside the two halves of the scaled and rotated square are two
opposite turned blocks on a circle, if the square is not rotated or the rectangles are squeezed
to squares. -/
theorem spin_comp_halves_comp_midRect (c φ l : ℝ) (h : Real.sin φ * (1 - l) = 0) :
    (fun i => ((spin c φ).comp (![lHalf, rHalf] i)).comp (midRect l)) =
      ringPair c φ (c * (1 - l * (15 / 16))) (c * (1 - l * (7 / 8)) / 2) φ := by
  funext i
  fin_cases i
  · exact spin_comp_lHalf_comp_midRect c φ l h
  · exact spin_comp_rHalf_comp_midRect c φ l h

/-- Two opposite turned blocks on a circle depend smoothly on their parameters. -/
theorem contDiff_ringPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r α p q ψ : E → ℝ} (hr : ContDiff ℝ ∞ r) (hα : ContDiff ℝ ∞ α) (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ fun x => ringPair (r x) (α x) (p x) (q x) (ψ x) := by
  have hs : ContDiff ℝ ∞ fun x => Real.sin (α x) := Real.contDiff_sin.comp hα
  have hc : ContDiff ℝ ∞ fun x => Real.cos (α x) := Real.contDiff_cos.comp hα
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_turned (contDiff_const.add ((hr.mul hs).div_const 4))
      (contDiff_const.sub ((hr.mul hc).div_const 4)) hp hq hψ
  · exact contDiff_turned (contDiff_const.sub ((hr.mul hs).div_const 4))
      (contDiff_const.add ((hr.mul hc).div_const 4)) hp hq hψ

/-- The full turn of the square, followed on its two halves, is joined by one homotopy step to
the same path followed on centred rectangles of the two halves that are small away from the
ends of the time interval. -/
theorem fullTurn_halves_step_midRect :
    HomotopyStep (fun t => ![(fullTurn t).comp lHalf, (fullTurn t).comp rHalf])
      (fun t i => ((fullTurn t).comp (![lHalf, rHalf] i)).comp (midRect (shrinkCut t))) := by
  have hL : ∀ t, (fun i => ((fullTurn t).comp (![lHalf, rHalf] i)).comp (midRect 0)) =
      ![(fullTurn t).comp lHalf, (fullTurn t).comp rHalf] := by
    intro t
    funext i
    rw [midRect_zero, comp_one]
    fin_cases i <;> rfl
  refine ⟨fun u t i => ((fullTurn t).comp (![lHalf, rHalf] i)).comp (midRect (u * shrinkCut t)),
    ?_, fun u hu t => ?_, ⟨1 / 108, by norm_num, fun u _ t ht => ?_⟩, fun t => ?_, fun t => ?_⟩
  · refine contDiff_pi.2 fun i => contDiff_comp
      (contDiff_comp (m := fun z : ℝ × ℝ => fullTurn z.2) (contDiff_fullTurn.comp contDiff_snd)
        contDiff_const)
      (contDiff_midRect (contDiff_fst.mul (contDiff_shrinkCut.comp contDiff_snd)))
  · obtain ⟨l0, l1⟩ := shrinkCut_mem t
    have hm : u * shrinkCut t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hu.1 l0, by nlinarith [hu.1, hu.2]⟩
    have hF := isPath_fullTurn.isConfig t
    have hh : IsConfig ![lHalf, rHalf] := by
      have h := isPath_cross.isConfig 0
      rwa [cross_of_le _ _ _ (by norm_num), cross_of_le _ _ _ (by norm_num)] at h
    refine IsConfig.comp_inner (c := fun i => (fullTurn t).comp (![lHalf, rHalf] i))
      (IsConfig.comp_block hh (hF.1 0) (hF.2.1 0))
      (d := fun _ => midRect (u * shrinkCut t)) (fun _ => ?_)
      (fun _ p hp => (isRect_midRect hm).app_mem hp)
    rw [midRect, det_rect]
    exact mul_pos (by linarith [hm.2]) (by linarith [hm.2])
  · have e : shrinkCut t = 0 := by
      rcases ht with ht | ht
      · exact shrinkCut_of_le (by linarith)
      · exact shrinkCut_of_ge (by linarith)
    simp only [e, mul_zero]
    exact hL t
  · simp only [zero_mul]
    exact hL t
  · simp only [one_mul]

/-- The path of two small blocks that go round their circle as two blocks that cross twice do,
during the first three quarters of the time interval, and then make a full turn each. The
blocks are small away from the ends of the time interval. -/
noncomputable def ringPath (t : ℝ) : Fin 2 → Block :=
  ringPair 1 (crossAngle t) (1 - shrinkCut t * (15 / 16)) ((1 - shrinkCut t * (7 / 8)) / 2)
    (turnAngle (4 * t - 3))

/-- The full turn of the square, followed on small centred rectangles of its two halves, is
joined by one homotopy step to the path of two small blocks that go round their circle first
and turn afterwards. -/
theorem fullTurn_midRect_step_ringPath :
    HomotopyStep (fun t i => ((fullTurn t).comp (![lHalf, rHalf] i)).comp (midRect (shrinkCut t)))
      ringPath := by
  have hL : ∀ t, (fun i => ((fullTurn t).comp (![lHalf, rHalf] i)).comp (midRect (shrinkCut t))) =
      ringPair (turnScale t) (turnAngle t) (turnScale t * (1 - shrinkCut t * (15 / 16)))
        (turnScale t * (1 - shrinkCut t * (7 / 8)) / 2) (turnAngle t) := by
    intro t
    refine spin_comp_halves_comp_midRect (turnScale t) (turnAngle t) _ ?_
    rcases le_total t (4 / 9) with ht | ht
    · rw [turnAngle_of_le ht, Real.sin_zero, zero_mul]
    · rcases le_total t (5 / 9) with ht' | ht'
      · rw [shrinkCut_of_mem (by linarith) (by linarith), sub_self, mul_zero]
      · rw [turnAngle_of_ge ht', Real.sin_two_pi, zero_mul]
  set H : ℝ → ℝ → Fin 2 → Block := fun u t =>
    ringPair ((1 - u) * turnScale t + u) ((1 - u) * turnAngle t + u * crossAngle t)
      (((1 - u) * turnScale t + u) * (1 - shrinkCut t * (15 / 16)))
      (((1 - u) * turnScale t + u) * (1 - shrinkCut t * (7 / 8)) / 2)
      ((1 - u) * turnAngle t + u * turnAngle (4 * t - 3)) with hH
  have h0 : ∀ t ≤ 1 / 27, ∀ u, H u t =
      ringPair 1 0 (1 - shrinkCut t * (15 / 16)) ((1 - shrinkCut t * (7 / 8)) / 2) 0 := by
    intro t ht u
    simp only [hH, turnScale_of_le (by linarith : t ≤ 1 / 9),
      turnAngle_of_le (by linarith : t ≤ 4 / 9), crossAngle_of_le (by linarith : t ≤ 1 / 18),
      turnAngle_of_le (by linarith : 4 * t - 3 ≤ 4 / 9)]
    congr 1 <;> ring
  have h1 : ∀ t, 53 / 54 ≤ t → ∀ u, H u t =
      ringPair 1 (2 * Real.pi) (1 - shrinkCut t * (15 / 16)) ((1 - shrinkCut t * (7 / 8)) / 2)
        (2 * Real.pi) := by
    intro t ht u
    simp only [hH, turnScale_of_ge (by linarith : 8 / 9 ≤ t),
      turnAngle_of_ge (by linarith : 5 / 9 ≤ t), crossAngle_of_ge (by linarith : 3 / 4 ≤ t),
      turnAngle_of_ge (by linarith : 5 / 9 ≤ 4 * t - 3)]
    congr 1 <;> ring
  have hE : ∀ t θ, Real.cos θ = 1 → Real.sin θ = 0 → IsConfig
      (ringPair 1 θ (1 - shrinkCut t * (15 / 16)) ((1 - shrinkCut t * (7 / 8)) / 2) θ) := by
    intro t θ hc hs
    obtain ⟨l0, l1⟩ := shrinkCut_mem t
    rw [ringPair_of_cos_eq_one hc hs]
    refine isConfig_turned_halves (by linarith) (by linarith) ?_ ?_
    · rw [hc, hs, abs_one, abs_zero]
      linarith
    · rw [hc, hs, abs_one, abs_zero]
      linarith
  refine ⟨H, ?_, fun u hu t => ?_, ⟨1 / 54, by norm_num, fun u _ t ht => ?_⟩, fun t => ?_,
    fun t => ?_⟩
  · have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1) * turnScale z.2 + z.1 :=
      ((contDiff_const.sub contDiff_fst).mul (contDiff_turnScale.comp contDiff_snd)).add
        contDiff_fst
    have hl : ContDiff ℝ ∞ fun z : ℝ × ℝ => shrinkCut z.2 := contDiff_shrinkCut.comp contDiff_snd
    have hφ : ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1) * turnAngle z.2 :=
      (contDiff_const.sub contDiff_fst).mul (contDiff_turnAngle.comp contDiff_snd)
    have hα : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 * crossAngle z.2 :=
      contDiff_fst.mul (contDiff_crossAngle.comp contDiff_snd)
    have hψ : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 * turnAngle (4 * z.2 - 3) :=
      contDiff_fst.mul (contDiff_turnAngle.comp
        ((contDiff_const.mul contDiff_snd).sub contDiff_const))
    exact contDiff_ringPair hc (hφ.add hα) (hc.mul (contDiff_const.sub (hl.mul contDiff_const)))
      ((hc.mul (contDiff_const.sub (hl.mul contDiff_const))).div_const 2) (hφ.add hψ)
  · rcases le_total t (1 / 27) with ht | ht
    · rw [h0 t ht u]
      exact hE t 0 Real.cos_zero Real.sin_zero
    · rcases le_total t (53 / 54) with ht' | ht'
      · obtain ⟨c0, c1⟩ := turnScale_mem t
        have hl := shrinkCut_of_mem ht ht'
        have hcu0 : 1 / 2 ≤ (1 - u) * turnScale t + u := by nlinarith [hu.1, hu.2]
        have hcu1 : (1 - u) * turnScale t + u ≤ 1 := by nlinarith [hu.1, hu.2]
        simp only [hH, hl]
        refine isConfig_ringPair_of_le hcu0 hcu1 ?_ ?_ ?_ ?_ _ _ <;> linarith
      · rw [h1 t ht' u]
        exact hE t _ Real.cos_two_pi Real.sin_two_pi
  · show H u t = fun i => ((fullTurn t).comp (![lHalf, rHalf] i)).comp (midRect (shrinkCut t))
    rw [hL t]
    rcases ht with ht | ht
    · rw [h0 t (by linarith) u, turnScale_of_le (by linarith), turnAngle_of_le (by linarith)]
      simp only [one_mul]
    · rw [h1 t (by linarith) u, turnScale_of_ge (by linarith), turnAngle_of_ge (by linarith)]
      simp only [one_mul]
  · show H 0 t = fun i => ((fullTurn t).comp (![lHalf, rHalf] i)).comp (midRect (shrinkCut t))
    rw [hL t]
    simp only [hH]
    congr 1 <;> ring
  · simp only [hH, ringPath]
    congr 1 <;> ring

/-! ### From the circle to the two crossings and the two turns -/

/-- The path of two small blocks on their circle is smooth. -/
theorem contDiff_ringPath : ContDiff ℝ ∞ ringPath :=
  contDiff_ringPair contDiff_const contDiff_crossAngle
    (contDiff_const.sub (contDiff_shrinkCut.mul contDiff_const))
    ((contDiff_const.sub (contDiff_shrinkCut.mul contDiff_const)).div_const 2)
    (contDiff_turnAngle.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Two opposite blocks on the circle of radius `1 / 4` that are not turned are rectangular
blocks. -/
theorem ringPair_zero (α kw kh : ℝ) :
    ringPair 1 α kw (kh / 2) 0 =
      ![rect (1 / 2 + Real.sin α / 4 - kw / 2) kw (1 / 2 - Real.cos α / 4 - kh / 4) (kh / 2),
        rect (1 / 2 - Real.sin α / 4 - kw / 2) kw (1 / 2 + Real.cos α / 4 - kh / 4) (kh / 2)] := by
  have e : kh / 2 / 2 = kh / 4 := by ring
  rw [ringPair, turned_eq_rect _ _ _ Real.cos_zero Real.sin_zero,
    turned_eq_rect _ _ _ Real.cos_zero Real.sin_zero]
  simp only [one_mul, e]

/-- Every convex combination of two opposite rectangular blocks on the circle of radius `1 / 4`
and of two rectangles is a block configuration, as soon as the two pairs are separated in the
same way. -/
theorem isConfig_ringPair_segment {α kw kh : ℝ} {c' : Fin 2 → Block} (hw : 0 < kw) (hh : 0 < kh)
    (hh' : kh ≤ 1) (hx : kw / 2 + |Real.sin α| / 4 ≤ 1 / 2) (hr' : ∀ j, IsRect (c' j))
    (hs : (kh ≤ Real.cos α ∧ YBelow (c' 0) (c' 1)) ∨ (kh ≤ -Real.cos α ∧ YBelow (c' 1) (c' 0)) ∨
      (kw ≤ Real.sin α / 2 ∧ XBelow (c' 1) (c' 0)) ∨
      (kw ≤ -Real.sin α / 2 ∧ XBelow (c' 0) (c' 1)))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsConfig ((1 - u) • ringPair 1 α kw (kh / 2) 0 + u • c') := by
  rw [ringPair_zero]
  have s1 := le_abs_self (Real.sin α)
  have s2 := neg_abs_le (Real.sin α)
  obtain ⟨c1, c2⟩ := abs_le.1 (Real.abs_cos_le_one α)
  have y01 : kh ≤ Real.cos α → YBelow
      (rect (1 / 2 + Real.sin α / 4 - kw / 2) kw (1 / 2 - Real.cos α / 4 - kh / 4) (kh / 2))
      (rect (1 / 2 - Real.sin α / 4 - kw / 2) kw (1 / 2 + Real.cos α / 4 - kh / 4) (kh / 2)) := by
    intro h
    show 1 / 2 - Real.cos α / 4 - kh / 4 + kh / 2 ≤ 1 / 2 + Real.cos α / 4 - kh / 4
    linarith
  have y10 : kh ≤ -Real.cos α → YBelow
      (rect (1 / 2 - Real.sin α / 4 - kw / 2) kw (1 / 2 + Real.cos α / 4 - kh / 4) (kh / 2))
      (rect (1 / 2 + Real.sin α / 4 - kw / 2) kw (1 / 2 - Real.cos α / 4 - kh / 4) (kh / 2)) := by
    intro h
    show 1 / 2 + Real.cos α / 4 - kh / 4 + kh / 2 ≤ 1 / 2 - Real.cos α / 4 - kh / 4
    linarith
  have x10 : kw ≤ Real.sin α / 2 → XBelow
      (rect (1 / 2 - Real.sin α / 4 - kw / 2) kw (1 / 2 + Real.cos α / 4 - kh / 4) (kh / 2))
      (rect (1 / 2 + Real.sin α / 4 - kw / 2) kw (1 / 2 - Real.cos α / 4 - kh / 4) (kh / 2)) := by
    intro h
    show 1 / 2 - Real.sin α / 4 - kw / 2 + kw ≤ 1 / 2 + Real.sin α / 4 - kw / 2
    linarith
  have x01 : kw ≤ -Real.sin α / 2 → XBelow
      (rect (1 / 2 + Real.sin α / 4 - kw / 2) kw (1 / 2 - Real.cos α / 4 - kh / 4) (kh / 2))
      (rect (1 / 2 - Real.sin α / 4 - kw / 2) kw (1 / 2 + Real.cos α / 4 - kh / 4) (kh / 2)) := by
    intro h
    show 1 / 2 + Real.sin α / 4 - kw / 2 + kw ≤ 1 / 2 - Real.sin α / 4 - kw / 2
    linarith
  refine isConfig_segment (fun j => ?_) hr' (fun i j hij => ?_) hu
  · fin_cases j
    · exact isRect_rect hw (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · exact isRect_rect hw (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · fin_cases i <;> fin_cases j <;> simp at hij
    · rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨0, y01 h, h'⟩
      · exact ⟨1, y10 h, h'⟩
      · exact ⟨3, x10 h, h'⟩
      · exact ⟨2, x01 h, h'⟩
    · rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨1, y01 h, h'⟩
      · exact ⟨0, y10 h, h'⟩
      · exact ⟨2, x10 h, h'⟩
      · exact ⟨3, x01 h, h'⟩

/-- Up to the time `4 / 9` of a crossing, the block that started in the half `y < 1 / 2` lies
below the other one in the second coordinate. -/
theorem yBelow_cross_of_le {t : ℝ} (ht : t ≤ 4 / 9) :
    YBelow (cross front lHalf rHalf t) (cross back rHalf lHalf t) := by
  rw [cross, cross, slide3_of_le ht, slide3_of_le ht]
  refine YBelow.combo yBelow_lHalf_rHalf ?_ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  simp only [lHalf, rHalf, front, back, comp_rect]
  norm_num [YBelow, rect]

/-- Between the times `2 / 9` and `7 / 9` of a crossing, the block that crosses through the
back half of the square lies below the other one in the first coordinate. -/
theorem xBelow_cross_of_mem {t : ℝ} (h1 : 2 / 9 ≤ t) (h2 : t ≤ 7 / 9) :
    XBelow (cross back rHalf lHalf t) (cross front lHalf rHalf t) := by
  rw [cross, cross, slide3_of_mem h1 h2, slide3_of_mem h1 h2]
  refine XBelow.combo ?_ ?_ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩ <;>
    simp only [lHalf, rHalf, front, back, comp_rect] <;> norm_num [XBelow, rect]

/-- From the time `5 / 9` of a crossing on, the block that started in the half `y > 1 / 2` lies
below the other one in the second coordinate. -/
theorem yBelow_cross_of_ge {t : ℝ} (ht : 5 / 9 ≤ t) :
    YBelow (cross back rHalf lHalf t) (cross front lHalf rHalf t) := by
  rw [cross, cross, slide3_of_ge ht, slide3_of_ge ht]
  refine YBelow.combo ?_ yBelow_lHalf_rHalf ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  simp only [lHalf, rHalf, front, back, comp_rect]
  norm_num [YBelow, rect]

/-- The path of blocks of a full turn is resting. -/
theorem isResting_fullTurn : IsResting fullTurn :=
  ⟨contDiff_fullTurn,
    fun t ht => by
      rw [fullTurn_eq_spin, fullTurn_eq_spin, turnScale_of_le ht, turnAngle_of_le (by linarith),
        turnScale_of_le (by norm_num), turnAngle_of_le (by norm_num)],
    fun t ht => by
      rw [fullTurn_eq_spin, fullTurn_eq_spin, turnScale_of_ge ht, turnAngle_of_ge (by linarith),
        turnScale_of_ge (by norm_num), turnAngle_of_ge (by norm_num)]⟩

/-- Outside the times between `4 / 9` and `5 / 9` the full turn keeps the sides of the square
parallel to the axes. -/
theorem abs_cos_add_abs_sin_turnAngle {t : ℝ} (ht : t ≤ 4 / 9 ∨ 5 / 9 ≤ t) :
    |Real.cos (turnAngle t)| + |Real.sin (turnAngle t)| = 1 := by
  rcases ht with ht | ht
  · rw [turnAngle_of_le ht, Real.cos_zero, Real.sin_zero, abs_one, abs_zero, add_zero]
  · rw [turnAngle_of_ge ht, Real.cos_two_pi, Real.sin_two_pi, abs_one, abs_zero, add_zero]

/-- The box of the turning square, whose side is the scaling factor times the sum of the
absolute values of the cosine and the sine of the angle, stays inside the unit square. -/
theorem turnScale_mul_le (t : ℝ) :
    turnScale t * (|Real.cos (turnAngle t)| + |Real.sin (turnAngle t)|) ≤ 1 := by
  obtain ⟨c0, c1⟩ := turnScale_mem t
  rcases le_total t (4 / 9) with ht | ht
  · rw [abs_cos_add_abs_sin_turnAngle (Or.inl ht)]
    linarith
  · rcases le_total t (5 / 9) with ht' | ht'
    · rw [turnScale_of_mem (by linarith) (by linarith)]
      linarith [abs_cos_add_abs_sin_le (turnAngle t)]
    · rw [abs_cos_add_abs_sin_turnAngle (Or.inr ht')]
      linarith

/-- While the two small blocks turn, during the last quarter of the time interval, their boxes
stay inside the two halves of the square: their sides are at most `1` in the first coordinate
and, before the squeezing into a half, in the second. -/
theorem shrinkCut_mul_le (t : ℝ) :
    (1 - shrinkCut t * (15 / 16)) *
        (|Real.cos (turnAngle (4 * t - 3))| + |Real.sin (turnAngle (4 * t - 3))|) ≤ 1 ∧
      (1 - shrinkCut t * (7 / 8)) *
        (|Real.cos (turnAngle (4 * t - 3))| + |Real.sin (turnAngle (4 * t - 3))|) ≤ 1 := by
  obtain ⟨l0, l1⟩ := shrinkCut_mem t
  rcases le_total (4 * t - 3) (4 / 9) with ht | ht
  · rw [abs_cos_add_abs_sin_turnAngle (Or.inl ht)]
    constructor <;> linarith
  · rcases le_total (4 * t - 3) (5 / 9) with ht' | ht'
    · rw [shrinkCut_of_mem (by linarith) (by linarith)]
      constructor <;> linarith [abs_cos_add_abs_sin_le (turnAngle (4 * t - 3))]
    · rw [abs_cos_add_abs_sin_turnAngle (Or.inr ht')]
      constructor <;> linarith

/-- At an angle with cosine `1` and sine `0`, two opposite blocks of full size on the circle of
radius `1 / 4`, turned by such an angle, are the two halves of the square. -/
theorem ringPair_eq_halves {α ψ : ℝ} (hc : Real.cos α = 1) (hs : Real.sin α = 0)
    (hc' : Real.cos ψ = 1) (hs' : Real.sin ψ = 0) :
    ringPair 1 α 1 (1 / 2) ψ = ![lHalf, rHalf] := by
  rw [ringPair_of_cos_eq_one hc hs, turned_eq_rect _ _ _ hc' hs', turned_eq_rect _ _ _ hc' hs',
    lHalf, rHalf]
  norm_num

/-- The path of two small blocks that go round their circle and then turn is joined by one
homotopy step to the path of the two halves of the square that cross twice and then turn. -/
theorem ringPath_step_cross_cross_fullTurn :
    HomotopyStep ringPath
      (concat (fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t])
        (concat (fun t => ![cross back rHalf lHalf t, cross front lHalf rHalf t])
          (fun t => ![lHalf.comp (fullTurn t), rHalf.comp (fullTurn t)]))) := by
  have hA := isPath_cross
  have hB : IsPath fun t => ![cross back rHalf lHalf t, cross front lHalf rHalf t] := by
    refine isPath_of_isResting (fun j => ?_) fun t => ?_
    · fin_cases j
      exacts [isResting_cross _ _ _, isResting_cross _ _ _]
    · have h := (isPath_cross.isConfig t).comp_injective (f := ![1, 0]) (by decide)
      convert h using 1
      funext j
      fin_cases j <;> rfl
  have hC : IsPath fun t => ![lHalf.comp (fullTurn t), rHalf.comp (fullTurn t)] := by
    refine isPath_of_isResting (fun j => ?_) fun t => ?_
    · fin_cases j
      exacts [isResting_fullTurn.comp_left _, isResting_fullTurn.comp_left _]
    · obtain ⟨c0, c1⟩ := turnScale_mem t
      have h := turnScale_mul_le t
      rw [fullTurn_eq_spin, lHalf_comp_spin, rHalf_comp_spin]
      exact isConfig_turned_halves (by linarith) (by linarith) h (by linarith)
  have eBC : (fun t => ![cross back rHalf lHalf t, cross front lHalf rHalf t]) 1 =
      (fun t => ![lHalf.comp (fullTurn t), rHalf.comp (fullTurn t)]) 0 := by
    simp [cross, slide3_one, fullTurn_zero]
  have hBC := hB.concat hC eBC
  have eA : (fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t]) 1 =
      concat (fun t => ![cross back rHalf lHalf t, cross front lHalf rHalf t])
        (fun t => ![lHalf.comp (fullTurn t), rHalf.comp (fullTurn t)]) 0 := by
    rw [concat_zero _ hC]
    simp [cross, slide3_one, slide3_zero]
  refine homotopyStep_of_segment contDiff_ringPath (hA.concat hBC eA).contDiff
    (fun u hu t => ?_) (δ := 1 / 108) (by norm_num) (fun t ht => ?_)
  · obtain ⟨l0, l1⟩ := shrinkCut_mem t
    rcases le_total t (3 / 4) with ht | ht
    · have hP : ringPath t = ringPair 1 (crossAngle t) (1 - shrinkCut t * (15 / 16))
          ((1 - shrinkCut t * (7 / 8)) / 2) 0 := by
        rw [ringPath, turnAngle_of_le (by linarith)]
      have hx : (1 - shrinkCut t * (15 / 16)) / 2 + |Real.sin (crossAngle t)| / 4 ≤ 1 / 2 := by
        rcases le_total t (1 / 27) with h | h
        · rw [crossAngle_of_le (by linarith), Real.sin_zero, abs_zero]
          linarith
        · rw [shrinkCut_of_mem h (by linarith)]
          linarith [Real.abs_sin_le_one (crossAngle t)]
      rw [hP]
      rcases le_total t (1 / 2) with ht2 | ht2
      · rw [concat_of_le _ hBC ht2]
        refine isConfig_ringPair_segment (by linarith) (by linarith) (by linarith) hx
          (c' := ![cross front lHalf rHalf (2 * t), cross back rHalf lHalf (2 * t)])
          (fun j => ?_) ?_ hu
        · fin_cases j
          exacts [isRect_cross_front _, isRect_cross_back _]
        rcases le_total t (1 / 6) with h1 | h1
        · refine Or.inl ⟨?_, yBelow_cross_of_le (by linarith)⟩
          rcases le_total t (1 / 27) with h | h
          · rw [crossAngle_of_le (by linarith), Real.cos_zero]
            linarith
          · rw [shrinkCut_of_mem h (by linarith)]
            linarith [half_le_cos_crossAngle_of_le h1]
        · have hl : shrinkCut t = 1 := shrinkCut_of_mem (by linarith) (by linarith)
          rw [hl]
          rcases le_total t (1 / 3) with h2 | h2
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith [half_le_sin_crossAngle h1 h2],
              xBelow_cross_of_mem (by linarith) (by linarith)⟩))
          · exact Or.inr (Or.inl ⟨by linarith [cos_crossAngle_le h2 (by linarith)],
              yBelow_cross_of_ge (by linarith)⟩)
      · rw [concat_of_ge hA eA ht2, concat_of_le _ hC (by linarith)]
        have hl : shrinkCut t = 1 := shrinkCut_of_mem (by linarith) (by linarith)
        refine isConfig_ringPair_segment (by linarith) (by linarith) (by linarith) hx
          (c' := ![cross back rHalf lHalf (2 * (2 * t - 1)),
            cross front lHalf rHalf (2 * (2 * t - 1))]) (fun j => ?_) ?_ hu
        · fin_cases j
          exacts [isRect_cross_back _, isRect_cross_front _]
        rw [hl]
        rcases le_total t (7 / 12) with h1 | h1
        · exact Or.inr (Or.inl ⟨by linarith [cos_crossAngle_le (by linarith) h1],
            yBelow_cross_of_le (by linarith)⟩)
        · rcases le_total t (2 / 3) with h2 | h2
          · exact Or.inr (Or.inr (Or.inr ⟨by linarith [sin_crossAngle_le h1 h2],
              xBelow_cross_of_mem (by linarith) (by linarith)⟩))
          · exact Or.inl ⟨by linarith [half_le_cos_crossAngle_of_ge h2],
              yBelow_cross_of_ge (by linarith)⟩
    · obtain ⟨c0, c1⟩ := turnScale_mem (4 * t - 3)
      obtain ⟨k1, k2⟩ := shrinkCut_mul_le t
      have k3 := turnScale_mul_le (4 * t - 3)
      have hP : ringPath t =
          ![turned (1 / 2, 1 / 4) (1 - shrinkCut t * (15 / 16)) ((1 - shrinkCut t * (7 / 8)) / 2)
              (turnAngle (4 * t - 3)),
            turned (1 / 2, 3 / 4) (1 - shrinkCut t * (15 / 16)) ((1 - shrinkCut t * (7 / 8)) / 2)
              (turnAngle (4 * t - 3))] := by
        rw [ringPath, crossAngle_of_ge ht]
        exact ringPair_of_cos_eq_one Real.cos_two_pi Real.sin_two_pi _ _ _
      have hQ : concat (fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t])
          (concat (fun t => ![cross back rHalf lHalf t, cross front lHalf rHalf t])
            (fun t => ![lHalf.comp (fullTurn t), rHalf.comp (fullTurn t)])) t =
          ![turned (1 / 2, 1 / 4) (turnScale (4 * t - 3)) (turnScale (4 * t - 3) / 2)
              (turnAngle (4 * t - 3)),
            turned (1 / 2, 3 / 4) (turnScale (4 * t - 3)) (turnScale (4 * t - 3) / 2)
              (turnAngle (4 * t - 3))] := by
        have hτ : 2 * (2 * t - 1) - 1 = 4 * t - 3 := by ring
        rw [concat_of_ge hA eA (by linarith), concat_of_ge hB eBC (by linarith)]
        simp only [hτ, fullTurn_eq_spin, lHalf_comp_spin, rHalf_comp_spin]
      have hcombo : ∀ p q p' q' ψ : ℝ,
          (1 - u) • ![turned (1 / 2, 1 / 4) p q ψ, turned (1 / 2, 3 / 4) p q ψ] +
            u • ![turned (1 / 2, 1 / 4) p' q' ψ, turned (1 / 2, 3 / 4) p' q' ψ] =
          ![turned (1 / 2, 1 / 4) ((1 - u) * p + u * p') ((1 - u) * q + u * q') ψ,
            turned (1 / 2, 3 / 4) ((1 - u) * p + u * p') ((1 - u) * q + u * q') ψ] := by
        intro p q p' q' ψ
        funext i
        fin_cases i
        · exact turned_combo u _ _ _ _ _ _
        · exact turned_combo u _ _ _ _ _ _
      rw [hP, hQ, hcombo]
      refine isConfig_turned_halves ?_ ?_ ?_ ?_
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2)
          (by linarith : (0 : ℝ) ≤ 1 - shrinkCut t * (15 / 16) - 1 / 16),
          mul_nonneg hu.1 (by linarith : (0 : ℝ) ≤ turnScale (4 * t - 3) - 1 / 16)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2)
          (by linarith : (0 : ℝ) ≤ (1 - shrinkCut t * (7 / 8)) / 2 - 1 / 16),
          mul_nonneg hu.1 (by linarith : (0 : ℝ) ≤ turnScale (4 * t - 3) / 2 - 1 / 16)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 k1),
          mul_nonneg hu.1 (sub_nonneg.2 k3)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 k2),
          mul_nonneg hu.1 (sub_nonneg.2 k3)]
  · rcases ht with ht | ht
    · have e : ringPath t = ringPair 1 0 1 (1 / 2) 0 := by
        rw [ringPath, shrinkCut_of_le (by linarith), crossAngle_of_le (by linarith),
          turnAngle_of_le (by linarith)]
        norm_num
      rw [concat_of_le _ hBC (by linarith), e,
        ringPair_eq_halves Real.cos_zero Real.sin_zero Real.cos_zero Real.sin_zero,
        cross_of_le _ _ _ (by linarith : 2 * t ≤ 1 / 9),
        cross_of_le _ _ _ (by linarith : 2 * t ≤ 1 / 9)]
    · have e : ringPath t = ringPair 1 (2 * Real.pi) 1 (1 / 2) (2 * Real.pi) := by
        rw [ringPath, shrinkCut_of_ge (by linarith), crossAngle_of_ge (by linarith),
          turnAngle_of_ge (by linarith)]
        norm_num
      have e' : fullTurn (2 * (2 * t - 1) - 1) = one := by
        rw [isResting_fullTurn.2.2 _ (by linarith), fullTurn_one]
      rw [concat_of_ge hA eA (by linarith), concat_of_ge hB eBC (by linarith), e,
        ringPair_eq_halves Real.cos_two_pi Real.sin_two_pi Real.cos_two_pi Real.sin_two_pi, e',
        comp_one, comp_one]

/-- The full turn of the square, followed on its two halves, is homotopic to the two halves
crossing twice, each time the lower half in front, followed by a full turn inside each half. -/
theorem fullTurn_tensor_homotopic :
    Homotopic (fun t => ![(fullTurn t).comp lHalf, (fullTurn t).comp rHalf])
      (concat (fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t])
        (concat (fun t => ![cross back rHalf lHalf t, cross front lHalf rHalf t])
          (fun t => ![lHalf.comp (fullTurn t), rHalf.comp (fullTurn t)]))) :=
  (Relation.EqvGen.rel _ _ fullTurn_halves_step_midRect).trans _ _ _
    ((Relation.EqvGen.rel _ _ fullTurn_midRect_step_ringPath).trans _ _ _
      (Relation.EqvGen.rel _ _ ringPath_step_cross_cross_fullTurn))

end Block

end RibbonGraphB
