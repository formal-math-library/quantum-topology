/-
Threading along a closed curve of the twice-punctured disc with a small loop inside a big loop
which goes around both holes.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.CurlDoubleAngle
import Canon.Lemmas.Skein.TwicePuncturedDisc.KinkAngle
import Canon.Lemmas.Skein.TwicePuncturedDisc.NotchFamily

/-!
# Kinked loops around both holes

Let a closed curve of the interior of the twice-punctured disc wind twice about the point
`X₀ = (0, 1 / 4)` between the holes: its small loop goes around `X₀` between the holes, its big
loop goes around `X₀` and both holes, and at the double point, below `X₀`, the branch which ends
the big loop passes over the other one.  Then threading a polynomial along a vertical band over
the curve is threading it along the kinked outer loop `Skein.TwicePuncturedDisc.curlLoop`
(`thread_verticalBand_eq_thread_curlLoop`).

The curve is `X₀ + ρ (sin 2α, -cos 2α)` for an increasing half-angle `α`.  The band is first
made a vertically framed knot at the heights `-cos α`.  Then the curve is moved in three radial
homotopies, along equal directions `(sin 2α, -cos 2α)`, each between two curves with the small
loop inside the big loop: about `X₀` onto the notched loop about `X₀`; through the notched loops
about the points `(0, y)` with `y` from `1 / 4` down to `-24 / 25`; and about
`(0, -24 / 25)` onto the limaçon of the kinked outer loop, run through with the half-angle `α`.
-/

open Real Set Polynomial TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **Threading along a kinked loop around both holes.**  Let `(x, y)` be a smooth closed plane
curve of period `1` which turns counterclockwise about the point `X₀ = (0, 1 / 4)` and crosses
the vertical line through `X₀` four times in a period: `x` is positive on `(0, ta)` and
`(1 / 2, tb)`, negative on `(ta, 1 / 2)` and `(tb, 1)`, and the point of parameter `0` lies below
`X₀`.  Suppose that

* the small loop `(0, 1 / 2)` lies inside the big loop `(1 / 2, 1)` as seen from `X₀`;
* the segments from `X₀` to the points of the small loop, and the rays from `X₀` beyond the
  points of the big loop, stay at distance more than `1` from the centres of the two holes, and
  the curve is at distance less than `4` from the centre of the disc;
* `g` is a smooth height of period `1` and `r > 0` a half-height with `g 0 - g (1 / 2) > 2r`: at
  the double point the branch through the parameter `0` passes over the other one.

Then threading a polynomial along the vertical band over the curve with heights `g` and
half-height `r` gives the same element of the skein module as threading it along the kinked
outer loop `curlLoop`. -/
theorem thread_verticalBand_eq_thread_curlLoop {x y g : ℝ → ℝ} {r ta tb : ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hg : ContDiff ℝ ∞ g)
    (hxp : Function.Periodic x 1) (hyp : Function.Periodic y 1) (hgp : Function.Periodic g 1)
    (hr : 0 < r) (hturn : ∀ t, 0 < x t * deriv y t - (y t - 1 / 4) * deriv x t)
    (hta : 0 < ta) (hta' : ta < 1 / 2) (htb : 1 / 2 < tb) (htb' : tb < 1)
    (hx1 : ∀ t ∈ Ioo 0 ta, 0 < x t) (hx2 : ∀ t ∈ Ioo ta (1 / 2), x t < 0)
    (hx3 : ∀ t ∈ Ioo (1 / 2) tb, 0 < x t) (hx4 : ∀ t ∈ Ioo tb 1, x t < 0)
    (hin : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ t' ∈ Ioo (1 / 2 : ℝ) 1, ∀ ρ, 0 < ρ → x t' = ρ * x t →
      y t' - 1 / 4 = ρ * (y t - 1 / 4) → 1 < ρ)
    (hover : 2 * r < g 0 - g (1 / 2))
    (hsmall : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ l ∈ Icc (0 : ℝ) 1,
      1 < (l * x t - 2) ^ 2 + (1 / 4 + l * (y t - 1 / 4)) ^ 2 ∧
        1 < (l * x t + 2) ^ 2 + (1 / 4 + l * (y t - 1 / 4)) ^ 2)
    (hbig : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∀ l, 1 ≤ l →
      1 < (l * x t - 2) ^ 2 + (1 / 4 + l * (y t - 1 / 4)) ^ 2 ∧
        1 < (l * x t + 2) ^ 2 + (1 / 4 + l * (y t - 1 / 4)) ^ 2)
    (hdisc : ∀ t, x t ^ 2 + y t ^ 2 < 16) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun t => toDisc !₂[x t, y t]) g r) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) fun _ => curlLoop := by
  have : T2Space (Opens.interior twicePuncturedDisc) := inferInstance
  obtain ⟨α, α', ρ, hα, hαd, hαpos, hαp, hα0, hαh, hρ, hρp, hρpos, hpol, -, -, hinρ, hdbl⟩ :=
    exists_doubleAngle hx hy hxp hyp hturn hta hta' htb htb' hx1 hx2 hx3 hx4 hin
  have hmono : StrictMono α := strictMono_of_deriv_pos fun t => by
    rw [(hαd t).deriv]
    exact hαpos t
  have hαk : ∀ (t : ℝ) (k : ℤ), α (t + k) = α t + 2 * π * k := angle_add_int hαp
  have hα1 : α 1 = 3 * π := by
    have := hαp 0
    rw [zero_add, hα0] at this
    linarith
  -- every parameter is an integer translate of a parameter of the small or of the big loop
  have hred : ∀ t, ∃ s, x t = x s ∧ y t = y s ∧
      ((s ∈ Icc (0 : ℝ) (1 / 2) ∧ sin (α t) ≤ 0) ∨ (s ∈ Icc (1 / 2 : ℝ) 1 ∧ 0 ≤ sin (α t))) := by
    intro t
    have ht := Int.fract_add_floor t
    have hs0 : 0 ≤ Int.fract t := Int.fract_nonneg t
    have hs1 : Int.fract t < 1 := Int.fract_lt_one t
    generalize Int.fract t = s at ht hs0 hs1
    have e1 : sin (α t) = sin (α s) := by
      rw [← ht, hαk s, show α s + 2 * π * ⌊t⌋ = α s + ⌊t⌋ * (2 * π) by ring,
        sin_add_int_mul_two_pi]
    have ex : x t = x s := by
      rw [← ht]
      simpa using hxp.int_mul ⌊t⌋ s
    have ey : y t = y s := by
      rw [← ht]
      simpa using hyp.int_mul ⌊t⌋ s
    refine ⟨s, ex, ey, ?_⟩
    rcases le_total s (1 / 2) with h | h
    · left
      refine ⟨⟨hs0, h⟩, ?_⟩
      have h1 : π ≤ α s := by rw [← hα0]; exact hmono.monotone hs0
      have h2 : α s ≤ 2 * π := by rw [← hαh]; exact hmono.monotone h
      have h3 : 0 ≤ sin (α s - π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [sin_sub_pi] at h3
      linarith
    · right
      refine ⟨⟨h, hs1.le⟩, ?_⟩
      have h1 : 2 * π ≤ α s := by rw [← hαh]; exact hmono.monotone h
      have h2 : α s ≤ 3 * π := by rw [← hα1]; exact hmono.monotone hs1.le
      have h3 : 0 ≤ sin (α s - 2 * π) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [sin_sub_two_pi] at h3
      linarith
  -- the points of the ray from `X₀` through a point of the curve, in the two coordinates
  have hray : ∀ t s l, x t = x s → y t = y s →
      l * ρ t * sin (2 * α t) = l * x s ∧
        1 / 4 - l * ρ t * cos (2 * α t) = 1 / 4 + l * (y s - 1 / 4) := by
    intro t s l ex ey
    rw [← ex, ← ey, (hpol t).1, (hpol t).2]
    constructor <;> ring
  -- the curve lies in the interior of the twice-punctured disc
  have hmemκ : ∀ t, (!₂[x t, y t] : EuclideanSpace ℝ (Fin 2)) ∈
      Opens.interior twicePuncturedDisc := by
    intro t
    obtain ⟨s, ex, ey, hs | hs⟩ := hred t
    · have h := hsmall s hs.1 1 ⟨zero_le_one, le_rfl⟩
      rw [one_mul, one_mul, ← ex, ← ey] at h
      exact mk_mem_interior_twicePuncturedDisc (hdisc t) (by linarith [h.2]) (by linarith [h.1])
    · have h := hbig s hs.1 1 le_rfl
      rw [one_mul, one_mul, ← ex, ← ey] at h
      exact mk_mem_interior_twicePuncturedDisc (hdisc t) (by linarith [h.2]) (by linarith [h.1])
  -- the parameters of the double point
  have hnode0 : ∀ t, cos (α t) = -1 → ∃ n : ℤ, t = 0 + n := by
    intro t ht
    have h1 : cos (α t - π) = 1 := by rw [cos_sub_pi, ht, neg_neg]
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h1
    refine ⟨n, hmono.injective ?_⟩
    rw [hαk 0 n, hα0]
    linarith
  have hnodeh : ∀ t, cos (α t) = 1 → ∃ n : ℤ, t = 1 / 2 + n := by
    intro t ht
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 ht
    refine ⟨n - 1, hmono.injective ?_⟩
    rw [hαk (1 / 2) (n - 1), hαh]
    push_cast
    linarith
  have hg0 : ∀ n : ℤ, g (0 + n) = g 0 := fun n => by simpa using hgp.int_mul n 0
  have hgh : ∀ n : ℤ, g (1 / 2 + n) = g (1 / 2) := fun n => by simpa using hgp.int_mul n (1 / 2)
  -- the band becomes the vertically framed knot at the heights `-cos α`
  have S0 : threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun t => toDisc !₂[x t, y t]) g r) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => verticalBand
          (fun t => toDisc !₂[0 + ρ t * sin (2 * α t), 1 / 4 - ρ t * cos (2 * α t)])
          (fun t => -cos (α t)) (1 / 4) := by
    have e : (fun t => toDisc (!₂[0 + ρ t * sin (2 * α t), 1 / 4 - ρ t * cos (2 * α t)] :
        EuclideanSpace ℝ (Fin 2))) = fun t => toDisc !₂[x t, y t] := by
      funext t
      rw [zero_add, ← (hpol t).1, ← (hpol t).2]
    rw [e]
    refine thread_verticalBand_eq_of_heights A (c := fun t => !₂[x t, y t])
      (c' := fun t => !₂[deriv x t, deriv y t]) (h₁ := fun t => -cos (α t)) (ρ₁ := 1 / 4)
      (contDiff_euclidean_two hx hy) (fun t => by simp only [hxp t, hyp t]) hmemκ
      (fun t => hasDerivAt_euclidean_two (hx.differentiable (by simp) t).hasDerivAt
        (hy.differentiable (by simp) t).hasDerivAt)
      (fun t h0 => ?_) hg (contDiff_cos.comp hα).neg hgp
      (fun t => by simp only [hαp t, cos_add_two_pi]) hr (by norm_num) (fun t t' heq => ?_) p
    · obtain ⟨e1, e2⟩ := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
      have := hturn t
      rw [e1, e2] at this
      simp at this
    · obtain ⟨e1, e2⟩ := euclidean_two_eq_iff.1 heq
      rcases hdbl t t' e1 e2 with hk | ⟨hc, hc'⟩ | ⟨hc, hc'⟩
      · exact Or.inl hk
      · obtain ⟨n, rfl⟩ := hnode0 t hc
        obtain ⟨n', rfl⟩ := hnodeh t' hc'
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [hg0, hgh]
          exact hover
        · rw [hc, hc']
          norm_num
      · obtain ⟨n, rfl⟩ := hnodeh t hc
        obtain ⟨n', rfl⟩ := hnode0 t' hc'
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [hg0, hgh]
          exact hover
        · rw [hc, hc']
          norm_num
  -- about `X₀` onto the notched loop
  have hq : |(1 / 4 : ℝ)| ≤ 1 := by rw [abs_of_pos] <;> norm_num
  have hq' : |(-(24 / 25) : ℝ)| ≤ 1 := by rw [abs_neg, abs_of_pos] <;> norm_num
  have hNp : ∀ y₀ : ℝ, Function.Periodic (fun t => notchRadius y₀ (α t)) 1 := fun y₀ t => by
    simp only [hαp t, notchRadius_add_two_pi]
  have S1 := thread_verticalKnot_eq_of_doubleAngle A (ρ₁ := fun t => notchRadius (1 / 4) (α t))
    0 (1 / 4) 0 (1 / 4) hα hαp hαd hαpos hρ (contDiff_notchRadius (1 / 4) hα) hρp (hNp (1 / 4))
    hρpos (fun t => notchRadius_pos hq (α t))
    (fun u hu t => by
      have hN := notchRadius_pos hq (α t)
      have hρt := hρpos t
      have hu0 := hu.1
      have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
      have hbetween : ∀ a b : ℝ, a ≤ b → a ≤ (1 - u) * a + u * b ∧ (1 - u) * a + u * b ≤ b :=
        fun a b hab => ⟨by nlinarith [mul_nonneg hu0 (sub_nonneg.2 hab)],
          by nlinarith [mul_nonneg hu1 (sub_nonneg.2 hab)]⟩
      have hbetween' : ∀ a b : ℝ, b ≤ a → b ≤ (1 - u) * a + u * b ∧ (1 - u) * a + u * b ≤ a :=
        fun a b hab => ⟨by nlinarith [mul_nonneg hu1 (sub_nonneg.2 hab)],
          by nlinarith [mul_nonneg hu0 (sub_nonneg.2 hab)]⟩
      obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (1 - u) * ρ t + u * notchRadius (1 / 4) (α t) := ⟨_, rfl⟩
      have hw0 : 0 < w := by
        rw [hw]
        rcases hu0.eq_or_lt with h | h
        · rw [← h]; simpa using hρt
        · have := mul_pos h hN
          have := mul_nonneg hu1 hρt.le
          linarith
      have e1 : (1 - u) * (0 + ρ t * sin (2 * α t)) +
          u * (0 + notchRadius (1 / 4) (α t) * sin (2 * α t)) = w * sin (2 * α t) := by
        rw [hw]
        ring
      have e2 : (1 - u) * (1 / 4 - ρ t * cos (2 * α t)) +
          u * (1 / 4 - notchRadius (1 / 4) (α t) * cos (2 * α t)) =
            1 / 4 - w * cos (2 * α t) := by
        rw [hw]
        ring
      refine mk_mem_interior_of_segment hu ?_ ?_ ?_
      · rw [zero_add, ← (hpol t).1, ← (hpol t).2]
        exact hdisc t
      · rw [zero_add]
        exact notch_sq_lt hq (α t)
      · rw [e1, e2]
        obtain ⟨s, ex, ey, hs | hs⟩ := hred t
        · -- the small loops
          rcases le_total (notchRadius (1 / 4) (α t)) (ρ t) with hle | hle
          · have hwle : w ≤ ρ t := hw ▸ (hbetween' _ _ hle).2
            have h := hsmall s hs.1 (w / ρ t) ⟨(div_pos hw0 hρt).le, (div_le_one hρt).2 hwle⟩
            obtain ⟨f1, f2⟩ := hray t s (w / ρ t) ex ey
            rw [← f1, ← f2, div_mul_cancel₀ w hρt.ne'] at h
            exact h
          · have hwle : w ≤ notchRadius (1 / 4) (α t) := hw ▸ (hbetween _ _ hle).2
            have h1 := notchRadius_le_half hq hs.2
            refine one_lt_of_abs_lt_one _ ?_
            rw [abs_mul, abs_of_pos hw0]
            have := mul_le_mul_of_nonneg_left (abs_sin_le_one (2 * α t)) hw0.le
            linarith
        · -- the big loops
          rcases le_total (ρ t) (notchRadius (1 / 4) (α t)) with hle | hle
          · have hwle : ρ t ≤ w := hw ▸ (hbetween _ _ hle).1
            have h := hbig s hs.1 (w / ρ t) ((one_le_div hρt).2 hwle)
            obtain ⟨f1, f2⟩ := hray t s (w / ρ t) ex ey
            rw [← f1, ← f2, div_mul_cancel₀ w hρt.ne'] at h
            exact h
          · exact notch_one_lt (by norm_num) le_rfl hs.2 (hw ▸ (hbetween' _ _ hle).1))
    hinρ (fun t t' hpos hs hc => notchRadius_lt_of_antipodal hq hpos hs hc) p
  -- through the notched loops about the points of the axis
  have S2 := thread_verticalKnot_eq_of_doubleAngle A
    (ρ₀ := fun t => notchRadius (1 / 4) (α t)) (ρ₁ := fun t => notchRadius (-(24 / 25)) (α t))
    0 (1 / 4) 0 (-(24 / 25)) hα hαp hαd hαpos (contDiff_notchRadius (1 / 4) hα)
    (contDiff_notchRadius (-(24 / 25)) hα) (hNp (1 / 4)) (hNp (-(24 / 25)))
    (fun t => notchRadius_pos hq (α t)) (fun t => notchRadius_pos hq' (α t))
    (fun u hu t => by
      have hu0 := hu.1
      have hu1 := hu.2
      have h := notch_mem_interior (y := (1 - u) * (1 / 4) + u * (-(24 / 25))) (by nlinarith)
        (by nlinarith) (α t)
      rw [notchRadius_affine] at h
      have e1 : (1 - u) * (0 + notchRadius (1 / 4) (α t) * sin (2 * α t)) +
          u * (0 + notchRadius (-(24 / 25)) (α t) * sin (2 * α t)) =
          ((1 - u) * notchRadius (1 / 4) (α t) + u * notchRadius (-(24 / 25)) (α t)) *
            sin (2 * α t) := by ring
      have e2 : (1 - u) * (1 / 4 - notchRadius (1 / 4) (α t) * cos (2 * α t)) +
          u * (-(24 / 25) - notchRadius (-(24 / 25)) (α t) * cos (2 * α t)) =
          (1 - u) * (1 / 4) + u * (-(24 / 25)) -
            ((1 - u) * notchRadius (1 / 4) (α t) + u * notchRadius (-(24 / 25)) (α t)) *
              cos (2 * α t) := by ring
      rw [e1, e2]
      exact h)
    (fun t t' hpos hs hc => notchRadius_lt_of_antipodal hq hpos hs hc)
    (fun t t' hpos hs hc => notchRadius_lt_of_antipodal hq' hpos hs hc) p
  -- about `(0, -24 / 25)` onto the limaçon
  have S3 := thread_verticalKnot_eq_of_doubleAngle A
    (ρ₀ := fun t => notchRadius (-(24 / 25)) (α t)) (ρ₁ := fun t => 3 / 2 * curlRoot (α t) ^ 2)
    0 (-(24 / 25)) 0 (-(24 / 25)) hα hαp hαd hαpos (contDiff_notchRadius (-(24 / 25)) hα)
    (contDiff_const.mul ((contDiff_curlRoot hα).pow 2)) (hNp (-(24 / 25)))
    (fun t => by simp only [hαp t, curlRoot_add_two_pi])
    (fun t => notchRadius_pos hq' (α t))
    (fun t => by have := curlRoot_pos (α t); positivity)
    (fun u hu t => by
      have hN := notchRadius_pos hq' (α t)
      have hm := curlRoot_pos (α t)
      have hC : 0 < 3 / 2 * curlRoot (α t) ^ 2 := by positivity
      have hu0 := hu.1
      have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
      have hbetween : ∀ a b : ℝ, a ≤ b → a ≤ (1 - u) * a + u * b ∧ (1 - u) * a + u * b ≤ b :=
        fun a b hab => ⟨by nlinarith [mul_nonneg hu0 (sub_nonneg.2 hab)],
          by nlinarith [mul_nonneg hu1 (sub_nonneg.2 hab)]⟩
      have hbetween' : ∀ a b : ℝ, b ≤ a → b ≤ (1 - u) * a + u * b ∧ (1 - u) * a + u * b ≤ a :=
        fun a b hab => ⟨by nlinarith [mul_nonneg hu1 (sub_nonneg.2 hab)],
          by nlinarith [mul_nonneg hu0 (sub_nonneg.2 hab)]⟩
      obtain ⟨w, hw⟩ : ∃ w : ℝ,
          w = (1 - u) * notchRadius (-(24 / 25)) (α t) + u * (3 / 2 * curlRoot (α t) ^ 2) :=
        ⟨_, rfl⟩
      have hw0 : 0 < w := by
        rw [hw]
        rcases hu0.eq_or_lt with h | h
        · rw [← h]; simpa using hN
        · have := mul_pos h hC
          have := mul_nonneg hu1 hN.le
          linarith
      have e1 : (1 - u) * (0 + notchRadius (-(24 / 25)) (α t) * sin (2 * α t)) +
          u * (0 + 3 / 2 * curlRoot (α t) ^ 2 * sin (2 * α t)) = w * sin (2 * α t) := by
        rw [hw]
        ring
      have e2 : (1 - u) * (-(24 / 25) - notchRadius (-(24 / 25)) (α t) * cos (2 * α t)) +
          u * (-(24 / 25) - 3 / 2 * curlRoot (α t) ^ 2 * cos (2 * α t)) =
            -(24 / 25) - w * cos (2 * α t) := by
        rw [hw]
        ring
      refine mk_mem_interior_of_segment hu ?_ ?_ ?_
      · rw [zero_add]
        exact notch_sq_lt hq' (α t)
      · rw [zero_add]
        exact curl_sq_lt (α t)
      · rw [e1, e2]
        rcases le_total (sin (α t)) 0 with hs | hs
        · -- the small loops
          have h1 := notchRadius_le_half hq' hs
          have h2 := curlRoot_le hs
          have h3 : 3 / 2 * curlRoot (α t) ^ 2 ≤ 27 / 50 := by nlinarith
          have hwle : w ≤ 27 / 50 := by
            rcases le_total (notchRadius (-(24 / 25)) (α t)) (3 / 2 * curlRoot (α t) ^ 2)
              with hle | hle
            · exact (hw ▸ (hbetween _ _ hle).2 : w ≤ _).trans h3
            · exact (hw ▸ (hbetween' _ _ hle).2 : w ≤ _).trans (by linarith)
          refine one_lt_of_abs_lt_one _ ?_
          rw [abs_mul, abs_of_pos hw0]
          have := mul_le_mul_of_nonneg_left (abs_sin_le_one (2 * α t)) hw0.le
          linarith
        · -- the big loops
          rcases le_total (notchRadius (-(24 / 25)) (α t)) (3 / 2 * curlRoot (α t) ^ 2)
            with hle | hle
          · exact notch_one_lt (by norm_num) (by norm_num) hs (hw ▸ (hbetween _ _ hle).1)
          · exact curl_one_lt hs (hw ▸ (hbetween' _ _ hle).1))
    (fun t t' hpos hs hc => notchRadius_lt_of_antipodal hq' hpos hs hc)
    (fun t t' hpos hs hc => by
      have h1 := curlRoot_lt_of_antipodal hpos hs hc
      have h2 := curlRoot_pos (α t')
      nlinarith)
    p
  exact S0.trans (S1.trans (S2.trans (S3.trans
    (thread_verticalKnot_doubleAngle_curl A hα hαp hαd hαpos p))))

end Skein.TwicePuncturedDisc
