/-
The first strand of the 0-smoothing of the corner model is an injective immersion.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcImage
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrands

/-!
# The first strand of the `0`-smoothing of the corner model is an injective immersion

The first strand `Skein.KCF.cornerZeroOne` of the `0`-smoothing of the new crossing of the corner
model joins the western to the southern face of the cube around the new crossing.  It is the glue
of three pieces: the western arm with the first half of the finger, the corner in the chart of
the new crossing, and the second half of the sag with the southern arm
(`Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrands`).  Each piece is injective, and seen from
above the pieces are separated by two lines: the first piece lies west of the line
`x = -14/5 - 3/80` and north of the line `y = -14/5 - 1/320`, the corner lies east of the first
line and north of the line `y = -14/5 - 3/80`, and the last piece lies south of that line and
east of the line `x = -14/5 - 1/320`.  Hence the strand is injective on the band `|s| ≤ 1`.

## Main statements

* `Skein.KCF.smoothingStrip_coord_bounds`: the coordinates of a window of the strip of a
  smoothing along its entry and its exit direction.
* `Skein.KCF.cornerZeroOne_inj`: the strand is injective on the band `|s| ≤ 1`.
* `Skein.KCF.injOn_cornerZeroOne`: it is injective on its window.
* `Skein.KCF.injective_fderiv_cornerZeroOne`: the strand is an immersion of the closed strip
  `|s| ≤ 1`: near every point it is one of its three pieces, and each of them is an immersion.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The entry and the exit coordinate of the strip of a smoothing -/

/-- **The entry and the exit coordinate of the strip of a smoothing.**  On the window
`α ≤ T ≤ β` of the strip which joins the half-axis of direction `axis d` to the half-axis of
direction `axis d'`, the coordinate along `axis d` is at most `1/4 - α`, with equality only for
`T = α`, the coordinate along `axis d'` is at most `β + 1/4`, with equality only for `T = β`,
and both are at least `-1/4`. -/
theorem smoothingStrip_coord_bounds {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t α β : ℝ}
    (ht : |t| ≤ 1) (hα : α < -(9 / 4)) (hβ : 9 / 4 < β) (hT : T ∈ Icc α β) :
    (-(1 / 4) ≤ smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d).1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d).2 ∧
      smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d).1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d).2 ≤ 1 / 4 - α ∧
      (smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d).1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d).2 = 1 / 4 - α → T = α)) ∧
    (-(1 / 4) ≤ smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d').1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d').2 ∧
      smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d').1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d').2 ≤ β + 1 / 4 ∧
      (smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d').1 +
        smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d').2 = β + 1 / 4 → T = β)) := by
  have key : ∀ α' β' : ℝ, α' ≤ -(9 / 4) → 9 / 4 ≤ β' → T ∈ Icc α' β' →
      smoothingStrip (axis d) (axis d') (T, t) ∈ smoothingRegion (axis d) (axis d') ∧
        smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d).1 +
          smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d).2 ≤ 1 / 4 - α' ∧
        smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d').1 +
          smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d').2 ≤ β' + 1 / 4 := by
    intro α' β' hα' hβ' hT'
    have hmem : smoothingStrip (axis d) (axis d') (T, t) ∈
        smoothingStrip (axis d) (axis d') '' (Icc α' β' ×ˢ Icc (-1 : ℝ) 1) :=
      mem_image_of_mem _ ⟨hT', abs_le.1 ht⟩
    rw [image_smoothingStrip_Icc h hα' hβ'] at hmem
    exact hmem
  obtain ⟨⟨-, hreg⟩, hA, hB⟩ := key α β hα.le hβ.le hT
  have h1 := abs_le_smoothAbs (smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d').1 +
    smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d').2 -
    (smoothingStrip (axis d) (axis d') (T, t) 0 * (axis d).1 +
      smoothingStrip (axis d) (axis d') (T, t) 1 * (axis d).2))
  have h2 := abs_le.1 hreg
  have h3 := abs_le.1 h1
  refine ⟨⟨by linarith [h2.1, h3.1, h3.2], hA, fun he => ?_⟩,
    ⟨by linarith [h2.1, h3.1, h3.2], hB, fun he => ?_⟩⟩
  · by_contra hne
    have hlt : α < T := lt_of_le_of_ne hT.1 (Ne.symm hne)
    have := (key (min T (-(9 / 4))) β (min_le_right _ _) hβ.le ⟨min_le_left _ _, hT.2⟩).2.1
    have hmin : α < min T (-(9 / 4)) := lt_min hlt hα
    linarith
  · by_contra hne
    have hlt : T < β := lt_of_le_of_ne hT.2 hne
    have := (key α (max T (9 / 4)) hα.le (le_max_right _ _) ⟨hT.1, le_max_left _ _⟩).2.2
    have hmax : max T (9 / 4) < β := max_lt hlt hβ
    linarith

/-! ### The three zones of the strand -/

/-- On the closed strip `|s| ≤ 1`, at the parameters `m ≤ -11/4` the strand `cornerZeroOne` is the
finger `cornerFinger ((m - 1/4) / 4, s)`. -/
private theorem zoneOne_finger {q : ℝ × ℝ} (hs : |q.2| ≤ 1) (h : q.1 ≤ -(11 / 4)) :
    cornerZeroOne q = cornerFinger ((q.1 - 1 / 4) / 4, q.2) :=
  cornerZeroOne_eq_finger (by linarith) (by linarith)

/-- On the closed strip `|s| ≤ 1`, at the parameters `-11/4 ≤ m ≤ 11/4` the strand `cornerZeroOne`
is the band `cornerArc 1 2`. -/
private theorem zoneOne_cross {q : ℝ × ℝ} (hs : |q.2| ≤ 1)
    (h : q.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4)) : cornerZeroOne q = cornerArc 1 2 q :=
  cornerZeroOne_eq_cross (by linarith) (by linarith [h.1]) (by linarith [h.2])

/-- On the closed strip `|s| ≤ 1`, at the parameters `11/4 ≤ m` the strand `cornerZeroOne` is the
sag run backwards, `cornerSag (-(m + 1/4) / 4, -s)`. -/
private theorem zoneOne_sag {q : ℝ × ℝ} (hs : |q.2| ≤ 1) (h : 11 / 4 ≤ q.1) :
    cornerZeroOne q = cornerSag (-(q.1 + 1 / 4) / 4, -q.2) :=
  cornerZeroOne_eq_sag (by linarith) (by linarith)

/-- The plan of the corner of the `0`-smoothing between the northern and the western arm of the
chart of the new crossing, on the window `|m| ≤ 11/4`. -/
private theorem strip_one_two {m s : ℝ} (hm : m ∈ Icc (-(11 / 4) : ℝ) (11 / 4))
    (hs : |s| ≤ 1) :
    (-(1 / 4) ≤ smoothingStrip (axis 1) (axis 2) (m, s) 1 ∧
      smoothingStrip (axis 1) (axis 2) (m, s) 1 ≤ 3 ∧
      (smoothingStrip (axis 1) (axis 2) (m, s) 1 = 3 → m = -(11 / 4))) ∧
    (smoothingStrip (axis 1) (axis 2) (m, s) 0 ≤ 1 / 4 ∧
      -3 ≤ smoothingStrip (axis 1) (axis 2) (m, s) 0 ∧
      (smoothingStrip (axis 1) (axis 2) (m, s) 0 = -3 → m = 11 / 4)) := by
  have e1 : (axis 1).1 = 0 ∧ (axis 1).2 = 1 := by simp [axis]
  have e2 : (axis 2).1 = -1 ∧ (axis 2).2 = 0 := by simp [axis]
  have := smoothingStrip_coord_bounds (d := 1) (d' := 2) (Or.inl (by decide)) hs (by norm_num)
    (by norm_num) hm
  rw [e1.1, e1.2, e2.1, e2.2] at this
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg] at this
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := this
  exact ⟨⟨h1, by linarith, fun he => h3 (by linarith)⟩, by linarith, by linarith,
    fun he => h6 (by linarith)⟩

/-- The western arm and the first half of the finger lie west of the line
`x = -14/5 - 3/80`, and north of the line `y = -14/5 - 1/320`. -/
private theorem fingerOne_plan {q : ℝ × ℝ} (hs : |q.2| ≤ 1) (h : q.1 ≤ -(11 / 4)) :
    (cornerZeroOne q 0 ≤ -(14 / 5) - 3 / 80 ∧
      (cornerZeroOne q 0 = -(14 / 5) - 3 / 80 → q.1 = -(11 / 4))) ∧
    -(14 / 5) - 1 / 320 ≤ cornerZeroOne q 1 := by
  have hy := (cornerFinger_one_mem (q := ((q.1 - 1 / 4) / 4, q.2)) hs).1
  rw [zoneOne_finger hs h, cornerFinger_apply_zero]
  exact ⟨⟨by linarith, fun he => by linarith⟩, hy⟩

/-- The corner in the chart of the new crossing lies east of the line `x = -14/5 - 3/80` and
north of the line `y = -14/5 - 3/80`. -/
private theorem crossOne_plan {q : ℝ × ℝ} (hs : |q.2| ≤ 1)
    (h : q.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4)) :
    (-(14 / 5) - 3 / 80 ≤ cornerZeroOne q 0 ∧
      (cornerZeroOne q 0 = -(14 / 5) - 3 / 80 → q.1 = -(11 / 4))) ∧
    -(14 / 5) - 3 / 80 ≤ cornerZeroOne q 1 ∧
      (cornerZeroOne q 1 = -(14 / 5) - 3 / 80 → q.1 = 11 / 4) := by
  obtain ⟨⟨-, a2, a3⟩, -, b2, b3⟩ := strip_one_two (m := q.1) (s := q.2) h hs
  rw [zoneOne_cross hs h, cornerArc_apply_zero, cornerArc_apply_one]
  exact ⟨⟨by linarith, fun he => a3 (by linarith)⟩, by linarith, fun he => b3 (by linarith)⟩

/-- The second half of the sag and the southern arm lie south of the line
`y = -14/5 - 3/80`, and east of the line `x = -14/5 - 1/320`. -/
private theorem sagOne_plan {q : ℝ × ℝ} (hs : |q.2| ≤ 1) (h : 11 / 4 ≤ q.1) :
    (cornerZeroOne q 1 ≤ -(14 / 5) - 3 / 80 ∧
      (cornerZeroOne q 1 = -(14 / 5) - 3 / 80 → q.1 = 11 / 4)) ∧
    -(14 / 5) - 1 / 320 ≤ cornerZeroOne q 0 := by
  have hx := (cornerSag_zero_mem (q := (-(q.1 + 1 / 4) / 4, -q.2)) (by rwa [abs_neg])).1
  rw [zoneOne_sag hs h, cornerSag_apply_one]
  exact ⟨⟨by linarith, fun he => by linarith⟩, hx⟩

/-! ### Each piece is injective -/

/-- The strand `cornerZeroOne` is injective on the part `m ≤ -11/4` of the strip `|s| ≤ 1`. -/
private theorem injOne_finger {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h : q.1 ≤ -(11 / 4)) (h' : q'.1 ≤ -(11 / 4)) (he : cornerZeroOne q = cornerZeroOne q') :
    q = q' := by
  rw [zoneOne_finger hq h, zoneOne_finger hq' h'] at he
  obtain ⟨e1, e2⟩ := Prod.mk.inj (injective_cornerFinger he)
  exact Prod.ext (by linarith) e2

/-- The strand `cornerZeroOne` is injective on the part `|m| ≤ 11/4` of the strip `|s| ≤ 1`. -/
private theorem injOne_cross {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h : q.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4)) (h' : q'.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4))
    (he : cornerZeroOne q = cornerZeroOne q') : q = q' := by
  rw [zoneOne_cross hq h, zoneOne_cross hq' h'] at he
  exact cornerArc_plan_inj (d := 1) (d' := 2) (Or.inl (by decide)) hq hq' (by rw [he])
    (by rw [he])

/-- The strand `cornerZeroOne` is injective on the part `11/4 ≤ m` of the strip `|s| ≤ 1`. -/
private theorem injOne_sag {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (h : 11 / 4 ≤ q.1) (h' : 11 / 4 ≤ q'.1) (he : cornerZeroOne q = cornerZeroOne q') :
    q = q' := by
  rw [zoneOne_sag hq h, zoneOne_sag hq' h'] at he
  obtain ⟨e1, e2⟩ := Prod.mk.inj (injective_cornerSag he)
  exact Prod.ext (by linarith) (by linarith)

/-! ### The strand -/

/-- The first strand of the `0`-smoothing of the corner model is injective on the band
`|s| ≤ 1`. -/
theorem cornerZeroOne_inj {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1)
    (he : cornerZeroOne q = cornerZeroOne q') : q = q' := by
  have h0 : cornerZeroOne q 0 = cornerZeroOne q' 0 := by rw [he]
  have h1 : cornerZeroOne q 1 = cornerZeroOne q' 1 := by rw [he]
  have zones : ∀ r : ℝ × ℝ, r.1 ≤ -(11 / 4) ∨ r.1 ∈ Icc (-(11 / 4) : ℝ) (11 / 4) ∨
      11 / 4 ≤ r.1 := by
    intro r
    rcases le_total r.1 (-(11 / 4)) with h | h
    · exact Or.inl h
    rcases le_total r.1 (11 / 4) with h' | h'
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr h')
  rcases zones q with z | z | z <;> rcases zones q' with z' | z' | z'
  · exact injOne_finger hq hq' z z' he
  · have a := fingerOne_plan hq z
    have b := crossOne_plan hq' z'
    have e : q'.1 = -(11 / 4) := b.1.2 (by linarith [a.1.1, b.1.1])
    exact injOne_finger hq hq' z e.le he
  · have a := fingerOne_plan hq z
    have b := sagOne_plan hq' z'
    linarith [a.1.1, b.2]
  · have a := crossOne_plan hq z
    have b := fingerOne_plan hq' z'
    have e : q.1 = -(11 / 4) := a.1.2 (by linarith [a.1.1, b.1.1])
    exact injOne_finger hq hq' e.le z' he
  · exact injOne_cross hq hq' z z' he
  · have a := crossOne_plan hq z
    have b := sagOne_plan hq' z'
    have e : q.1 = 11 / 4 := a.2.2 (by linarith [a.2.1, b.1.1])
    exact injOne_sag hq hq' e.ge z' he
  · have a := sagOne_plan hq z
    have b := fingerOne_plan hq' z'
    linarith [a.2, b.1.1]
  · have a := sagOne_plan hq z
    have b := crossOne_plan hq' z'
    have e : q'.1 = 11 / 4 := b.2.2 (by linarith [a.1.1, b.2.1])
    exact injOne_sag hq hq' z e.ge he
  · exact injOne_sag hq hq' z z' he

/-- The strand `t1` is injective on its window (the three zones are separated by the lines
`x = -14/5 - 3/80` and `y = -14/5 - 3/80`; each piece is injective). -/
theorem injOn_cornerZeroOne :
    InjOn cornerZeroOne (Icc (-(63 / 4) : ℝ) (63 / 4) ×ˢ Icc (-1 : ℝ) 1) :=
  fun _ hq _ hq' he => cornerZeroOne_inj (abs_le.2 hq.2) (abs_le.2 hq'.2) he

/-! ### The strand is an immersion -/

/-- The affine change of parameter `x ↦ (x - 1/4) / 4` of the finger has derivative `1/4` at every
point. -/
private theorem hasDerivAt_fingerClock (m : ℝ) :
    HasDerivAt (fun x : ℝ => (x - 1 / 4) / 4) (1 / 4) m :=
  ((hasDerivAt_id m).sub_const (1 / 4)).div_const 4

/-- The affine change of parameter `x ↦ -(x + 1/4) / 4` of the sag has derivative `-1/4` at every
point. -/
private theorem hasDerivAt_sagClock (m : ℝ) :
    HasDerivAt (fun x : ℝ => -(x + 1 / 4) / 4) (-(1 / 4)) m := by
  have h := (((hasDerivAt_id m).add_const (1 / 4)).neg).div_const 4
  rwa [show -(1 : ℝ) / 4 = -(1 / 4) by ring] at h

/-- **The strand `t1` is an immersion** on the closed strip `|s| ≤ 1`: near every point it is
the finger, the corner in the chart of the new crossing, or the sag run through backwards. -/
theorem injective_fderiv_cornerZeroOne (m : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    Function.Injective (fderiv ℝ cornerZeroOne (m, s)) := by
  have hs2 : |s| < 2 := lt_of_le_of_lt hs (by norm_num)
  rcases lt_or_ge m (-2) with h | h
  · rw [(cornerZeroOne_eventuallyEq_finger (q := (m, s)) hs2
      (show m < -(7 / 4) by linarith)).fderiv_eq]
    exact injective_fderiv_clock (Q := cornerFinger) (α := fun x => (x - 1 / 4) / 4)
      (contDiff_cornerFinger.differentiable (by simp) _)
      (hasDerivAt_fingerClock m).differentiableAt
      (by rw [(hasDerivAt_fingerClock m).deriv]; norm_num) (injective_fderiv_cornerFinger _ _)
  rcases lt_or_ge m 2 with h' | h'
  · rw [(cornerZeroOne_eventuallyEq_cross (q := (m, s)) hs2
      (show -(23 / 4) < m by linarith) (show m < 23 / 4 by linarith)).fderiv_eq]
    exact injective_fderiv_cornerArc (Or.inl (by decide)) hs
  · rw [(cornerZeroOne_eventuallyEq_sag (q := (m, s)) hs2
      (show 7 / 4 < m by linarith)).fderiv_eq]
    exact injective_fderiv_clock_neg (Q := cornerSag) (α := fun x => -(x + 1 / 4) / 4)
      (contDiff_cornerSag.differentiable (by simp) _)
      (hasDerivAt_sagClock m).differentiableAt
      (by rw [(hasDerivAt_sagClock m).deriv]; norm_num) (injective_fderiv_cornerSag _ _)

end Skein.KCF
