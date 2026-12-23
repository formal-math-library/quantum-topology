/-
The quarters under a swap of two ends, and blocks that differ by turns about a swap.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Flip
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StandardQuarters
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.SwapReal
import Mathlib.Topology.UrysohnsLemma

/-!
# Relabelling by a swap

A swap of two ends of the pants that commutes with conjugation turns the halves over, so with
half a turn of the fibre it carries the quarters of a standard level to the opposite ones and
permutes the corners. Blocks that arise from others by a turn, a swap and a second turn, the two
turns without winding about each end, are carried by an isotopy to the plain swap of the middle.

## Main definitions

* `Manifold3.SeifertBlocks.swapCorner`: the permutation of the corners.

## Main results

* `Manifold3.SeifertBlocks.swap_im_nonpos_iff`, `Manifold3.SeifertBlocks.odd_swap_shift_iff`
* `Manifold3.SeifertBlocks.mapsTo_signQuarter_swap`,
  `Manifold3.SeifertBlocks.pants_cornerPoint_swap`
* `Manifold3.SeifertBlocks.exists_relabel`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

/-! ### The halves -/

section Halves

variable {σ : ℂ → ℂ} {i : Fin 3} {u₀ : ℝ} {s : Fin 3 → ℤ}

/-- The real axis is kept. -/
theorem swap_im_eq_zero_iff (hσb : BijOn σ domain domain)
    (hσc : ∀ z ∈ domain, σ (conj z) = conj (σ z)) {z : ℂ} (hz : z ∈ domain) :
    (σ z).im = 0 ↔ z.im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.conj_eq_iff_im, ← hσc z hz]
  exact hσb.injOn.eq_iff (conj_mem_domain hz) hz

variable (hi : i ≠ 0) (hσ : ContinuousOn σ domain) (hσb : BijOn σ domain domain)
  (hσc : ∀ z ∈ domain, σ (conj z) = conj (σ z))
  (hσr : ∀ j, ∀ u ≤ u₀, ∀ χ, σ (ring j u χ) = ring (Equiv.swap 0 i j) u (χ + s j * π))

include hi hσ hσb hσc hσr

/-- **A swap turns the halves over.** -/
theorem swap_im_nonpos_iff {z : ℂ} (hz : z ∈ domain) : (σ z).im ≤ 0 ↔ 0 ≤ z.im := by
  set v := min u₀ (-4)
  have hv₀ : v ≤ u₀ := min_le_left _ _
  obtain ⟨hr, hR⟩ := radii_of_le (show v ≤ -2 by linarith [min_le_right u₀ (-4)])
  have hr0 := (innerRadius_mem v).1
  have hsign : ∀ k : ℤ, (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := fun k =>
    (Int.even_or_odd k).imp Even.neg_one_zpow Odd.neg_one_zpow
  -- a point of the upper half near the end that is kept
  obtain ⟨p, hp, hp0, hp1⟩ : ∃ p ∈ domain, 0 < p.im ∧ (σ p).im < 0 := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
    · have hw := ring_mem_domain 2 v (((1 : ℤ) : ℝ) * π)
      have h := (swap_middle_interval_iff hi hσ hσb hσc hσr hw).1 (by
        rw [(ring_int_mul_pi v 1).2.2, zpow_one]
        simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
        constructor <;> linarith)
      rw [hσr 2 v hv₀, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide, if_pos rfl,
        ← add_mul, ← Int.cast_add, (ring_int_mul_pi v _).2.2, Complex.ofReal_re,
        zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one] at h
      have hodd : (-1 : ℝ) ^ s 2 = -1 := by
        rcases hsign (s 2) with e | e
        · rw [e] at h; linarith [h.2]
        · exact e
      refine ⟨ring 2 v (-(π / 2)), ring_mem_domain _ _ _, ?_, ?_⟩
      · simp [ring_im, hr0]
      · rw [hσr 2 v hv₀, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide, ring_im,
          Real.sin_add_int_mul_pi, hodd]
        simp [hr0]
    · have hw := ring_mem_domain 1 v (((0 : ℤ) : ℝ) * π)
      have h := (swap_middle_interval_iff hi hσ hσb hσc hσr hw).1 (by
        rw [(ring_int_mul_pi v 0).2.1, zpow_zero]
        simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
        constructor <;> linarith)
      rw [hσr 1 v hv₀, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide, if_neg (by decide),
        ← add_mul, ← Int.cast_add, (ring_int_mul_pi v _).2.1, Complex.ofReal_re, zero_add] at h
      have hodd : (-1 : ℝ) ^ s 1 = -1 := by
        rcases hsign (s 1) with e | e
        · rw [e] at h; linarith [h.2]
        · exact e
      refine ⟨ring 1 v (-(π / 2)), ring_mem_domain _ _ _, ?_, ?_⟩
      · simp [ring_im, hr0]
      · rw [hσr 1 v hv₀, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide, ring_im,
          Real.sin_add_int_mul_pi, hodd]
        simp [hr0]
  -- so every point of the upper half goes down
  set H : Set ℂ := Metric.ball 0 4 ∩ {w | 0 < w.im}
  have hHd : H ⊆ domain := by
    rintro w ⟨hw, hw0⟩
    refine ⟨hw, ?_⟩
    rintro (rfl | rfl) <;> simp at hw0
  have hH : IsPreconnected H :=
    ((convex_ball 0 4).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hdown : ∀ w ∈ H, (σ w).im < 0 := fun w hw => by
    by_contra hge
    obtain ⟨q, hq, hq0⟩ := hH.intermediate_value (show p ∈ H from ⟨hp.1, hp0⟩) hw
      (Complex.continuous_im.comp_continuousOn (hσ.mono hHd)) ⟨hp1.le, not_lt.1 hge⟩
    exact hq.2.ne' ((swap_im_eq_zero_iff hσb hσc (hHd hq)).1 hq0)
  rcases lt_trichotomy z.im 0 with h | h | h
  · have := hdown (conj z) ⟨(conj_mem_domain hz).1, by simpa using h⟩
    rw [hσc z hz, Complex.conj_im] at this
    exact iff_of_false (by linarith) (by linarith)
  · exact iff_of_true ((swap_im_eq_zero_iff hσb hσc hz).2 h).le h.ge
  · exact iff_of_true (hdown z ⟨hz.1, h⟩).le h.le

/-- A swap turns the halves over, from below. -/
theorem swap_im_nonneg_iff {z : ℂ} (hz : z ∈ domain) : 0 ≤ (σ z).im ↔ z.im ≤ 0 := by
  have h := swap_im_nonpos_iff hi hσ hσb hσc hσr (conj_mem_domain hz)
  rw [hσc z hz] at h
  simpa using h

/-- **The half turns of a swap**: the end that is kept is turned by an odd number of them. -/
theorem odd_swap_shift_iff (j : Fin 3) : Odd (s j) ↔ Equiv.swap 0 i j = j := by
  set v := min u₀ (-4)
  have hr0 := (innerRadius_mem v).1
  have hR : 0 < outerRadius v := by linarith [(outerRadius_mem v).1]
  have h := swap_im_nonpos_iff hi hσ hσb hσc hσr (ring_mem_domain j v (π / 2))
  rw [hσr j v (min_le_left _ _), ring_im, ring_im, Real.sin_add_int_mul_pi, Real.sin_pi_div_two,
    mul_one, mul_one] at h
  obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals
    rcases Int.even_or_odd (s _) with he | he
    · rw [he.neg_one_zpow] at h
      refine iff_of_false (Int.not_odd_iff_even.2 he) ?_
      simp [Equiv.swap_apply_def] at h ⊢ <;>
        first | linarith | linarith [h.1 hr0.le]
    · rw [he.neg_one_zpow] at h
      refine iff_of_true he ?_
      simp [Equiv.swap_apply_def] at h ⊢ <;>
        first | linarith | linarith [h.1 hr0.le] | linarith [h.1 hR.le] | linarith [h.2 hR.le]

end Halves

/-- The permutation of the corners under the swap of the ends `0` and `i`. -/
def swapCorner (i : Fin 3) : Fin 6 → Fin 6 :=
  if i = 1 then ![5, 4, 3, 2, 1, 0] else ![3, 2, 1, 0, 5, 4]

theorem cornerWall_swapCorner {i : Fin 3} (hi : i ≠ 0) (c : Fin 6) :
    cornerWall (swapCorner i c) = Equiv.swap 0 i (cornerWall c) := by
  obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
  all_goals
    fin_cases c <;> simp [swapCorner, cornerWall, Equiv.swap_apply_def]

theorem cornerAngle_swapCorner {i : Fin 3} (hi : i ≠ 0) (c : Fin 6) :
    cornerAngle (swapCorner i c) =
      if Equiv.swap 0 i (cornerWall c) = cornerWall c then π - cornerAngle c else cornerAngle c := by
  obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
  all_goals
    fin_cases c <;> simp [swapCorner, cornerWall, cornerAngle, Equiv.swap_apply_def]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b α' β' a' b' : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {σ : ℂ → ℂ} {i : Fin 3} {u₀ : ℝ} {s : Fin 3 → ℤ}

section Quarters

variable (hi : i ≠ 0) (hσ : ContinuousOn σ domain) (hσb : BijOn σ domain domain)
  (hσc : ∀ z ∈ domain, σ (conj z) = conj (σ z))
  (hσr : ∀ j, ∀ u ≤ u₀, ∀ χ, σ (ring j u χ) = ring (Equiv.swap 0 i j) u (χ + s j * π))

include hi hσ hσb hσc hσr

/-- **Quarters under a swap**: with half a turn of the fibre they go to the opposite ones. -/
theorem mapsTo_signQuarter_swap (B' : SeifertBlocks o α' β' a' b') {u : ℝ} (hu : u ≤ -2)
    {S S' : Set (Fin 3)} (f : C(B'.stdLevel u S, B.stdLevel u S'))
    (hf : ∀ φ, ∀ z ∈ middleRegion u, ∀ x : B'.stdLevel u S, (x : M) = B'.pants (φ, z) →
      (f x : M) = B.pants (φ + π, σ z)) (p q : Bool) :
    MapsTo f (B'.signQuarter (B'.stdLevel u S) p q) (B.signQuarter (B.stdLevel u S') (!p) (!q)) := by
  rintro x ⟨⟨φ, z⟩, ⟨hz, hp, hq⟩, hx⟩
  simp only at hz hp hq
  have hon := (B'.pants_mem_stdLevel hu S hz).1 (hx ▸ x.2)
  refine ⟨(φ + π, σ z), ⟨hσb.mapsTo hz, ?_, ?_⟩, (hf φ z hon.1 x hx.symm).symm⟩
  · cases p <;> simp [boolSign] at hp ⊢ <;> linarith
  · have h1 := swap_im_nonpos_iff hi hσ hσb hσc hσr hz
    have h2 := swap_im_nonneg_iff hi hσ hσb hσc hσr hz
    cases q <;> simp [boolSign] at hq ⊢
    exacts [h2.2 hq, h1.2 hq]

/-- **Corners under a swap**, the sides exchanged. -/
theorem pants_cornerPoint_swap {u : ℝ} (hu₀ : u ≤ u₀) (S : Set (Fin 3)) (c : Fin 6) :
    B.pants ((cornerPoint u S c).1 + π, σ (cornerPoint u S c).2) =
      B.pants (cornerPoint u (Equiv.swap 0 i '' S)ᶜ (swapCorner i c)) := by
  set j := cornerWall c
  have hw : cornerWall (swapCorner i c) = Equiv.swap 0 i j := cornerWall_swapCorner hi c
  have hring : σ (ring j u (cornerAngle c)) =
      ring (Equiv.swap 0 i j) u (cornerAngle (swapCorner i c)) := by
    rw [hσr j u hu₀, cornerAngle_swapCorner hi c]
    have hA : cornerAngle c = 0 ∨ cornerAngle c = π := by fin_cases c <;> simp [cornerAngle]
    split_ifs with he
    · obtain ⟨m, hm⟩ := (odd_swap_shift_iff hi hσ hσb hσc hσr j).2 he
      rcases hA with hA | hA
      · rw [hA, show (0 : ℝ) + s j * π = (π - 0) + m * (2 * π) by rw [hm]; push_cast; ring,
          ring_add_int]
      · rw [hA, show π + s j * π = (π - π) + ((m + 1 : ℤ) : ℝ) * (2 * π) by
          rw [hm]; push_cast; ring, ring_add_int]
    · obtain ⟨m, hm⟩ := Int.not_odd_iff_even.1
        (mt (odd_swap_shift_iff hi hσ hσb hσc hσr j).1 he)
      rw [show cornerAngle c + s j * π = cornerAngle c + m * (2 * π) by rw [hm]; push_cast; ring,
        ring_add_int]
  show B.pants (wallPhase S j + π, σ (ring j u (cornerAngle c))) =
    B.pants (wallPhase _ (cornerWall (swapCorner i c)),
      ring (cornerWall (swapCorner i c)) u (cornerAngle (swapCorner i c)))
  rw [hring, hw]
  refine (B.pants_eq_iff _ _ _ _ (ring_mem_domain _ _ _) (ring_mem_domain _ _ _)).2 ⟨rfl, ?_⟩
  have hmem : Equiv.swap 0 i j ∈ (Equiv.swap 0 i '' S)ᶜ ↔ j ∉ S := by
    rw [mem_compl_iff, (Equiv.swap 0 i).injective.mem_set_image]
  by_cases hj : j ∈ S
  · exact ⟨0, by simp only [wallPhase, if_pos hj, if_neg fun h => hmem.1 h hj]; simp⟩
  · exact ⟨1, by simp only [wallPhase, if_neg hj, if_pos (hmem.2 hj)]; push_cast; ring⟩

end Quarters

/-! ### The argument of a turn about a swap -/

theorem hubCut_conj (c : ℝ) (z : ℂ) : hubCut c (conj z) = hubCut c z := by
  rw [hubCut, hubCut, show ‖conj z - (c : ℂ)‖ = ‖z - c‖ by
    rw [show conj z - (c : ℂ) = conj (z - c) by simp, RCLike.norm_conj]]

theorem turnMap_conj (m : Fin 3 → ℤ) (z : ℂ) : turnMap m (conj z) = conj (turnMap m z) := by
  simp [turnMap, hubOne, hubTwo, hubCut_conj, map_zpow₀, map_div₀, map_ofNat]

/-- The points of the pants in the closed upper half. -/
def closedUpperPants : Set ℂ :=
  domain ∩ {z | 0 ≤ z.im}

/-- A nowhere zero function on the upper half of the pants has a continuous argument. -/
theorem exists_arg_closedUpperPants {G : ℂ → ℂ} (hG : ContinuousOn G closedUpperPants)
    (h0 : ∀ z ∈ closedUpperPants, G z ≠ 0) :
    ∃ f : ℂ → ℝ, ContinuousOn f closedUpperPants ∧
      ∀ z ∈ closedUpperPants, G z = ‖G z‖ * Complex.exp ((f z : ℂ) * Complex.I) := by
  classical
  let p : unitInterval × closedUpperPants → ℂ := fun q =>
    ((1 - (q.1 : ℝ) : ℝ) : ℂ) * Complex.I + ((q.1 : ℝ) : ℂ) * (q.2 : ℂ)
  have hp : ∀ q, p q ∈ closedUpperPants := by
    rintro ⟨⟨r, hr0, hr1⟩, ⟨z, ⟨hz, hz'⟩, (him : 0 ≤ z.im)⟩⟩
    rcases hr1.eq_or_lt with rfl | hlt
    · simpa [p, closedUpperPants] using And.intro (show z ∈ domain from ⟨hz, hz'⟩) him
    have hpim : 0 < (p (⟨r, hr0, hr1⟩, ⟨z, ⟨hz, hz'⟩, him⟩)).im := by
      simp [p]
      nlinarith [mul_nonneg hr0 him]
    refine ⟨⟨?_, fun h => ?_⟩, hpim.le⟩
    · rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 hr1), Real.norm_of_nonneg hr0]
      nlinarith [mul_le_mul_of_nonneg_left hz.le hr0]
    · rcases h with h | h <;> rw [h] at hpim <;> simp at hpim
  have hpc : Continuous p := by fun_prop
  let H : C(unitInterval × closedUpperPants, Circle) :=
    ⟨fun q => ⟨G (p q) / (‖G (p q)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [h0 _ (hp q)])⟩,
      Continuous.subtype_mk ((hG.comp_continuous hpc hp).div
        (Complex.continuous_ofReal.comp (hG.comp_continuous hpc hp).norm)
        fun q => by simpa using h0 _ (hp q)) _⟩
  have hI : Complex.I ∈ closedUpperPants := by
    refine ⟨⟨by simp, ?_⟩, by simp⟩
    rintro (h | h)
    · exact Complex.I_ne_zero h
    · exact absurd (congrArg Complex.im h) (by simp)
  set θ := Complex.arg (G Complex.I)
  have hexp : ∀ (z : ℂ) (hz : z ∈ closedUpperPants) (t : ℝ),
      Circle.exp t = ⟨G z / (‖G z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [h0 z hz])⟩ →
      G z = ‖G z‖ * Complex.exp ((t : ℂ) * Complex.I) := fun z hz t h => by
    rw [← Circle.coe_exp, h, mul_div_cancel₀ _ (by simpa using h0 z hz)]
  have H0 : ∀ x, H (0, x) = Circle.exp ((ContinuousMap.const closedUpperPants θ) x) := fun x =>
    Subtype.ext (by
      have h := Complex.norm_mul_exp_arg_mul_I (G Complex.I)
      show G (p (0, x)) / (‖G (p (0, x))‖ : ℂ) = _
      simp only [p, Set.Icc.coe_zero, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
        zero_mul, add_zero, ContinuousMap.const_apply, Circle.coe_exp]
      rw [div_eq_iff (by simpa using h0 _ hI), mul_comm]
      exact h.symm)
  let L := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const _ θ) H0
  refine ⟨fun z => if h : z ∈ closedUpperPants then L (1, ⟨z, h⟩) else 0, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (L.continuous.comp (f := fun x : closedUpperPants => ((1 : unitInterval), x)) (by fun_prop)).congr
      fun x => ?_
    simp [x.2]
  · simp only [dif_pos hz]
    refine hexp z hz _ ((congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ H0) _).trans ?_)
    exact Subtype.ext (by
      show G (p (1, ⟨z, hz⟩)) / (‖G (p (1, ⟨z, hz⟩))‖ : ℂ) = G z / (‖G z‖ : ℂ)
      simp [p])

/-- A continuous function with values in the multiples of `π` on a preconnected set is constant
there. -/
theorem eq_of_sin_eq_zero {f : ℂ → ℝ} {T : Set ℂ} (hT : IsPreconnected T) (hf : ContinuousOn f T)
    (h : ∀ z ∈ T, Real.sin (f z) = 0) {z w : ℂ} (hz : z ∈ T) (hw : w ∈ T) : f z = f w := by
  by_contra hne
  wlog hlt : f z < f w generalizing z w
  · exact this hw hz (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 (h z hz)
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (h w hw)
  have hmn : m < n := by
    have : (m : ℝ) * π < n * π := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this Real.pi_pos.le
  have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  obtain ⟨y, hy, hy'⟩ := hT.intermediate_value hz hw hf
    (show f z + π / 2 ∈ Icc (f z) (f w) from
      ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  have := h y hy
  rw [hy', ← hm, Real.sin_add_pi_div_two, Real.cos_int_mul_pi] at this
  exact zpow_ne_zero m (by norm_num) this

/-- The windings of a turn about the ends. -/
def turnWinding (m : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![m 1 + m 2, -m 1, -m 2]

section Arg

variable (hσ : ContinuousOn σ domain) (hσb : BijOn σ domain domain)
  (hσc : ∀ z ∈ domain, σ (conj z) = conj (σ z))
  (hσr : ∀ j, ∀ u ≤ u₀, ∀ χ, σ (ring j u χ) = ring (Equiv.swap 0 i j) u (χ + s j * π))

include hσ hσb hσc hσr

/-- **Two turns about a swap without winding** have a continuous common argument on the pants. -/
theorem exists_arg_swap {μ δ : Fin 3 → ℤ}
    (hwind : ∀ j, j ≠ 0 → turnWinding μ j + turnWinding δ (Equiv.swap 0 i j) = 0) :
    ∃ g : ℂ → ℝ, ContinuousOn g domain ∧ ∀ z ∈ domain, ∃ m : ℤ,
      Complex.arg (turnMap μ z) + Complex.arg (turnMap δ (σ z)) = g z + m * (2 * π) := by
  classical
  set G : ℂ → ℂ := fun z => turnMap μ z * turnMap δ (σ z) with hGdef
  have hG0 : ∀ z ∈ domain, G z ≠ 0 := fun z hz =>
    mul_ne_zero (turnMap_ne_zero _ hz) (turnMap_ne_zero _ (hσb.mapsTo hz))
  have hTc : ∀ n, ContinuousOn (turnMap n) domain := fun n w hw =>
    (contDiffAt_turnMap n hw).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G domain := (hTc μ).mul ((hTc δ).comp hσ hσb.mapsTo)
  have hGconj : ∀ z ∈ domain, G (conj z) = conj (G z) := fun z hz => by
    simp [hGdef, turnMap_conj, hσc z hz]
  have hsub : closedUpperPants ⊆ domain := inter_subset_left
  obtain ⟨f, hfc, hf⟩ := exists_arg_closedUpperPants (hGc.mono hsub) fun z hz => hG0 z hz.1
  have hreal : ∀ z ∈ closedUpperPants, (G z).im = 0 → Real.sin (f z) = 0 := fun z hz h => by
    rw [hf z hz, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h
    exact (mul_eq_zero.1 h).resolve_left (norm_ne_zero_iff.2 (hG0 z hz.1))
  have haxis : ∀ z ∈ domain, z.im = 0 → (G z).im = 0 := fun z hz h => by
    rw [← Complex.conj_eq_iff_im, ← hGconj z hz, Complex.conj_eq_iff_im.2 h]
  set v := min u₀ (-4)
  have hv₀ : v ≤ u₀ := min_le_left _ _
  have hv : v ≤ -2 := by linarith [min_le_right u₀ (-4)]
  obtain ⟨hr, hR⟩ := radii_of_le hv
  have hr0 := (innerRadius_mem v).1
  -- on the half circles about the holes nothing turns
  have hsemi : ∀ j : Fin 3, j ≠ 0 → f (ring j v (-π)) = f (ring j v 0) := by
    intro j hj
    have hup : ∀ χ ∈ Icc (-π) 0, ring j v χ ∈ closedUpperPants := fun χ hχ =>
      ⟨ring_mem_domain _ _ _, by
        show 0 ≤ (ring j v χ).im
        rw [ring_im]
        have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hχ.2 hχ.1
        obtain rfl | rfl : j = 1 ∨ j = 2 := by fin_cases j <;> simp at hj ⊢
        all_goals simp; nlinarith⟩
    refine eq_of_sin_eq_zero (T := (fun χ => ring j v χ) '' Icc (-π) 0)
      (isPreconnected_Icc.image _ ((contDiff_ring j).continuous.comp
        (f := fun χ : ℝ => (v, χ)) (by fun_prop)).continuousOn)
      (hfc.mono (image_subset_iff.2 hup)) ?_ (mem_image_of_mem _ ⟨le_rfl, by linarith [Real.pi_pos]⟩)
      (mem_image_of_mem _ ⟨by linarith [Real.pi_pos], le_rfl⟩)
    rintro _ ⟨χ, hχ, rfl⟩
    refine hreal _ (hup χ hχ) ?_
    obtain ⟨r₁, -, h1⟩ := exists_turnMap_ring μ hv j χ
    obtain ⟨r₂, -, h2⟩ := exists_turnMap_ring δ hv (Equiv.swap 0 i j) (χ + s j * π)
    have hw : (turnWinding μ j : ℝ) + turnWinding δ (Equiv.swap 0 i j) = 0 := by
      exact_mod_cast hwind j hj
    simp only [hGdef]
    rw [hσr j v hv₀, h1, h2, mul_mul_mul_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    refine mul_eq_zero_of_right _ (Real.sin_eq_zero_iff.2 ⟨(![μ 2, 0, μ 2] j : ℤ) +
      turnWinding δ (Equiv.swap 0 i j) * s j + (![δ 2, 0, δ 2] (Equiv.swap 0 i j) : ℤ), ?_⟩)
    simp only [turnWinding] at hw ⊢
    push_cast
    linear_combination -χ * hw
  -- one value on the real axis
  have hintv : ∀ (a b x y : ℝ), (∀ t ∈ Ioo a b, (t : ℂ) ∈ domain) → x ∈ Ioo a b → y ∈ Ioo a b →
      f x = f y := fun a b x y hd hx hy => by
    refine eq_of_sin_eq_zero (T := Complex.ofReal '' Ioo a b)
      (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn)
      (hfc.mono (image_subset_iff.2 fun t ht => ⟨hd t ht, by simp⟩)) ?_
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    rintro _ ⟨t, ht, rfl⟩
    exact hreal _ ⟨hd t ht, by simp⟩ (haxis _ (hd t ht) (by simp))
  have hmem : ∀ x : ℝ, (x : ℂ) ∈ domain ↔ |x| < 4 ∧ x ≠ 0 ∧ x ≠ 3 / 4 := fun x => by
    simp only [domain, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, mem_insert_iff,
      mem_singleton_iff, not_or, Complex.ofReal_eq_zero, Complex.ofReal_inj, Complex.norm_real,
      Real.norm_eq_abs]
  have he : ∀ k : ℤ, ring 1 v (k * π) = (((-1 : ℝ) ^ k * innerRadius v : ℝ) : ℂ) ∧
      ring 2 v (k * π) = ((3 / 4 + (-1 : ℝ) ^ k * innerRadius v : ℝ) : ℂ) :=
    fun k => (ring_int_mul_pi v k).2
  set x₀ : ℂ := ((innerRadius v : ℝ) : ℂ) with hx₀
  set c := f x₀
  have h10 : ring 1 v 0 = x₀ := by simpa using (he 0).1
  have h20 : ring 2 v 0 = ((3 / 4 + innerRadius v : ℝ) : ℂ) := by simpa using (he 0).2
  have h11 : ring 1 v (-π) = ((-innerRadius v : ℝ) : ℂ) := by simpa using (he (-1)).1
  have h21 : ring 2 v (-π) = ((3 / 4 - innerRadius v : ℝ) : ℂ) := by
    simpa [← sub_eq_add_neg] using (he (-1)).2
  have hall : ∀ z ∈ domain, z.im = 0 → f z = c := by
    intro z hz hz0
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl (by simp [hz0])⟩
    obtain ⟨h4, hx0, hx1⟩ := (hmem x).1 hz
    rw [abs_lt] at h4
    have hd : ∀ a b : ℝ, -4 ≤ a → b ≤ 4 → (b ≤ 0 ∨ (0 ≤ a ∧ b ≤ 3 / 4) ∨ 3 / 4 ≤ a) →
        ∀ t ∈ Ioo a b, (t : ℂ) ∈ domain := fun a b ha hb h t ht => (hmem t).2 ⟨abs_lt.2
      ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by rcases h with h | ⟨h, h'⟩ | h <;> intro e <;> linarith [ht.1, ht.2],
      by rcases h with h | ⟨h, h'⟩ | h <;> intro e <;> linarith [ht.1, ht.2]⟩
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [hintv (-4) 0 x (-innerRadius v) (hd _ _ le_rfl (by norm_num) (Or.inl le_rfl))
        ⟨h4.1, h⟩ ⟨by linarith, by linarith⟩, ← h11, hsemi 1 (by decide), h10]
    rcases lt_or_gt_of_ne hx1 with h' | h'
    · exact hintv 0 (3 / 4) x (innerRadius v)
        (hd _ _ (by norm_num) (by norm_num) (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩))) ⟨h, h'⟩
        ⟨hr0, by linarith⟩
    · rw [hintv (3 / 4) 4 x (3 / 4 + innerRadius v)
        (hd _ _ (by norm_num) le_rfl (Or.inr (Or.inr le_rfl))) ⟨h', h4.2⟩
        ⟨by linarith, by linarith⟩, ← h20, ← hsemi 2 (by decide), h21]
      exact hintv 0 (3 / 4) (3 / 4 - innerRadius v) (innerRadius v)
        (hd _ _ (by norm_num) (by norm_num) (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)))
        ⟨by linarith, by linarith⟩ ⟨hr0, by linarith⟩
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (hreal x₀ ⟨h10 ▸ ring_mem_domain _ _ _, by simp [hx₀]⟩
    (haxis _ (h10 ▸ ring_mem_domain _ _ _) (by simp [hx₀])))
  -- reflect
  set g : ℂ → ℝ := fun z => if 0 ≤ z.im then f z else 2 * c - f (conj z) with hgdef
  refine ⟨g, ?_, fun z hz => ?_⟩
  · refine ContinuousOn.if (fun z hz => ?_) (hfc.mono ?_) ?_
    · have hz0 : z.im = 0 := ((frontier_le_subset_eq continuous_const Complex.continuous_im) hz.2).symm
      rw [show conj z = z from Complex.conj_eq_iff_im.2 hz0, hall z hz.1 hz0]
      ring
    · rintro z ⟨hz, hz'⟩
      rw [(isClosed_le continuous_const Complex.continuous_im).closure_eq] at hz'
      exact ⟨hz, hz'⟩
    · refine continuousOn_const.sub (hfc.comp Complex.continuous_conj.continuousOn ?_)
      rintro z ⟨hz, hz'⟩
      simp only [not_le] at hz'
      exact ⟨conj_mem_domain hz, by
        simpa using (closure_lt_subset_le Complex.continuous_im continuous_const) hz'⟩
  -- the argument
  have hgz : G z = ‖G z‖ * Complex.exp ((g z : ℂ) * Complex.I) := by
    simp only [hgdef]
    split_ifs with h
    · exact hf z ⟨hz, h⟩
    · have h' : conj z ∈ closedUpperPants := ⟨conj_mem_domain hz, by simp; linarith⟩
      have e := congrArg conj (hf _ h')
      rw [hGconj z hz, Complex.conj_conj, RCLike.norm_conj, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I] at e
      refine e.trans ?_
      congr 1
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
      show _ = ((2 * f x₀ - f (conj z) : ℝ) : ℂ) * Complex.I + _
      rw [← hn]
      push_cast
      ring
  have hpol : G z = ‖G z‖ * Complex.exp (((Complex.arg (turnMap μ z) +
      Complex.arg (turnMap δ (σ z)) : ℝ) : ℂ) * Complex.I) := by
    simp only [hGdef]
    rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add,
      mul_mul_mul_comm, Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
  exact Circle.exp_eq_exp.1 (Subtype.ext (by
    rw [Circle.coe_exp, Circle.coe_exp]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hG0 z hz)))
      (hpol.symm.trans hgz)))

end Arg

/-! ### Relabelling -/

/-- A cut-off that is `1` on the middle and supported in a compact part of the pants. -/
theorem exists_middle_cutoff (u : ℝ) :
    ∃ (ρ : ℂ → ℝ) (K : Set ℂ), Continuous ρ ∧ IsCompact K ∧ K ⊆ domain ∧
      (∀ z ∈ middleRegion u, ρ z = 1) ∧ ∀ z ∉ K, ρ z = 0 := by
  have hc : ∀ w, IsCompact (middleRegion w) := fun w =>
    (isCompact_closedBall (0 : ℂ) (outerRadius w)).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_const
          (continuous_norm.comp (continuous_sub_right Sweep.hole)))))
      fun z hz => mem_closedBall_zero_iff.2 hz.1
  set T : Set ℂ := {z | outerRadius (u - 1) ≤ ‖z‖} ∪
    ({z | ‖z‖ ≤ innerRadius (u - 1)} ∪ {z | ‖z - Sweep.hole‖ ≤ innerRadius (u - 1)})
  have hT : IsClosed T := (isClosed_le continuous_const continuous_norm).union
    ((isClosed_le continuous_norm continuous_const).union
      (isClosed_le (continuous_norm.comp (continuous_sub_right Sweep.hole)) continuous_const))
  have hlt : u - 1 < u := by linarith
  have hdis : Disjoint (middleRegion u) T := disjoint_left.2 fun z ⟨h1, h2, h3⟩ => by
    rintro (h | h | h)
    · linarith [strictAnti_outerRadius hlt, show outerRadius (u - 1) ≤ ‖z‖ from h]
    · linarith [strictMono_innerRadius hlt, show ‖z‖ ≤ innerRadius (u - 1) from h]
    · linarith [strictMono_innerRadius hlt, show ‖z - Sweep.hole‖ ≤ innerRadius (u - 1) from h]
  obtain ⟨ρ, h1, h0, -, -⟩ := exists_continuous_one_zero_of_isCompact (hc u) hT hdis
  refine ⟨ρ, middleRegion (u - 1), ρ.continuous, hc _, middleRegion_subset_domain _,
    fun z hz => h1 hz, fun z hz => h0 ?_⟩
  by_contra hn
  simp only [T, mem_union, mem_ofPred_eq, not_or, not_le] at hn
  exact hz ⟨hn.1.le, hn.2.1.le, hn.2.2.le⟩

variable [T2Space M]

/-- **Relabelling**: if blocks `B''` come from `B` by a turn, a swap with half a turn of the fibre
and a second turn, without winding about the holes together, an isotopy carries `B''` to the
plain swap of `B` over the middle. -/
theorem exists_relabel (B'' : SeifertBlocks o α' β' a' b') (hσ : ContinuousOn σ domain)
    (hσb : BijOn σ domain domain) (hσc : ∀ z ∈ domain, σ (conj z) = conj (σ z))
    (hσr : ∀ j, ∀ u ≤ u₀, ∀ χ, σ (ring j u χ) = ring (Equiv.swap 0 i j) u (χ + s j * π))
    {μ δ : Fin 3 → ℤ}
    (hwind : ∀ j, j ≠ 0 → turnWinding μ j + turnWinding δ (Equiv.swap 0 i j) = 0)
    (hpants : ∀ φ, ∀ z ∈ domain, B''.pants (φ, z) =
      B.pants (φ + Complex.arg (turnMap μ z) + π + Complex.arg (turnMap δ (σ z)), σ z))
    (hcore : ∀ j, ∃ d : ℝ, ∀ t, B''.torus j (t, 0) = B.torus (Equiv.swap 0 i j) (t + d, 0))
    {u : ℝ} (hu : u ≤ -2) (hu₀ : u ≤ u₀) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      (∀ S h, k '' B''.stdSide u S h = B.stdSide u (Equiv.swap 0 i '' S) (-h)) ∧
      ∀ φ, ∀ z ∈ middleRegion u, k (B''.pants (φ, z)) = B.pants (φ + π, σ z) := by
  obtain ⟨g, hgc, hg⟩ := exists_arg_swap hσ hσb hσc hσr hwind
  obtain ⟨ρ, K, hρc, hK, hKd, hρ1, hρ0⟩ := exists_middle_cutoff u
  let F : unitInterval → ℝ × ℂ → ℝ × ℂ := fun t p => (p.1 - t * (ρ p.2 * g p.2), p.2)
  have hF : ContinuousOn (fun q : unitInterval × (ℝ × ℂ) => F q.1 q.2) (univ ×ˢ (univ ×ˢ domain)) := by
    have h1 : ContinuousOn (fun q : unitInterval × (ℝ × ℂ) => g q.2.2) (univ ×ˢ (univ ×ˢ domain)) :=
      hgc.comp (f := fun q : unitInterval × (ℝ × ℂ) => q.2.2) (by fun_prop) fun q hq => hq.2.2
    exact (ContinuousOn.sub (by fun_prop) (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.mul (by fun_prop) h1))).prodMk (by fun_prop)
  obtain ⟨k, hk, hkp, hko⟩ := B''.exists_isotopic_of_family hF
    (fun t => BijOn.mk (fun p hp => hp)
      (fun p _ q _ h => by
        simp only [F, Prod.mk.injEq] at h
        exact Prod.ext (by rw [h.2] at h; linarith [h.1]) h.2)
      fun p hp => ⟨(p.1 + t * (ρ p.2 * g p.2), p.2), hp, by simp [F]⟩)
    (fun t φ z _ m => Prod.ext (by simp [F]; ring) rfl)
    (fun φ z _ => by simp [F]) hK hKd fun t φ z _ hzK => by simp [F, hρ0 z hzK]
  have hcorefix : ∀ j t, k (B''.torus j (t, 0)) = B''.torus j (t, 0) := fun j t =>
    hko _ fun ⟨⟨φ, z⟩, ⟨_, hz⟩, h⟩ => B''.torus_zero_ne j t φ z (hKd hz) h.symm
  -- the image of a point of the pants
  have himg : ∀ φ, ∀ z ∈ domain, ∃ ψ, k (B''.pants (φ, z)) = B.pants (ψ + π, σ z) ∧
      (z ∈ middleRegion u → ∃ m : ℤ, ψ = φ + m * (2 * π)) := fun φ z hz => by
    refine ⟨φ - ρ z * g z + Complex.arg (turnMap μ z) + Complex.arg (turnMap δ (σ z)), ?_,
      fun hm => ?_⟩
    · rw [hkp φ z hz, show F 1 (φ, z) = (φ - ρ z * g z, z) by simp [F], hpants _ z hz]
      congr 2
      ring
    · obtain ⟨m, hm'⟩ := hg z hz
      exact ⟨m, by rw [hρ1 z hm]; linarith⟩
  refine ⟨k, hk, fun S h => ?_, fun φ z hm => ?_⟩
  swap
  · have hz := middleRegion_subset_domain u hm
    obtain ⟨ψ, hψ, hψm⟩ := himg φ z hz
    obtain ⟨m, rfl⟩ := hψm hm
    rw [hψ]
    exact (B.pants_eq_iff _ _ _ _ (hσb.mapsTo hz) (hσb.mapsTo hz)).2 ⟨rfl, m, by ring⟩
  set e := Equiv.swap (0 : Fin 3) i
  suffices hiff : ∀ x, k x ∈ B.stdSide u (e '' S) (-h) ↔ x ∈ B''.stdSide u S h from
    Subset.antisymm (image_subset_iff.2 fun x hx => (hiff x).2 hx) fun y hy =>
      ⟨k.symm y, (hiff _).1 (by rwa [k.apply_symm_apply]), k.apply_symm_apply y⟩
  intro x
  rcases B''.cover x with ⟨φ, z, hz, rfl⟩ | ⟨j, t, rfl⟩
  · obtain ⟨ψ, hψ, hψm⟩ := himg φ z hz
    rw [hψ, B.pants_mem_stdSide_iff (hσb.mapsTo hz), B''.pants_mem_stdSide_iff hz,
      mem_middleRegion_swap_iff e.surjective hσb hσr hu hu₀ hz, exists_mem_image,
      exists_congr fun j => and_congr_right fun _ => collarEnd_swap_iff hσb hσr hu hu₀ j hz]
    refine or_congr_right (and_congr_right fun hm => ?_)
    obtain ⟨m, rfl⟩ := hψm hm
    rw [Real.cos_add_pi, Real.cos_add_int_mul_two_pi, neg_mul_neg]
  · obtain ⟨d, hd⟩ := hcore j
    rw [hcorefix, B''.core_mem_stdSide_iff, hd, B.core_mem_stdSide_iff,
      e.injective.mem_set_image]

end Manifold3.SeifertBlocks

end
