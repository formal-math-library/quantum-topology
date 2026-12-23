import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimLine
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Collar
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Discs
import Canon.Lemmas.BordismPresentation.StringNet.Normal.RimChange
import Canon.Lemmas.Published5.StringNet.CollarExamples
import Canon.Lemmas.Published5.StringNet.PlaneCollars
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Polar coordinates round the centre of the square

The cylinder is embedded in the plane round the centre of the unit square. Downwards it runs into
the centre, the circle at each integer height is the rim of a square, run clockwise, and a square is
half as large as the next one above it. One strand runs straight up to the middle of the top side.

## Main definitions and results

* `RefinedNotions.StringNet.polar`: the map of the cylinder.
* `RefinedNotions.StringNet.isSurfaceEmbedding_polar`: it is an embedding of oriented surfaces.
* `RefinedNotions.StringNet.range_polar`: only the centre is missing.
* `RefinedNotions.StringNet.image_polar`: the part up to the height zero is the square.
* `RefinedNotions.StringNet.exists_collarMap`: the cylinder embedded in the open square.
-/

open Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet

namespace RefinedNotions.StringNet

section Radius

/-- The size of the square at a height: `2 ^ n` at an integer `n` and affine in between. -/
noncomputable def radius (y : ℝ) : ℝ :=
  2 ^ ⌊y⌋ * (1 + Int.fract y)

theorem radius_pos (y : ℝ) : 0 < radius y :=
  mul_pos (by positivity) (by linarith [Int.fract_nonneg y])

theorem radius_eq {n : ℤ} {y : ℝ} (h : y ∈ Icc (n : ℝ) (n + 1)) :
    radius y = 2 ^ n * (1 + (y - n)) := by
  rcases h.2.lt_or_eq with h' | rfl
  · rw [radius, Int.fract, Int.floor_eq_iff.2 ⟨h.1, h'⟩]
  · have h1 : ⌊(n : ℝ) + 1⌋ = n + 1 := by exact_mod_cast Int.floor_intCast (n + 1)
    rw [radius, Int.fract, h1, zpow_add_one₀ two_ne_zero]
    push_cast
    ring

theorem radius_intCast (n : ℤ) : radius n = 2 ^ n := by
  rw [radius_eq ⟨le_rfl, by linarith⟩, sub_self, add_zero, mul_one]

theorem strictMono_radius : StrictMono radius := fun x y h => by
  have h2 : ∀ n : ℤ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have hx := Int.fract_lt_one x
  rcases (Int.floor_mono h.le).eq_or_lt with e | hlt
  · have : Int.fract x < Int.fract y := by
      rw [Int.fract, Int.fract, e]
      linarith
    rw [radius, radius, e]
    exact mul_lt_mul_of_pos_left (by linarith) (h2 _)
  · calc radius x < 2 ^ ⌊x⌋ * 2 := mul_lt_mul_of_pos_left (by linarith) (h2 _)
      _ = 2 ^ (⌊x⌋ + 1) := (zpow_add_one₀ two_ne_zero _).symm
      _ ≤ 2 ^ ⌊y⌋ := zpow_le_zpow_right₀ one_le_two (by lia)
      _ ≤ radius y := le_mul_of_one_le_right (h2 _).le (by linarith [Int.fract_nonneg y])

theorem exists_radius_eq {r : ℝ} (hr : 0 < r) : ∃ y, radius y = r := by
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow hr one_lt_two
  have hn : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨n + (r / 2 ^ n - 1), ?_⟩
  have h3 : 1 ≤ r / 2 ^ n := (one_le_div hn).2 h1
  have h4 : r / 2 ^ n ≤ 2 := (div_le_iff₀ hn).2 (by
    rw [zpow_add_one₀ two_ne_zero] at h2
    linarith)
  rw [radius_eq (n := n) ⟨by linarith, by linarith⟩]
  field_simp
  ring

theorem continuous_radius : Continuous radius :=
  continuous_iff_continuousAt.2 fun y => by
    refine continuousAt_of_monotoneOn_of_exists_between (strictMono_radius.monotone.monotoneOn univ)
      univ_mem (fun b hb => ?_) fun b hb => ?_
    · obtain ⟨r, h1, h2⟩ := exists_between (max_lt hb (radius_pos y))
      obtain ⟨x, rfl⟩ := exists_radius_eq ((le_max_right _ _).trans_lt h1)
      exact ⟨x, mem_univ x, (le_max_left _ _).trans_lt h1, h2⟩
    · obtain ⟨r, h1, h2⟩ := exists_between hb
      obtain ⟨x, rfl⟩ := exists_radius_eq ((radius_pos y).trans h1)
      exact ⟨x, mem_univ x, h1, h2⟩

end Radius

section Angle

/-- The angle on the square at the height `y` of the strand `x`. At integer heights it is `x`, and
so it is on the strands through the corners of the squares and the middles of their sides. -/
noncomputable def angle (x y : ℝ) : ℝ :=
  (⌊8 * x⌋ + max (Int.fract (8 * x)) (2 * Int.fract (8 * x) + Int.fract y - 1) /
    (1 + Int.fract y)) / 8

theorem angle_eq {j : ℤ} {x : ℝ} (h : 8 * x ∈ Icc (j : ℝ) (j + 1)) (y : ℝ) :
    angle x y = (j + max (8 * x - j) (2 * (8 * x - j) + Int.fract y - 1) /
      (1 + Int.fract y)) / 8 := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  rcases h.2.lt_or_eq with h' | h'
  · rw [angle, Int.fract, Int.floor_eq_iff.2 ⟨h.1, h'⟩]
  · have h2 : ⌊8 * x⌋ = j + 1 := by
      rw [h']
      exact_mod_cast Int.floor_intCast (j + 1)
    rw [angle, Int.fract, h2, h']
    push_cast
    rw [sub_self, add_sub_cancel_left, max_eq_left (by linarith), max_eq_right (by linarith),
      zero_div, add_zero, mul_one, add_sub_right_comm, show (2 : ℝ) - 1 = 1 by norm_num,
      div_self (by linarith)]

theorem angle_add_intCast (x y : ℝ) (m : ℤ) : angle (x + m) y = angle x y + m := by
  have h : 8 * (x + m) = 8 * x + (8 * m : ℤ) := by
    push_cast
    ring
  rw [angle, angle, h, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

theorem angle_mem {j : ℤ} {x : ℝ} (h : 8 * x ∈ Ico (j : ℝ) (j + 1)) (y : ℝ) :
    8 * angle x y ∈ Ico (j : ℝ) (j + 1) := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  rw [angle_eq (Ico_subset_Icc_self h), mul_div_cancel₀ _ (by norm_num)]
  have h2 : 0 < 1 + Int.fract y := by linarith
  refine ⟨le_add_of_nonneg_right (div_nonneg (le_max_of_le_left (by linarith [h.1])) h2.le),
    add_lt_add_right ((div_lt_one h2).2 (max_lt (by linarith [h.2]) (by linarith [h.2]))) _⟩

theorem strictMono_angle (y : ℝ) : StrictMono (angle · y) := fun x x' h => by
  have hx : ∀ x : ℝ, 8 * x ∈ Ico (⌊8 * x⌋ : ℝ) (⌊8 * x⌋ + 1) := fun x =>
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have h2 : 0 < 1 + Int.fract y := by linarith [Int.fract_nonneg y]
  rcases (Int.floor_mono (by linarith : 8 * x ≤ 8 * x')).eq_or_lt with e | hlt
  · have h3 : Int.fract (8 * x) < Int.fract (8 * x') := by
      rw [Int.fract, Int.fract, e]
      linarith
    simp only [angle, e]
    gcongr
    exact max_lt_max h3 (by linarith)
  · have h3 : (⌊8 * x⌋ : ℝ) + 1 ≤ ⌊8 * x'⌋ := by exact_mod_cast hlt
    have h4 : 8 * angle x y < 8 * angle x' y :=
      ((angle_mem (hx x) y).2.trans_le h3).trans_le (angle_mem (hx x') y).1
    linarith

theorem exists_angle_eq (u y : ℝ) : ∃ x, angle x y = u := by
  set s := Int.fract y with hs
  have h0 : 0 ≤ s := Int.fract_nonneg y
  have h1 : s < 1 := Int.fract_lt_one y
  set q := Int.fract (8 * u) * (1 + s) with hq
  have hq0 : 0 ≤ q := mul_nonneg (Int.fract_nonneg _) (by linarith)
  have hq1 : q ≤ 1 + s := mul_le_of_le_one_left (by linarith) (Int.fract_lt_one _).le
  have ht : 8 * ((⌊8 * u⌋ + min q ((q + 1 - s) / 2)) / 8) - ⌊8 * u⌋ = min q ((q + 1 - s) / 2) := by
    ring
  have hm0 : 0 ≤ min q ((q + 1 - s) / 2) := le_min hq0 (by linarith)
  have hm1 : min q ((q + 1 - s) / 2) ≤ 1 := (min_le_right _ _).trans (by linarith)
  refine ⟨(⌊8 * u⌋ + min q ((q + 1 - s) / 2)) / 8, ?_⟩
  rw [angle_eq (j := ⌊8 * u⌋) ⟨by linarith, by linarith⟩, ht, ← hs]
  have h3 : max (min q ((q + 1 - s) / 2)) (2 * min q ((q + 1 - s) / 2) + s - 1) = q := by
    rcases le_total q ((q + 1 - s) / 2) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring
  rw [h3, hq, mul_div_cancel_right₀ _ (by linarith), Int.floor_add_fract]
  ring

theorem continuous_angle : Continuous fun p : ℝ × ℝ => angle p.1 p.2 := by
  set g : ℝ → ℝ → ℝ := fun t s => max 0 (min (t * s) ((1 - t) * (1 - s))) / (8 * (1 + s)) with hg
  have e : ∀ p : ℝ × ℝ, angle p.1 p.2 = p.1 - g (Int.fract (8 * p.1)) (Int.fract p.2) := fun p => by
    have h : p.1 = (⌊8 * p.1⌋ + Int.fract (8 * p.1)) / 8 := by
      rw [Int.floor_add_fract]
      ring
    have t0 := Int.fract_nonneg (8 * p.1)
    have t1 := Int.fract_lt_one (8 * p.1)
    have s0 := Int.fract_nonneg p.2
    have s1 := Int.fract_lt_one p.2
    nth_rw 2 [h]
    rw [angle, hg]
    set t := Int.fract (8 * p.1)
    set s := Int.fract p.2
    have hs : 1 + s ≠ 0 := by linarith
    dsimp only
    rw [max_eq_right (le_min (mul_nonneg t0 s0) (mul_nonneg (by linarith) (by linarith)))]
    rcases le_total t (2 * t + s - 1) with h' | h'
    · rw [max_eq_right h', min_eq_right (by nlinarith)]
      field_simp
      ring
    · rw [max_eq_left h', min_eq_left (by nlinarith)]
      field_simp
      ring
  have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => g q.2 (Int.fract q.1.2) := by
    refine ContinuousOn.comp_fract (f := fun (q : (ℝ × ℝ) × ℝ) s => g q.2 s) ?_ (by fun_prop)
      fun q => by simp [hg]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_
    have : 0 ≤ q.2 := hq.2.1
    positivity
  exact (continuous_fst.sub (ContinuousOn.comp_fract (f := fun (p : ℝ × ℝ) t => g t (Int.fract p.2))
    h1.continuousOn (by fun_prop) fun p => by simp [hg])).congr fun p => (e p).symm

end Angle

section Lift

/-- The rim on each side of the square, read from the centre and run through again and again. -/
theorem rim_fract {k : ℤ} {u : ℝ} (h : 4 * u ∈ Icc (k : ℝ) (k + 1)) :
    rim (Int.fract u) = Complex.I ^ k * ⟨4 * u - k - 1 / 2, -1 / 2⟩ + squareCentre := by
  have key : ∀ {k : ℤ} {u : ℝ}, 4 * u ∈ Ico (k : ℝ) (k + 1) →
      rim (Int.fract u) = Complex.I ^ k * ⟨4 * u - k - 1 / 2, -1 / 2⟩ + squareCentre := by
    intro k u h
    obtain ⟨q, m, rfl⟩ : ∃ (q : ℤ) (m : Fin 4), k = 4 * q + m := ⟨k / 4, ⟨(k % 4).toNat, by lia⟩, by
      simp only
      lia⟩
    have hm : (m.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast m.2
    have hm0 : (0 : ℝ) ≤ m.1 := by positivity
    push_cast at h
    have hf : Int.fract u = u - q := by
      rw [Int.fract, Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩]
    have hI : Complex.I ^ (4 * q + m.1 : ℤ) = Complex.I ^ m.1 := by
      rw [zpow_add₀ Complex.I_ne_zero, zpow_mul, zpow_natCast]
      have : Complex.I ^ (4 : ℤ) = 1 := by exact_mod_cast Complex.I_pow_four
      rw [this, one_zpow, one_mul]
    rw [hf, rim_quarter m ⟨by linarith [h.1], by linarith [h.2]⟩, hI]
    fin_cases m <;> apply Complex.ext <;> simp [pow_succ] <;> ring
  rcases h.2.lt_or_eq with h' | h'
  · exact key ⟨h.1, h'⟩
  · rw [key (k := k + 1) ⟨by push_cast; exact h'.ge, by push_cast; linarith⟩,
      zpow_add_one₀ Complex.I_ne_zero, mul_assoc, h']
    congr 2
    apply Complex.ext <;> simp <;> ring

theorem continuous_rim_fract : Continuous fun u : ℝ => rim (Int.fract u) :=
  ContinuousOn.comp_fract'' continuous_rim.continuousOn (RimLoop.rim_zero.trans
    RimLoop.rim_one.symm)

/-- The map of the cylinder on pairs of a number and a height. -/
noncomputable def polarLift (z : ℂ) : ℂ :=
  AffineMap.homothety squareCentre (radius z.im) (rim (Int.fract (9 / 8 - angle z.re z.im)))

theorem continuous_polarLift : Continuous polarLift := by
  have h1 : Continuous fun z : ℂ => rim (Int.fract (9 / 8 - angle z.re z.im)) :=
    continuous_rim_fract.comp (continuous_const.sub
      (continuous_angle.comp (Complex.continuous_re.prodMk Complex.continuous_im)))
  have h2 := continuous_radius.comp Complex.continuous_im
  exact ((h2.smul (h1.sub continuous_const)).add continuous_const :)

theorem polarLift_add_intCast (z : ℂ) (m : ℤ) : polarLift (z + m) = polarLift z := by
  rw [polarLift, Complex.add_re, Complex.intCast_re, Complex.add_im, Complex.intCast_im, add_zero,
    angle_add_intCast, ← sub_sub, Int.fract_sub_intCast, polarLift]

theorem exists_upper (a b c d e : ℝ) : ∃ A : ℂ →ᵃ[ℝ] ℂ, LinearMap.det A.linear = a * d ∧
    ∀ z, A z = ⟨a * z.re + b * z.im + c, d * z.im + e⟩ := by
  refine ⟨(Complex.reLm.smulRight (⟨a, 0⟩ : ℂ) + Complex.imLm.smulRight (⟨b, d⟩ : ℂ)).toAffineMap +
    AffineMap.const ℝ ℂ ⟨c, e⟩, ?_, fun z => ?_⟩
  · rw [det_eq_cross]
    simp [cross]
  · apply Complex.ext <;> simp <;> ring

/-- Over a triangle the map is affine and preserves the orientation. -/
theorem exists_piece (j n : ℤ) (b : Fin 2) : ∃ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear ∧
    ∀ z : ℂ, ⌊8 * z.re⌋ = j → ⌊z.im⌋ = n →
      (max (8 * z.re - j) (2 * (8 * z.re - j) + (z.im - n) - 1) =
        (b.1 + 1) * (8 * z.re - j) + b.1 * (z.im - n - 1)) → polarLift z = A z := by
  obtain ⟨i, ε, rfl⟩ : ∃ (i : ℤ) (ε : Fin 2), j = 2 * i + ε := ⟨j / 2, ⟨(j % 2).toNat, by lia⟩, by
    simp only
    lia⟩
  have hε : (0 : ℝ) ≤ ε.1 ∧ (ε.1 : ℝ) ≤ 1 := ⟨by positivity, by exact_mod_cast ε.is_le⟩
  obtain ⟨A, hA, h⟩ := exists_upper (-4 * (b.1 + 1)) ((ε.1 - b.1) / 2)
    ((ε.1 * (1 - n) + (b.1 + 1) * (2 * i + ε.1) + b.1 * (n + 1)) / 2) (-1 / 2) ((n - 1) / 2)
  refine ⟨(similarity (2 ^ n * Complex.I ^ (4 - i - ε.1 : ℤ)) squareCentre).comp A, ?_,
    fun z hj hn hb => ?_⟩
  · rw [AffineMap.comp_linear, LinearMap.det_comp, hA]
    exact mul_pos (det_similarity_linear_pos (mul_ne_zero (zpow_ne_zero _ two_ne_zero)
      (zpow_ne_zero _ Complex.I_ne_zero)) _) (by nlinarith [(Nat.cast_nonneg b.1 : (0 : ℝ) ≤ b.1)])
  · have h8 : 8 * z.re ∈ Ico ((2 * i + ε.1 : ℤ) : ℝ) ((2 * i + ε.1 : ℤ) + 1) :=
      Int.floor_eq_iff.1 hj
    have hs := Int.floor_eq_iff.1 hn
    have hf : Int.fract z.im = z.im - n := by rw [Int.fract, hn]
    have hs0 : 0 < 1 + (z.im - n) := by linarith [hs.1]
    have ha := angle_mem h8 z.im
    have ha' := angle_eq (Ico_subset_Icc_self h8) z.im
    rw [hf, hb] at ha'
    push_cast at ha ha'
    rw [polarLift, rim_fract (k := 4 - i - ε.1) ⟨?_, ?_⟩, AffineMap.homothety_apply, radius_eq
      ⟨hs.1, hs.2.le⟩, AffineMap.comp_apply, h, similarity_apply, vsub_eq_sub, add_sub_cancel_right,
      vadd_eq_add, ha']
    · congr 1
      rw [Complex.real_smul]
      push_cast
      rw [mul_assoc, mul_assoc, mul_left_comm _ (Complex.I ^ _)]
      congr 2
      apply Complex.ext
      · simp
        field_simp
        ring
      · simp
        ring
    · push_cast
      linarith [ha.2]
    · push_cast
      linarith [ha.1]

theorem exists_pieces (z : ℂ) : ∃ u ∈ 𝓝 z, ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ),
    (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧ ∀ w ∈ u, ∃ a ∈ A, polarLift w = a w := by
  classical
  choose A hA h using exists_piece
  have hfl : ∀ x y : ℝ, y ∈ Ioo (x - 1) (x + 1) → ⌊y⌋ ∈ Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 1) :=
    fun x y hy => by
      rw [← Int.floor_sub_one, ← Int.floor_add_one]
      exact Finset.mem_Icc.2 ⟨Int.floor_mono hy.1.le, Int.floor_mono hy.2.le⟩
  refine ⟨{w | 8 * w.re ∈ Ioo (8 * z.re - 1) (8 * z.re + 1) ∧ w.im ∈ Ioo (z.im - 1) (z.im + 1)},
    ((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))).mem_nhds
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    ((Finset.Icc (⌊8 * z.re⌋ - 1) (⌊8 * z.re⌋ + 1) ×ˢ Finset.Icc (⌊z.im⌋ - 1) (⌊z.im⌋ + 1)) ×ˢ
      Finset.univ).image fun p => A p.1.1 p.1.2 p.2, ?_, fun w hw => ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun p _ => hA _ _ _
  · obtain ⟨b, hb⟩ : ∃ b : Fin 2, max (8 * w.re - ⌊8 * w.re⌋)
        (2 * (8 * w.re - ⌊8 * w.re⌋) + (w.im - ⌊w.im⌋) - 1) =
        (b.1 + 1) * (8 * w.re - ⌊8 * w.re⌋) + b.1 * (w.im - ⌊w.im⌋ - 1) := by
      rcases max_choice (8 * w.re - ⌊8 * w.re⌋)
        (2 * (8 * w.re - ⌊8 * w.re⌋) + (w.im - ⌊w.im⌋) - 1) with e | e
      · exact ⟨0, e.trans (by simp)⟩
      · refine ⟨1, e.trans ?_⟩
        simp only [Fin.val_one, Nat.cast_one]
        ring
    exact ⟨_, Finset.mem_image.2 ⟨((_, _), b), Finset.mem_product.2 ⟨Finset.mem_product.2
      ⟨hfl _ _ hw.1, hfl _ _ hw.2⟩, Finset.mem_univ b⟩, rfl⟩, h _ _ b w rfl rfl hb⟩

theorem rectGauge_rim {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rectGauge (1 / 2) (1 / 2) (rim t - squareCentre) = 1 := by
  simpa using (mem_frontier_insetSquare_iff (η₁ := 0) (η₂ := 0) (z := rim t) (by norm_num)
    (by norm_num)).1 (by simpa [insetSquare, unitSquare] using rim_mem_frontier ht)

/-- The height of a point is read from the square on whose rim it is carried. -/
theorem rectGauge_polarLift (z : ℂ) :
    rectGauge (1 / 2) (1 / 2) (polarLift z - squareCentre) = radius z.im := by
  rw [polarLift, AffineMap.homothety_apply, vadd_eq_add, add_sub_cancel_right, vsub_eq_sub,
    rectGauge_smul (radius_pos _).le, rectGauge_rim ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    mul_one]

theorem polarLift_eq_iff {z w : ℂ} : polarLift z = polarLift w ↔ proj z = proj w := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have him : z.im = w.im := strictMono_radius.injective (by
      rw [← rectGauge_polarLift, ← rectGauge_polarLift, h])
    rw [polarLift, polarLift, him, AffineMap.homothety_apply, AffineMap.homothety_apply] at h
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 (rim_injOn ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (sub_left_injective
        (smul_right_injective ℂ (radius_pos w.im).ne' (add_right_cancel h))))
    refine proj_eq_iff.2 ⟨⟨-m, ?_⟩, him⟩
    have := (strictMono_angle w.im).injective (a₁ := z.re + m) (a₂ := w.re) (by
      simp only [angle_add_intCast]
      linarith)
    push_cast
    linarith
  · obtain ⟨⟨m, hm⟩, him⟩ := proj_eq_iff.1 h
    rw [← polarLift_add_intCast w m]
    congr 1
    apply Complex.ext
    · simp [← hm]
    · simp [him]

theorem exists_polarLift_eq {w : ℂ} (hw : w ≠ squareCentre) : ∃ z, polarLift z = w := by
  have h0 : w - squareCentre ≠ 0 := sub_ne_zero.2 hw
  have hr : 0 < rectGauge (1 / 2) (1 / 2) (w - squareCentre) := by
    by_contra h
    refine h0 (Complex.ext ?_ ?_)
    · have := (le_max_left _ _).trans (not_lt.1 h)
      exact abs_nonpos_iff.1 (by linarith)
    · have := (le_max_right _ _).trans (not_lt.1 h)
      exact abs_nonpos_iff.1 (by linarith)
  obtain ⟨y, hy⟩ := exists_radius_eq hr
  obtain ⟨t, ht, e⟩ := exists_rim_eq (z := squareCentre + (radius y)⁻¹ • (w - squareCentre))
    (mem_of_mem_frontier_unitSquare (by
      have := (mem_frontier_insetSquare_iff (η₁ := 0) (η₂ := 0)
        (z := squareCentre + (radius y)⁻¹ • (w - squareCentre)) (by norm_num) (by norm_num)).2 (by
          rw [sub_zero, add_sub_cancel_left, rectGauge_smul (inv_nonneg.2 (radius_pos y).le), ← hy,
            inv_mul_cancel₀ (radius_pos y).ne'])
      simpa [insetSquare, unitSquare] using this))
  obtain ⟨x, hx⟩ := exists_angle_eq (9 / 8 - t) y
  refine ⟨⟨x, y⟩, ?_⟩
  simp only [polarLift]
  rw [hx, sub_sub_cancel, Int.fract_eq_self.2 ht, e, AffineMap.homothety_apply, vsub_eq_sub,
    add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (radius_pos y).ne', one_smul, vadd_eq_add,
    sub_add_cancel]

end Lift

section Map

/-- Polar coordinates round the centre of the square. -/
noncomputable def polar (x : Cylinder) : ℂ :=
  Function.Periodic.lift (f := fun t : ℝ => polarLift ⟨t, x.2⟩) (c := 1) (fun t =>
    (congrArg polarLift (Complex.ext (by simp) (by simp))).trans
      (polarLift_add_intCast ⟨t, x.2⟩ 1)) x.1

theorem polar_proj (z : ℂ) : polar (proj z) = polarLift z := rfl

theorem continuous_polar : Continuous polar :=
  (isLocalHomeomorph_proj.isOpenMap.isQuotientMap continuous_proj surjective_proj).continuous_iff.2
    continuous_polarLift

theorem injective_polar : Function.Injective polar := fun x y h => by
  obtain ⟨z, rfl⟩ := surjective_proj x
  obtain ⟨w, rfl⟩ := surjective_proj y
  exact polarLift_eq_iff.1 h

theorem rectGauge_polar (x : Cylinder) :
    rectGauge (1 / 2) (1 / 2) (polar x - squareCentre) = radius x.2 := by
  obtain ⟨z, rfl⟩ := surjective_proj x
  exact rectGauge_polarLift z

/-- **The cylinder is embedded in the plane round the centre of the square.** -/
theorem isSurfaceEmbedding_polar : IsSurfaceEmbedding orientation plane polar where
  continuous := continuous_polar
  injective := injective_polar
  positive := by
    rintro e he e' rfl x hx -
    obtain ⟨u, hu, A, hA, hs⟩ := exists_pieces (e x)
    refine ⟨e.source ∩ e ⁻¹' u, inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx hu), A,
      by simpa using hA, fun y hy => ?_⟩
    obtain ⟨a, ha, h⟩ := hs _ hy.2
    refine ⟨a, ha, Eq.trans ?_ h⟩
    rw [← polar_proj, (he y hy.1 : proj (e y) = y)]
    rfl

theorem polar_ne (x : Cylinder) : polar x ≠ squareCentre := fun h => by
  have := rectGauge_polar x
  rw [h, sub_self] at this
  exact (radius_pos x.2).ne (by simpa [rectGauge] using this)

/-- Only the centre of the square is missing. -/
theorem range_polar : range polar = {squareCentre}ᶜ := by
  refine subset_antisymm (range_subset_iff.2 polar_ne) fun w hw => ?_
  obtain ⟨z, rfl⟩ := exists_polarLift_eq hw
  exact ⟨proj z, rfl⟩

/-- **The circle at an integer height** is the rim of a square, run clockwise. -/
theorem polar_intCast (x : ℝ) (n : ℤ) : polar (proj ⟨x, n⟩) =
    AffineMap.homothety squareCentre (2 ^ n : ℝ) (rim (Int.fract (9 / 8 - x))) := by
  have h : angle x n = x := by
    have h1 := Int.fract_lt_one (8 * x)
    rw [angle, Int.fract_intCast, max_eq_left (by linarith), add_zero, div_one,
      Int.floor_add_fract]
    ring
  rw [polar_proj, polarLift, h, radius_intCast]

/-- **The strand at the angle `1 / 2`** runs straight to the middle of the top side. -/
theorem polar_half (y : ℝ) : polar (proj ⟨1 / 2, y⟩) =
    AffineMap.lineMap squareCentre (rim (5 / 8)) (radius y) := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  have h : angle (1 / 2) y = 1 / 2 := by
    rw [angle_eq (j := 4) (by norm_num), max_eq_left (by norm_num; linarith)]
    norm_num
  rw [polar_proj, polarLift, h, show (9 / 8 - 1 / 2 : ℝ) = 5 / 8 by norm_num,
    Int.fract_eq_self.2 (by norm_num)]
  rfl

theorem lineMap_rim (r : ℝ) :
    AffineMap.lineMap squareCentre (rim (5 / 8)) r = ⟨1 / 2, 1 / 2 + r / 2⟩ := by
  rw [rim_quarter 2 (by norm_num), AffineMap.lineMap_apply]
  change r • ((⟨3 - 4 * (5 / 8), 1⟩ : ℂ) - squareCentre) + squareCentre = _
  apply Complex.ext
  · norm_num [squareCentre]
  · simp [squareCentre]
    ring

/-- The part below a height and the centre fill a square. -/
theorem insert_image_polar (y : ℝ) : insert squareCentre (polar '' {x | x.2 ≤ y}) =
    AffineMap.homothety squareCentre (radius y) '' unitSquare := by
  have hy := radius_pos y
  have hsq : ∀ z, z ∈ unitSquare ↔ rectGauge (1 / 2) (1 / 2) (z - squareCentre) ≤ 1 := fun z => by
    simpa [insetSquare, unitSquare] using mem_insetSquare_iff (η₁ := 0) (η₂ := 0) (z := z)
      (by norm_num) (by norm_num)
  ext w
  constructor
  · have h0 : squareCentre ∈ unitSquare := openUnitSquare_subset squareCentre_mem
    rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨squareCentre, h0, by simp⟩
    · refine ⟨squareCentre + (radius y)⁻¹ • (polar x - squareCentre), (hsq _).2 ?_, ?_⟩
      · rw [add_sub_cancel_left, rectGauge_smul (inv_nonneg.2 hy.le), rectGauge_polar]
        exact (inv_mul_le_one₀ hy).2 (strictMono_radius.monotone hx)
      · rw [AffineMap.homothety_apply, vsub_eq_sub, add_sub_cancel_left, smul_smul,
          mul_inv_cancel₀ hy.ne', one_smul, vadd_eq_add, sub_add_cancel]
  · rintro ⟨z, hz, rfl⟩
    refine or_iff_not_imp_left.2 fun h => ?_
    obtain ⟨x, hx⟩ := range_polar.symm.subset h
    refine ⟨x, strictMono_radius.le_iff_le.1 ?_, hx⟩
    rw [← rectGauge_polar, hx, AffineMap.homothety_apply, vadd_eq_add, add_sub_cancel_right,
      rectGauge_smul hy.le]
    exact mul_le_of_le_one_right hy.le ((hsq z).1 hz)

/-- **The part of the cylinder up to the height zero is the square without its centre.** -/
theorem image_polar : polar '' {x | x.2 ≤ 0} = unitSquare \ {squareCentre} := by
  have h0 : radius 0 = 1 := by simpa using radius_intCast 0
  have h := insert_image_polar 0
  rw [h0, AffineMap.homothety_one, AffineMap.coe_id, image_id] at h
  have hc : squareCentre ∉ polar '' {x | x.2 ≤ 0} := fun ⟨x, _, hx⟩ => polar_ne x hx
  rw [← h]
  exact (insert_sdiff_self_of_notMem hc).symm

theorem polar_mem {x : Cylinder} (hx : x.2 ≤ 0) : polar x ∈ unitSquare :=
  (image_polar.subset ⟨x, hx, rfl⟩).1

theorem exists_polar_eq {z : ℂ} (hz : z ∈ unitSquare) (h0 : z ≠ squareCentre) :
    ∃ x : Cylinder, x.2 ≤ 0 ∧ polar x = z :=
  image_polar.symm.subset ⟨hz, h0⟩

theorem polar_half_neg_one : polar (proj ⟨1 / 2, -1⟩) = ⟨1 / 2, 3 / 4⟩ := by
  have h : radius (-1) = 1 / 2 := by simpa using radius_intCast (-1)
  rw [polar_half, h, lineMap_rim]
  norm_num

/-- The points straight above the centre lie on the strand at the angle `1 / 2`. -/
theorem exists_polar_half {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 4)) :
    ∃ y ≤ -1, polar (proj ⟨1 / 2, y⟩) = ⟨1 / 2, 1 / 2 + s⟩ := by
  have h : radius (-1) = 1 / 2 := by simpa using radius_intCast (-1)
  obtain ⟨y, hy⟩ := exists_radius_eq (r := 2 * s) (by linarith [hs.1])
  refine ⟨y, strictMono_radius.le_iff_le.1 (by linarith [hs.2]), ?_⟩
  rw [polar_half, hy, lineMap_rim, mul_div_cancel_left₀ _ two_ne_zero]

/-- Downwards the cylinder runs into the centre. -/
theorem tendsto_polar : Tendsto polar (comap Prod.snd atBot) (𝓝 squareCentre) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨y, rfl⟩ := exists_radius_eq hε
  filter_upwards [(eventually_lt_atBot y).comap Prod.snd] with x hx
  have h := rectGauge_polar x
  have h1 := (le_max_left _ _).trans h.le
  have h2 := (le_max_right _ _).trans h.le
  refine lt_of_le_of_lt ?_ (strictMono_radius hx)
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  linarith

theorem isSurfaceEmbedding_affine {a : ℂ →ᵃ[ℝ] ℂ} (ha : 0 < LinearMap.det a.linear) :
    IsSurfaceEmbedding plane plane a where
  continuous := a.continuous_of_finiteDimensional
  injective := (AffineMap.linear_injective_iff a).1
    (LinearMap.equivOfDetNeZero a.linear ha.ne').injective
  positive := by
    rintro e rfl e' rfl x - -
    exact ⟨univ, univ_mem, {a}, by simpa using ha, fun y _ => ⟨a, by simp, rfl⟩⟩

/-- **The cylinder is embedded in the open square**, up to the height zero by polar coordinates in
the square of half the size. -/
theorem exists_collarMap : ∃ φ : Cylinder → ℂ, IsSurfaceEmbedding orientation plane φ ∧
    (∀ x, φ x ∈ openUnitSquare \ {squareCentre}) ∧
      ∀ x, x.2 ≤ 0 → φ x = AffineMap.homothety squareCentre (1 / 2 : ℝ) (polar x) := by
  refine ⟨AffineMap.homothety squareCentre (1 / 2 : ℝ) ∘ polar ∘ squashMap,
    (isSurfaceEmbedding_affine (det_homothety_pos (by norm_num))).comp
      (isSurfaceEmbedding_polar.comp isSurfaceEmbedding_squashMap), fun x => ⟨?_, fun h => ?_⟩,
    fun x hx => ?_⟩
  · obtain ⟨z, hz, e⟩ := (insert_image_polar (1 / 2)).subset
      (.inr ⟨squashMap x, (squash_lt_half x.2).le, rfl⟩)
    have h : radius (1 / 2) = 3 / 2 := by
      rw [radius_eq (n := 0) (by norm_num)]
      norm_num
    have := homothety_mem_openUnitSquare (r := 3 / 4) (by norm_num) hz
    rw [Function.comp_apply, Function.comp_apply, ← e, h, ← AffineMap.homothety_mul_apply]
    norm_num
    exact this
  · refine polar_ne (squashMap x) ((isSurfaceEmbedding_affine (det_homothety_pos
      (by norm_num : (0 : ℝ) < 1 / 2))).injective (Eq.trans h ?_))
    simp
  · rw [Function.comp_apply, Function.comp_apply, show squashMap x = x from
      Prod.ext rfl (squash_of_nonpos hx)]

end Map

end RefinedNotions.StringNet
