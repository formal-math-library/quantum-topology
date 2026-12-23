import Canon.Lemmas.BordismPresentation.StringNet.Cells.Rim
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Generic
import Canon.Lemmas.Supplements.StringNet.OpenPart
import Canon.Lemmas.Published5.StringNet.Lift
import Canon.Lemmas.Published5.StringNet.Squash
import Canon.Lemmas.Published5.StringNet.SurfaceEmbedding

/-!
# The cylinder as a square ring

The cylinder is drawn in the unit square, round its centre: the circle at each height runs
clockwise along the sides of a square with the same centre, and the vertical line over the point
zero of the circle runs straight up. So every embedded disc in an oriented surface without a smaller
square in it is a collar.

## Main definitions

* `Published5.StringNet.ringRadius`: the ratio of the square at a height to the unit square.
* `Published5.StringNet.squareRing`: the map of the cylinder.
* `Published5.StringNet.holedSurface`, `Published5.StringNet.squareCollars`: a surface without small
  squares in disjoint discs, and its collars.

## Main results

* `Published5.StringNet.isSurfaceEmbedding_squareRing`: in a disc it is an embedding of surfaces.
* `Published5.StringNet.image_interior_squareCollars`: the surface above the height zero.
-/

open Set Filter Topology TopologicalSpace Supplements.StringNet
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

namespace Published5.StringNet

/-! ### The radius -/

/-- The ratio of the square at the height `t` to the unit square: an increasing function from the
line onto the numbers between `1 / 16` and `7 / 16`, affine between `-2` and `2`. -/
noncomputable def ringRadius (t : ℝ) : ℝ :=
  1 / 4 + 3 / 8 * squash (-squash (-(1 / 2 * t)))

/-- The radius depends continuously on the height. -/
theorem continuous_ringRadius : Continuous ringRadius :=
  continuous_const.add (continuous_const.mul
    (continuous_squash.comp (continuous_squash.comp (continuous_const.mul continuous_id).neg).neg))

/-- The radius grows with the height. -/
theorem strictMono_ringRadius : StrictMono ringRadius := fun s t h => by
  have h1 : squash (-(1 / 2 * t)) < squash (-(1 / 2 * s)) := strictMono_squash (by linarith)
  have h2 := strictMono_squash (neg_lt_neg h1)
  unfold ringRadius
  linarith

/-- **Near the height zero the radius is affine.** -/
theorem ringRadius_eq {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) : ringRadius t = 1 / 4 + 3 / 64 * t := by
  have h : ∀ y ∈ Icc (0 : ℝ) 1, squash y = y / 4 := fun y hy => by
    rw [squash_of_mem (m := 0) (by simpa using hy)]
    norm_num
    ring
  rw [ringRadius]
  rcases le_total 0 t with h0 | h0
  · rw [squash_of_nonpos (y := -(1 / 2 * t)) (by linarith), h _ ⟨by linarith, by linarith [ht.2]⟩]
    ring
  · rw [h (-(1 / 2 * t)) ⟨by linarith, by linarith [ht.1]⟩, squash_of_nonpos (by linarith)]
    ring

/-- The bounds of the radius. -/
theorem ringRadius_mem (t : ℝ) : ringRadius t ∈ Ioo (1 / 16 : ℝ) (7 / 16) := by
  have h1 := squash_lt_half (-squash (-(1 / 2 * t)))
  have h2 : -(1 / 2) < squash (-squash (-(1 / 2 * t))) := by
    have h3 := squash_lt_half (-(1 / 2 * t))
    rcases le_total 0 (-squash (-(1 / 2 * t))) with h | h
    · have h4 := monotone_squash h
      rw [squash_of_nonpos le_rfl] at h4
      linarith
    · rw [squash_of_nonpos h]
      linarith
  constructor <;> unfold ringRadius <;> linarith

/-- Weaker bounds of the radius. -/
theorem ringRadius_mem_Icc (t : ℝ) : ringRadius t ∈ Icc (1 / 16 : ℝ) 1 :=
  ⟨(ringRadius_mem t).1.le, (ringRadius_mem t).2.le.trans (by norm_num)⟩

/-- Near every height the radius has only finitely many pieces. -/
theorem exists_pieces_ringRadius (t : ℝ) : ∃ u ∈ 𝓝 t, ∃ A : Finset (ℝ × ℝ), (∀ p ∈ A, 0 < p.1) ∧
    ∀ s ∈ u, ∃ p ∈ A, ringRadius s = p.1 * s + p.2 := by
  classical
  obtain ⟨u, hu, A, hA, h⟩ := exists_pieces_squash (-(1 / 2 * t))
  obtain ⟨v, hv, B, hB, h'⟩ := exists_pieces_squash (-squash (-(1 / 2 * t)))
  have hc : Continuous fun s : ℝ => -(1 / 2 * s) := by fun_prop
  refine ⟨_, inter_mem (hc.continuousAt hu) ((continuous_squash.comp hc).neg.continuousAt hv),
    Finset.image₂ (fun p q => (3 / 16 * (q.1 * p.1), 1 / 4 + 3 / 8 * (q.2 - q.1 * p.2))) A B,
    fun r hr => ?_, fun s ⟨hs, hs'⟩ => ?_⟩
  · obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_image₂.1 hr
    have := mul_pos (hB q hq) (hA p hp)
    simp only
    linarith
  · obtain ⟨p, hp, e⟩ := h _ hs
    obtain ⟨q, hq, e'⟩ := h' _ hs'
    refine ⟨_, Finset.mem_image₂_of_mem hp hq, ?_⟩
    change squash (-squash (-(1 / 2 * s))) = q.1 * -squash (-(1 / 2 * s)) + q.2 at e'
    change squash (-(1 / 2 * s)) = p.1 * -(1 / 2 * s) + p.2 at e
    rw [ringRadius, e', e]
    ring

/-! ### The sides -/

/-- The point at the time `u` on a side of the square with the ratio `r`, which is passed from
`-r` to `r` for `u` from `-1` to `1`. -/
noncomputable def sidePoint (u r : ℝ) : ℝ :=
  max (min u (u / 16 + (r - 1 / 16))) (u / 16 - (r - 1 / 16))

variable {u v r : ℝ}

/-- The sides are symmetric. -/
theorem sidePoint_neg (hr : 1 / 16 ≤ r) : sidePoint (-u) r = -sidePoint u r := by
  simp only [sidePoint, max_def, min_def]
  split_ifs <;> linarith

/-- The sides are passed in one direction. -/
theorem strictMono_sidePoint (r : ℝ) : StrictMono fun u => sidePoint u r := fun u v h =>
  max_lt_max (min_lt_min h (by linarith)) (by linarith)

/-- The end of a side. -/
theorem sidePoint_one (hr : r ∈ Icc (1 / 16 : ℝ) 1) : sidePoint 1 r = r := by
  rw [sidePoint, min_eq_right (by linarith [hr.2]), max_eq_left (by linarith [hr.1])]
  ring

/-- The start of a side. -/
theorem sidePoint_neg_one (hr : r ∈ Icc (1 / 16 : ℝ) 1) : sidePoint (-1) r = -r := by
  rw [sidePoint_neg hr.1, sidePoint_one hr]

/-- One coordinate of the square with the ratio `r`: it runs along a side from `-r` to `r` and stays
there beyond. -/
noncomputable def ringPoint (u r : ℝ) : ℝ :=
  max (-r) (min r (sidePoint u r))

/-- The coordinate runs along the side. -/
theorem ringPoint_of_mem (hr : r ∈ Icc (1 / 16 : ℝ) 1) (hu : u ∈ Icc (-1 : ℝ) 1) :
    ringPoint u r = sidePoint u r := by
  have h1 := (strictMono_sidePoint r).monotone hu.1
  have h2 := (strictMono_sidePoint r).monotone hu.2
  simp only [sidePoint_one hr, sidePoint_neg_one hr] at h1 h2
  rw [ringPoint, min_eq_right h2, max_eq_right h1]

/-- The coordinate stays at the end of the side. -/
theorem ringPoint_of_le (hr : r ∈ Icc (1 / 16 : ℝ) 1) (hu : 1 ≤ u) : ringPoint u r = r := by
  have h1 := (strictMono_sidePoint r).monotone hu
  simp only [sidePoint_one hr] at h1
  rw [ringPoint, min_eq_left h1, max_eq_right (by linarith [hr.1])]

/-- The coordinate stays at the start of the side. -/
theorem ringPoint_of_le_neg (hr : r ∈ Icc (1 / 16 : ℝ) 1) (hu : u ≤ -1) : ringPoint u r = -r := by
  have h1 := (strictMono_sidePoint r).monotone hu
  simp only [sidePoint_neg_one hr] at h1
  rw [ringPoint, min_eq_right (by linarith [hr.1]), max_eq_left h1]

/-- The coordinate depends continuously on the time and the ratio. -/
theorem continuous_ringPoint : Continuous fun p : ℝ × ℝ => ringPoint p.1 p.2 := by
  unfold ringPoint sidePoint
  fun_prop

/-! ### The ring -/

/-- **The cylinder as a square ring**: the circle at the height `t` runs clockwise, from the middle
of the upper side on, along the sides of the square with the ratio `ringRadius t`. -/
noncomputable def squareRing (x : Cylinder) : ℂ :=
  ⟨1 / 2 + ringPoint (2 - 8 * ‖x.1 - ((1 / 4 : ℝ) : AddCircle (1 : ℝ))‖) (ringRadius x.2) / 2,
    1 / 2 + ringPoint (2 - 8 * ‖x.1‖) (ringRadius x.2) / 2⟩

/-- The ring is continuous. -/
theorem continuous_squareRing : Continuous squareRing := by
  have h1 : Continuous fun x : Cylinder => x.1 := continuous_fst
  have h2 : Continuous fun x : Cylinder => ringRadius x.2 :=
    continuous_ringRadius.comp continuous_snd
  refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)
  · exact continuous_const.add ((continuous_ringPoint.comp ((continuous_const.sub
      (continuous_const.mul (h1.sub continuous_const).norm)).prodMk h2)).div_const _)
  · exact continuous_const.add ((continuous_ringPoint.comp ((continuous_const.sub
      (continuous_const.mul h1.norm)).prodMk h2)).div_const _)

/-- The distance to the base point of the circle. -/
theorem norm_coe_eq_abs {x y : ℝ} {m : ℤ} (h : x = y + m) (hy : |y| ≤ 1 / 2) :
    ‖(x : AddCircle (1 : ℝ))‖ = |y| := by
  have h0 : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩
  have e : (x : AddCircle (1 : ℝ)) = y := by rw [h, AddCircle.coe_add, h0, add_zero]
  rw [e, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by rwa [abs_one])]

/-- The distance to the base point near the opposite point. -/
theorem norm_coe_eq_half_sub {x d : ℝ} {m : ℤ} (h : x = 1 / 2 + d + m) (hd : |d| ≤ 1 / 8) :
    ‖(x : AddCircle (1 : ℝ))‖ = 1 / 2 - |d| := by
  rw [abs_le] at hd
  rcases le_total d 0 with h0 | h0
  · rw [norm_coe_eq_abs h (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith),
      abs_of_nonpos h0]
    ring
  · rw [norm_coe_eq_abs (y := d - 1 / 2) (m := m + 1) (by push_cast; linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith), abs_of_nonneg h0]
    ring

/-- **The sides of the ring**: the `j`-th quarter of the circle, up to its middle, is a side of the
square, turned clockwise `j` times from the upper side. -/
theorem squareRing_proj (j : Fin 4) (m : ℤ) {x : ℝ} (t : ℝ) (hx : |x - (m + j / 4)| ≤ 1 / 8) :
    squareRing (proj ⟨x, t⟩) = squareCentre + (-Complex.I) ^ (j : ℕ) / 2 *
      ⟨sidePoint (8 * (x - (m + j / 4))) (ringRadius t), ringRadius t⟩ := by
  obtain ⟨d, hd⟩ : ∃ d, x - (m + (j : ℝ) / 4) = d := ⟨_, rfl⟩
  have hr := ringRadius_mem_Icc t
  rw [hd] at hx ⊢
  have hd' := abs_le.1 hx
  have h8 : 8 * |d| ≤ 1 := by linarith
  have hu : 8 * d ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu' : -(8 * d) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain rfl : x = d + (m + (j : ℝ) / 4) := by linarith
  have e1 : (proj ⟨d + (m + (j : ℝ) / 4), t⟩).1 - ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) =
      ((d + (m + (j : ℝ) / 4) - 1 / 4 : ℝ) : AddCircle (1 : ℝ)) := (AddCircle.coe_sub _ _ _).symm
  have e2 : (proj ⟨d + (m + (j : ℝ) / 4), t⟩).1 =
      ((d + (m + (j : ℝ) / 4) : ℝ) : AddCircle (1 : ℝ)) := rfl
  have e3 : (proj ⟨d + (m + (j : ℝ) / 4), t⟩).2 = t := rfl
  rw [squareRing, e1, e2, e3]
  fin_cases j
  · rw [norm_coe_eq_abs (y := d - 1 / 4) (m := m) (by simp; ring)
      (abs_le.2 ⟨by linarith, by linarith⟩), norm_coe_eq_abs (y := d) (m := m) (by simp)
      (by linarith), abs_of_nonpos (by linarith : d - 1 / 4 ≤ 0),
      ringPoint_of_le (u := 2 - 8 * |d|) hr (by linarith),
      show 2 - 8 * -(d - 1 / 4) = 8 * d by ring, ringPoint_of_mem hr hu]
    apply Complex.ext <;> simp [squareCentre] <;> ring
  · rw [norm_coe_eq_abs (y := d) (m := m) (by simp; ring) (by linarith),
      norm_coe_eq_abs (y := d + 1 / 4) (m := m) (by simp; ring)
      (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith : 0 ≤ d + 1 / 4),
      ringPoint_of_le hr (by linarith), show 2 - 8 * (d + 1 / 4) = -(8 * d) by ring,
      ringPoint_of_mem hr hu', sidePoint_neg hr.1]
    apply Complex.ext <;> simp [squareCentre] <;> ring
  · rw [norm_coe_eq_abs (y := d + 1 / 4) (m := m) (by simp; ring)
      (abs_le.2 ⟨by linarith, by linarith⟩), norm_coe_eq_half_sub (d := d) (m := m)
      (by simp; ring) hx, abs_of_nonneg (by linarith : 0 ≤ d + 1 / 4),
      ringPoint_of_le_neg (u := 2 - 8 * (1 / 2 - |d|)) hr (by linarith),
      show 2 - 8 * (d + 1 / 4) = -(8 * d) by ring,
      ringPoint_of_mem hr hu', sidePoint_neg hr.1]
    apply Complex.ext <;> simp [squareCentre, pow_succ] <;> ring
  · rw [norm_coe_eq_half_sub (d := d) (m := m) (by simp; ring) hx,
      norm_coe_eq_abs (y := d - 1 / 4) (m := m + 1) (by push_cast; simp; ring)
      (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith : d - 1 / 4 ≤ 0),
      ringPoint_of_le_neg hr (by linarith), show 2 - 8 * -(d - 1 / 4) = 8 * d by ring,
      ringPoint_of_mem hr hu]
    apply Complex.ext <;> simp [squareCentre, pow_succ] <;> ring

/-- **The vertical line over the base point** runs straight up from the centre. -/
theorem squareRing_proj_zero (t : ℝ) :
    squareRing (proj ⟨0, t⟩) = ⟨1 / 2, (1 + ringRadius t) / 2⟩ := by
  have h := sidePoint_neg (u := 0) (ringRadius_mem_Icc t).1
  rw [neg_zero] at h
  rw [squareRing_proj 0 0 t (by norm_num)]
  apply Complex.ext
  · simp [squareCentre]
    linarith
  · simp [squareCentre]
    ring

/-- Every point of the circle lies in the middle part of a quarter. -/
theorem exists_quarter (x : ℝ) : ∃ (j : Fin 4) (m : ℤ), |x - (m + j / 4)| ≤ 1 / 8 := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |4 * x - n| ≤ 1 / 2 := ⟨_, abs_sub_round _⟩
  have hn0 : 0 ≤ n % 4 := Int.emod_nonneg _ (by norm_num)
  have hn4 : n % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, (j : ℤ) = n % 4 := ⟨⟨(n % 4).toNat, by omega⟩, by simp [hn0]⟩
  have hnm : (n : ℝ) = 4 * (n / 4 : ℤ) + j := by
    have := Int.mul_ediv_add_emod n 4
    rw [← hj] at this
    exact_mod_cast this.symm
  refine ⟨j, n / 4, ?_⟩
  rw [abs_le] at hn ⊢
  constructor <;> linarith [hn.1, hn.2]

/-- Affine maps of the plane that keep the horizontal direction, up to a factor. -/
theorem exists_affine_ring (c : ℂ) (p q s α β : ℝ) : ∃ a : ℂ →ᵃ[ℝ] ℂ,
    LinearMap.det a.linear = Complex.normSq c * (p * α) ∧
      ∀ w, a w = squareCentre + c * ⟨p * w.re + q * w.im + s, α * w.im + β⟩ := by
  refine ⟨(Complex.reLm.smulRight (c * ⟨p, 0⟩) + Complex.imLm.smulRight (c * ⟨q, α⟩)).toAffineMap +
    AffineMap.const ℝ ℂ (squareCentre + c * ⟨s, β⟩), ?_, fun z => ?_⟩
  · rw [det_eq_cross]
    simp only [AffineMap.add_linear, LinearMap.toAffineMap_linear, AffineMap.const_linear,
      add_zero, LinearMap.add_apply, LinearMap.smulRight_apply, Complex.reLm_coe, Complex.imLm_coe,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, zero_add,
      cross_mul_mul]
    simp [cross]
  · apply Complex.ext <;> simp <;> ring

/-- **Near every point the ring has finitely many affine pieces**, which keep the orientation. -/
theorem exists_pieces_squareRing (z : ℂ) : ∃ u ∈ 𝓝 z, ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ),
    (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧ ∀ w ∈ u, ∃ a ∈ A, squareRing (proj w) = a w := by
  classical
  obtain ⟨u, hu, B, hB, h⟩ := exists_pieces_ringRadius z.im
  choose a hdet ha using exists_affine_ring
  -- the pieces of the sides
  let P : Finset (ℝ × ℝ) := {(1, 0), (1 / 16, 1), (1 / 16, -1)}
  have hP : ∀ v r, ∃ p ∈ P, sidePoint v r = p.1 * v + p.2 * (r - 1 / 16) := fun v r => by
    rcases max_choice (min v (v / 16 + (r - 1 / 16))) (v / 16 - (r - 1 / 16)) with h | h
    · rcases min_choice v (v / 16 + (r - 1 / 16)) with h' | h'
      · exact ⟨(1, 0), by simp [P], by rw [sidePoint, h, h']; ring⟩
      · exact ⟨(1 / 16, 1), by simp [P], by rw [sidePoint, h, h']; ring⟩
    · exact ⟨(1 / 16, -1), by simp [P], by rw [sidePoint, h]; ring⟩
  refine ⟨_, inter_mem (Complex.continuous_im.continuousAt hu)
    (Complex.continuous_re.continuousAt (Ioo_mem_nhds (sub_one_lt z.re) (lt_add_one z.re))),
    (((Finset.univ : Finset (Fin 4)) ×ˢ Finset.Icc (⌊z.re⌋ - 2) (⌊z.re⌋ + 2)) ×ˢ (P ×ˢ B)).image
      fun i => a ((-Complex.I) ^ (i.1.1 : ℕ) / 2) (i.2.1.1 * 8) (i.2.1.2 * i.2.2.1)
        (i.2.1.2 * (i.2.2.2 - 1 / 16) - i.2.1.1 * 8 * (i.1.2 + i.1.1 / 4)) i.2.2.1 i.2.2.2,
    fun b hb => ?_, fun w ⟨hw, hw'⟩ => ?_⟩
  · obtain ⟨⟨⟨j, m⟩, p, q⟩, hi, rfl⟩ := Finset.mem_image.1 hb
    simp only [Finset.mem_product] at hi
    rw [hdet]
    have h1 : 0 < p.1 := by
      have := hi.2.1
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> norm_num
    have h2 := hB q hi.2.2
    exact mul_pos (Complex.normSq_pos.2 (div_ne_zero (pow_ne_zero _
      (neg_ne_zero.2 Complex.I_ne_zero)) two_ne_zero)) (by positivity)
  · -- the quarter in which the point lies
    obtain ⟨j, m, hx⟩ := exists_quarter w.re
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hj3 : (j : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    have h1 := Int.floor_le z.re
    have h2 := Int.lt_floor_add_one z.re
    have hx' := abs_le.1 hx
    have hm : m ∈ Finset.Icc (⌊z.re⌋ - 2) (⌊z.re⌋ + 2) := by
      rw [Finset.mem_Icc]
      constructor
      · have : ((⌊z.re⌋ - 2 : ℤ) : ℝ) - 1 < m := by
          push_cast
          linarith [hw'.1]
        exact_mod_cast Int.sub_one_lt_iff.1 (by exact_mod_cast this)
      · have : (m : ℝ) < (⌊z.re⌋ + 2 : ℤ) + 1 := by
          push_cast
          linarith [hw'.2]
        exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
    obtain ⟨q, hq, hr⟩ := h _ hw
    obtain ⟨p, hp, hs⟩ := hP (8 * (w.re - (m + j / 4))) (ringRadius w.im)
    refine ⟨_, Finset.mem_image.2 ⟨((j, m), (p, q)), Finset.mem_product.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_univ j, hm⟩, Finset.mem_product.2 ⟨hp, hq⟩⟩, rfl⟩, ?_⟩
    rw [ha]
    refine (squareRing_proj j _ w.im hx).trans ?_
    rw [hs, hr]
    congr 3
    ring

/-- Two sides of concentric squares meet only in corners. -/
theorem eq_of_turn_eq {j j' : Fin 4} {s r s' r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hs : |s| ≤ r)
    (hs' : |s'| ≤ r')
    (h : (-Complex.I) ^ (j : ℕ) * (⟨s, r⟩ : ℂ) = (-Complex.I) ^ (j' : ℕ) * ⟨s', r'⟩) :
    r = r' ∧ (j = j' ∧ s = s' ∨ s = r ∧ s' = -r' ∧ j' = j + 1 ∨
      s = -r ∧ s' = r' ∧ j = j' + 1) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  obtain ⟨h3, h4⟩ := abs_le.1 hs'
  fin_cases j <;> fin_cases j' <;> simp [Complex.ext_iff, pow_succ] at h <;>
    first
    | exact ⟨by linarith, .inl ⟨rfl, by linarith⟩⟩
    | exact ⟨by linarith, .inr (.inl ⟨by linarith, by linarith, rfl⟩)⟩
    | exact ⟨by linarith, .inr (.inr ⟨by linarith, by linarith, rfl⟩)⟩
    | (exfalso; linarith)

/-- The points of a side. -/
theorem abs_sidePoint_le {d : ℝ} (hr : r ∈ Icc (1 / 16 : ℝ) 1) (hd : |d| ≤ 1 / 8) :
    |sidePoint (8 * d) r| ≤ r := by
  have hd := abs_le.1 hd
  have h1 := (strictMono_sidePoint r).monotone (show -1 ≤ 8 * d by linarith)
  have h2 := (strictMono_sidePoint r).monotone (show 8 * d ≤ 1 by linarith)
  simp only [sidePoint_one hr, sidePoint_neg_one hr] at h1 h2
  exact abs_le.2 ⟨h1, h2⟩

/-- **The ring does not meet itself.** -/
theorem injective_squareRing : Function.Injective squareRing := by
  intro x y h
  obtain ⟨⟨x, t⟩, rfl⟩ := surjective_proj x
  obtain ⟨⟨y, u⟩, rfl⟩ := surjective_proj y
  obtain ⟨j, m, hx⟩ := exists_quarter x
  obtain ⟨i, n, hy⟩ := exists_quarter y
  have ht := ringRadius_mem_Icc t
  have hu := ringRadius_mem_Icc u
  rw [squareRing_proj j m t hx, squareRing_proj i n u hy, add_right_inj, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_left_inj' two_ne_zero] at h
  obtain ⟨h0, h⟩ := eq_of_turn_eq (by linarith [ht.1]) (by linarith [hu.1]) (abs_sidePoint_le ht hx)
    (abs_sidePoint_le hu hy) h
  obtain rfl := strictMono_ringRadius.injective h0
  have hone : ∀ {d}, sidePoint (8 * d) (ringRadius t) = ringRadius t → 8 * d = 1 := fun h =>
    (strictMono_sidePoint _).injective (h.trans (sidePoint_one ht).symm)
  have hneg : ∀ {d}, sidePoint (8 * d) (ringRadius t) = -ringRadius t → 8 * d = -1 := fun h =>
    (strictMono_sidePoint _).injective (h.trans (sidePoint_neg_one ht).symm)
  have key : ∀ i j : Fin 4, j = i + 1 → ∃ e : ℤ, (j : ℝ) = i + 1 + 4 * e := by
    intro i j h
    obtain ⟨e, he⟩ : ∃ e : ℤ, ((j : ℕ) : ℤ) = (i : ℕ) + 1 + 4 * e := by
      subst h
      fin_cases i
      exacts [⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨-1, rfl⟩]
    exact ⟨e, by exact_mod_cast he⟩
  refine proj_eq_iff.2 ⟨?_, rfl⟩
  rcases h with ⟨rfl, h⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have := (strictMono_sidePoint _).injective h
    exact ⟨m - n, by push_cast; linarith⟩
  · obtain ⟨e, he⟩ := key _ _ h3
    have h1 := hone h1
    have h2 := hneg h2
    exact ⟨m - n - e, by push_cast; linarith⟩
  · obtain ⟨e, he⟩ := key _ _ h3
    have h1 := hneg h1
    have h2 := hone h2
    exact ⟨m - n + e, by push_cast; linarith⟩

/-- The ring lies inside the square. -/
theorem squareRing_mem (x : Cylinder) : squareRing x ∈ openUnitSquare := by
  have hr := ringRadius_mem x.2
  have h : ∀ u, ringPoint u (ringRadius x.2) ∈ Ioo (-1 : ℝ) 1 := fun u =>
    ⟨lt_of_lt_of_le (by linarith [hr.2]) (le_max_left _ _),
      max_lt (by linarith [hr.1]) ((min_le_left _ _).trans_lt (hr.2.trans (by norm_num)))⟩
  have h1 := h (2 - 8 * ‖x.1 - ((1 / 4 : ℝ) : AddCircle (1 : ℝ))‖)
  have h2 := h (2 - 8 * ‖x.1‖)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [squareRing] <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The height of a point of the ring** is its distance to the centre. -/
theorem squareRing_mem_centredBox_iff {x : Cylinder} {s : ℝ} :
    squareRing x ∈ centredBox squareCentre s ↔ ringRadius x.2 ≤ 2 * s := by
  obtain ⟨⟨x, t⟩, rfl⟩ := surjective_proj x
  obtain ⟨j, m, hx⟩ := exists_quarter x
  have hr := ringRadius_mem_Icc t
  have hp := abs_le.1 (abs_sidePoint_le hr hx)
  rw [squareRing_proj j m t hx, show (proj ⟨x, t⟩).2 = t from rfl]
  generalize sidePoint (8 * (x - (m + j / 4))) (ringRadius t) = p at hp
  have hr0 := hr.1
  generalize ringRadius t = r at hp hr0
  rw [centredBox, Complex.mem_reProdIm]
  fin_cases j <;> simp [squareCentre, pow_succ] <;> constructor <;> intro h <;>
    first
    | linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    | exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The line squashed to a half-line comes near to its end. -/
theorem exists_lt_squash {a : ℝ} (ha : a < 1 / 2) : ∃ y, 0 ≤ y ∧ a < squash y := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 ha) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, n.cast_nonneg, ?_⟩
  rw [squash_of_mem (m := n) ⟨le_rfl, by linarith⟩, pow_succ]
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  nlinarith

/-- Every radius between `1 / 16` and `7 / 16` belongs to a height. -/
theorem exists_ringRadius_eq (hr : r ∈ Ioo (1 / 16 : ℝ) (7 / 16)) : ∃ t, ringRadius t = r := by
  obtain ⟨y, hy, h⟩ := exists_lt_squash (a := |8 / 3 * (r - 1 / 4)|) (by
    rw [abs_lt]
    constructor <;> linarith [hr.1, hr.2])
  have h := abs_lt.1 h
  have h1 : ringRadius (2 * y) = 1 / 4 + 3 / 8 * squash y := by
    rw [ringRadius, show 1 / 2 * (2 * y) = y by ring, squash_of_nonpos (neg_nonpos.2 hy), neg_neg]
  have h2 : ringRadius (-(2 * y)) = 1 / 4 - 3 / 8 * squash y := by
    have h0 := monotone_squash hy
    rw [squash_of_nonpos le_rfl] at h0
    rw [ringRadius, show -(1 / 2 * -(2 * y)) = y by ring, squash_of_nonpos (neg_nonpos.2 h0)]
    ring
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show -(2 * y) ≤ 2 * y by linarith)
    continuous_ringRadius.continuousOn
    (show r ∈ Icc (ringRadius (-(2 * y))) (ringRadius (2 * y)) from ⟨by linarith, by linarith⟩)
  exact ⟨t, ht⟩

/-- **The points of the ring**: all those of the square between its two ends. -/
theorem exists_squareRing_eq {z : ℂ} (hz : z ∉ centredBox squareCentre (1 / 32)) {s : ℝ}
    (hs : s < 7 / 32) (hz' : z ∈ centredBox squareCentre s) : ∃ x, squareRing x = z := by
  -- the side that the point is on
  obtain ⟨j, p, r, hpr, hr, he⟩ : ∃ (j : Fin 4) (p r : ℝ), |p| ≤ r ∧ r ∈ Ioo (1 / 16 : ℝ) (7 / 16) ∧
      z = squareCentre + (-Complex.I) ^ (j : ℕ) / 2 * ⟨p, r⟩ := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz'
    simp only at h1 h2 h3 h4
    have hmax : 1 / 32 < |z.re - 1 / 2| ∨ 1 / 32 < |z.im - 1 / 2| := by
      by_contra! h
      have h5 := abs_le.1 h.1
      have h6 := abs_le.1 h.2
      refine hz ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;>
        linarith [h5.1, h5.2, h6.1, h6.2]
    rcases le_total |z.re - 1 / 2| |z.im - 1 / 2| with h | h
    · have h0 : 1 / 32 < |z.im - 1 / 2| := hmax.elim (fun h' => h'.trans_le h) id
      rcases le_total 0 (z.im - 1 / 2) with h5 | h5
      · rw [abs_of_nonneg h5] at h h0
        refine ⟨0, 2 * (z.re - 1 / 2), 2 * (z.im - 1 / 2), ?_, ⟨by linarith, by linarith⟩, ?_⟩
        · rw [abs_mul, abs_two]
          linarith
        · apply Complex.ext <;> simp [squareCentre]
      · rw [abs_of_nonpos h5] at h h0
        refine ⟨2, -(2 * (z.re - 1 / 2)), -(2 * (z.im - 1 / 2)), ?_, ⟨by linarith, by linarith⟩, ?_⟩
        · rw [abs_neg, abs_mul, abs_two]
          linarith
        · apply Complex.ext <;> simp [squareCentre] <;> ring
    · have h0 : 1 / 32 < |z.re - 1 / 2| := hmax.elim id fun h' => h'.trans_le h
      rcases le_total 0 (z.re - 1 / 2) with h5 | h5
      · rw [abs_of_nonneg h5] at h h0
        refine ⟨1, -(2 * (z.im - 1 / 2)), 2 * (z.re - 1 / 2), ?_, ⟨by linarith, by linarith⟩, ?_⟩
        · rw [abs_neg, abs_mul, abs_two]
          linarith
        · apply Complex.ext <;> simp [squareCentre] <;> ring
      · rw [abs_of_nonpos h5] at h h0
        refine ⟨3, 2 * (z.im - 1 / 2), -(2 * (z.re - 1 / 2)), ?_, ⟨by linarith, by linarith⟩, ?_⟩
        · rw [abs_mul, abs_two]
          linarith
        · apply Complex.ext <;> simp [squareCentre, pow_succ]
  obtain ⟨t, rfl⟩ := exists_ringRadius_eq hr
  have hr := ringRadius_mem_Icc t
  have hp := abs_le.1 hpr
  obtain ⟨u, hu, h⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    (f := fun u => sidePoint u (ringRadius t)) (by unfold sidePoint; fun_prop)
    (show p ∈ Icc (sidePoint (-1) (ringRadius t)) (sidePoint 1 (ringRadius t)) by
      rwa [sidePoint_one hr, sidePoint_neg_one hr])
  refine ⟨proj ⟨u / 8 + ((0 : ℤ) + j / 4), t⟩, ?_⟩
  rw [squareRing_proj j 0 t (by
    rw [add_sub_cancel_right, abs_le]
    constructor <;> linarith [hu.1, hu.2]), add_sub_cancel_right, mul_div_cancel₀ _ (by norm_num)]
  rw [he, ← h]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
  {h : ℂ → S}

/-- **The ring in a disc is an embedding of the cylinder.** -/
theorem isSurfaceEmbedding_squareRing (hd : IsEmbeddedDisc σ U h) :
    IsSurfaceEmbedding orientation σ (h ∘ squareRing) := by
  classical
  have hsub : ∀ x, squareRing x ∈ unitSquare := fun x => openUnitSquare_subset (squareRing_mem x)
  refine ⟨(continuousOn_disc hd).comp_continuous continuous_squareRing hsub, fun x y e =>
    injective_squareRing (hd.injOn (hsub x) (hsub y) e), fun e he e' he' x hx hx' => ?_⟩
  have hp : ∀ p ∈ e.source, squareRing p = squareRing (proj (e p)) := fun p hp => by
    rw [(he p hp : proj (e p) = p)]
  obtain ⟨u, hu, A, hA, hs⟩ := exists_pieces_squareRing (e x)
  obtain ⟨v, hv, B, hB, hs'⟩ := hd.positive _ (squareRing_mem x) e' he' hx'
  refine ⟨_, inter_mem (inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx hu))
    (continuous_squareRing.continuousAt hv), Finset.image₂ (fun b a => b.comp a) B A,
    fun c hc => ?_, fun y ⟨⟨hy, hyu⟩, hy'⟩ => ?_⟩
  · obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hc
    simpa [LinearMap.det_comp] using mul_pos (by simpa using hB b hb) (by simpa using hA a ha)
  · obtain ⟨a, ha, e₁⟩ := hs _ hyu
    obtain ⟨b, hb, e₂⟩ := hs' _ hy'
    refine ⟨_, Finset.mem_image₂_of_mem hb ha, ?_⟩
    rw [AffineMap.comp_apply, ← e₁, ← hp y hy]
    exact e₂

/-! ### The collars -/

/-- Small squares with the same centre lie in the unit square. -/
theorem centredBox_subset_unitSquare {s : ℝ} (hs : s ≤ 1 / 2) :
    centredBox squareCentre s ⊆ unitSquare := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  simp only at h1 h2 h3 h4
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- An embedding of a surface whose values lie in an open part is an embedding in this part. -/
theorem isSurfaceEmbedding_codRestrict {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T]
    {τ : SurfaceOrientation T} {φ : T → S} (hφ : IsSurfaceEmbedding τ σ φ) (O : Opens S)
    (hO : ∀ x, φ x ∈ O) : IsSurfaceEmbedding τ (openOrientation σ O) fun x => ⟨φ x, hO x⟩ := by
  refine ⟨hφ.continuous.subtype_mk _, fun x y h => hφ.injective (congrArg Subtype.val h), ?_⟩
  rintro e he _ ⟨e₀, he₀, hne, rfl⟩ x hx hx'
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hx'
  exact hφ.positive e he e₀ he₀ x hx hx'

variable {A : Type} [Finite A] {g : A → ℂ → S}

/-- The surface without a small square round the centre of each of finitely many discs. -/
def holedSurface (hd : ∀ a, IsEmbeddedDisc σ univ (g a)) : Opens S :=
  ⟨(⋃ a, g a '' centredBox squareCentre (1 / 32))ᶜ, by
    have := σ.t2Space
    exact (isClosed_iUnion_of_finite fun a => ((isCompact_centredBox _ _).image_of_continuousOn
      ((continuousOn_disc (hd a)).mono (centredBox_subset_unitSquare (by norm_num)))).isClosed)
        |>.isOpen_compl⟩

/-- The rings in disjoint discs are in the surface without the small squares. -/
theorem squareRing_mem_holedSurface (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare)) (a : A)
    (x : Cylinder) : g a (squareRing x) ∈ holedSurface hd := by
  intro h
  obtain ⟨b, z, hz, e⟩ := mem_iUnion.1 h
  have hz' := centredBox_subset_unitSquare (by norm_num) hz
  have hx := openUnitSquare_subset (squareRing_mem x)
  obtain rfl : b = a := by
    by_contra hab
    exact disjoint_left.1 (hg hab) (mem_image_of_mem _ hz') (e ▸ mem_image_of_mem _ hx)
  obtain rfl := (hd b).injOn hz' hx e
  linarith [squareRing_mem_centredBox_iff.1 hz, (ringRadius_mem x.2).1]

/-- The parts of the rings below a height are squares, in the surface without the small ones. -/
theorem iUnion_squareRing (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare)) (t : ℝ) :
    ⋃ a, (fun x => (⟨g a (squareRing x), squareRing_mem_holedSurface hd hg a x⟩ :
      holedSurface hd)) '' {x | x.2 ≤ t} =
      Subtype.val ⁻¹' ⋃ a, g a '' centredBox squareCentre (ringRadius t / 2) := by
  ext ⟨p, hp⟩
  simp only [mem_iUnion, mem_preimage]
  refine exists_congr fun a => ⟨?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨_, squareRing_mem_centredBox_iff.2 ?_, congrArg Subtype.val h⟩
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact strictMono_ringRadius.monotone hx
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := exists_squareRing_eq (fun h => hp (mem_iUnion.2 ⟨a, z, h, rfl⟩))
      (show ringRadius t / 2 < 7 / 32 by linarith [(ringRadius_mem t).2]) hz
    refine ⟨x, ?_, rfl⟩
    have h := squareRing_mem_centredBox_iff.1 hz
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    exact strictMono_ringRadius.le_iff_le.1 h

/-- **The standard collars**: the surface without small squares round the centres of disjoint discs
has the rings in these discs as collars. -/
noncomputable def squareCollars (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare)) :
    Collars (openOrientation σ (holedSurface hd)) A where
  map a x := ⟨g a (squareRing x), squareRing_mem_holedSurface hd hg a x⟩
  isSurfaceEmbedding a := isSurfaceEmbedding_codRestrict (isSurfaceEmbedding_squareRing (hd a)) _ _
  disjoint a b hab := disjoint_left.2 (by
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    have h : g b (squareRing y) = g a (squareRing x) := congrArg Subtype.val h
    exact disjoint_left.1 (hg hab) (mem_image_of_mem _ (openUnitSquare_subset (squareRing_mem x)))
      (h ▸ mem_image_of_mem _ (openUnitSquare_subset (squareRing_mem y))))
  isClosed := by
    have := σ.t2Space
    rw [iUnion_squareRing hd hg]
    exact (isClosed_iUnion_of_finite fun a => ((isCompact_centredBox _ _).image_of_continuousOn
      ((continuousOn_disc (hd a)).mono (centredBox_subset_unitSquare (by
        linarith [(ringRadius_mem 0).2])))).isClosed).preimage continuous_subtype_val

/-- **The surface with the standard collars** is the complement of the squares round the centres of
the discs that are a quarter as large as the discs. -/
theorem image_interior_squareCollars (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare)) :
    Subtype.val '' (squareCollars hd hg).interior =
      (⋃ a, g a '' centredBox squareCentre (1 / 8))ᶜ := by
  have e : (squareCollars hd hg).interior =
      Subtype.val ⁻¹' (⋃ a, g a '' centredBox squareCentre (1 / 8))ᶜ := by
    rw [preimage_compl]
    refine congrArg compl ((iUnion_squareRing hd hg 0).trans ?_)
    rw [ringRadius_eq (by norm_num)]
    norm_num
  rw [e]
  refine image_preimage_eq_of_subset fun p hp => ⟨⟨p, fun h => ?_⟩, rfl⟩
  obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 h
  refine hp (mem_iUnion.2 ⟨a, z, centredBox_subset ?_ ?_ hz, rfl⟩) <;> norm_num

end Published5.StringNet
