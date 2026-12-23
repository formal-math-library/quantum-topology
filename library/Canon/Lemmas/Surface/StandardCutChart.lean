/-
Charts of the cut standard surface around the top points of the hole circles.
-/
import Canon.Lemmas.Surface.StandardCut
import Canon.Lemmas.Surface.StandardHole

/-!
# Crossing charts on the cut standard surface

Near the top point `(c, r, 0)` of the boundary circle of its `k`-th hole (centre `(c, 0)`,
radius `r`), the standard surface `z² = ((x - c)² + y² - r²) · G (x, y)` of genus `g` is
parametrised explicitly by the coordinates `u = x - c` and `w = z / √G (x, y)`: the point with
the coordinates `(u, w)` is `(c + u, √(r² + w² - u²), w √G)`.  Here `G` is the profile of the
surface without the factor of the hole `k`, which is positive near that hole.  In these
coordinates the hole circle is the axis `w = 0` and the section of the surface by the plane
`x = c` is the axis `u = 0`.

* `Surface.StandardCut.cofactor g k`: the function `G`.
* `Surface.StandardCut.chart g k`: the resulting open embedding of the plane into the cut
  standard surface; the unit circle of the plane corresponds to `u² + w² = (r / 4)²`.
* `Surface.StandardCut.isOpenEmbedding_chart`
* `Surface.StandardCut.mem_range_chart_iff`, `Surface.StandardCut.mem_image_chart_closedBall_iff`:
  the image of the plane and of the closed unit disc, by inequalities in the coordinates.
* `Surface.StandardCut.disjoint_image_chart_closedBall`: the closed discs of different holes
  are disjoint.
-/

open Set Metric

noncomputable section

namespace Surface.StandardCut

open StandardModel

variable {g : ℕ}

/-- The profile of the standard surface of genus `g` without the factor of the hole `k`: the
factor of the unit disc times the factors of the other holes. -/
def cofactor (g : ℕ) (k : Fin g) (x y : ℝ) : ℝ :=
  (1 - x ^ 2 - y ^ 2) * ∏ i ∈ Finset.univ.erase k, hole g i x y

/-- The profile is the factor of the hole `k` times the cofactor. -/
theorem profile_eq_hole_mul_cofactor (k : Fin g) (x y : ℝ) :
    profile g x y = hole g k x y * cofactor g k x y := by
  rw [profile_eq, cofactor, ← Finset.mul_prod_erase _ (fun i => hole g i x y) (Finset.mem_univ k)]
  ring

/-- The factor of the hole `k` in terms of its centre and its radius. -/
theorem hole_eq (k : Fin g) (x y : ℝ) :
    hole g k x y = (x - holeCentre g k) ^ 2 + y ^ 2 - holeRadius g ^ 2 := rfl

/-- The cofactor is continuous. -/
theorem continuous_cofactor (k : Fin g) {X : Type*} [TopologicalSpace X] {x y : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous fun p => cofactor g k (x p) (y p) := by
  unfold cofactor hole
  fun_prop

/-- The disc of radius `2 r` about the centre of a hole lies to the right of the line
`x = -1`. -/
theorem neg_one_lt_centre_sub_two_radius (k : Fin g) :
    -1 < holeCentre g k - 2 * holeRadius g := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos k)
  have hi : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have h : (2 * (k : ℝ) + 1) / g - 2 * (1 / (3 * (g : ℝ))) = (6 * (k : ℝ) + 1) / (3 * g) := by
    field_simp
    ring
  have h2 : 0 < (6 * (k : ℝ) + 1) / (3 * g) := by positivity
  unfold holeCentre holeRadius
  linarith

/-- The disc of radius `2 r` about the centre of a hole lies to the left of the line `x = 1`. -/
theorem centre_add_two_radius_lt_one (k : Fin g) :
    holeCentre g k + 2 * holeRadius g < 1 := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos k)
  have hi : (k : ℝ) + 1 ≤ g := by exact_mod_cast k.2
  have h : (2 * (k : ℝ) + 1) / g + 2 * (1 / (3 * (g : ℝ))) = (6 * (k : ℝ) + 5) / (3 * g) := by
    field_simp
    ring
  have h2 : (6 * (k : ℝ) + 5) / (3 * g) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  unfold holeCentre holeRadius
  linarith

/-- The centres of two different holes are more than three radii apart. -/
theorem three_radius_lt_abs_holeCentre_sub {k l : Fin g} (hkl : k ≠ l) :
    3 * holeRadius g < |holeCentre g k - holeCentre g l| :=
  three_radius_lt_abs_centre_sub hkl

/-- Every hole lies to the left of the level of the cut. -/
theorem holeCentre_add_holeRadius_lt_level (k : Fin g) :
    holeCentre g k + holeRadius g < level g :=
  centre_add_radius_lt_level k

/-- The cofactor of the hole `k` is positive at the points less than two radii away from the
centre of the hole. -/
theorem cofactor_pos {k : Fin g} {x y : ℝ} (h : hole g k x y < 3 * holeRadius g ^ 2) :
    0 < cofactor g k x y := by
  have hr := holeRadius_pos k
  rw [hole_eq] at h
  have hx : |x - holeCentre g k| < 2 * holeRadius g :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg y]) (by linarith)
  refine mul_pos ?_ (Finset.prod_pos fun i hi => ?_)
  · exact disc_pos_of_sq_le (by linarith) (neg_one_lt_centre_sub_two_radius k)
      (centre_add_two_radius_lt_one k) (by nlinarith)
  · have hik : k ≠ i := (Finset.ne_of_mem_erase hi).symm
    have h3 := three_radius_lt_abs_holeCentre_sub hik
    rw [hole_eq]
    obtain ⟨h4, h5⟩ := abs_lt.1 hx
    rcases lt_abs.1 h3 with h6 | h6
    · have h7 : holeRadius g < x - holeCentre g i := by linarith
      nlinarith [sq_nonneg y]
    · have h7 : holeRadius g < holeCentre g i - x := by linarith
      nlinarith [sq_nonneg y]

/-- The size `r / 4` of the crossing charts: the unit circle of the plane corresponds to the
circle of this radius in the coordinates `(u, w)`. -/
def chartScale (g : ℕ) : ℝ := holeRadius g / 4

/-- The size of the crossing charts is positive. -/
theorem chartScale_pos (k : Fin g) : 0 < chartScale g := by
  have h := holeRadius_pos k
  unfold chartScale
  positivity

/-- The ordinate `√(r² + w² - u²)` of the point of the surface with the coordinates
`(u, w) = (r / 4) v`. -/
def chartHeight (g : ℕ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √(holeRadius g ^ 2 + (chartScale g * v 1) ^ 2 - (chartScale g * v 0) ^ 2)

/-- The parametrisation of the standard surface of genus `g` near the top point of the boundary
circle of the hole `k`: the point with the coordinates `(u, w) = (r / 4) v` is
`(c + u, √(r² + w² - u²), w √G)`, where `G` is the cofactor of the hole. -/
def chartParam (g : ℕ) (k : Fin g) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  point₃ (holeCentre g k + chartScale g * v 0) (chartHeight g v)
    (chartScale g * v 1 *
      √(cofactor g k (holeCentre g k + chartScale g * v 0) (chartHeight g v)))

/-- The coordinates `(x - c, z / √G (x, y))`, divided by `r / 4`, of a point `(x, y, z)` near the
top point of the boundary circle of the hole `k`: the inverse of `chartParam`. -/
def chartInv (g : ℕ) (k : Fin g) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint ((q 0 - holeCentre g k) / chartScale g)
    (q 2 / √(cofactor g k (q 0) (q 1)) / chartScale g)

/-- The open set of the points `(x, y, z)` with `y > 0` at which the cofactor of the hole `k` is
positive: there the coordinates `chartInv` are continuous. -/
def chartDomain (g : ℕ) (k : Fin g) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | 0 < q 1 ∧ 0 < cofactor g k (q 0) (q 1)}

/-- On the disc of radius `3 / 2` the coordinates `(u, w) = (r / 4) v` satisfy
`u² + w² < 9 r² / 64`. -/
theorem chartScale_sq_lt {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) (k : Fin g) :
    (chartScale g * v 0) ^ 2 + (chartScale g * v 1) ^ 2 < 9 / 64 * holeRadius g ^ 2 := by
  have hn : v 0 ^ 2 + v 1 ^ 2 < 9 / 4 := by
    rw [← norm_sq_fin_two]
    nlinarith [norm_nonneg v]
  have hr := holeRadius_pos k
  unfold chartScale
  nlinarith [sq_pos_of_pos hr]

/-- The square of the ordinate `√(r² + w² - u²)`. -/
theorem chartHeight_sq {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) (k : Fin g) :
    chartHeight g v ^ 2 =
      holeRadius g ^ 2 + (chartScale g * v 1) ^ 2 - (chartScale g * v 0) ^ 2 := by
  have h := chartScale_sq_lt hv k
  have hr := holeRadius_pos k
  unfold chartHeight
  rw [Real.sq_sqrt]
  nlinarith [sq_nonneg (chartScale g * v 1), sq_pos_of_pos hr]

/-- The ordinate `√(r² + w² - u²)` is positive. -/
theorem chartHeight_pos {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) (k : Fin g) :
    0 < chartHeight g v := by
  have h := chartScale_sq_lt hv k
  have hr := holeRadius_pos k
  unfold chartHeight
  refine Real.sqrt_pos.2 ?_
  nlinarith [sq_nonneg (chartScale g * v 1), sq_pos_of_pos hr]

/-- The factor of the hole `k` at the point with the coordinates `(u, w)` is `w²`. -/
theorem hole_chartHeight {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) (k : Fin g) :
    hole g k (holeCentre g k + chartScale g * v 0) (chartHeight g v) =
      (chartScale g * v 1) ^ 2 := by
  rw [hole_eq, chartHeight_sq hv k]
  ring

/-- The cofactor of the hole `k` is positive at the point with the coordinates `(u, w)`. -/
theorem cofactor_chartHeight_pos {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2)
    (k : Fin g) :
    0 < cofactor g k (holeCentre g k + chartScale g * v 0) (chartHeight g v) := by
  refine cofactor_pos ?_
  rw [hole_chartHeight hv k]
  have h := chartScale_sq_lt hv k
  have hr := holeRadius_pos k
  nlinarith [sq_nonneg (chartScale g * v 0), sq_pos_of_pos hr]

/-- The parametrisation is continuous. -/
theorem continuous_chartParam (g : ℕ) (k : Fin g) : Continuous (chartParam g k) := by
  have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hx : Continuous fun v : EuclideanSpace ℝ (Fin 2) =>
      holeCentre g k + chartScale g * v 0 := continuous_const.add (continuous_const.mul h0)
  have hy : Continuous (chartHeight g) := by
    unfold chartHeight
    fun_prop
  exact continuous_point₃ hx hy
    ((continuous_const.mul h1).mul (continuous_cofactor k hx hy).sqrt)

/-- The set `chartDomain g k` is open. -/
theorem isOpen_chartDomain (g : ℕ) (k : Fin g) : IsOpen (chartDomain g k) := by
  have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  exact (isOpen_lt continuous_const h1).inter
    (isOpen_lt continuous_const (continuous_cofactor k h0 h1))

/-- The coordinates `chartInv` are continuous on `chartDomain g k`. -/
theorem continuousOn_chartInv (g : ℕ) (k : Fin g) :
    ContinuousOn (chartInv g k) (chartDomain g k) := by
  have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  have ha : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) =>
      (q 0 - holeCentre g k) / chartScale g) (chartDomain g k) :=
    ((h0.sub continuous_const).div_const _).continuousOn
  have hb : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) =>
      q 2 / √(cofactor g k (q 0) (q 1)) / chartScale g) (chartDomain g k) := by
    refine ContinuousOn.div_const ?_ _
    exact h2.continuousOn.div (continuous_cofactor k h0 h1).sqrt.continuousOn
      fun q hq => (Real.sqrt_pos.2 hq.2).ne'
  have hc : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) =>
      (fun i : Fin 2 => if i = 0 then (q 0 - holeCentre g k) / chartScale g
        else q 2 / √(cofactor g k (q 0) (q 1)) / chartScale g)) (chartDomain g k) := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · simpa using ha
    · simpa using hb
  have hd : chartInv g k = fun q : EuclideanSpace ℝ (Fin 3) =>
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (q 0 - holeCentre g k) / chartScale g
        else q 2 / √(cofactor g k (q 0) (q 1)) / chartScale g) := by
    funext q
    ext i
    fin_cases i <;> simp [chartInv, planePoint]
  rw [hd]
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn hc

/-- On the disc of radius `3 / 2` the parametrisation takes its values in the cut surface, in
the set `chartDomain g k`. -/
theorem chartParam_mem {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) (k : Fin g) :
    chartParam g k v ∈ carrier g ∩ chartDomain g k := by
  have hc := cofactor_chartHeight_pos hv k
  refine ⟨⟨?_, ?_⟩, chartHeight_pos hv k, hc⟩
  · change (chartParam g k v) 2 ^ 2 = profile g ((chartParam g k v) 0) ((chartParam g k v) 1)
    simp only [chartParam, point₃_zero, point₃_one, point₃_two]
    rw [profile_eq_hole_mul_cofactor k, hole_chartHeight hv k, mul_pow, Real.sq_sqrt hc.le]
  · have h := chartScale_sq_lt hv k
    have hr := holeRadius_pos k
    have hl := holeCentre_add_holeRadius_lt_level k
    simp only [chartParam, point₃_zero]
    nlinarith [sq_nonneg (chartScale g * v 1), sq_nonneg (chartScale g * v 0 - holeRadius g)]

/-- On the disc of radius `3 / 2` the coordinates invert the parametrisation. -/
theorem chartInv_chartParam {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) (k : Fin g) :
    chartInv g k (chartParam g k v) = v := by
  have hc := Real.sqrt_pos.2 (cofactor_chartHeight_pos hv k)
  have he := chartScale_pos k
  refine Eq.trans ?_ (planePoint_eta v)
  unfold chartInv
  simp only [chartParam, point₃_zero, point₃_one, point₃_two]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ he.ne', mul_div_cancel_right₀ _ hc.ne',
    mul_div_cancel_left₀ _ he.ne']

/-- On the part of the standard surface in `chartDomain g k` the parametrisation inverts the
coordinates. -/
theorem chartParam_chartInv {k : Fin g} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard g)
    (hd : q ∈ chartDomain g k) : chartParam g k (chartInv g k q) = q := by
  obtain ⟨hy, hc⟩ := hd
  have hq' : q 2 ^ 2 = hole g k (q 0) (q 1) * cofactor g k (q 0) (q 1) := by
    rw [← profile_eq_hole_mul_cofactor k]
    exact hq
  have hs := Real.sqrt_pos.2 hc
  have he := chartScale_pos k
  have e0 : chartScale g * (chartInv g k q) 0 = q 0 - holeCentre g k := by
    simp only [chartInv, planePoint_zero]
    rw [mul_div_cancel₀ _ he.ne']
  have e1 : chartScale g * (chartInv g k q) 1 = q 2 / √(cofactor g k (q 0) (q 1)) := by
    simp only [chartInv, planePoint_one]
    rw [mul_div_cancel₀ _ he.ne']
  have e2 : (q 2 / √(cofactor g k (q 0) (q 1))) ^ 2 = hole g k (q 0) (q 1) := by
    rw [div_pow, Real.sq_sqrt hc.le, hq', mul_div_assoc, div_self hc.ne', mul_one]
  have e3 : chartHeight g (chartInv g k q) = q 1 := by
    unfold chartHeight
    rw [e0, e1, e2, hole_eq]
    have h : holeRadius g ^ 2 + ((q 0 - holeCentre g k) ^ 2 + q 1 ^ 2 - holeRadius g ^ 2) -
        (q 0 - holeCentre g k) ^ 2 = q 1 ^ 2 := by ring
    rw [h, Real.sqrt_sq hy.le]
  refine Eq.trans ?_ (point₃_eta q)
  unfold chartParam
  rw [e3, e0, e1, add_sub_cancel, div_mul_cancel₀ _ hs.ne']

/-- **The crossing chart of the hole `k`**: the map of the plane into the cut standard surface
of genus `g` that sends `p` to the point with the coordinates
`(u, w) = (r / 4) · 3 p / (1 + 2 ‖p‖)` near the top point of the boundary circle of the hole
`k`.  On the unit circle `(u, w) = (r / 4) p`. -/
def chart (g : ℕ) (k : Fin g) (p : EuclideanSpace ℝ (Fin 2)) : ↥(carrier g) :=
  ⟨chartParam g k (radialShrink p), (chartParam_mem (norm_radialShrink_lt p) k).1⟩

/-- The crossing chart, as a point of `ℝ³`. -/
theorem coe_chart (k : Fin g) (p : EuclideanSpace ℝ (Fin 2)) :
    (chart g k p : EuclideanSpace ℝ (Fin 3)) = chartParam g k (radialShrink p) := rfl

/-- On the unit circle the crossing chart is the parametrisation `chartParam`. -/
theorem coe_chart_of_norm_eq_one (k : Fin g) {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1) :
    (chart g k p : EuclideanSpace ℝ (Fin 3)) = chartParam g k p := by
  rw [coe_chart, radialShrink, hp]
  norm_num

/-- A point of the cut surface in `chartDomain g k` whose coordinates are a point `p` of the
unit circle is the image of `p` under the crossing chart. -/
theorem chart_eq_of_chartInv_eq (k : Fin g) {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1)
    {q : ↥(carrier g)} (hd : (q : EuclideanSpace ℝ (Fin 3)) ∈ chartDomain g k)
    (h : chartInv g k q = p) : chart g k p = q := by
  apply Subtype.ext
  rw [coe_chart_of_norm_eq_one k hp, ← h, chartParam_chartInv q.2.1 hd]

/-- **The crossing charts are open embeddings** of the plane into the cut standard surface. -/
theorem isOpenEmbedding_chart (g : ℕ) (k : Fin g) : Topology.IsOpenEmbedding (chart g k) := by
  have hcont : ContinuousOn (fun q : ↥(carrier g) => chartInv g k q)
      {q : ↥(carrier g) | (q : EuclideanSpace ℝ (Fin 3)) ∈ chartDomain g k} :=
    (continuousOn_chartInv g k).comp continuous_subtype_val.continuousOn fun q hq => hq
  have hopen : IsOpen {q : ↥(carrier g) | (q : EuclideanSpace ℝ (Fin 3)) ∈ chartDomain g k} :=
    (isOpen_chartDomain g k).preimage continuous_subtype_val
  have hW : IsOpen {q : ↥(carrier g) | (q : EuclideanSpace ℝ (Fin 3)) ∈ chartDomain g k ∧
      ‖chartInv g k q‖ < 3 / 2} := by
    have h := hcont.isOpen_inter_preimage hopen (isOpen_ball (x := 0) (ε := 3 / 2))
    convert h using 1
    ext q
    simp
  refine isOpenEmbedding_of_continuousOn_leftInverse
    (g := fun q : ↥(carrier g) => radialStretch (chartInv g k q)) hW ?_ ?_ ?_ ?_ ?_
  · exact Continuous.subtype_mk ((continuous_chartParam g k).comp continuous_radialShrink) _
  · exact continuousOn_radialStretch.comp (hcont.mono fun q hq => hq.1) fun q hq => hq.2
  · intro p
    refine ⟨(chartParam_mem (norm_radialShrink_lt p) k).2, ?_⟩
    rw [coe_chart, chartInv_chartParam (norm_radialShrink_lt p) k]
    exact norm_radialShrink_lt p
  · intro p
    change radialStretch (chartInv g k (chartParam g k (radialShrink p))) = p
    rw [chartInv_chartParam (norm_radialShrink_lt p) k, radialStretch_radialShrink]
  · rintro q ⟨hqd, hq⟩
    apply Subtype.ext
    change chartParam g k (radialShrink (radialStretch (chartInv g k q))) = q
    rw [radialShrink_radialStretch hq, chartParam_chartInv q.2.1 hqd]

/-- The point with the coordinates `(u, w) = (r / 4) v` satisfies
`2 (x - c)² + y² = r² + u² + w²`. -/
theorem chartParam_sq {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) (k : Fin g) :
    2 * ((chartParam g k v) 0 - holeCentre g k) ^ 2 + (chartParam g k v) 1 ^ 2 =
      holeRadius g ^ 2 + chartScale g ^ 2 * ‖v‖ ^ 2 := by
  simp only [chartParam, point₃_zero, point₃_one]
  rw [chartHeight_sq hv k, norm_sq_fin_two]
  ring

/-- A point `(x, y, z)` of the standard surface with `y > 0` and
`2 (x - c)² + y² < r² + (3 r / 8)²` lies in `chartDomain g k`, and its coordinates `v` satisfy
`(r / 4)² ‖v‖² = 2 (x - c)² + y² - r²`. -/
theorem norm_chartInv_sq {k : Fin g} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard g)
    (hy : 0 < q 1)
    (h : 2 * (q 0 - holeCentre g k) ^ 2 + q 1 ^ 2 < holeRadius g ^ 2 + (3 / 2 * chartScale g) ^ 2) :
    q ∈ chartDomain g k ∧ chartScale g ^ 2 * ‖chartInv g k q‖ ^ 2 =
      2 * (q 0 - holeCentre g k) ^ 2 + q 1 ^ 2 - holeRadius g ^ 2 := by
  have hr := holeRadius_pos k
  have he := chartScale_pos k
  have hc : 0 < cofactor g k (q 0) (q 1) := by
    refine cofactor_pos ?_
    rw [hole_eq]
    unfold chartScale at h
    nlinarith [sq_nonneg (q 0 - holeCentre g k), sq_pos_of_pos hr]
  refine ⟨⟨hy, hc⟩, ?_⟩
  have hq' : q 2 ^ 2 = hole g k (q 0) (q 1) * cofactor g k (q 0) (q 1) := by
    rw [← profile_eq_hole_mul_cofactor k]
    exact hq
  have e2 : (q 2 / √(cofactor g k (q 0) (q 1))) ^ 2 = hole g k (q 0) (q 1) := by
    rw [div_pow, Real.sq_sqrt hc.le, hq', mul_div_assoc, div_self hc.ne', mul_one]
  rw [norm_sq_fin_two]
  simp only [chartInv, planePoint_zero, planePoint_one]
  rw [div_pow, div_pow, e2, hole_eq]
  field_simp
  ring

/-- **The image of the crossing chart.**  A point `(x, y, z)` of the cut surface lies in the
image of the crossing chart of the hole `k` exactly when `y > 0` and
`2 (x - c)² + y² < r² + (3 r / 8)²`. -/
theorem mem_range_chart_iff (k : Fin g) (q : ↥(carrier g)) :
    q ∈ range (chart g k) ↔ 0 < (q : EuclideanSpace ℝ (Fin 3)) 1 ∧
      2 * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 < holeRadius g ^ 2 + (3 / 2 * chartScale g) ^ 2 := by
  have he := chartScale_pos k
  constructor
  · rintro ⟨p, rfl⟩
    have hp := norm_radialShrink_lt p
    refine ⟨(chartParam_mem hp k).2.1, ?_⟩
    rw [coe_chart, chartParam_sq hp k]
    have h1 : ‖radialShrink p‖ ^ 2 < 9 / 4 := by nlinarith [norm_nonneg (radialShrink p)]
    nlinarith [mul_lt_mul_of_pos_left h1 (sq_pos_of_pos he)]
  · rintro ⟨hy, h⟩
    obtain ⟨hd, hn⟩ := norm_chartInv_sq q.2.1 hy h
    have hv : ‖chartInv g k q‖ < 3 / 2 := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [sq_pos_of_pos he, mul_le_mul hcon hcon (by norm_num) (norm_nonneg _)]
    refine ⟨radialStretch (chartInv g k q), Subtype.ext ?_⟩
    rw [coe_chart, radialShrink_radialStretch hv, chartParam_chartInv q.2.1 hd]

/-- **The closed disc of the crossing chart.**  A point `(x, y, z)` of the cut surface lies in
the image of the closed unit disc under the crossing chart of the hole `k` exactly when `y > 0`
and `2 (x - c)² + y² ≤ r² + (r / 4)²`. -/
theorem mem_image_chart_closedBall_iff (k : Fin g) (q : ↥(carrier g)) :
    q ∈ chart g k '' closedBall 0 1 ↔ 0 < (q : EuclideanSpace ℝ (Fin 3)) 1 ∧
      2 * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 ≤ holeRadius g ^ 2 + chartScale g ^ 2 := by
  have he := chartScale_pos k
  constructor
  · rintro ⟨p, hp1, rfl⟩
    have hp := norm_radialShrink_lt p
    have hp2 : ‖radialShrink p‖ ≤ 1 :=
      (norm_radialShrink_le_one_iff p).2 (mem_closedBall_zero_iff.1 hp1)
    refine ⟨(chartParam_mem hp k).2.1, ?_⟩
    rw [coe_chart, chartParam_sq hp k]
    have h1 : ‖radialShrink p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (radialShrink p)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (chartScale g))]
  · rintro ⟨hy, h⟩
    obtain ⟨hd, hn⟩ := norm_chartInv_sq q.2.1 hy
      (lt_of_le_of_lt h (by nlinarith [sq_pos_of_pos he]))
    have hv : ‖chartInv g k q‖ ≤ 1 := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [sq_pos_of_pos he, mul_lt_mul hcon hcon.le one_pos (norm_nonneg _)]
    have hv' : ‖chartInv g k q‖ < 3 / 2 := by linarith
    refine ⟨radialStretch (chartInv g k q), ?_, Subtype.ext ?_⟩
    · rw [mem_closedBall_zero_iff, ← norm_radialShrink_le_one_iff,
        radialShrink_radialStretch hv']
      exact hv
    · rw [coe_chart, radialShrink_radialStretch hv', chartParam_chartInv q.2.1 hd]

/-- The closed discs of the crossing charts of different holes are disjoint. -/
theorem disjoint_image_chart_closedBall {k l : Fin g} (hkl : k ≠ l) :
    Disjoint (chart g k '' closedBall 0 1) (chart g l '' closedBall 0 1) := by
  rw [Set.disjoint_left]
  intro q hk hl
  obtain ⟨-, hk⟩ := (mem_image_chart_closedBall_iff k q).1 hk
  obtain ⟨-, hl⟩ := (mem_image_chart_closedBall_iff l q).1 hl
  have hr := holeRadius_pos k
  have h3 := three_radius_lt_abs_holeCentre_sub hkl
  have h1 : |(q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k| < holeRadius g := by
    refine abs_lt_of_sq_lt_sq ?_ hr.le
    unfold chartScale at hk
    nlinarith [sq_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 1), sq_pos_of_pos hr]
  have h2 : |(q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g l| < holeRadius g := by
    refine abs_lt_of_sq_lt_sq ?_ hr.le
    unfold chartScale at hl
    nlinarith [sq_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 1), sq_pos_of_pos hr]
  have h4 : |holeCentre g k - holeCentre g l| ≤
      |(q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k| +
        |(q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g l| := by
    have h5 : holeCentre g k - holeCentre g l =
        ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g l) -
          ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) := by ring
    rw [h5, add_comm]
    exact abs_sub _ _
  linarith

end Surface.StandardCut
