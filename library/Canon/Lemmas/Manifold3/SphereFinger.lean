/-
A finger move on the equatorial sphere of the 3-sphere: two round circles that cross twice.
-/
import Canon.Lemmas.Manifold3.SphereHandleslide

/-!
# A finger move on the equatorial sphere of the 3-sphere

On the equatorial 2-sphere of the 3-sphere, seen through the stereographic projection, the
circle of radius `12 / 13` about `0` and the circle of radius `5 / 13` about `1` cross in the two
points `(144 ± 60 i) / 169`, at right angles.  The functions `‖ζ - 1‖ ^ 2 - 25 / 169` and
`‖ζ‖ ^ 2 - 144 / 169` are coordinates of the plane near either point, and give crossing charts
there.  So the lower circles of radii `12 / 13` and `3` about `0` and the upper circles of
radius `5 / 13` about `0` and `1` form a pointed Heegaard diagram with two crossings, and the
upper circles of a diagram without crossings grow to them.

## Main results

* `Manifold3.SphereSlide.stereoChart`: the stereographic projection as a chart of the Heegaard
  surface.
* `Manifold3.SphereSlide.isCrossingChart_finger`: the crossing charts at the two common points.
* `Manifold3.SphereSlide.isPointedHeegaardDiagram_finger`: the diagram with two crossings.
* `Manifold3.SphereSlide.isPointedHeegaardDiagram_discs`: the diagrams with two small upper
  circles about `0` and `1`, without crossings.
* `Manifold3.SphereSlide.exists_growing`: the two circles about `0` and `1` grow.
* `Manifold3.SphereSlide.ncard_finger`: the number of crossings.
-/

noncomputable section

namespace Manifold3

open Set Metric Topology

open scoped RealInnerProductSpace

namespace SphereSlide

open UnknotDiagram

/-! ### The stereographic chart -/

/-- The stereographic projection as a chart of the Heegaard surface: it is defined off the pole
and its values fill the plane. -/
def stereoChart : OpenPartialHomeomorph ↥(lower ∩ upper) ℂ where
  toFun x := stereoInv x
  invFun ζ := ⟨stereo ζ, stereo_mem ζ⟩
  source := {x | (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ pole}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' ζ _ := stereo_ne_pole ζ
  left_inv' x hx := Subtype.ext (stereo_stereoInv x.2 hx)
  right_inv' ζ _ := stereoInv_stereo ζ
  open_source := isOpen_compl_singleton.preimage continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_stereoInv_comp
      (F := fun p : {x : ↥(lower ∩ upper) | (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ pole} =>
        ((p : ↥(lower ∩ upper)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (continuous_subtype_val.comp continuous_subtype_val) (fun p => p.1.2) fun p => p.2
  continuousOn_invFun := (continuous_stereo.subtype_mk _).continuousOn

/-! ### Coordinates near the crossings -/

/-- The coordinates of the plane adapted to the circle of radius `12 / 13` about `0` and the
circle of radius `5 / 13` about `1`: the real part vanishes exactly on the second circle and the
imaginary part exactly on the first. -/
def fingerMap (ζ : ℂ) : ℂ :=
  ((32 * ((ζ.re - 1) ^ 2 + ζ.im ^ 2 - 25 / 169) : ℝ) : ℂ) +
    ((32 * (ζ.re ^ 2 + ζ.im ^ 2 - 144 / 169) : ℝ) : ℂ) * Complex.I

theorem fingerMap_re (ζ : ℂ) :
    (fingerMap ζ).re = 32 * ((ζ.re - 1) ^ 2 + ζ.im ^ 2 - 25 / 169) := by
  simp only [fingerMap, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

theorem fingerMap_im (ζ : ℂ) : (fingerMap ζ).im = 32 * (ζ.re ^ 2 + ζ.im ^ 2 - 144 / 169) := by
  simp only [fingerMap, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]

theorem continuous_fingerMap : Continuous fingerMap := by
  unfold fingerMap
  fun_prop

/-- The real part of the point with the coordinates `z`. -/
def fingerRe (z : ℂ) : ℝ :=
  144 / 169 + (z.im - z.re) / 64

/-- The square of the imaginary part of the point with the coordinates `z`. -/
def fingerSq (z : ℂ) : ℝ :=
  z.im / 32 + 144 / 169 - fingerRe z ^ 2

/-- The point with the coordinates `z` in the half plane of sign `ε`. -/
def fingerInv (ε : ℝ) (z : ℂ) : ℂ :=
  (fingerRe z : ℂ) + ((ε * √(fingerSq z) : ℝ) : ℂ) * Complex.I

theorem fingerInv_re (ε : ℝ) (z : ℂ) : (fingerInv ε z).re = fingerRe z := by
  simp only [fingerInv, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

theorem fingerInv_im (ε : ℝ) (z : ℂ) : (fingerInv ε z).im = ε * √(fingerSq z) := by
  simp only [fingerInv, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]

theorem continuous_fingerInv (ε : ℝ) : Continuous (fingerInv ε) := by
  unfold fingerInv fingerSq fingerRe
  fun_prop

/-- In the unit disc of the coordinates the square of the imaginary part is positive. -/
theorem fingerSq_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < fingerSq z := by
  have h1 : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    nlinarith
  have hb : -1 < z.im ∧ z.im < 1 := by
    constructor <;> nlinarith [sq_nonneg z.re]
  have ha : -1 < z.re ∧ z.re < 1 := by
    constructor <;> nlinarith [sq_nonneg z.im]
  unfold fingerSq fingerRe
  nlinarith [sq_nonneg (z.im - z.re), sq_nonneg (z.im + z.re)]

/-- The coordinates of the point with the coordinates `z`. -/
theorem fingerMap_fingerInv {ε : ℝ} (hε : ε ^ 2 = 1) {z : ℂ} (hz : 0 ≤ fingerSq z) :
    fingerMap (fingerInv ε z) = z := by
  have hs : (ε * √(fingerSq z)) ^ 2 = fingerSq z := by
    rw [mul_pow, hε, one_mul, Real.sq_sqrt hz]
  apply Complex.ext
  · rw [fingerMap_re, fingerInv_re, fingerInv_im, hs]
    unfold fingerSq fingerRe
    ring
  · rw [fingerMap_im, fingerInv_re, fingerInv_im, hs]
    unfold fingerSq
    ring

/-- A point of the half plane of sign `ε` is the point with its coordinates. -/
theorem fingerInv_fingerMap {ε : ℝ} (hε : ε ^ 2 = 1) {ζ : ℂ} (hζ : 0 < ε * ζ.im) :
    fingerInv ε (fingerMap ζ) = ζ := by
  have hre : fingerRe (fingerMap ζ) = ζ.re := by
    rw [fingerRe, fingerMap_re, fingerMap_im]
    ring
  have hsq : fingerSq (fingerMap ζ) = ζ.im ^ 2 := by
    rw [fingerSq, hre, fingerMap_im]
    ring
  apply Complex.ext
  · rw [fingerInv_re, hre]
  · rw [fingerInv_im, hsq, Real.sqrt_sq_eq_abs]
    have hε' : ε = 1 ∨ ε = -1 := by
      have h : (ε - 1) * (ε + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hε' with rfl | rfl
    · rw [one_mul] at hζ ⊢
      exact abs_of_pos hζ
    · rw [abs_of_neg (by linarith), neg_one_mul, neg_neg]

/-- The chart of the plane around the crossing point of the two circles in the half plane of
sign `ε`, onto the unit disc. -/
def fingerChart (ε : ℝ) (hε : ε ^ 2 = 1) : OpenPartialHomeomorph ℂ ℂ where
  toFun := fingerMap
  invFun := fingerInv ε
  source := {ζ | 0 < ε * ζ.im ∧ ‖fingerMap ζ‖ < 1}
  target := ball 0 1
  map_source' _ h := mem_ball_zero_iff.2 h.2
  map_target' z hz := by
    have hz' := mem_ball_zero_iff.1 hz
    have hs := fingerSq_pos hz'
    refine ⟨?_, ?_⟩
    · rw [fingerInv_im, ← mul_assoc, ← sq, hε, one_mul]
      exact Real.sqrt_pos.2 hs
    · rw [fingerMap_fingerInv hε hs.le]
      exact hz'
  left_inv' _ h := fingerInv_fingerMap hε h.1
  right_inv' _ hz := fingerMap_fingerInv hε (fingerSq_pos (mem_ball_zero_iff.1 hz)).le
  open_source := (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) (g := fun ζ : ℂ => ε * ζ.im)
    continuous_const (by fun_prop)).inter (isOpen_lt continuous_fingerMap.norm continuous_const)
  open_target := isOpen_ball
  continuousOn_toFun := continuous_fingerMap.continuousOn
  continuousOn_invFun := (continuous_fingerInv ε).continuousOn

/-! ### The crossing charts -/

/-- The distance of a point of the plane to a real centre, in coordinates. -/
theorem norm_sub_eq_iff {c ρ : ℝ} (hρ : 0 ≤ ρ) (ζ : ℂ) :
    ‖ζ - c‖ = ρ ↔ (ζ.re - c) ^ 2 + ζ.im ^ 2 = ρ ^ 2 := by
  rw [← norm_sub_ofReal_sq, pow_left_inj₀ (norm_nonneg _) hρ two_ne_zero]

/-- The points of the lower circles of the finger diagram, the circles of radii `12 / 13` and
`3` about `0`. -/
theorem stereo_mem_lower_finger_iff (ζ : ℂ) :
    stereo ζ ∈ circleSet ![circ 0 (12 / 13), circ 0 3] ↔
      ζ.re ^ 2 + ζ.im ^ 2 = 144 / 169 ∨ ζ.re ^ 2 + ζ.im ^ 2 = 9 := by
  rw [circleSet_pair, mem_union, stereo_mem_range_circ (by norm_num),
    stereo_mem_range_circ (by norm_num), norm_sub_eq_iff (by norm_num),
    norm_sub_eq_iff (by norm_num)]
  norm_num

/-- The points of the upper circles of the finger diagram, the circles of radius `5 / 13` about
`0` and `1`. -/
theorem stereo_mem_upper_finger_iff (ζ : ℂ) :
    stereo ζ ∈ circleSet ![circ 0 (5 / 13), circ 1 (5 / 13)] ↔
      ζ.re ^ 2 + ζ.im ^ 2 = 25 / 169 ∨ (ζ.re - 1) ^ 2 + ζ.im ^ 2 = 25 / 169 := by
  rw [circleSet_pair, mem_union, stereo_mem_range_circ (by norm_num),
    stereo_mem_range_circ (by norm_num), norm_sub_eq_iff (by norm_num),
    norm_sub_eq_iff (by norm_num)]
  norm_num

/-- The crossing charts of the finger diagram: around the point with the coordinates `0` in
either half plane, the lower circles are the real axis and the upper circles the imaginary
axis of the coordinates. -/
theorem isCrossingChart_finger {ε : ℝ} (hε : ε ^ 2 = 1) :
    IsCrossingChart (lower ∩ upper) (circleSet ![circ 0 (12 / 13), circ 0 3])
      (circleSet ![circ 0 (5 / 13), circ 1 (5 / 13)]) (stereo (fingerInv ε 0))
      (stereoChart.trans (fingerChart ε hε)) := by
  refine ⟨?_, rfl, fun z hz => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_left.2 fun _ _ => mem_univ _
  · have hz' := mem_ball_zero_iff.1 hz
    have hmap := fingerMap_fingerInv hε (fingerSq_pos hz').le
    have hre := congrArg Complex.re hmap
    have him := congrArg Complex.im hmap
    rw [fingerMap_re] at hre
    rw [fingerMap_im] at him
    have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz')
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz')
    change (stereo (fingerInv ε z) ∈ _ ↔ _) ∧ (stereo (fingerInv ε z) ∈ _ ↔ _)
    rw [stereo_mem_lower_finger_iff, stereo_mem_upper_finger_iff]
    refine ⟨⟨?_, fun h => Or.inl (by linarith)⟩, ⟨?_, fun h => Or.inr (by linarith)⟩⟩
    · rintro (h | h)
      · linarith
      · linarith
    · rintro (h | h)
      · linarith
      · linarith

/-- A common point of a lower and an upper circle of the finger diagram is one of the two points
with the coordinates `0`. -/
theorem eq_stereo_fingerInv {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p ∈ circleSet ![circ 0 (12 / 13), circ 0 3] ∩
      circleSet ![circ 0 (5 / 13), circ 1 (5 / 13)]) :
    p = stereo (fingerInv 1 0) ∨ p = stereo (fingerInv (-1) 0) := by
  have hp0 := hp.1
  rw [circleSet_pair] at hp0
  obtain ⟨ζ, rfl⟩ : ∃ ζ, stereo ζ = p := by
    rcases hp0 with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> exact ⟨_, rfl⟩
  rw [mem_inter_iff, stereo_mem_lower_finger_iff, stereo_mem_upper_finger_iff] at hp
  obtain ⟨h1 | h1, h2 | h2⟩ := hp
  · linarith
  · have hmap : fingerMap ζ = 0 := by
      apply Complex.ext
      · rw [fingerMap_re, h2]
        norm_num
      · rw [fingerMap_im, h1]
        norm_num
    have hre : ζ.re = 144 / 169 := by linarith
    have him : ζ.im ≠ 0 := by
      intro h
      rw [hre, h] at h1
      norm_num at h1
    rcases lt_or_gt_of_ne him with h | h
    · right
      rw [← hmap, fingerInv_fingerMap (by norm_num) (by linarith)]
    · left
      rw [← hmap, fingerInv_fingerMap (by norm_num) (by linarith)]
  · linarith
  · nlinarith [sq_nonneg ζ.im]

/-- The two points with the coordinates `0` lie on a lower and on an upper circle of the finger
diagram. -/
theorem stereo_fingerInv_mem {ε : ℝ} (hε : ε ^ 2 = 1) :
    stereo (fingerInv ε 0) ∈ circleSet ![circ 0 (12 / 13), circ 0 3] ∩
      circleSet ![circ 0 (5 / 13), circ 1 (5 / 13)] := by
  have hmap := fingerMap_fingerInv hε (fingerSq_pos (z := 0) (by simp)).le
  have hre := congrArg Complex.re hmap
  have him := congrArg Complex.im hmap
  rw [fingerMap_re, Complex.zero_re] at hre
  rw [fingerMap_im, Complex.zero_im] at him
  rw [mem_inter_iff, stereo_mem_lower_finger_iff, stereo_mem_upper_finger_iff]
  exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩

/-- The lower and the upper circles of the finger diagram have exactly two common points. -/
theorem ncard_finger :
    (circleSet ![circ 0 (12 / 13), circ 0 3] ∩
      circleSet ![circ 0 (5 / 13), circ 1 (5 / 13)]).ncard = 2 := by
  have hset : circleSet ![circ 0 (12 / 13), circ 0 3] ∩
      circleSet ![circ 0 (5 / 13), circ 1 (5 / 13)] =
      {stereo (fingerInv 1 0), stereo (fingerInv (-1) 0)} := by
    refine Subset.antisymm (fun p hp => eq_stereo_fingerInv hp) ?_
    rintro p (rfl | rfl)
    · exact stereo_fingerInv_mem (by norm_num)
    · exact stereo_fingerInv_mem (by norm_num)
  rw [hset, ncard_pair]
  intro h
  have h1 := congrArg Complex.im (stereo_injective h)
  rw [fingerInv_im, fingerInv_im] at h1
  have hs := Real.sqrt_pos.2 (fingerSq_pos (z := 0) (by simp))
  linarith

/-! ### The diagrams -/

/-- The finger diagram: the lower circles of radii `12 / 13` and `3` about `0`, the upper circles
of radius `5 / 13` about `0` and `1`, and the three basepoints.  The first lower circle and the
second upper circle cross in two points. -/
theorem isPointedHeegaardDiagram_finger :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 (12 / 13), circ 0 3]
      ![circ 0 (5 / 13), circ 1 (5 / 13)] basepoints := by
  refine isPointedHeegaardDiagram_circ_of_transverse (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (concentric_components (by norm_num) (by norm_num) (by norm_num))
    (two_discs_components (by norm_num) (by norm_num))
  · intro ζ h0 h1
    linarith
  · intro ζ h0 h1
    linarith [one_le_norm_add_norm ζ]
  · intro p hp
    rcases eq_stereo_fingerInv hp with rfl | rfl
    · exact ⟨_, isCrossingChart_finger (by norm_num)⟩
    · exact ⟨_, isCrossingChart_finger (by norm_num)⟩

/-- The diagrams without crossings: the lower circles of radii `r < 1 < R` about `0` and the
upper circles of radius `τ` about `0` and `1`, where `τ < r`, `r + τ < 1` and `1 + τ < R`, and
the three basepoints. -/
theorem isPointedHeegaardDiagram_discs {r R τ : ℝ} (hτ : 0 < τ) (hτr : τ < r) (hr : r + τ < 1)
    (hR : 1 + τ < R) :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 r, circ 0 R] ![circ 0 τ, circ 1 τ]
      basepoints := by
  refine isPointedHeegaardDiagram_circ (by linarith) (by linarith) hτ hτ ?_ ?_ ?_
    (concentric_components (by linarith) (by linarith) (by linarith))
    (two_discs_components hτ (by linarith))
  · intro ζ h0 h1
    linarith
  · intro ζ h0 h1
    linarith [one_le_norm_add_norm ζ]
  · rintro ζ (h | h)
    · exact ⟨by linarith, by linarith [one_le_norm_add_norm ζ]⟩
    · exact ⟨by linarith, by linarith [norm_sub_zero_le ζ]⟩

/-- In the diagrams without crossings no lower circle meets an upper circle. -/
theorem circleSet_inter_discs {r R τ : ℝ} (hτ : 0 < τ) (hτr : τ < r) (hr : r + τ < 1)
    (hR : 1 + τ < R) :
    circleSet ![circ 0 r, circ 0 R] ∩ circleSet ![circ 0 τ, circ 1 τ] = ∅ := by
  have hr0 : 0 < r := hτ.trans hτr
  have hR0 : 0 < R := by linarith
  rw [circleSet_pair, circleSet_pair, eq_empty_iff_forall_notMem]
  rintro p ⟨hp, hp'⟩
  obtain ⟨ζ, rfl⟩ : ∃ ζ, stereo ζ = p := by
    rcases hp with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> exact ⟨_, rfl⟩
  rw [mem_union, stereo_mem_range_circ hr0, stereo_mem_range_circ hR0] at hp
  rw [mem_union, stereo_mem_range_circ hτ, stereo_mem_range_circ hτ] at hp'
  rcases hp with h | h <;> rcases hp' with h' | h'
  · linarith
  · linarith [one_le_norm_add_norm ζ]
  · linarith
  · linarith [norm_sub_zero_le ζ]

/-! ### Growing circles -/

/-- The circles of radius `τ` about `0` and `1` grow, or shrink, to the circles of radius `τ'`:
at every time the two circles are disjoint simple closed curves on the surface off the
basepoints. -/
theorem exists_growing {τ τ' : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1 / 2) (hτ' : 0 < τ')
    (hτ'1 : τ' < 1 / 2) :
    ∃ F : Fin (0 + 3 - 1) → unitInterval × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, Continuous (F i)) ∧
      (∀ i, (range fun u => F i (0, u)) = range (![circ 0 τ, circ 1 τ] i)) ∧
      (∀ i, (range fun u => F i (1, u)) = range (![circ 0 τ', circ 1 τ'] i)) ∧
      ∀ t : unitInterval,
        (∀ i, IsEmbedding (fun u => F i (t, u)) ∧
          (range fun u => F i (t, u)) ⊆ (lower ∩ upper) \ range basepoints) ∧
        Pairwise fun i j => Disjoint (range fun u => F i (t, u)) (range fun u => F j (t, u)) := by
  have h2 : ∀ P : Fin 2 → Prop, P 0 → P 1 → ∀ i, P i := by
    intro P h0 h1 i
    fin_cases i <;> assumption
  have hpw : ∀ r : Fin 2 → Fin 2 → Prop, r 0 1 → r 1 0 → Pairwise r := by
    intro r h01 h10 i j hij
    fin_cases i <;> fin_cases j <;> first | exact h01 | exact h10 | exact absurd rfl hij
  have hc : ∀ c : ℝ, Continuous fun p : unitInterval × Circle =>
      circ c ((1 - (p.1 : ℝ)) * τ + (p.1 : ℝ) * τ') p.2 :=
    fun c => continuous_stereo.comp (by fun_prop)
  have ht : ∀ t : unitInterval, 0 < (1 - (t : ℝ)) * τ + (t : ℝ) * τ' ∧
      (1 - (t : ℝ)) * τ + (t : ℝ) * τ' < 1 / 2 := by
    intro t
    have h0 := t.2.1
    have h1 := t.2.2
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]
      constructor <;> linarith
    · have e1 := mul_pos h hτ'
      have e2 := mul_nonneg (sub_nonneg.2 h1) hτ.le
      have e3 := mul_pos h (sub_pos.2 hτ'1)
      have e4 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hτ1.le)
      constructor <;> nlinarith
  have hd : ∀ t : unitInterval,
      Disjoint (range (circ 0 ((1 - (t : ℝ)) * τ + (t : ℝ) * τ')))
        (range (circ 1 ((1 - (t : ℝ)) * τ + (t : ℝ) * τ'))) := fun t =>
    disjoint_range_circ (ht t).1 (ht t).1 fun ζ h0 h1 => by
      linarith [(ht t).2, one_le_norm_add_norm ζ]
  refine ⟨![fun p => circ 0 ((1 - (p.1 : ℝ)) * τ + (p.1 : ℝ) * τ') p.2,
      fun p => circ 1 ((1 - (p.1 : ℝ)) * τ + (p.1 : ℝ) * τ') p.2],
    h2 _ (hc 0) (hc 1), h2 _ ?_ ?_, h2 _ ?_ ?_,
    fun t => ⟨h2 _ ⟨?_, ?_⟩ ⟨?_, ?_⟩, hpw _ (hd t) (hd t).symm⟩⟩
  · change (range fun u => circ 0 ((1 - ((0 : unitInterval) : ℝ)) * τ +
      ((0 : unitInterval) : ℝ) * τ') u) = range (circ 0 τ)
    rw [Set.Icc.coe_zero, zero_mul, add_zero, sub_zero, one_mul]
  · change (range fun u => circ 1 ((1 - ((0 : unitInterval) : ℝ)) * τ +
      ((0 : unitInterval) : ℝ) * τ') u) = range (circ 1 τ)
    rw [Set.Icc.coe_zero, zero_mul, add_zero, sub_zero, one_mul]
  · change (range fun u => circ 0 ((1 - ((1 : unitInterval) : ℝ)) * τ +
      ((1 : unitInterval) : ℝ) * τ') u) = range (circ 0 τ')
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
  · change (range fun u => circ 1 ((1 - ((1 : unitInterval) : ℝ)) * τ +
      ((1 : unitInterval) : ℝ) * τ') u) = range (circ 1 τ')
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
  · exact isEmbedding_circ 0 (ht t).1.ne'
  · change range (circ 0 ((1 - (t : ℝ)) * τ + (t : ℝ) * τ')) ⊆
      (lower ∩ upper) \ range basepoints
    refine range_circ_subset_diff (ht t).1 ?_ ?_
    · rw [Complex.ofReal_zero, sub_zero, norm_zero]
      exact (ht t).1.ne
    · rw [Complex.ofReal_zero, sub_zero, norm_one]
      linarith [(ht t).2]
  · exact isEmbedding_circ 1 (ht t).1.ne'
  · change range (circ 1 ((1 - (t : ℝ)) * τ + (t : ℝ) * τ')) ⊆
      (lower ∩ upper) \ range basepoints
    refine range_circ_subset_diff (ht t).1 ?_ ?_
    · rw [Complex.ofReal_one, zero_sub, norm_neg, norm_one]
      linarith [(ht t).2]
    · rw [Complex.ofReal_one, sub_self, norm_zero]
      exact (ht t).1.ne

end SphereSlide

end Manifold3
