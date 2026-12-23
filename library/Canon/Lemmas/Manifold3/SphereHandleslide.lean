/-
Round circles on the equatorial 2-sphere of the 3-sphere, through the stereographic projection.
-/
import Canon.Lemmas.Manifold3.UnknotDiagram
import Canon.Lemmas.Topology.CircleWinding

/-!
# Round circles on the equatorial sphere of the 3-sphere

The equatorial 2-sphere `x₁ = 0` of the unit sphere of `ℝ⁴` is the Heegaard surface of the
splitting into the two hemispheres.  The inverse stereographic projection `stereo` maps the
complex plane onto this sphere without its pole `(0, 0, 0, 1)`, and `stereoN` is the chart
around the pole.  The image of the circle of centre `c` (real) and radius `ρ` of the plane is
the circle `circ c ρ`.

## Main results

* `Manifold3.SphereSlide.exists_stereo_eq`: every point of the equatorial sphere other than the
  pole is a value of `stereo`.
* `Manifold3.SphereSlide.exists_disc_lower`, `Manifold3.SphereSlide.exists_disc_upper`: every
  circle bounds a disc in either hemisphere.
* `Manifold3.SphereSlide.existsUnique_mem_connectedComponentIn`: a criterion for the condition
  that every component holds exactly one basepoint.
* `Manifold3.SphereSlide.isPointedHeegaardDiagram_before`,
  `Manifold3.SphereSlide.isPointedHeegaardDiagram_after`: two pointed Heegaard diagrams of genus
  zero with three basepoints, the images of `0` and `1` and the pole.  Before, the lower circles
  are the circles of radius `1 / 4` about `0` and `1`; after, the second one is replaced by the
  circle of radius `3` about `0`.
* `Manifold3.SphereSlide.pants`: the pair of pants between these three circles, the image of
  the disc with two holes.
* `Manifold3.SphereSlide.false_of_isotopy`: an isotopy in the surface off the basepoints cannot
  take a circle that does not go around `0` onto a circle about `0`.
* `Manifold3.SphereSlide.isPointedHeegaardDiagram_shifted`: the diagram with the lower circles
  of radii `1 / 4` and `3` about `1`; `Manifold3.SphereSlide.isPointedHeegaardDiagram_inner`:
  the diagram whose inner lower circle lies inside the inner upper circle.
* `Manifold3.SphereSlide.isPointedHeegaardDiagram_concentric`,
  `Manifold3.SphereSlide.isPointedHeegaardDiagram_before_swap`: diagrams with two lower circles
  about `0`; `Manifold3.SphereSlide.not_isPointedHeegaardDiagram_common`: a circle is not a
  lower and an upper circle of one pointed Heegaard diagram.
* `Manifold3.SphereSlide.exists_translation`, `Manifold3.SphereSlide.exists_scaling`: two moving
  families of circles, the first across the basepoints, the second off the basepoints.
-/

noncomputable section

namespace Manifold3

open Set Metric Topology

open scoped RealInnerProductSpace

namespace SphereSlide

open UnknotDiagram

/-! ### The stereographic projection -/

/-- The vector of `ℝ⁴` of the inverse stereographic projection of the complex plane onto the
sphere `x₁ = 0`; for the sign `ε = 1` the origin goes to `(0, 0, 0, -1)` and for `ε = -1` to the
pole `(0, 0, 0, 1)`. -/
def stereoVec (ε : ℝ) (ζ : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[2 * ζ.re / (1 + ‖ζ‖ ^ 2), 0, 2 * ζ.im / (1 + ‖ζ‖ ^ 2), ε * (‖ζ‖ ^ 2 - 1) / (1 + ‖ζ‖ ^ 2)]

/-- The denominator of the stereographic projection is positive. -/
theorem one_add_sq_pos (ζ : ℂ) : 0 < 1 + ‖ζ‖ ^ 2 := by positivity

/-- The inverse stereographic projection takes its values in the unit sphere. -/
theorem norm_stereoVec {ε : ℝ} (hε : ε ^ 2 = 1) (ζ : ℂ) : ‖stereoVec ε ζ‖ = 1 := by
  have h : ‖stereoVec ε ζ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [stereoVec, Real.norm_eq_abs, sq_abs]
    have hn := re_sq_add_im_sq ζ
    have hp := one_add_sq_pos ζ
    simp
    field_simp
    nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The inverse stereographic projection is continuous. -/
theorem continuous_stereoVec (ε : ℝ) : Continuous (stereoVec ε) := by
  have h3 : ∀ ζ : ℂ, 1 + ‖ζ‖ ^ 2 ≠ 0 := fun ζ => (one_add_sq_pos ζ).ne'
  have h2 : Continuous fun ζ : ℂ => 1 + ‖ζ‖ ^ 2 := by fun_prop
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (by fun_prop : Continuous fun ζ : ℂ => 2 * ζ.re).div h2 h3
  · exact continuous_const
  · exact (by fun_prop : Continuous fun ζ : ℂ => 2 * ζ.im).div h2 h3
  · exact (by fun_prop : Continuous fun ζ : ℂ => ε * (‖ζ‖ ^ 2 - 1)).div h2 h3

/-- The inverse stereographic projection of the complex plane onto the sphere `x₁ = 0` of the
3-sphere without its pole `(0, 0, 0, 1)`; the origin goes to `(0, 0, 0, -1)`. -/
def stereo (ζ : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨stereoVec 1 ζ, mem_sphere_zero_iff_norm.2 (norm_stereoVec (one_pow 2) ζ)⟩

/-- The chart of the sphere `x₁ = 0` around its pole `(0, 0, 0, 1)`, the value at the origin. -/
def stereoN (ζ : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨stereoVec (-1) ζ, mem_sphere_zero_iff_norm.2 (norm_stereoVec (by norm_num) ζ)⟩

/-- The pole `(0, 0, 0, 1)` of the sphere `x₁ = 0`. -/
def pole : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := stereoN 0

/-- The stereographic projection is continuous. -/
theorem continuous_stereo : Continuous stereo :=
  (continuous_stereoVec 1).subtype_mk _

/-- The chart around the pole is continuous. -/
theorem continuous_stereoN : Continuous stereoN :=
  (continuous_stereoVec (-1)).subtype_mk _

/-- The coordinate `0` of the stereographic projection. -/
theorem stereo_zero (ζ : ℂ) :
    (stereo ζ : EuclideanSpace ℝ (Fin 4)) 0 = 2 * ζ.re / (1 + ‖ζ‖ ^ 2) := rfl

/-- The coordinate `1` of the stereographic projection. -/
theorem stereo_one (ζ : ℂ) : (stereo ζ : EuclideanSpace ℝ (Fin 4)) 1 = 0 := rfl

/-- The coordinate `2` of the stereographic projection. -/
theorem stereo_two (ζ : ℂ) :
    (stereo ζ : EuclideanSpace ℝ (Fin 4)) 2 = 2 * ζ.im / (1 + ‖ζ‖ ^ 2) := rfl

/-- The coordinate `3` of the stereographic projection. -/
theorem stereo_three (ζ : ℂ) :
    (stereo ζ : EuclideanSpace ℝ (Fin 4)) 3 = 1 * (‖ζ‖ ^ 2 - 1) / (1 + ‖ζ‖ ^ 2) := rfl

/-- The coordinates of the pole. -/
theorem coe_pole : (pole : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 0, 1] := by
  ext i
  fin_cases i <;> simp [pole, stereoN, stereoVec]

/-- The values of the stereographic projection lie on the Heegaard surface. -/
theorem stereo_mem (ζ : ℂ) : stereo ζ ∈ lower ∩ upper :=
  ⟨(mem_lower_iff _).2 (stereo_one ζ).ge, (mem_upper_iff _).2 (stereo_one ζ).le⟩

/-- The values of the chart around the pole lie on the Heegaard surface. -/
theorem stereoN_mem (ζ : ℂ) : stereoN ζ ∈ lower ∩ upper :=
  ⟨(mem_lower_iff _).2 (le_of_eq rfl), (mem_upper_iff _).2 (le_of_eq rfl)⟩

/-- The stereographic projection is injective. -/
theorem stereo_injective : Function.Injective stereo := by
  intro ζ ξ h
  have e0 : 2 * ζ.re / (1 + ‖ζ‖ ^ 2) = 2 * ξ.re / (1 + ‖ξ‖ ^ 2) :=
    congrFun (congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ⇑(y : EuclideanSpace ℝ (Fin 4))) h) 0
  have e2 : 2 * ζ.im / (1 + ‖ζ‖ ^ 2) = 2 * ξ.im / (1 + ‖ξ‖ ^ 2) :=
    congrFun (congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ⇑(y : EuclideanSpace ℝ (Fin 4))) h) 2
  have e3 : 1 * (‖ζ‖ ^ 2 - 1) / (1 + ‖ζ‖ ^ 2) = 1 * (‖ξ‖ ^ 2 - 1) / (1 + ‖ξ‖ ^ 2) :=
    congrFun (congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ⇑(y : EuclideanSpace ℝ (Fin 4))) h) 3
  have hζ := one_add_sq_pos ζ
  have hξ := one_add_sq_pos ξ
  have hn : ‖ζ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [div_eq_div_iff hζ.ne' hξ.ne'] at e3
    linarith
  rw [hn] at e0 e2
  apply Complex.ext
  · have := (div_left_inj' hξ.ne').1 e0
    linarith
  · have := (div_left_inj' hξ.ne').1 e2
    linarith

/-- The stereographic projection misses the pole. -/
theorem stereo_ne_pole (ζ : ℂ) : stereo ζ ≠ pole := by
  intro h
  have e3 : 1 * (‖ζ‖ ^ 2 - 1) / (1 + ‖ζ‖ ^ 2) = (pole : EuclideanSpace ℝ (Fin 4)) 3 :=
    congrFun (congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ⇑(y : EuclideanSpace ℝ (Fin 4))) h) 3
  rw [coe_pole] at e3
  have e3' : (‖ζ‖ ^ 2 - 1) / (1 + ‖ζ‖ ^ 2) = 1 := by simpa using e3
  have hζ := one_add_sq_pos ζ
  rw [div_eq_one_iff_eq hζ.ne'] at e3'
  linarith

/-- Every point of the Heegaard surface other than the pole is a value of the stereographic
projection. -/
theorem exists_stereo_eq {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ lower ∩ upper)
    (hp : y ≠ pole) : ∃ ζ, stereo ζ = y := by
  have h1 : (y : EuclideanSpace ℝ (Fin 4)) 1 = 0 :=
    le_antisymm ((mem_upper_iff y).1 hy.2) ((mem_lower_iff y).1 hy.1)
  have hs := sum_sq y
  rw [h1] at hs
  have h3 : (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
    intro h3
    rw [h3] at hs
    have h0 : (y : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by nlinarith
    have h2 : (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by nlinarith
    refine hp (Subtype.ext ?_)
    rw [coe_pole]
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have hd : 1 - (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
  refine ⟨⟨(y : EuclideanSpace ℝ (Fin 4)) 0 / (1 - (y : EuclideanSpace ℝ (Fin 4)) 3),
    (y : EuclideanSpace ℝ (Fin 4)) 2 / (1 - (y : EuclideanSpace ℝ (Fin 4)) 3)⟩, Subtype.ext ?_⟩
  set ζ : ℂ := ⟨(y : EuclideanSpace ℝ (Fin 4)) 0 / (1 - (y : EuclideanSpace ℝ (Fin 4)) 3),
    (y : EuclideanSpace ℝ (Fin 4)) 2 / (1 - (y : EuclideanSpace ℝ (Fin 4)) 3)⟩ with hζ
  have hn : ‖ζ‖ ^ 2 = (1 + (y : EuclideanSpace ℝ (Fin 4)) 3) /
      (1 - (y : EuclideanSpace ℝ (Fin 4)) 3) := by
    rw [← re_sq_add_im_sq, hζ]
    simp only
    field_simp
    nlinarith
  have hn1 : 1 + ‖ζ‖ ^ 2 = 2 / (1 - (y : EuclideanSpace ℝ (Fin 4)) 3) := by
    rw [hn]
    field_simp
    ring
  ext i
  fin_cases i
  · change 2 * ζ.re / (1 + ‖ζ‖ ^ 2) = (y : EuclideanSpace ℝ (Fin 4)) 0
    rw [hn1, hζ]
    simp only
    field_simp
  · exact h1.symm
  · change 2 * ζ.im / (1 + ‖ζ‖ ^ 2) = (y : EuclideanSpace ℝ (Fin 4)) 2
    rw [hn1, hζ]
    simp only
    field_simp
  · change 1 * (‖ζ‖ ^ 2 - 1) / (1 + ‖ζ‖ ^ 2) = (y : EuclideanSpace ℝ (Fin 4)) 3
    rw [hn1, hn]
    field_simp
    ring

/-- The chart around the pole and the stereographic projection differ by the inversion in the
unit circle. -/
theorem exists_stereo_eq_stereoN {ζ : ℂ} (hζ : ζ ≠ 0) :
    ∃ ξ : ℂ, ‖ξ‖ = ‖ζ‖⁻¹ ∧ stereo ξ = stereoN ζ := by
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hnorm : ‖((‖ζ‖⁻¹ ^ 2 : ℝ) : ℂ) * ζ‖ = ‖ζ‖⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  refine ⟨((‖ζ‖⁻¹ ^ 2 : ℝ) : ℂ) * ζ, hnorm, Subtype.ext ?_⟩
  have hp := one_add_sq_pos ζ
  ext i
  fin_cases i
  · change 2 * (((‖ζ‖⁻¹ ^ 2 : ℝ) : ℂ) * ζ).re / (1 + ‖((‖ζ‖⁻¹ ^ 2 : ℝ) : ℂ) * ζ‖ ^ 2) =
      2 * ζ.re / (1 + ‖ζ‖ ^ 2)
    rw [hnorm, Complex.re_ofReal_mul]
    field_simp
    ring
  · rfl
  · change 2 * (((‖ζ‖⁻¹ ^ 2 : ℝ) : ℂ) * ζ).im / (1 + ‖((‖ζ‖⁻¹ ^ 2 : ℝ) : ℂ) * ζ‖ ^ 2) =
      2 * ζ.im / (1 + ‖ζ‖ ^ 2)
    rw [hnorm, Complex.im_ofReal_mul]
    field_simp
    ring
  · change 1 * (‖((‖ζ‖⁻¹ ^ 2 : ℝ) : ℂ) * ζ‖ ^ 2 - 1) / (1 + ‖((‖ζ‖⁻¹ ^ 2 : ℝ) : ℂ) * ζ‖ ^ 2) =
      -1 * (‖ζ‖ ^ 2 - 1) / (1 + ‖ζ‖ ^ 2)
    rw [hnorm]
    field_simp
    ring

/-! ### Round circles -/

/-- The function on the 3-sphere that is negative at the points `stereo ζ` with `ζ` inside the
circle of centre `c` and radius `ρ` of the plane, zero on the image of the circle and positive
at the other points of the surface, among them the pole. -/
def side (c ρ : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  1 + (y : EuclideanSpace ℝ (Fin 4)) 3 - 2 * c * (y : EuclideanSpace ℝ (Fin 4)) 0 +
    (c ^ 2 - ρ ^ 2) * (1 - (y : EuclideanSpace ℝ (Fin 4)) 3)

/-- The side function is continuous. -/
theorem continuous_side (c ρ : ℝ) : Continuous (side c ρ) := by
  have h : ∀ i : Fin 4, Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (y : EuclideanSpace ℝ (Fin 4)) i := fun i =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  have h0 := h 0
  have h3 := h 3
  unfold side
  fun_prop

/-- The square of the distance of a complex number to a real number. -/
theorem norm_sub_ofReal_sq (ζ : ℂ) (c : ℝ) : ‖ζ - c‖ ^ 2 = (ζ.re - c) ^ 2 + ζ.im ^ 2 := by
  rw [← re_sq_add_im_sq]
  simp

/-- The side function along the stereographic projection. -/
theorem side_stereo (c ρ : ℝ) (ζ : ℂ) :
    side c ρ (stereo ζ) = 2 * (‖ζ - c‖ ^ 2 - ρ ^ 2) / (1 + ‖ζ‖ ^ 2) := by
  have hp := one_add_sq_pos ζ
  have hn := re_sq_add_im_sq ζ
  rw [side, stereo_zero, stereo_three, norm_sub_ofReal_sq]
  field_simp
  nlinarith

/-- The side function at the pole. -/
theorem side_pole (c ρ : ℝ) : side c ρ pole = 2 := by
  rw [side, coe_pole]
  simp
  ring

/-- The side function is negative inside the circle. -/
theorem side_stereo_neg_iff (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (ζ : ℂ) :
    side c ρ (stereo ζ) < 0 ↔ ‖ζ - c‖ < ρ := by
  have hp := one_add_sq_pos ζ
  rw [side_stereo, div_neg_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact lt_of_pow_lt_pow_left₀ 2 hρ (by linarith)
  · intro h
    refine Or.inr ⟨?_, hp⟩
    have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    linarith

/-- The side function is positive outside the circle. -/
theorem side_stereo_pos_iff (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (ζ : ℂ) :
    0 < side c ρ (stereo ζ) ↔ ρ < ‖ζ - c‖ := by
  have hp := one_add_sq_pos ζ
  rw [side_stereo, div_pos_iff]
  constructor
  · rintro (h | h)
    · exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
    · linarith
  · intro h
    refine Or.inl ⟨?_, hp⟩
    have := pow_lt_pow_left₀ h hρ two_ne_zero
    linarith

/-- The circle of centre `c` and radius `ρ` of the plane, on the Heegaard surface. -/
def circ (c ρ : ℝ) (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  stereo (c + ρ * u)

/-- The circles are continuous. -/
theorem continuous_circ (c ρ : ℝ) : Continuous (circ c ρ) :=
  continuous_stereo.comp (by fun_prop)

/-- The circles are simple closed curves. -/
theorem isEmbedding_circ (c : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : IsEmbedding (circ c ρ) := by
  refine ((continuous_circ c ρ).isClosedEmbedding fun u v h => ?_).isEmbedding
  have h1 : (c : ℂ) + ρ * u = c + ρ * v := stereo_injective h
  exact Circle.coe_injective
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ) (add_left_cancel h1))

/-- The circles lie on the Heegaard surface. -/
theorem range_circ_subset (c ρ : ℝ) : range (circ c ρ) ⊆ lower ∩ upper := by
  rintro _ ⟨u, rfl⟩
  exact stereo_mem _

/-- The points of a circle are the images of the points at distance `ρ` of the centre. -/
theorem stereo_mem_range_circ {c ρ : ℝ} (hρ : 0 < ρ) {ζ : ℂ} :
    stereo ζ ∈ range (circ c ρ) ↔ ‖ζ - c‖ = ρ := by
  constructor
  · rintro ⟨u, hu⟩
    rw [← stereo_injective hu]
    simp [abs_of_pos hρ, Circle.norm_coe]
  · intro h
    have hn : ‖(ζ - c) / ρ‖ = 1 := by
      rw [norm_div, h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_self hρ.ne']
    refine ⟨⟨(ζ - c) / ρ, mem_sphere_zero_iff_norm.2 hn⟩, congrArg stereo ?_⟩
    have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    change (c : ℂ) + ρ * ((ζ - c) / ρ) = ζ
    field_simp
    ring

/-- The pole lies on no circle. -/
theorem pole_notMem_range_circ (c ρ : ℝ) : pole ∉ range (circ c ρ) := by
  rintro ⟨u, hu⟩
  exact stereo_ne_pole _ hu

/-! ### Discs in the two hemispheres -/

/-- The vector of `ℝ⁴` at the point `z` of the disc obtained from the disc `G` of the surface by
pushing its interior into the hemisphere of sign `ε`. -/
def pushVec (ε : ℝ) (G : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (z : closedBall (0 : ℂ) 1) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(G z : EuclideanSpace ℝ (Fin 4)) 0 / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2),
    ε * (1 - ‖(z : ℂ)‖ ^ 2) / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2),
    (G z : EuclideanSpace ℝ (Fin 4)) 2 / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2),
    (G z : EuclideanSpace ℝ (Fin 4)) 3 / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2)]

/-- The normalising factor of the pushed disc is positive. -/
theorem sqrt_one_add_sq_pos (s : ℝ) : 0 < √(1 + s ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The pushed disc lies on the unit sphere. -/
theorem norm_pushVec {ε : ℝ} (hε : ε ^ 2 = 1)
    {G : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hS : ∀ z, (G z : EuclideanSpace ℝ (Fin 4)) 1 = 0) (z : closedBall (0 : ℂ) 1) :
    ‖pushVec ε G z‖ = 1 := by
  have h : ‖pushVec ε G z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [pushVec, Real.norm_eq_abs, sq_abs]
    have hs := sum_sq (G z)
    rw [hS z] at hs
    have hr : √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) ^ 2 = 1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hp := sqrt_one_add_sq_pos (1 - ‖(z : ℂ)‖ ^ 2)
    simp
    field_simp
    nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- A disc of the equatorial sphere is pushed into the hemisphere of sign `ε`: there is an
embedded disc with the same boundary circle whose coordinate `x₁` is `ε (1 - ‖z‖²)` up to a
positive factor. -/
theorem exists_disc {ε : ℝ} (hε : ε ^ 2 = 1)
    {G : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hG : Continuous G)
    (hinj : Function.Injective G) (hS : ∀ z, (G z : EuclideanSpace ℝ (Fin 4)) 1 = 0) :
    ∃ F : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding F ∧
      (∀ z : closedBall (0 : ℂ) 1, (F z : EuclideanSpace ℝ (Fin 4)) 1 =
        ε * (1 - ‖(z : ℂ)‖ ^ 2) / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2)) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → F z = G z := by
  have hε0 : ε ≠ 0 := by
    rintro rfl
    norm_num at hε
  have hcoord : ∀ i : Fin 4, Continuous fun z : closedBall (0 : ℂ) 1 =>
      (G z : EuclideanSpace ℝ (Fin 4)) i := fun i =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp hG))
  have hr : Continuous fun z : closedBall (0 : ℂ) 1 => √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have hr0 : ∀ z : closedBall (0 : ℂ) 1, √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) ≠ 0 := fun z =>
    (sqrt_one_add_sq_pos _).ne'
  have hc : Continuous (pushVec ε G) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (hcoord 0).div hr hr0
    · exact (by fun_prop : Continuous fun z : closedBall (0 : ℂ) 1 =>
        ε * (1 - ‖(z : ℂ)‖ ^ 2)).div hr hr0
    · exact (hcoord 2).div hr hr0
    · exact (hcoord 3).div hr hr0
  refine ⟨fun z => ⟨pushVec ε G z, mem_sphere_zero_iff_norm.2 (norm_pushVec hε hS z)⟩,
    ((hc.subtype_mk _).isClosedEmbedding fun z z' h => ?_).isEmbedding, fun z => rfl,
    fun z hz => Subtype.ext ?_⟩
  · have hv : pushVec ε G z = pushVec ε G z' := congrArg Subtype.val h
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hz' : ‖(z' : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z'.2
    have hs : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
    have hs' : 0 ≤ 1 - ‖(z' : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z' : ℂ)]
    have hp := sqrt_one_add_sq_pos (1 - ‖(z : ℂ)‖ ^ 2)
    have hp' := sqrt_one_add_sq_pos (1 - ‖(z' : ℂ)‖ ^ 2)
    have hq : √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) ^ 2 = 1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hq' : √(1 + (1 - ‖(z' : ℂ)‖ ^ 2) ^ 2) ^ 2 = 1 + (1 - ‖(z' : ℂ)‖ ^ 2) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have e1 : ε * (1 - ‖(z : ℂ)‖ ^ 2) / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) =
        ε * (1 - ‖(z' : ℂ)‖ ^ 2) / √(1 + (1 - ‖(z' : ℂ)‖ ^ 2) ^ 2) :=
      congrFun (congrArg (⇑) hv) 1
    -- the heights agree
    have e1' : (1 - ‖(z : ℂ)‖ ^ 2) / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) =
        (1 - ‖(z' : ℂ)‖ ^ 2) / √(1 + (1 - ‖(z' : ℂ)‖ ^ 2) ^ 2) := by
      rw [mul_div_assoc, mul_div_assoc] at e1
      exact mul_left_cancel₀ hε0 e1
    have hss : 1 - ‖(z : ℂ)‖ ^ 2 = 1 - ‖(z' : ℂ)‖ ^ 2 := by
      rw [div_eq_div_iff hp.ne' hp'.ne'] at e1'
      have h2 : ((1 - ‖(z : ℂ)‖ ^ 2) * √(1 + (1 - ‖(z' : ℂ)‖ ^ 2) ^ 2)) ^ 2 =
          ((1 - ‖(z' : ℂ)‖ ^ 2) * √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2)) ^ 2 := by rw [e1']
      rw [mul_pow, mul_pow, hq, hq'] at h2
      have h3 : (1 - ‖(z : ℂ)‖ ^ 2) ^ 2 = (1 - ‖(z' : ℂ)‖ ^ 2) ^ 2 := by nlinarith
      exact (pow_left_inj₀ hs hs' two_ne_zero).1 h3
    have hrr : √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) = √(1 + (1 - ‖(z' : ℂ)‖ ^ 2) ^ 2) := by
      rw [hss]
    refine hinj (Subtype.ext ?_)
    ext i
    fin_cases i
    · have e0 : (G z : EuclideanSpace ℝ (Fin 4)) 0 / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) =
          (G z' : EuclideanSpace ℝ (Fin 4)) 0 / √(1 + (1 - ‖(z' : ℂ)‖ ^ 2) ^ 2) :=
        congrFun (congrArg (⇑) hv) 0
      rw [hrr] at e0
      exact (div_left_inj' hp'.ne').1 e0
    · exact (hS z).trans (hS z').symm
    · have e2 : (G z : EuclideanSpace ℝ (Fin 4)) 2 / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) =
          (G z' : EuclideanSpace ℝ (Fin 4)) 2 / √(1 + (1 - ‖(z' : ℂ)‖ ^ 2) ^ 2) :=
        congrFun (congrArg (⇑) hv) 2
      rw [hrr] at e2
      exact (div_left_inj' hp'.ne').1 e2
    · have e3 : (G z : EuclideanSpace ℝ (Fin 4)) 3 / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) =
          (G z' : EuclideanSpace ℝ (Fin 4)) 3 / √(1 + (1 - ‖(z' : ℂ)‖ ^ 2) ^ 2) :=
        congrFun (congrArg (⇑) hv) 3
      rw [hrr] at e3
      exact (div_left_inj' hp'.ne').1 e3
  · change pushVec ε G z = (G z : EuclideanSpace ℝ (Fin 4))
    have h1 : (1 : ℝ) - ‖(z : ℂ)‖ ^ 2 = 0 := by rw [hz]; ring
    ext i
    fin_cases i
    · change (G z : EuclideanSpace ℝ (Fin 4)) 0 / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) =
        (G z : EuclideanSpace ℝ (Fin 4)) 0
      rw [h1]
      simp
    · change ε * (1 - ‖(z : ℂ)‖ ^ 2) / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) =
        (G z : EuclideanSpace ℝ (Fin 4)) 1
      rw [h1, hS z]
      simp
    · change (G z : EuclideanSpace ℝ (Fin 4)) 2 / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) =
        (G z : EuclideanSpace ℝ (Fin 4)) 2
      rw [h1]
      simp
    · change (G z : EuclideanSpace ℝ (Fin 4)) 3 / √(1 + (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) =
        (G z : EuclideanSpace ℝ (Fin 4)) 3
      rw [h1]
      simp

/-- Every circle bounds a disc embedded in the lower hemisphere, which meets the Heegaard
surface exactly along the circle. -/
theorem exists_disc_lower (c : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ∃ F : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding F ∧
      range F ⊆ lower ∧ (∀ z : closedBall (0 : ℂ) 1, F z ∈ upper ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = circ c ρ u := by
  have hG : Continuous fun z : closedBall (0 : ℂ) 1 => stereo (c + ρ * z) :=
    continuous_stereo.comp (by fun_prop)
  have hinj : Function.Injective fun z : closedBall (0 : ℂ) 1 => stereo (c + ρ * z) :=
    fun z z' h => Subtype.ext
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ) (add_left_cancel (stereo_injective h)))
  obtain ⟨F, hF, h1, h2⟩ := exists_disc (one_pow 2) hG hinj fun z => stereo_one _
  refine ⟨F, hF, ?_, fun z => ?_, fun z u hzu => ?_⟩
  · rintro _ ⟨z, rfl⟩
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [mem_lower_iff, h1]
    have hp := sqrt_one_add_sq_pos (1 - ‖(z : ℂ)‖ ^ 2)
    have : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
    positivity
  · have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hp := sqrt_one_add_sq_pos (1 - ‖(z : ℂ)‖ ^ 2)
    rw [mem_upper_iff, h1, one_mul, div_nonpos_iff]
    constructor
    · rintro (h | h)
      · linarith
      · have : ‖(z : ℂ)‖ ^ 2 = 1 := by nlinarith [norm_nonneg (z : ℂ)]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    · intro h
      exact Or.inr ⟨by rw [h]; norm_num, hp.le⟩
  · rw [h2 z (by rw [hzu]; exact Circle.norm_coe u)]
    change stereo (c + ρ * z) = stereo (c + ρ * u)
    rw [hzu]

/-- Every circle bounds a disc embedded in the upper hemisphere, which meets the Heegaard
surface exactly along the circle. -/
theorem exists_disc_upper (c : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ∃ F : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding F ∧
      range F ⊆ upper ∧ (∀ z : closedBall (0 : ℂ) 1, F z ∈ lower ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = circ c ρ u := by
  have hG : Continuous fun z : closedBall (0 : ℂ) 1 => stereo (c + ρ * z) :=
    continuous_stereo.comp (by fun_prop)
  have hinj : Function.Injective fun z : closedBall (0 : ℂ) 1 => stereo (c + ρ * z) :=
    fun z z' h => Subtype.ext
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ) (add_left_cancel (stereo_injective h)))
  obtain ⟨F, hF, h1, h2⟩ := exists_disc (ε := -1) (by norm_num) hG hinj fun z => stereo_one _
  refine ⟨F, hF, ?_, fun z => ?_, fun z u hzu => ?_⟩
  · rintro _ ⟨z, rfl⟩
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [mem_upper_iff, h1]
    have hp := sqrt_one_add_sq_pos (1 - ‖(z : ℂ)‖ ^ 2)
    have : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
    rw [div_nonpos_iff]
    exact Or.inr ⟨by linarith, hp.le⟩
  · have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hp := sqrt_one_add_sq_pos (1 - ‖(z : ℂ)‖ ^ 2)
    rw [mem_lower_iff, h1, div_nonneg_iff]
    constructor
    · rintro (h | h)
      · have : ‖(z : ℂ)‖ ^ 2 = 1 := by nlinarith [norm_nonneg (z : ℂ)]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
      · linarith
    · intro h
      exact Or.inl ⟨by rw [h]; norm_num, hp.le⟩
  · rw [h2 z (by rw [hzu]; exact Circle.norm_coe u)]
    change stereo (c + ρ * z) = stereo (c + ρ * u)
    rw [hzu]

/-! ### One basepoint in every component -/

/-- A criterion for the condition on the basepoints of a pointed diagram: if the set `F` is
covered by open sets `O i`, disjoint on `F`, each `F ∩ O i` lies in a connected subset `T i` of
`F`, and the point `w i` lies in `T i` and in `O i`, then every connected component of `F`
contains exactly one of the points `w i`. -/
theorem existsUnique_mem_connectedComponentIn {M : Type*} [TopologicalSpace M] {F : Set M}
    {k : ℕ} {w : Fin k → M} (O T : Fin k → Set M) (hO : ∀ i, IsOpen (O i))
    (hd : ∀ i j, i < j → F ∩ (O i ∩ O j) = ∅) (hF : F ⊆ ⋃ i, O i)
    (hT : ∀ i, IsPreconnected (T i)) (hOT : ∀ i, F ∩ O i ⊆ T i) (hTF : ∀ i, T i ⊆ F)
    (hwT : ∀ i, w i ∈ T i) (hwO : ∀ i, w i ∈ O i) :
    ∀ x ∈ F, ∃! i, w i ∈ connectedComponentIn F x := by
  have hd' : ∀ i j, i ≠ j → ∀ y, y ∈ F → y ∈ O i → y ∈ O j → False := by
    intro i j hij y hy hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hd i j h).subset ⟨hy, hi, hj⟩
    · exact (hd j i h).subset ⟨hy, hj, hi⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hF hx)
  have h1 : T i ⊆ connectedComponentIn F x :=
    (hT i).subset_connectedComponentIn (hOT i ⟨hx, hi⟩) (hTF i)
  refine ⟨i, h1 (hwT i), fun j hj => ?_⟩
  by_contra hji
  have hC : IsPreconnected (connectedComponentIn F x) := isPreconnected_connectedComponentIn
  have hCF : connectedComponentIn F x ⊆ F := connectedComponentIn_subset F x
  have hx' : x ∈ connectedComponentIn F x := mem_connectedComponentIn hx
  have hsub : connectedComponentIn F x ⊆ O i ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), O l := by
    intro y hy
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hF (hCF hy))
    by_cases hli : l = i
    · exact Or.inl (hli ▸ hl)
    · exact Or.inr (mem_iUnion₂.2 ⟨l, hli, hl⟩)
  have hdis : connectedComponentIn F x ∩ (O i ∩ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), O l) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy.2.2
    exact hd' i l (Ne.symm hl) y (hCF hy.1) hy.2.1 hyl
  rcases isPreconnected_iff_subset_of_disjoint.1 hC (O i) (⋃ l ∈ ({i}ᶜ : Set (Fin k)), O l)
    (hO i) (isOpen_biUnion fun l _ => hO l) hsub hdis with h | h
  · exact hd' i j (Ne.symm hji) (w j) (hTF j (hwT j)) (h hj) (hwO j)
  · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 (h hx')
    exact hd' i l (Ne.symm hl) x hx hi hxl

/-! ### Connected subsets of the plane -/

/-- The complex numbers whose norm lies in a connected set of non-negative numbers form a
connected set: a disc, an annulus or the outside of a disc. -/
theorem isPreconnected_norm_mem {s : Set ℝ} (hs : IsPreconnected s) (h0 : ∀ t ∈ s, 0 ≤ t) :
    IsPreconnected {ζ : ℂ | ‖ζ‖ ∈ s} := by
  have hc : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
    fun_prop
  have h : {ζ : ℂ | ‖ζ‖ ∈ s} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' s ×ˢ univ := by
    ext ζ
    constructor
    · intro hζ
      exact ⟨(‖ζ‖, Complex.arg ζ), ⟨hζ, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I ζ⟩
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      change ‖(t : ℂ) * Complex.exp (θ * Complex.I)‖ ∈ s
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (h0 t ht)]
      exact ht
  rw [h]
  exact (hs.prod isPreconnected_univ).image _ hc.continuousOn

/-- The plane without two closed discs of radius `ρ < 1 / 2` about `0` and `1` is connected. -/
theorem isPreconnected_two_holes {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) :
    IsPreconnected {ζ : ℂ | ρ < ‖ζ - (0 : ℝ)‖ ∧ ρ < ‖ζ - (1 : ℝ)‖} := by
  -- the two half planes above and below the discs, joined by the line between the discs
  have him : ∀ (ξ : ℂ) (c : ℝ), ρ < |ξ.im| → ρ < ‖ξ - c‖ := fun ξ c h =>
    h.trans_le (by simpa using Complex.abs_im_le_norm (ξ - c))
  have hre : ∀ (ξ : ℂ) (c : ℝ), ρ < |ξ.re - c| → ρ < ‖ξ - c‖ := fun ξ c h =>
    h.trans_le (by simpa using Complex.abs_re_le_norm (ξ - c))
  set L : Set ℂ := range fun t : ℝ => (1 / 2 : ℂ) + t * Complex.I with hL
  set C : Set ℂ := {ξ : ℂ | ρ < ξ.im} ∪ (L ∪ {ξ : ℂ | ξ.im < -ρ}) with hC
  have hLc : IsPreconnected L := isPreconnected_range (by fun_prop)
  have hCc : IsPreconnected C := by
    refine IsPreconnected.union ((1 / 2 : ℂ) + (ρ + 1 : ℝ) * Complex.I) ?_
      (Or.inl ⟨ρ + 1, rfl⟩) (convex_halfSpace_im_gt ρ).isPreconnected ?_
    · change ρ < ((1 / 2 : ℂ) + (ρ + 1 : ℝ) * Complex.I).im
      simp
    · refine IsPreconnected.union ((1 / 2 : ℂ) + (-(ρ + 1) : ℝ) * Complex.I) ⟨-(ρ + 1), rfl⟩ ?_
        hLc (convex_halfSpace_im_lt (-ρ)).isPreconnected
      change ((1 / 2 : ℂ) + (-(ρ + 1) : ℝ) * Complex.I).im < -ρ
      simp
  have hCU : C ⊆ {ζ : ℂ | ρ < ‖ζ - (0 : ℝ)‖ ∧ ρ < ‖ζ - (1 : ℝ)‖} := by
    rintro ξ (h | ⟨t, rfl⟩ | h)
    · have h' : ρ < |ξ.im| := h.trans_le (le_abs_self _)
      exact ⟨him ξ 0 h', him ξ 1 h'⟩
    · refine ⟨hre _ 0 ?_, hre _ 1 ?_⟩
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
        norm_num
        linarith
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
        norm_num
        linarith
    · have h2 : ξ.im < -ρ := h
      have h' : ρ < |ξ.im| := by
        rw [abs_of_neg (by linarith)]
        linarith
      exact ⟨him ξ 0 h', him ξ 1 h'⟩
  -- the vertical segment from a point away from the real axis
  set S : ℂ → Set ℂ := fun ζ =>
    (fun t : ℝ => ζ + (t * (if 0 ≤ ζ.im then ρ + 1 else -(ρ + 1)) : ℝ) * Complex.I) '' Icc 0 1
    with hS
  have hSc : ∀ ζ, IsPreconnected (S ζ) := fun ζ =>
    isPreconnected_Icc.image _ (by fun_prop : Continuous fun t : ℝ =>
      ζ + (t * (if 0 ≤ ζ.im then ρ + 1 else -(ρ + 1)) : ℝ) * Complex.I).continuousOn
  have hSU : ∀ ζ ∈ {ζ : ℂ | ρ < ‖ζ - (0 : ℝ)‖ ∧ ρ < ‖ζ - (1 : ℝ)‖},
      S ζ ⊆ {ζ : ℂ | ρ < ‖ζ - (0 : ℝ)‖ ∧ ρ < ‖ζ - (1 : ℝ)‖} := by
    rintro ζ ⟨h0, h1⟩ _ ⟨t, ht, rfl⟩
    have key : ∀ c : ℝ, ‖ζ - c‖ ≤
        ‖ζ + (t * (if 0 ≤ ζ.im then ρ + 1 else -(ρ + 1)) : ℝ) * Complex.I - c‖ := by
      intro c
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_sub_ofReal_sq, norm_sub_ofReal_sq]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
      split_ifs with hi
      · nlinarith [ht.1, ht.2, mul_nonneg ht.1 (by linarith : (0 : ℝ) ≤ ρ + 1)]
      · nlinarith [ht.1, ht.2, mul_nonneg ht.1 (by linarith : (0 : ℝ) ≤ ρ + 1)]
    exact ⟨h0.trans_le (key 0), h1.trans_le (key 1)⟩
  have hSC : ∀ ζ : ℂ, ζ + ((1 : ℝ) * (if 0 ≤ ζ.im then ρ + 1 else -(ρ + 1)) : ℝ) * Complex.I ∈
      S ζ ∩ C := by
    intro ζ
    refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
    by_cases hi : 0 ≤ ζ.im
    · refine Or.inl ?_
      change ρ < (ζ + ((1 : ℝ) * (if 0 ≤ ζ.im then ρ + 1 else -(ρ + 1)) : ℝ) * Complex.I).im
      rw [if_pos hi]
      simp
      linarith
    · refine Or.inr (Or.inr ?_)
      change (ζ + ((1 : ℝ) * (if 0 ≤ ζ.im then ρ + 1 else -(ρ + 1)) : ℝ) * Complex.I).im < -ρ
      rw [if_neg hi]
      simp
      linarith
  have hU : {ζ : ℂ | ρ < ‖ζ - (0 : ℝ)‖ ∧ ρ < ‖ζ - (1 : ℝ)‖} =
      ⋃ ζ : {ζ : ℂ | ρ < ‖ζ - (0 : ℝ)‖ ∧ ρ < ‖ζ - (1 : ℝ)‖}, S ζ ∪ C := by
    refine Subset.antisymm (fun ζ hζ => mem_iUnion.2 ⟨⟨ζ, hζ⟩, Or.inl ⟨0, ?_, ?_⟩⟩)
      (iUnion_subset fun ζ => union_subset (hSU ζ ζ.2) hCU)
    · exact ⟨le_rfl, zero_le_one⟩
    · simp
  rw [hU]
  refine isPreconnected_iUnion ⟨(1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I, ?_⟩ fun ζ => ?_
  · exact mem_iInter.2 fun ζ => Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
  · exact IsPreconnected.union' ⟨_, hSC ζ⟩ (hSc ζ) hCc

/-- The criterion for three basepoints. -/
theorem existsUnique_basepoint_three {M : Type*} [TopologicalSpace M] {F : Set M}
    {w : Fin 3 → M} {O₀ O₁ O₂ T₀ T₁ T₂ : Set M} (hO : IsOpen O₀ ∧ IsOpen O₁ ∧ IsOpen O₂)
    (hd : F ∩ (O₀ ∩ O₁) = ∅ ∧ F ∩ (O₀ ∩ O₂) = ∅ ∧ F ∩ (O₁ ∩ O₂) = ∅) (hF : F ⊆ O₀ ∪ O₁ ∪ O₂)
    (hT : IsPreconnected T₀ ∧ IsPreconnected T₁ ∧ IsPreconnected T₂)
    (hOT : F ∩ O₀ ⊆ T₀ ∧ F ∩ O₁ ⊆ T₁ ∧ F ∩ O₂ ⊆ T₂) (hTF : T₀ ⊆ F ∧ T₁ ⊆ F ∧ T₂ ⊆ F)
    (hw : w 0 ∈ T₀ ∩ O₀ ∧ w 1 ∈ T₁ ∩ O₁ ∧ w 2 ∈ T₂ ∩ O₂) :
    (∀ i, w i ∈ F) ∧ ∀ x ∈ F, ∃! i, w i ∈ connectedComponentIn F x := by
  have h3 : ∀ P : Fin 3 → Prop, P 0 → P 1 → P 2 → ∀ i, P i := by
    intro P h0 h1 h2 i
    fin_cases i <;> assumption
  refine ⟨h3 _ (hTF.1 hw.1.1) (hTF.2.1 hw.2.1.1) (hTF.2.2 hw.2.2.1),
    existsUnique_mem_connectedComponentIn ![O₀, O₁, O₂] ![T₀, T₁, T₂] (h3 _ hO.1 hO.2.1 hO.2.2)
      ?_ ?_ (h3 _ hT.1 hT.2.1 hT.2.2) (h3 _ hOT.1 hOT.2.1 hOT.2.2) (h3 _ hTF.1 hTF.2.1 hTF.2.2)
      (h3 _ hw.1.1 hw.2.1.1 hw.2.2.1) (h3 _ hw.1.2 hw.2.1.2 hw.2.2.2)⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact hd.1 | exact hd.2.1 | exact hd.2.2 | exact absurd hij (by decide)
  · intro y hy
    rcases hF hy with (h | h) | h
    · exact mem_iUnion.2 ⟨0, h⟩
    · exact mem_iUnion.2 ⟨1, h⟩
    · exact mem_iUnion.2 ⟨2, h⟩

/-! ### The complement of two circles -/

/-- The three basepoints: the images of `0` and `1`, and the pole. -/
def basepoints : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ![stereo 0, stereo 1, pole]

/-- The three basepoints are distinct. -/
theorem basepoints_injective : Function.Injective basepoints := by
  have h01 : stereo 0 ≠ stereo 1 := fun h => zero_ne_one (stereo_injective h)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact absurd h h01
      | exact absurd h.symm h01
      | exact absurd h (stereo_ne_pole _)
      | exact absurd h.symm (stereo_ne_pole _)

/-- The points of a family of two circles. -/
theorem circleSet_pair {M : Type*} (a b : Circle → M) :
    circleSet ![a, b] = range a ∪ range b := by
  ext x
  simp [circleSet, Fin.exists_fin_two]

/-- The values of the stereographic projection off two circles. -/
theorem stereo_mem_diff_iff {c₀ ρ₀ c₁ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) (ζ : ℂ) :
    stereo ζ ∈ (lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁] ↔
      ‖ζ - c₀‖ ≠ ρ₀ ∧ ‖ζ - c₁‖ ≠ ρ₁ := by
  rw [circleSet_pair, mem_sdiff, mem_union, stereo_mem_range_circ hρ₀, stereo_mem_range_circ hρ₁,
    not_or]
  exact and_iff_right (stereo_mem ζ)

/-- The pole lies on the surface off two circles. -/
theorem pole_mem_diff (c₀ ρ₀ c₁ ρ₁ : ℝ) :
    pole ∈ (lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁] := by
  rw [circleSet_pair]
  exact ⟨stereoN_mem 0, fun h => h.elim (pole_notMem_range_circ _ _) (pole_notMem_range_circ _ _)⟩

/-- A connected subset of the plane that contains the outside of a disc gives, with the pole, a
connected subset of the sphere. -/
theorem isPreconnected_insert_pole {V : Set ℂ} (hV : IsPreconnected V) {R : ℝ} (hR : 0 < R)
    (hRV : ∀ ξ : ℂ, R < ‖ξ‖ → ξ ∈ V) : IsPreconnected (insert pole (stereo '' V)) := by
  have hsub : stereoN '' ball 0 R⁻¹ ⊆ insert pole (stereo '' V) := by
    rintro _ ⟨ζ, hζ, rfl⟩
    by_cases h0 : ζ = 0
    · rw [h0]
      exact Or.inl rfl
    · obtain ⟨ξ, hξ, h⟩ := exists_stereo_eq_stereoN h0
      refine Or.inr ⟨ξ, hRV ξ ?_, h⟩
      rw [hξ]
      exact (lt_inv_comm₀ hR (norm_pos_iff.2 h0)).2 (mem_ball_zero_iff.1 hζ)
  have h : insert pole (stereo '' V) = stereo '' V ∪ stereoN '' ball 0 R⁻¹ := by
    refine Subset.antisymm ?_ (union_subset (subset_insert _ _) hsub)
    rintro y (rfl | hy)
    · exact Or.inr ⟨0, mem_ball_self (inv_pos.2 hR), rfl⟩
    · exact Or.inl hy
  rw [h]
  have hζ : ((R⁻¹ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) R⁻¹ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact half_lt_self (inv_pos.2 hR)
  have h0 : ((R⁻¹ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  obtain ⟨ξ, hξ, hξ'⟩ := exists_stereo_eq_stereoN h0
  refine IsPreconnected.union (stereoN ((R⁻¹ / 2 : ℝ) : ℂ)) ⟨ξ, hRV ξ ?_, hξ'⟩ ⟨_, hζ, rfl⟩
    (hV.image _ continuous_stereo.continuousOn)
    ((convex_ball (0 : ℂ) R⁻¹).isPreconnected.image _ continuous_stereoN.continuousOn)
  rw [hξ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp
  linarith

/-- The basepoint condition for two circles on the sphere, from the plane: the plane without
the two circles is the union of three disjoint connected sets `V₀ ∋ 0`, `V₁ ∋ 1` and `V₂`, the
last of which contains the outside of a disc, and these are cut out by open sets `O₀`, `O₁`
and `O₂` of the 3-sphere, the last of which contains the pole. -/
theorem components_of_planar {c₀ ρ₀ c₁ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁)
    {O₀ O₁ O₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {V₀ V₁ V₂ : Set ℂ}
    (hO : IsOpen O₀ ∧ IsOpen O₁ ∧ IsOpen O₂)
    (hV : IsPreconnected V₀ ∧ IsPreconnected V₁ ∧ IsPreconnected V₂)
    (h0 : ∀ ζ, stereo ζ ∈ O₀ ↔ ζ ∈ V₀) (h1 : ∀ ζ, stereo ζ ∈ O₁ ↔ ζ ∈ V₁)
    (h2 : ∀ ζ, stereo ζ ∈ O₂ ↔ ζ ∈ V₂) (hp : pole ∉ O₀ ∧ pole ∉ O₁ ∧ pole ∈ O₂)
    (hdisj : Disjoint V₀ V₁ ∧ Disjoint V₀ V₂ ∧ Disjoint V₁ V₂)
    (hcover : ∀ ζ : ℂ, ‖ζ - c₀‖ ≠ ρ₀ → ‖ζ - c₁‖ ≠ ρ₁ → ζ ∈ V₀ ∪ V₁ ∪ V₂)
    (hoff : ∀ ζ ∈ V₀ ∪ V₁ ∪ V₂, ‖ζ - c₀‖ ≠ ρ₀ ∧ ‖ζ - c₁‖ ≠ ρ₁)
    {R : ℝ} (hR : 0 < R) (hRV : ∀ ξ : ℂ, R < ‖ξ‖ → ξ ∈ V₂) (hw : (0 : ℂ) ∈ V₀ ∧ (1 : ℂ) ∈ V₁) :
    (∀ i, basepoints i ∈ (lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁]) ∧
      ∀ x ∈ (lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁], ∃! i, basepoints i ∈
        connectedComponentIn ((lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁]) x := by
  have hcases : ∀ y ∈ (lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁],
      y = pole ∨ ∃ ζ, stereo ζ = y ∧ ‖ζ - c₀‖ ≠ ρ₀ ∧ ‖ζ - c₁‖ ≠ ρ₁ := by
    intro y hy
    by_cases hyp : y = pole
    · exact Or.inl hyp
    · obtain ⟨ζ, rfl⟩ := exists_stereo_eq hy.1 hyp
      exact Or.inr ⟨ζ, rfl, (stereo_mem_diff_iff hρ₀ hρ₁ ζ).1 hy⟩
  have hin : ∀ ζ ∈ V₀ ∪ V₁ ∪ V₂,
      stereo ζ ∈ (lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁] := fun ζ hζ =>
    (stereo_mem_diff_iff hρ₀ hρ₁ ζ).2 (hoff ζ hζ)
  refine existsUnique_basepoint_three (T₀ := stereo '' V₀) (T₁ := stereo '' V₁)
    (T₂ := insert pole (stereo '' V₂)) hO ⟨?_, ?_, ?_⟩ ?_
    ⟨hV.1.image _ continuous_stereo.continuousOn, hV.2.1.image _ continuous_stereo.continuousOn,
      isPreconnected_insert_pole hV.2.2 hR hRV⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
    ⟨⟨⟨0, hw.1, rfl⟩, (h0 0).2 hw.1⟩, ⟨⟨1, hw.2, rfl⟩, (h1 1).2 hw.2⟩, Or.inl rfl, hp.2.2⟩
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    rcases hcases y hy.1 with rfl | ⟨ζ, rfl, -⟩
    · exact hp.1 hy.2.1
    · exact disjoint_left.1 hdisj.1 ((h0 ζ).1 hy.2.1) ((h1 ζ).1 hy.2.2)
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    rcases hcases y hy.1 with rfl | ⟨ζ, rfl, -⟩
    · exact hp.1 hy.2.1
    · exact disjoint_left.1 hdisj.2.1 ((h0 ζ).1 hy.2.1) ((h2 ζ).1 hy.2.2)
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    rcases hcases y hy.1 with rfl | ⟨ζ, rfl, -⟩
    · exact hp.2.1 hy.2.1
    · exact disjoint_left.1 hdisj.2.2 ((h1 ζ).1 hy.2.1) ((h2 ζ).1 hy.2.2)
  · intro y hy
    rcases hcases y hy with rfl | ⟨ζ, rfl, hζ0, hζ1⟩
    · exact Or.inr hp.2.2
    · rcases hcover ζ hζ0 hζ1 with (h | h) | h
      · exact Or.inl (Or.inl ((h0 ζ).2 h))
      · exact Or.inl (Or.inr ((h1 ζ).2 h))
      · exact Or.inr ((h2 ζ).2 h)
  · rintro y ⟨hy, hy0⟩
    rcases hcases y hy with rfl | ⟨ζ, rfl, -⟩
    · exact absurd hy0 hp.1
    · exact ⟨ζ, (h0 ζ).1 hy0, rfl⟩
  · rintro y ⟨hy, hy1⟩
    rcases hcases y hy with rfl | ⟨ζ, rfl, -⟩
    · exact absurd hy1 hp.2.1
    · exact ⟨ζ, (h1 ζ).1 hy1, rfl⟩
  · rintro y ⟨hy, hy2⟩
    rcases hcases y hy with rfl | ⟨ζ, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ζ, (h2 ζ).1 hy2, rfl⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact hin ζ (Or.inl (Or.inl hζ))
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact hin ζ (Or.inl (Or.inr hζ))
  · rintro y (rfl | ⟨ζ, hζ, rfl⟩)
    · exact pole_mem_diff _ _ _ _
    · exact hin ζ (Or.inr hζ)

/-- An open disc of the plane about a real centre is connected. -/
theorem isPreconnected_norm_sub_lt (c ρ : ℝ) : IsPreconnected {ζ : ℂ | ‖ζ - c‖ < ρ} := by
  have h : {ζ : ℂ | ‖ζ - c‖ < ρ} = ball (c : ℂ) ρ := by
    ext ζ
    rw [mem_ball_iff_norm]
    rfl
  rw [h]
  exact (convex_ball _ _).isPreconnected

/-- The distances of a complex number to `0` and to `1` add up to at least `1`. -/
theorem one_le_norm_add_norm (ζ : ℂ) : 1 ≤ ‖ζ - (0 : ℝ)‖ + ‖ζ - (1 : ℝ)‖ := by
  have h := norm_sub_le (ζ - (0 : ℝ)) (ζ - (1 : ℝ))
  simpa using h

/-- The distance to `1` is at most the distance to `0` plus `1`. -/
theorem norm_sub_one_le (ζ : ℂ) : ‖ζ - (1 : ℝ)‖ ≤ ‖ζ - (0 : ℝ)‖ + 1 := by
  have h := norm_sub_le (ζ - (0 : ℝ)) ((1 : ℝ) : ℂ)
  simpa using h

/-- The distance to `0` is at most the distance to `1` plus `1`. -/
theorem norm_sub_zero_le (ζ : ℂ) : ‖ζ - (0 : ℝ)‖ ≤ ‖ζ - (1 : ℝ)‖ + 1 := by
  have h := norm_add_le (ζ - (1 : ℝ)) ((1 : ℝ) : ℂ)
  simpa using h

/-- The basepoint condition for the circles of radius `ρ < 1 / 2` about `0` and `1`: the two
discs hold the images of `0` and `1`, and their common outside holds the pole. -/
theorem two_discs_components {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) :
    (∀ i, basepoints i ∈ (lower ∩ upper) \ circleSet ![circ 0 ρ, circ 1 ρ]) ∧
      ∀ x ∈ (lower ∩ upper) \ circleSet ![circ 0 ρ, circ 1 ρ], ∃! i, basepoints i ∈
        connectedComponentIn ((lower ∩ upper) \ circleSet ![circ 0 ρ, circ 1 ρ]) x := by
  refine components_of_planar hρ0 hρ0 (O₀ := {y | side 0 ρ y < 0}) (O₁ := {y | side 1 ρ y < 0})
    (O₂ := {y | 0 < side 0 ρ y ∧ 0 < side 1 ρ y})
    (V₀ := {ζ | ‖ζ - (0 : ℝ)‖ < ρ}) (V₁ := {ζ | ‖ζ - (1 : ℝ)‖ < ρ})
    (V₂ := {ζ | ρ < ‖ζ - (0 : ℝ)‖ ∧ ρ < ‖ζ - (1 : ℝ)‖})
    ⟨isOpen_lt (continuous_side 0 ρ) continuous_const,
      isOpen_lt (continuous_side 1 ρ) continuous_const,
      (isOpen_lt continuous_const (continuous_side 0 ρ)).inter
        (isOpen_lt continuous_const (continuous_side 1 ρ))⟩
    ⟨isPreconnected_norm_sub_lt 0 ρ, isPreconnected_norm_sub_lt 1 ρ,
      isPreconnected_two_holes hρ0.le hρ⟩
    (fun ζ => side_stereo_neg_iff 0 hρ0.le ζ) (fun ζ => side_stereo_neg_iff 1 hρ0.le ζ)
    (fun ζ => and_congr (side_stereo_pos_iff 0 hρ0.le ζ) (side_stereo_pos_iff 1 hρ0.le ζ))
    ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_ ?_ (R := 2) two_pos ?_ ⟨?_, ?_⟩
  · change ¬ side 0 ρ pole < 0
    rw [side_pole]
    norm_num
  · change ¬ side 1 ρ pole < 0
    rw [side_pole]
    norm_num
  · change 0 < side 0 ρ pole ∧ 0 < side 1 ρ pole
    rw [side_pole, side_pole]
    norm_num
  · refine disjoint_left.2 fun ζ (h0 : ‖ζ - (0 : ℝ)‖ < ρ) (h1 : ‖ζ - (1 : ℝ)‖ < ρ) => ?_
    linarith [one_le_norm_add_norm ζ]
  · exact disjoint_left.2 fun ζ (h0 : ‖ζ - (0 : ℝ)‖ < ρ) h2 => lt_asymm h0 h2.1
  · exact disjoint_left.2 fun ζ (h1 : ‖ζ - (1 : ℝ)‖ < ρ) h2 => lt_asymm h1 h2.2
  · intro ζ h0 h1
    rcases lt_or_gt_of_ne h0 with h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_or_gt_of_ne h1 with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨h, h'⟩
  · rintro ζ ((h | h) | h)
    · have h0 : ‖ζ - (0 : ℝ)‖ < ρ := h
      exact ⟨h0.ne, by linarith [one_le_norm_add_norm ζ]⟩
    · have h1 : ‖ζ - (1 : ℝ)‖ < ρ := h
      exact ⟨by linarith [one_le_norm_add_norm ζ], h1.ne⟩
    · exact ⟨h.1.ne', h.2.ne'⟩
  · intro ξ hξ
    have h0 : ‖ξ - (0 : ℝ)‖ = ‖ξ‖ := by simp
    exact ⟨by rw [h0]; linarith, by linarith [norm_sub_zero_le ξ]⟩
  · change ‖(0 : ℂ) - (0 : ℝ)‖ < ρ
    simpa using hρ0
  · change ‖(1 : ℂ) - (1 : ℝ)‖ < ρ
    simpa using hρ0

/-- The basepoint condition for the circles of radii `r < 1 < R` about `0`: the inner disc holds
the image of `0`, the annulus the image of `1` and the outside the pole. -/
theorem concentric_components {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R) :
    (∀ i, basepoints i ∈ (lower ∩ upper) \ circleSet ![circ 0 r, circ 0 R]) ∧
      ∀ x ∈ (lower ∩ upper) \ circleSet ![circ 0 r, circ 0 R], ∃! i, basepoints i ∈
        connectedComponentIn ((lower ∩ upper) \ circleSet ![circ 0 r, circ 0 R]) x := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have h0 : ∀ ζ : ℂ, ‖ζ - (0 : ℝ)‖ = ‖ζ‖ := fun ζ => by simp
  have hV₁ : IsPreconnected {ζ : ℂ | r < ‖ζ - (0 : ℝ)‖ ∧ ‖ζ - (0 : ℝ)‖ < R} := by
    have h := isPreconnected_norm_mem (isPreconnected_Ioo (a := r) (b := R))
      fun t ht => (hr.trans ht.1).le
    have h' : {ζ : ℂ | r < ‖ζ - (0 : ℝ)‖ ∧ ‖ζ - (0 : ℝ)‖ < R} = {ζ : ℂ | ‖ζ‖ ∈ Ioo r R} := by
      ext ζ
      simp only [mem_ofPred_eq, h0, mem_Ioo]
    rwa [h']
  have hV₂ : IsPreconnected {ζ : ℂ | R < ‖ζ - (0 : ℝ)‖} := by
    have h := isPreconnected_norm_mem (isPreconnected_Ioi (a := R))
      fun t ht => (hR0.trans ht).le
    have h' : {ζ : ℂ | R < ‖ζ - (0 : ℝ)‖} = {ζ : ℂ | ‖ζ‖ ∈ Ioi R} := by
      ext ζ
      simp only [mem_ofPred_eq, h0, mem_Ioi]
    rwa [h']
  refine components_of_planar hr hR0 (O₀ := {y | side 0 r y < 0})
    (O₁ := {y | 0 < side 0 r y ∧ side 0 R y < 0}) (O₂ := {y | 0 < side 0 R y})
    (V₀ := {ζ | ‖ζ - (0 : ℝ)‖ < r}) (V₁ := {ζ | r < ‖ζ - (0 : ℝ)‖ ∧ ‖ζ - (0 : ℝ)‖ < R})
    (V₂ := {ζ | R < ‖ζ - (0 : ℝ)‖})
    ⟨isOpen_lt (continuous_side 0 r) continuous_const,
      (isOpen_lt continuous_const (continuous_side 0 r)).inter
        (isOpen_lt (continuous_side 0 R) continuous_const),
      isOpen_lt continuous_const (continuous_side 0 R)⟩
    ⟨isPreconnected_norm_sub_lt 0 r, hV₁, hV₂⟩
    (fun ζ => side_stereo_neg_iff 0 hr.le ζ)
    (fun ζ => and_congr (side_stereo_pos_iff 0 hr.le ζ) (side_stereo_neg_iff 0 hR0.le ζ))
    (fun ζ => side_stereo_pos_iff 0 hR0.le ζ)
    ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_ ?_ (R := R) hR0 ?_ ⟨?_, ?_⟩
  · change ¬ side 0 r pole < 0
    rw [side_pole]
    norm_num
  · change ¬ (0 < side 0 r pole ∧ side 0 R pole < 0)
    rw [side_pole, side_pole]
    norm_num
  · change 0 < side 0 R pole
    rw [side_pole]
    norm_num
  · exact disjoint_left.2 fun ζ (h : ‖ζ - (0 : ℝ)‖ < r) h' => lt_asymm h h'.1
  · refine disjoint_left.2 fun ζ (h : ‖ζ - (0 : ℝ)‖ < r) (h' : R < ‖ζ - (0 : ℝ)‖) => ?_
    linarith
  · exact disjoint_left.2 fun ζ h (h' : R < ‖ζ - (0 : ℝ)‖) => lt_asymm h.2 h'
  · intro ζ h h'
    rcases lt_or_gt_of_ne h with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_or_gt_of_ne h' with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  · rintro ζ ((h | h) | h)
    · have h1 : ‖ζ - (0 : ℝ)‖ < r := h
      exact ⟨h1.ne, by linarith⟩
    · exact ⟨h.1.ne', h.2.ne⟩
    · have h1 : R < ‖ζ - (0 : ℝ)‖ := h
      exact ⟨by linarith, h1.ne'⟩
  · intro ξ hξ
    change R < ‖ξ - (0 : ℝ)‖
    rwa [h0]
  · change ‖(0 : ℂ) - (0 : ℝ)‖ < r
    simpa using hr
  · change r < ‖(1 : ℂ) - (0 : ℝ)‖ ∧ ‖(1 : ℂ) - (0 : ℝ)‖ < R
    simpa using ⟨hr1, hR⟩

/-! ### Diagrams of round circles -/

/-- Two circles are disjoint when no point of the plane lies on both. -/
theorem disjoint_range_circ {c ρ c' ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : ∀ ζ : ℂ, ‖ζ - c‖ = ρ → ‖ζ - c'‖ ≠ ρ') :
    Disjoint (range (circ c ρ)) (range (circ c' ρ')) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ h'
  exact h _ ((stereo_mem_range_circ hρ).1 ⟨u, rfl⟩) ((stereo_mem_range_circ hρ').1 h')

/-- Two circles that do not meet are different. -/
theorem range_circ_ne {c ρ c' ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : ∀ ζ : ℂ, ‖ζ - c‖ = ρ → ‖ζ - c'‖ ≠ ρ') : range (circ c ρ) ≠ range (circ c' ρ') := by
  intro e
  have hd := disjoint_range_circ hρ hρ' h
  rw [e] at hd
  exact (range_nonempty (circ c' ρ')).ne_empty (disjoint_self.1 hd)

/-- Two pairs of round circles, with the three basepoints, form a pointed Heegaard diagram of
genus zero on the two hemispheres as soon as the circles of either pair are disjoint, every
common point of a circle of the first pair and a circle of the second pair has a crossing
chart, and every component of the complement of either pair holds one basepoint. -/
theorem isPointedHeegaardDiagram_circ_of_transverse {c₀ ρ₀ c₁ ρ₁ d₀ τ₀ d₁ τ₁ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁)
    (hα : ∀ ζ : ℂ, ‖ζ - c₀‖ = ρ₀ → ‖ζ - c₁‖ ≠ ρ₁) (hβ : ∀ ζ : ℂ, ‖ζ - d₀‖ = τ₀ → ‖ζ - d₁‖ ≠ τ₁)
    (htr : ∀ p ∈ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁] ∩ circleSet ![circ d₀ τ₀, circ d₁ τ₁],
      ∃ c, IsCrossingChart (lower ∩ upper) (circleSet ![circ c₀ ρ₀, circ c₁ ρ₁])
        (circleSet ![circ d₀ τ₀, circ d₁ τ₁]) p c)
    (hlow : (∀ i, basepoints i ∈ (lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁]) ∧
      ∀ x ∈ (lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁], ∃! i, basepoints i ∈
        connectedComponentIn ((lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁]) x)
    (hup : (∀ i, basepoints i ∈ (lower ∩ upper) \ circleSet ![circ d₀ τ₀, circ d₁ τ₁]) ∧
      ∀ x ∈ (lower ∩ upper) \ circleSet ![circ d₀ τ₀, circ d₁ τ₁], ∃! i, basepoints i ∈
        connectedComponentIn ((lower ∩ upper) \ circleSet ![circ d₀ τ₀, circ d₁ τ₁]) x) :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ c₀ ρ₀, circ c₁ ρ₁] ![circ d₀ τ₀, circ d₁ τ₁]
      basepoints := by
  have h2 : ∀ P : Fin 2 → Prop, P 0 → P 1 → ∀ i, P i := by
    intro P h0 h1 i
    fin_cases i <;> assumption
  have hpw : ∀ r : Fin 2 → Fin 2 → Prop, r 0 1 → r 1 0 → Pairwise r := by
    intro r h01 h10 i j hij
    fin_cases i <;> fin_cases j <;> first | exact h01 | exact h10 | exact absurd rfl hij
  exact
    { isHeegaardSplitting := isHeegaardSplitting
      lower_isEmbedding := h2 _ (isEmbedding_circ c₀ hρ₀.ne') (isEmbedding_circ c₁ hρ₁.ne')
      upper_isEmbedding := h2 _ (isEmbedding_circ d₀ hτ₀.ne') (isEmbedding_circ d₁ hτ₁.ne')
      lower_subset := h2 _ (range_circ_subset c₀ ρ₀) (range_circ_subset c₁ ρ₁)
      upper_subset := h2 _ (range_circ_subset d₀ τ₀) (range_circ_subset d₁ τ₁)
      lower_disjoint := hpw _ (disjoint_range_circ hρ₀ hρ₁ hα)
        (disjoint_range_circ hρ₀ hρ₁ hα).symm
      upper_disjoint := hpw _ (disjoint_range_circ hτ₀ hτ₁ hβ)
        (disjoint_range_circ hτ₀ hτ₁ hβ).symm
      lower_bounds := h2 _ (exists_disc_lower c₀ hρ₀.ne') (exists_disc_lower c₁ hρ₁.ne')
      upper_bounds := h2 _ (exists_disc_upper d₀ hτ₀.ne') (exists_disc_upper d₁ hτ₁.ne')
      transverse := htr
      basepoint_pos := by norm_num
      basepoint_injective := basepoints_injective
      basepoint_mem := fun i =>
        ⟨(hlow.1 i).1, fun h => h.elim (hlow.1 i).2 (hup.1 i).2⟩
      lower_component := hlow.2
      upper_component := hup.2 }

/-- Two pairs of round circles, with the three basepoints, form a pointed Heegaard diagram of
genus zero on the two hemispheres as soon as the four circles are pairwise disjoint and every
component of the complement of either pair holds one basepoint. -/
theorem isPointedHeegaardDiagram_circ {c₀ ρ₀ c₁ ρ₁ d₀ τ₀ d₁ τ₁ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρ₁ : 0 < ρ₁) (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁)
    (hα : ∀ ζ : ℂ, ‖ζ - c₀‖ = ρ₀ → ‖ζ - c₁‖ ≠ ρ₁) (hβ : ∀ ζ : ℂ, ‖ζ - d₀‖ = τ₀ → ‖ζ - d₁‖ ≠ τ₁)
    (hαβ : ∀ ζ : ℂ, ‖ζ - c₀‖ = ρ₀ ∨ ‖ζ - c₁‖ = ρ₁ → ‖ζ - d₀‖ ≠ τ₀ ∧ ‖ζ - d₁‖ ≠ τ₁)
    (hlow : (∀ i, basepoints i ∈ (lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁]) ∧
      ∀ x ∈ (lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁], ∃! i, basepoints i ∈
        connectedComponentIn ((lower ∩ upper) \ circleSet ![circ c₀ ρ₀, circ c₁ ρ₁]) x)
    (hup : (∀ i, basepoints i ∈ (lower ∩ upper) \ circleSet ![circ d₀ τ₀, circ d₁ τ₁]) ∧
      ∀ x ∈ (lower ∩ upper) \ circleSet ![circ d₀ τ₀, circ d₁ τ₁], ∃! i, basepoints i ∈
        connectedComponentIn ((lower ∩ upper) \ circleSet ![circ d₀ τ₀, circ d₁ τ₁]) x) :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ c₀ ρ₀, circ c₁ ρ₁] ![circ d₀ τ₀, circ d₁ τ₁]
      basepoints := by
  refine isPointedHeegaardDiagram_circ_of_transverse hρ₀ hρ₁ hτ₀ hτ₁ hα hβ ?_ hlow hup
  rintro p ⟨hp, hp'⟩
  exfalso
  rw [circleSet_pair] at hp hp'
  have key : ∀ ζ : ℂ, ‖ζ - c₀‖ = ρ₀ ∨ ‖ζ - c₁‖ = ρ₁ →
      stereo ζ ∉ range (circ d₀ τ₀) ∪ range (circ d₁ τ₁) := by
    intro ζ hζ h
    rw [mem_union, stereo_mem_range_circ hτ₀, stereo_mem_range_circ hτ₁] at h
    exact h.elim (hαβ ζ hζ).1 (hαβ ζ hζ).2
  rcases hp with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact key _ (Or.inl ((stereo_mem_range_circ hρ₀).1 ⟨u, rfl⟩)) hp'
  · exact key _ (Or.inr ((stereo_mem_range_circ hρ₁).1 ⟨u, rfl⟩)) hp'

/-- The diagram before the handleslide: the lower circles of radius `1 / 4` about `0` and `1`,
two upper circles about `0`, of radii `r < 1 / 4` and `R ≥ 3 / 2`, and the three basepoints. -/
theorem isPointedHeegaardDiagram_before {r R : ℝ} (hr : 0 < r) (hr' : r < 1 / 4)
    (hR : 3 / 2 ≤ R) :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 (1 / 4), circ 1 (1 / 4)]
      ![circ 0 r, circ 0 R] basepoints := by
  refine isPointedHeegaardDiagram_circ (by norm_num) (by norm_num) hr (by linarith) ?_ ?_ ?_
    (two_discs_components (by norm_num) (by norm_num))
    (concentric_components hr (by linarith) (by linarith))
  · intro ζ h0 h1
    linarith [one_le_norm_add_norm ζ]
  · intro ζ h0 h1
    linarith
  · rintro ζ (h | h)
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith [one_le_norm_add_norm ζ], by linarith [norm_sub_zero_le ζ]⟩

/-- The diagram after the handleslide: the lower circles of radii `ρ < 1` and `3` about `0`,
two upper circles about `0`, of radii `r < ρ` and `R` between `3 / 2` and `3`, and the three
basepoints. -/
theorem isPointedHeegaardDiagram_after {ρ r R : ℝ} (hr : 0 < r) (hr' : r < ρ) (hρ : ρ < 1)
    (hR : 3 / 2 ≤ R) (hR' : R < 3) :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 ρ, circ 0 3]
      ![circ 0 r, circ 0 R] basepoints := by
  refine isPointedHeegaardDiagram_circ (by linarith) (by norm_num) hr (by linarith) ?_ ?_ ?_
    (concentric_components (by linarith) hρ (by norm_num))
    (concentric_components hr (by linarith) (by linarith))
  · intro ζ h0 h1
    linarith
  · intro ζ h0 h1
    linarith
  · rintro ζ (h | h)
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

/-! ### The pair of pants -/

/-- The pair of pants on the Heegaard surface: the stereographic projection on the disc with
two holes. -/
def pants : C(discWithHoles 2, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun z => stereo z, continuous_stereo.comp continuous_subtype_val⟩

/-- The pair of pants is embedded. -/
theorem isEmbedding_pants : IsEmbedding pants := by
  have : CompactSpace (discWithHoles 2) :=
    isCompact_iff_compactSpace.1 (isCompact_discWithHoles 2)
  exact (pants.continuous.isClosedEmbedding fun z z' h =>
    Subtype.ext (stereo_injective h)).isEmbedding

/-- A point of the disc with two holes is at distance at least `1 / 4` of `0` and of `1`. -/
theorem norm_ge_of_mem_discWithHoles {z : ℂ} (hz : z ∈ discWithHoles 2) :
    ‖z‖ ≤ 3 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ := by
  obtain ⟨h1, h2⟩ := hz
  have h0 := h2 0 (by norm_num)
  have h1' := h2 1 (by norm_num)
  norm_num at h0 h1' h1
  exact ⟨h1, h0, h1'⟩

/-- A complex number of norm at most `3` at distance at least `1 / 4` of `0` and of `1` lies in
the disc with two holes. -/
theorem mem_discWithHoles_two {z : ℂ} (h : ‖z‖ ≤ 3) (h0 : 1 / 4 ≤ ‖z‖) (h1 : 1 / 4 ≤ ‖z - 1‖) :
    z ∈ discWithHoles 2 := by
  refine ⟨by norm_num; exact h, fun k hk => ?_⟩
  interval_cases k
  · simpa using h0
  · simpa using h1

/-- The pair of pants lies on the Heegaard surface and avoids the three basepoints. -/
theorem range_pants_subset : range pants ⊆ (lower ∩ upper) \ range basepoints := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨-, h0, h1⟩ := norm_ge_of_mem_discWithHoles z.2
  refine ⟨stereo_mem _, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · have h : (0 : ℂ) = z := stereo_injective hi
    rw [← h] at h0
    norm_num at h0
  · have h : (1 : ℂ) = z := stereo_injective hi
    rw [← h] at h1
    norm_num at h1
  · exact stereo_ne_pole _ hi.symm

/-- The outer boundary circle of the pair of pants is the circle of radius `3` about `0`. -/
theorem pants_image_outer :
    pants '' {z | ‖(z : ℂ)‖ = 3} = range (circ 0 3) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine (stereo_mem_range_circ (by norm_num)).2 ?_
    have hz' : ‖(z : ℂ)‖ = 3 := hz
    simpa using hz'
  · rintro ⟨u, rfl⟩
    have hu : ‖((3 : ℝ) : ℂ) * u‖ = 3 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe]
      norm_num
    have h1 : ‖((3 : ℝ) : ℂ) * u - 1‖ ≥ 2 := by
      have := norm_sub_norm_le (((3 : ℝ) : ℂ) * u) 1
      rw [hu, norm_one] at this
      linarith
    refine ⟨⟨((3 : ℝ) : ℂ) * u, mem_discWithHoles_two hu.le (by rw [hu]; norm_num)
      (by linarith)⟩, hu, ?_⟩
    change stereo (((3 : ℝ) : ℂ) * u) = stereo (((0 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * u)
    simp

/-- The boundary circle of the pair of pants around `0` is the circle of radius `1 / 4`. -/
theorem pants_image_zero :
    pants '' {z | ‖(z : ℂ)‖ = 1 / 4} = range (circ 0 (1 / 4)) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine (stereo_mem_range_circ (by norm_num)).2 ?_
    have hz' : ‖(z : ℂ)‖ = 1 / 4 := hz
    simpa using hz'
  · rintro ⟨u, rfl⟩
    have hu : ‖((1 / 4 : ℝ) : ℂ) * u‖ = 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe]
      norm_num
    have h1 : ‖((1 / 4 : ℝ) : ℂ) * u - 1‖ ≥ 3 / 4 := by
      have := norm_sub_norm_le (1 : ℂ) (((1 / 4 : ℝ) : ℂ) * u)
      rw [hu, norm_one, norm_sub_rev] at this
      linarith
    refine ⟨⟨((1 / 4 : ℝ) : ℂ) * u, mem_discWithHoles_two (by rw [hu]; norm_num) hu.ge
      (by linarith)⟩, hu, ?_⟩
    change stereo (((1 / 4 : ℝ) : ℂ) * u) = stereo (((0 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * u)
    simp

/-- The boundary circle of the pair of pants around `1` is the circle of radius `1 / 4`. -/
theorem pants_image_one :
    pants '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = range (circ 1 (1 / 4)) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine (stereo_mem_range_circ (by norm_num)).2 ?_
    have hz' : ‖(z : ℂ) - 1‖ = 1 / 4 := hz
    simpa using hz'
  · rintro ⟨u, rfl⟩
    have hu : ‖((1 / 4 : ℝ) : ℂ) * u‖ = 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe]
      norm_num
    have h0 : ‖(1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * u‖ ≥ 3 / 4 := by
      have := norm_sub_norm_le (1 : ℂ) (-(((1 / 4 : ℝ) : ℂ) * u))
      rw [norm_neg, hu, norm_one, sub_neg_eq_add] at this
      linarith
    have h3 : ‖(1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * u‖ ≤ 3 := by
      have := norm_add_le (1 : ℂ) (((1 / 4 : ℝ) : ℂ) * u)
      rw [hu, norm_one] at this
      linarith
    have h1 : ‖(1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * u - 1‖ = 1 / 4 := by
      rw [add_sub_cancel_left, hu]
    refine ⟨⟨(1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * u, mem_discWithHoles_two h3 (by linarith) h1.ge⟩,
      h1, ?_⟩
    change stereo ((1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * u) =
      stereo (((1 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * u)
    simp

/-- Three sets that are, in some order, three pairwise disjoint sets of which two are known to
be non-empty are pairwise disjoint. -/
theorem disjoint_of_insert_eq {α : Type*} {A B C X Y Z : Set α} (nA : A.Nonempty)
    (nB : B.Nonempty) (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (h : ({A, B, C} : Set (Set α)) = {X, Y, Z}) :
    Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z := by
  have h3 : ({A, B, C} : Set (Set α)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨A, B, C, dAB.ne nA.ne_empty, dAC.ne nA.ne_empty, dBC.ne nB.ne_empty,
      rfl⟩
  have hpw : ({A, B, C} : Set (Set α)).PairwiseDisjoint id := by
    intro s hs t ht hst
    simp only [mem_insert_iff, mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · exact absurd rfl hst
    · exact dAB
    · exact dAC
    · exact dAB.symm
    · exact absurd rfl hst
    · exact dBC
    · exact dAC.symm
    · exact dBC.symm
    · exact absurd rfl hst
  rw [h] at h3 hpw
  have two : ∀ U V : Set α, ({U, V} : Set (Set α)).ncard ≠ 3 := fun U V e => by
    have h1 := Set.ncard_insert_le U ({V} : Set (Set α))
    rw [Set.ncard_singleton, e] at h1
    norm_num at h1
  have hXY : X ≠ Y := by
    rintro rfl
    rw [Set.insert_idem] at h3
    exact two _ _ h3
  have hXZ : X ≠ Z := by
    rintro rfl
    rw [Set.insert_comm, Set.pair_eq_singleton] at h3
    exact two _ _ h3
  have hYZ : Y ≠ Z := by
    rintro rfl
    rw [Set.pair_eq_singleton] at h3
    exact two _ _ h3
  exact ⟨hpw (by simp) (by simp) hXY, hpw (by simp) (by simp) hXZ, hpw (by simp) (by simp) hYZ⟩

/-- If the three boundary circles of an injective image of the disc with two holes are, in some
order, three given sets, then these three sets are pairwise disjoint. -/
theorem disjoint_of_boundary_eq {M : Type*} {P : discWithHoles 2 → M}
    (hP : Function.Injective P) {X Y Z : Set M}
    (h : ({P '' {z | ‖(z : ℂ)‖ = 3}, P '' {z | ‖(z : ℂ)‖ = 1 / 4},
      P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} : Set (Set M)) = {X, Y, Z}) :
    Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z := by
  have m3 : (3 : ℂ) ∈ discWithHoles 2 :=
    mem_discWithHoles_two (by norm_num) (by norm_num) (by norm_num)
  have m4 : (1 / 4 : ℂ) ∈ discWithHoles 2 :=
    mem_discWithHoles_two (by norm_num) (by norm_num) (by norm_num)
  refine disjoint_of_insert_eq ⟨P ⟨3, m3⟩, mem_image_of_mem P (by simp)⟩
    ⟨P ⟨1 / 4, m4⟩, mem_image_of_mem P (by simp)⟩
    (disjoint_image_of_injective hP (disjoint_left.2 fun z h1 h2 => ?_))
    (disjoint_image_of_injective hP (disjoint_left.2 fun z h1 h2 => ?_))
    (disjoint_image_of_injective hP (disjoint_left.2 fun z h1 h2 => ?_)) h
  · have e1 : ‖(z : ℂ)‖ = 3 := h1
    have e2 : ‖(z : ℂ)‖ = 1 / 4 := h2
    rw [e1] at e2
    norm_num at e2
  · have e1 : ‖(z : ℂ)‖ = 3 := h1
    have e2 : ‖(z : ℂ) - 1‖ = 1 / 4 := h2
    have e3 := norm_sub_norm_le (z : ℂ) 1
    rw [e1, e2, norm_one] at e3
    norm_num at e3
  · have e1 : ‖(z : ℂ)‖ = 1 / 4 := h1
    have e2 : ‖(z : ℂ) - 1‖ = 1 / 4 := h2
    have e3 := norm_sub_norm_le (1 : ℂ) (z : ℂ)
    rw [norm_sub_rev, e1, e2, norm_one] at e3
    norm_num at e3

/-- The three boundary circles of the pair of pants are the circles of radius `1 / 4` about `0`
and `1` and the circle of radius `3` about `0`. -/
theorem pants_boundary :
    ({pants '' {z | ‖(z : ℂ)‖ = 3}, pants '' {z | ‖(z : ℂ)‖ = 1 / 4},
      pants '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} :
        Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) =
      {range (circ 0 (1 / 4)), range (circ 1 (1 / 4)), range (circ 0 3)} := by
  rw [pants_image_outer, pants_image_zero, pants_image_one]
  ext s
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- The data of the handleslide of the circle of radius `1 / 4` about `1` over the circle of
radius `1 / 4` about `0`: the pair of pants is embedded in the surface off the basepoints, and
its three boundary circles are the two old circles and the circle of radius `3` about `0`.  The
new family `![a, b]` is given by any two parametrised curves with these images. -/
theorem exists_pants_data {a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ha : range a = range (circ 0 (1 / 4))) (hb : range b = range (circ 0 3)) :
    ∃ i j : Fin (0 + 3 - 1), i ≠ j ∧
      (∀ l, l ≠ j → range (![a, b] l) = range (![circ 0 (1 / 4), circ 1 (1 / 4)] l)) ∧
      ∃ P : C(discWithHoles 2, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsEmbedding P ∧
        range P ⊆ (lower ∩ upper) \ range basepoints ∧
        (∀ l, l ≠ i → l ≠ j →
          Disjoint (range P) (range (![circ 0 (1 / 4), circ 1 (1 / 4)] l))) ∧
        ({P '' {z | ‖(z : ℂ)‖ = 3}, P '' {z | ‖(z : ℂ)‖ = 1 / 4},
            P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} :
              Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) =
          {range (![circ 0 (1 / 4), circ 1 (1 / 4)] i),
            range (![circ 0 (1 / 4), circ 1 (1 / 4)] j), range (![a, b] j)} := by
  refine ⟨0, 1, by decide, ?_, pants, isEmbedding_pants, range_pants_subset, ?_, ?_⟩
  · intro l hl
    fin_cases l
    · exact ha
    · exact absurd rfl hl
  · intro l h0 h1
    fin_cases l
    · exact absurd rfl h0
    · exact absurd rfl h1
  · change _ = ({range (circ 0 (1 / 4)), range (circ 1 (1 / 4)), range b} : Set (Set _))
    rw [hb]
    exact pants_boundary

/-! ### The inverse of the stereographic projection -/

/-- The stereographic projection of the sphere `x₁ = 0` from its pole onto the complex plane;
at the pole the value is `0`. -/
def stereoInv (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ :=
  ((y : EuclideanSpace ℝ (Fin 4)) 0 / (1 - (y : EuclideanSpace ℝ (Fin 4)) 3) : ℝ) +
    ((y : EuclideanSpace ℝ (Fin 4)) 2 / (1 - (y : EuclideanSpace ℝ (Fin 4)) 3) : ℝ) * Complex.I

/-- The stereographic projection is a left inverse of its inverse. -/
theorem stereoInv_stereo (ζ : ℂ) : stereoInv (stereo ζ) = ζ := by
  have hp := one_add_sq_pos ζ
  have h3 : 1 - 1 * (‖ζ‖ ^ 2 - 1) / (1 + ‖ζ‖ ^ 2) = 2 / (1 + ‖ζ‖ ^ 2) := by
    field_simp
    ring
  have ha : 2 * ζ.re / (1 + ‖ζ‖ ^ 2) / (2 / (1 + ‖ζ‖ ^ 2)) = ζ.re := by field_simp
  have hb : 2 * ζ.im / (1 + ‖ζ‖ ^ 2) / (2 / (1 + ‖ζ‖ ^ 2)) = ζ.im := by field_simp
  rw [stereoInv, stereo_zero, stereo_two, stereo_three, h3, ha, hb]
  exact Complex.re_add_im ζ

/-- The stereographic projection inverts `stereo` on the surface off the pole. -/
theorem stereo_stereoInv {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ lower ∩ upper)
    (hp : y ≠ pole) : stereo (stereoInv y) = y := by
  obtain ⟨ζ, rfl⟩ := exists_stereo_eq hy hp
  rw [stereoInv_stereo]

/-- The stereographic projection is continuous along a family of points of the surface off the
pole. -/
theorem continuous_stereoInv_comp {X : Type*} [TopologicalSpace X]
    {F : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hF : Continuous F)
    (hmem : ∀ p, F p ∈ lower ∩ upper) (hp : ∀ p, F p ≠ pole) :
    Continuous fun p => stereoInv (F p) := by
  have hcoord : ∀ i : Fin 4, Continuous fun p => (F p : EuclideanSpace ℝ (Fin 4)) i := fun i =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp hF))
  have h3 : ∀ p, 1 - (F p : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := by
    intro p
    obtain ⟨ζ, hζ⟩ := exists_stereo_eq (hmem p) (hp p)
    have hq := one_add_sq_pos ζ
    rw [← hζ, stereo_three]
    have : 1 - 1 * (‖ζ‖ ^ 2 - 1) / (1 + ‖ζ‖ ^ 2) = 2 / (1 + ‖ζ‖ ^ 2) := by
      field_simp
      ring
    rw [this]
    positivity
  have hd : Continuous fun p => 1 - (F p : EuclideanSpace ℝ (Fin 4)) 3 :=
    continuous_const.sub (hcoord 3)
  have ha : Continuous fun p => (F p : EuclideanSpace ℝ (Fin 4)) 0 /
      (1 - (F p : EuclideanSpace ℝ (Fin 4)) 3) := (hcoord 0).div hd h3
  have hb : Continuous fun p => (F p : EuclideanSpace ℝ (Fin 4)) 2 /
      (1 - (F p : EuclideanSpace ℝ (Fin 4)) 3) := (hcoord 2).div hd h3
  unfold stereoInv
  fun_prop

/-- An isotopy in the Heegaard surface off the basepoints cannot take a circle that does not go
around `0` onto a circle about `0`: the winding number about `0` would change. -/
theorem false_of_isotopy {F : unitInterval × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hF : Continuous F) (hmem : ∀ p, F p ∈ (lower ∩ upper) \ range basepoints)
    {s t : unitInterval} {c ρ R : ℝ} (hρ : 0 < ρ) (hc : ρ < c) (hR : 0 < R)
    (hs : (range fun u => F (s, u)) = range (circ c ρ))
    (ht : (range fun u => F (t, u)) = range (circ 0 R))
    (hinj : Function.Injective fun u => F (t, u)) : False := by
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hpole : ∀ p, F p ≠ pole := fun p h => (hmem p).2 ⟨2, h.symm⟩
  have hst : ∀ p, stereo (stereoInv (F p)) = F p := fun p =>
    stereo_stereoInv (hmem p).1 (hpole p)
  refine Circle.false_of_homotopy_punctured (G := fun p => stereoInv (F p))
    (continuous_stereoInv_comp hF (fun p => (hmem p).1) hpole) (fun p h0 => ?_) (a := s)
    (b := t) (fun u => ?_) hR (fun u v huv => hinj ?_) ?_
  · refine (hmem p).2 ⟨0, ?_⟩
    have := hst p
    rw [h0] at this
    exact this
  · have h1 : stereo (stereoInv (F (s, u))) ∈ range (circ c ρ) := by
      rw [hst, ← hs]
      exact mem_range_self u
    have h2 := (stereo_mem_range_circ hρ).1 h1
    have h3 := Complex.abs_re_le_norm (stereoInv (F (s, u)) - c)
    rw [h2] at h3
    have h4 : (stereoInv (F (s, u)) - (c : ℂ)).re = (stereoInv (F (s, u))).re - c := by simp
    rw [h4] at h3
    linarith [neg_abs_le ((stereoInv (F (s, u))).re - c)]
  · have h1 : stereo (stereoInv (F (t, u))) = stereo (stereoInv (F (t, v))) :=
      congrArg stereo huv
    rwa [hst, hst] at h1
  · ext ζ
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : stereo (stereoInv (F (t, u))) ∈ range (circ 0 R) := by
        rw [hst, ← ht]
        exact mem_range_self u
      have h2 := (stereo_mem_range_circ hR).1 h1
      simpa using h2
    · intro hζ
      have hζ' : ‖ζ‖ = R := hζ
      have h1 : stereo ζ ∈ range (circ 0 R) :=
        (stereo_mem_range_circ hR).2 (by simpa using hζ')
      rw [← ht] at h1
      obtain ⟨u, hu⟩ := h1
      refine ⟨u, ?_⟩
      have hu' : F (t, u) = stereo ζ := hu
      change stereoInv (F (t, u)) = ζ
      rw [hu', stereoInv_stereo]

/-! ### Circles about `1`, and moving circles -/

/-- The complex numbers whose distance to a real number lies in a connected set of non-negative
numbers form a connected set. -/
theorem isPreconnected_norm_sub_mem (c : ℝ) {s : Set ℝ} (hs : IsPreconnected s)
    (h0 : ∀ t ∈ s, 0 ≤ t) : IsPreconnected {ζ : ℂ | ‖ζ - c‖ ∈ s} := by
  have h : {ζ : ℂ | ‖ζ - c‖ ∈ s} = (fun ζ : ℂ => ζ + c) '' {ζ : ℂ | ‖ζ‖ ∈ s} := by
    ext ζ
    constructor
    · intro hζ
      exact ⟨ζ - c, hζ, sub_add_cancel ζ (c : ℂ)⟩
    · rintro ⟨ξ, hξ, rfl⟩
      change ‖ξ + (c : ℂ) - c‖ ∈ s
      rwa [add_sub_cancel_right]
  rw [h]
  exact (isPreconnected_norm_mem hs h0).image _ (by fun_prop : Continuous fun ζ : ℂ =>
    ζ + c).continuousOn

/-- The basepoint condition for the circles of radii `r < 1 < R` about `1`: the inner disc holds
the image of `1`, the annulus the image of `0` and the outside the pole. -/
theorem concentric_components_one {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R) :
    (∀ i, basepoints i ∈ (lower ∩ upper) \ circleSet ![circ 1 r, circ 1 R]) ∧
      ∀ x ∈ (lower ∩ upper) \ circleSet ![circ 1 r, circ 1 R], ∃! i, basepoints i ∈
        connectedComponentIn ((lower ∩ upper) \ circleSet ![circ 1 r, circ 1 R]) x := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hV₀ : IsPreconnected {ζ : ℂ | r < ‖ζ - (1 : ℝ)‖ ∧ ‖ζ - (1 : ℝ)‖ < R} :=
    isPreconnected_norm_sub_mem 1 (isPreconnected_Ioo (a := r) (b := R))
      fun t ht => (hr.trans ht.1).le
  have hV₂ : IsPreconnected {ζ : ℂ | R < ‖ζ - (1 : ℝ)‖} :=
    isPreconnected_norm_sub_mem 1 (isPreconnected_Ioi (a := R)) fun t ht => (hR0.trans ht).le
  refine components_of_planar hr hR0 (O₀ := {y | 0 < side 1 r y ∧ side 1 R y < 0})
    (O₁ := {y | side 1 r y < 0}) (O₂ := {y | 0 < side 1 R y})
    (V₀ := {ζ | r < ‖ζ - (1 : ℝ)‖ ∧ ‖ζ - (1 : ℝ)‖ < R}) (V₁ := {ζ | ‖ζ - (1 : ℝ)‖ < r})
    (V₂ := {ζ | R < ‖ζ - (1 : ℝ)‖})
    ⟨(isOpen_lt continuous_const (continuous_side 1 r)).inter
        (isOpen_lt (continuous_side 1 R) continuous_const),
      isOpen_lt (continuous_side 1 r) continuous_const,
      isOpen_lt continuous_const (continuous_side 1 R)⟩
    ⟨hV₀, isPreconnected_norm_sub_lt 1 r, hV₂⟩
    (fun ζ => and_congr (side_stereo_pos_iff 1 hr.le ζ) (side_stereo_neg_iff 1 hR0.le ζ))
    (fun ζ => side_stereo_neg_iff 1 hr.le ζ)
    (fun ζ => side_stereo_pos_iff 1 hR0.le ζ)
    ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_ ?_ (R := R + 1) (by linarith) ?_ ⟨?_, ?_⟩
  · change ¬ (0 < side 1 r pole ∧ side 1 R pole < 0)
    rw [side_pole, side_pole]
    norm_num
  · change ¬ side 1 r pole < 0
    rw [side_pole]
    norm_num
  · change 0 < side 1 R pole
    rw [side_pole]
    norm_num
  · exact disjoint_left.2 fun ζ h (h' : ‖ζ - (1 : ℝ)‖ < r) => lt_asymm h.1 h'
  · exact disjoint_left.2 fun ζ h (h' : R < ‖ζ - (1 : ℝ)‖) => lt_asymm h.2 h'
  · refine disjoint_left.2 fun ζ (h : ‖ζ - (1 : ℝ)‖ < r) (h' : R < ‖ζ - (1 : ℝ)‖) => ?_
    linarith
  · intro ζ h h'
    rcases lt_or_gt_of_ne h with h1 | h1
    · exact Or.inl (Or.inr h1)
    · rcases lt_or_gt_of_ne h' with h2 | h2
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr h2
  · rintro ζ ((h | h) | h)
    · exact ⟨h.1.ne', h.2.ne⟩
    · have h1 : ‖ζ - (1 : ℝ)‖ < r := h
      exact ⟨h1.ne, by linarith⟩
    · have h1 : R < ‖ζ - (1 : ℝ)‖ := h
      exact ⟨by linarith, h1.ne'⟩
  · intro ξ hξ
    have h0 : ‖ξ - (0 : ℝ)‖ = ‖ξ‖ := by simp
    change R < ‖ξ - (1 : ℝ)‖
    linarith [norm_sub_zero_le ξ]
  · change r < ‖(0 : ℂ) - (1 : ℝ)‖ ∧ ‖(0 : ℂ) - (1 : ℝ)‖ < R
    simpa using ⟨hr1, hR⟩
  · change ‖(1 : ℂ) - (1 : ℝ)‖ < r
    simpa using hr

/-- The diagram with the lower circles of radii `1 / 4` and `3` about `1`, two upper circles
about `0`, of radii `r < 1 / 4` and `R` between `3 / 2` and `2`, and the three basepoints. -/
theorem isPointedHeegaardDiagram_shifted {r R : ℝ} (hr : 0 < r) (hr' : r < 1 / 4)
    (hR : 3 / 2 ≤ R) (hR' : R < 2) :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ 1 (1 / 4), circ 1 3]
      ![circ 0 r, circ 0 R] basepoints := by
  refine isPointedHeegaardDiagram_circ (by norm_num) (by norm_num) hr (by linarith) ?_ ?_ ?_
    (concentric_components_one (by norm_num) (by norm_num) (by norm_num))
    (concentric_components hr (by linarith) (by linarith))
  · intro ζ h0 h1
    linarith
  · intro ζ h0 h1
    linarith
  · rintro ζ (h | h)
    · exact ⟨by linarith [one_le_norm_add_norm ζ], by linarith [norm_sub_zero_le ζ]⟩
    · exact ⟨by linarith [norm_sub_one_le ζ], by linarith [norm_sub_one_le ζ]⟩

/-- The diagram with the lower circles of radii `ρ` and `3` about `0` and two upper circles
about `0`, of radii `r` between `ρ` and `1` and `R` between `3 / 2` and `3`, and the three
basepoints: here the inner lower circle lies inside the inner upper circle. -/
theorem isPointedHeegaardDiagram_inner {ρ r R : ℝ} (hρ : 0 < ρ) (hr : ρ < r) (hr' : r < 1)
    (hR : 3 / 2 ≤ R) (hR' : R < 3) :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 ρ, circ 0 3]
      ![circ 0 r, circ 0 R] basepoints := by
  refine isPointedHeegaardDiagram_circ hρ (by norm_num) (by linarith) (by linarith) ?_ ?_ ?_
    (concentric_components hρ (by linarith) (by norm_num))
    (concentric_components (by linarith) hr' (by linarith))
  · intro ζ h0 h1
    linarith
  · intro ζ h0 h1
    linarith
  · rintro ζ (h | h)
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

/-- Two pairs of circles about `0`: the lower circles of radii `r < 1 < R` and the upper circles
of radii `ρ < 1 < P`, with `r ≠ ρ` and `R ≠ P`, and the three basepoints. -/
theorem isPointedHeegaardDiagram_concentric {r R ρ P : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hR : 1 < R) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hP : 1 < P) (h : r ≠ ρ) (h' : R ≠ P) :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 r, circ 0 R]
      ![circ 0 ρ, circ 0 P] basepoints := by
  refine isPointedHeegaardDiagram_circ hr (by linarith) hρ (by linarith) ?_ ?_ ?_
    (concentric_components hr hr1 hR) (concentric_components hρ hρ1 hP)
  · intro ζ h0 h1
    linarith
  · intro ζ h0 h1
    linarith
  · rintro ζ (h0 | h0)
    · exact ⟨fun h1 => h (h0.symm.trans h1), fun h1 => by linarith⟩
    · exact ⟨fun h1 => by linarith, fun h1 => h' (h0.symm.trans h1)⟩

/-- The diagram before the handleslide with the two families exchanged: two lower circles about
`0`, of radii `r < 1 / 4` and `R ≥ 3 / 2`, the upper circles of radius `1 / 4` about `0` and
`1`, and the three basepoints. -/
theorem isPointedHeegaardDiagram_before_swap {r R : ℝ} (hr : 0 < r) (hr' : r < 1 / 4)
    (hR : 3 / 2 ≤ R) :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 r, circ 0 R]
      ![circ 0 (1 / 4), circ 1 (1 / 4)] basepoints := by
  refine isPointedHeegaardDiagram_circ hr (by linarith) (by norm_num) (by norm_num) ?_ ?_ ?_
    (concentric_components hr (by linarith) (by linarith))
    (two_discs_components (by norm_num) (by norm_num))
  · intro ζ h0 h1
    linarith
  · intro ζ h0 h1
    linarith [one_le_norm_add_norm ζ]
  · rintro ζ (h | h)
    · exact ⟨by linarith, by linarith [one_le_norm_add_norm ζ]⟩
    · exact ⟨by linarith, by linarith [norm_sub_zero_le ζ]⟩

/-- Near the centre of a crossing chart the two sets differ: if every point of `A` off `B` lies
in the closed set `A₁`, the centre lies in `A₁`, as the limit of the points of the real axis of
the chart. -/
theorem mem_of_isCrossingChart {M : Type*} [TopologicalSpace M] {S A B A₁ : Set M} {p : M}
    {c : OpenPartialHomeomorph S ℂ} (hc : IsCrossingChart S A B p c) (hA₁ : IsClosed A₁)
    (h : A \ B ⊆ A₁) : p ∈ A₁ := by
  have h0 : (0 : ℂ) ∈ c.target := by
    rw [hc.1]
    exact mem_ball_self one_pos
  have hcont : ContinuousAt (fun z : ℂ => ((c.symm z : S) : M)) 0 :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0)
  have ht : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  rw [← hc.2.1]
  refine hA₁.mem_of_tendsto (hcont.tendsto.comp ht) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hz : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2
  refine h ⟨(hc.2.2 _ hz).1.2 (Complex.ofReal_im t), fun hB => ?_⟩
  have h1 := (hc.2.2 _ hz).2.1 hB
  rw [Complex.ofReal_re] at h1
  exact ht.1.ne' h1

/-- A circle cannot be a lower and an upper circle of a pointed Heegaard diagram: the circles
of radii `ρ` and `R` about `0` as lower circles and the circle of radius `R` as an upper circle
do not belong to a pointed Heegaard diagram, whatever the other upper circle is. -/
theorem not_isPointedHeegaardDiagram_common {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≠ R)
    {b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    ¬ IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 ρ, circ 0 R] ![b, circ 0 R] w := by
  intro h
  have hp : circ 0 R 1 ∈ circleSet ![circ 0 ρ, circ 0 R] ∩ circleSet ![b, circ 0 R] := by
    rw [circleSet_pair, circleSet_pair]
    exact ⟨Or.inr (mem_range_self 1), Or.inr (mem_range_self 1)⟩
  obtain ⟨c, hc⟩ := h.transverse _ hp
  have hmem : circ 0 R 1 ∈ range (circ 0 ρ) := by
    refine mem_of_isCrossingChart hc (isCompact_range (continuous_circ 0 ρ)).isClosed ?_
    rw [circleSet_pair, circleSet_pair]
    rintro x ⟨hx | hx, hx'⟩
    · exact hx
    · exact absurd (Or.inr hx) hx'
  exact disjoint_left.1 (disjoint_range_circ hρ hR fun ζ h0 h1 => hρR (h0.symm.trans h1)) hmem
    (mem_range_self 1)

/-- A circle that passes neither through `0` nor through `1` lies on the surface off the
basepoints. -/
theorem range_circ_subset_diff {c ρ : ℝ} (hρ : 0 < ρ) (h0 : ‖(0 : ℂ) - c‖ ≠ ρ)
    (h1 : ‖(1 : ℂ) - c‖ ≠ ρ) : range (circ c ρ) ⊆ (lower ∩ upper) \ range basepoints := by
  intro y hy
  refine ⟨range_circ_subset c ρ hy, ?_⟩
  rintro ⟨i, rfl⟩
  fin_cases i
  · exact h0 ((stereo_mem_range_circ hρ).1 hy)
  · exact h1 ((stereo_mem_range_circ hρ).1 hy)
  · exact pole_notMem_range_circ c ρ hy

/-- The translation of the circles of radii `1 / 4` and `3` about `0` to the circles about `1`:
at every time the two circles are disjoint simple closed curves on the surface; the smaller
one passes through the basepoints on its way. -/
theorem exists_translation :
    ∃ F : Fin (0 + 3 - 1) → unitInterval × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, Continuous (F i)) ∧
      (∀ i, (range fun u => F i (0, u)) = range (![circ 0 (1 / 4), circ 0 3] i)) ∧
      (∀ i, (range fun u => F i (1, u)) = range (![circ 1 (1 / 4), circ 1 3] i)) ∧
      ∀ t : unitInterval,
        (∀ i, IsEmbedding (fun u => F i (t, u)) ∧
          (range fun u => F i (t, u)) ⊆ (lower ∩ upper) \ ∅) ∧
        Pairwise fun i j => Disjoint (range fun u => F i (t, u)) (range fun u => F j (t, u)) := by
  have h2 : ∀ P : Fin 2 → Prop, P 0 → P 1 → ∀ i, P i := by
    intro P h0 h1 i
    fin_cases i <;> assumption
  have hpw : ∀ r : Fin 2 → Fin 2 → Prop, r 0 1 → r 1 0 → Pairwise r := by
    intro r h01 h10 i j hij
    fin_cases i <;> fin_cases j <;> first | exact h01 | exact h10 | exact absurd rfl hij
  have hc : ∀ ρ : ℝ, Continuous fun p : unitInterval × Circle => circ (p.1 : ℝ) ρ p.2 :=
    fun ρ => continuous_stereo.comp (by fun_prop)
  have hd : ∀ t : ℝ, Disjoint (range (circ t (1 / 4))) (range (circ t 3)) := fun t =>
    disjoint_range_circ (by norm_num) (by norm_num) fun ζ h0 h1 => by linarith
  refine ⟨![fun p => circ (p.1 : ℝ) (1 / 4) p.2, fun p => circ (p.1 : ℝ) 3 p.2],
    h2 _ (hc (1 / 4)) (hc 3), h2 _ ?_ ?_, h2 _ ?_ ?_, fun t => ⟨h2 _ ⟨?_, ?_⟩ ⟨?_, ?_⟩,
      hpw _ (hd t) (hd t).symm⟩⟩
  · change (range fun u => circ ((0 : unitInterval) : ℝ) (1 / 4) u) = range (circ 0 (1 / 4))
    rw [Set.Icc.coe_zero]
  · change (range fun u => circ ((0 : unitInterval) : ℝ) 3 u) = range (circ 0 3)
    rw [Set.Icc.coe_zero]
  · change (range fun u => circ ((1 : unitInterval) : ℝ) (1 / 4) u) = range (circ 1 (1 / 4))
    rw [Set.Icc.coe_one]
  · change (range fun u => circ ((1 : unitInterval) : ℝ) 3 u) = range (circ 1 3)
    rw [Set.Icc.coe_one]
  · exact isEmbedding_circ (t : ℝ) (by norm_num)
  · rw [sdiff_empty]
    exact range_circ_subset (t : ℝ) (1 / 4)
  · exact isEmbedding_circ (t : ℝ) (by norm_num)
  · rw [sdiff_empty]
    exact range_circ_subset (t : ℝ) 3

/-- The circle of radius `1 / 4` about `0` is scaled to the circle of radius `ρ < 1` while the
circle of radius `3` stays: at every time the two circles are disjoint simple closed curves on
the surface off the basepoints. -/
theorem exists_scaling {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ F : Fin (0 + 3 - 1) → unitInterval × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, Continuous (F i)) ∧
      (∀ i, (range fun u => F i (0, u)) = range (![circ 0 (1 / 4), circ 0 3] i)) ∧
      (∀ i, (range fun u => F i (1, u)) = range (![circ 0 ρ, circ 0 3] i)) ∧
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
  have hc : Continuous fun p : unitInterval × Circle =>
      circ 0 ((1 - (p.1 : ℝ)) / 4 + (p.1 : ℝ) * ρ) p.2 :=
    continuous_stereo.comp (by fun_prop)
  have ht : ∀ t : unitInterval, 0 < (1 - (t : ℝ)) / 4 + (t : ℝ) * ρ ∧
      (1 - (t : ℝ)) / 4 + (t : ℝ) * ρ < 1 := by
    intro t
    have h0 := t.2.1
    have h1 := t.2.2
    constructor
    · rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]
        norm_num
      · have := mul_pos h hρ
        linarith
    · nlinarith
  have hd : ∀ t : unitInterval,
      Disjoint (range (circ 0 ((1 - (t : ℝ)) / 4 + (t : ℝ) * ρ))) (range (circ 0 3)) := fun t =>
    disjoint_range_circ (ht t).1 (by norm_num) fun ζ h0 h1 => by linarith [(ht t).2]
  refine ⟨![fun p => circ 0 ((1 - (p.1 : ℝ)) / 4 + (p.1 : ℝ) * ρ) p.2, fun p => circ 0 3 p.2],
    h2 _ hc ((continuous_circ 0 3).comp continuous_snd), h2 _ ?_ rfl, h2 _ ?_ rfl,
    fun t => ⟨h2 _ ⟨?_, ?_⟩ ⟨?_, ?_⟩, hpw _ (hd t) (hd t).symm⟩⟩
  · change (range fun u => circ 0 ((1 - ((0 : unitInterval) : ℝ)) / 4 +
      ((0 : unitInterval) : ℝ) * ρ) u) = range (circ 0 (1 / 4))
    rw [Set.Icc.coe_zero, zero_mul, add_zero, sub_zero]
  · change (range fun u => circ 0 ((1 - ((1 : unitInterval) : ℝ)) / 4 +
      ((1 : unitInterval) : ℝ) * ρ) u) = range (circ 0 ρ)
    rw [Set.Icc.coe_one, sub_self, zero_div, zero_add, one_mul]
  · exact isEmbedding_circ 0 (ρ := (1 - (t : ℝ)) / 4 + (t : ℝ) * ρ) (ht t).1.ne'
  · change range (circ 0 ((1 - (t : ℝ)) / 4 + (t : ℝ) * ρ)) ⊆
      (lower ∩ upper) \ range basepoints
    refine range_circ_subset_diff (ht t).1 ?_ ?_
    · rw [Complex.ofReal_zero, sub_zero, norm_zero]
      exact (ht t).1.ne
    · rw [Complex.ofReal_zero, sub_zero, norm_one]
      exact (ht t).2.ne'
  · exact isEmbedding_circ 0 (by norm_num)
  · change range (circ 0 3) ⊆ (lower ∩ upper) \ range basepoints
    exact range_circ_subset_diff (by norm_num) (by simp) (by simp)

end SphereSlide

end Manifold3
