/-
Embedded loops around the holes of the standard closed surface of genus `g`.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.Circle
import Mathlib.Analysis.Complex.Circle

/-!
# Loops around the holes of the standard surface

The standard closed surface `Surface.standard g` of genus `g` is the double of the unit disc with
`g` round holes.  The boundary circle of the `i`-th hole lies on the surface; it is an embedded
circle, and it is not null-homotopic, because the angle around the centre of the hole is a
continuous map from the surface to the circle that restricts to the identity on it.

* `Surface.holeLoop g i`: the boundary circle of the `i`-th hole, as a map of the circle.
* `Surface.isEmbedding_holeLoop`: it is an embedding.
* `Surface.not_nullhomotopic_holeLoop`: it is not null-homotopic.
-/

open Topology

noncomputable section

namespace Surface

/-- The centre of the `i`-th hole of the standard surface of genus `g` is `(c, 0)` with this
`c`. -/
def holeCentre (g : ℕ) (i : Fin g) : ℝ := -1 + (2 * (i : ℝ) + 1) / g

/-- The radius of the holes of the standard surface of genus `g`. -/
def holeRadius (g : ℕ) : ℝ := 1 / (3 * (g : ℝ))

theorem holeRadius_pos {g : ℕ} (i : Fin g) : 0 < holeRadius g := by
  have hg : (0 : ℝ) < g := by exact_mod_cast i.pos
  unfold holeRadius
  positivity

theorem holeCentre_sq_lt_one {g : ℕ} (i : Fin g) : holeCentre g i ^ 2 < 1 := by
  have hg : (0 : ℝ) < g := by exact_mod_cast i.pos
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : 0 < (2 * ((i : ℕ) : ℝ) + 1) / g := by positivity
  have h2 : (2 * ((i : ℕ) : ℝ) + 1) / g < 2 := by
    rw [div_lt_iff₀ hg]; linarith
  unfold holeCentre
  nlinarith

theorem holeRadius_sq_lt_dist_sq {g : ℕ} {i j : Fin g} (hij : j ≠ i) :
    holeRadius g ^ 2 < (holeCentre g i - holeCentre g j) ^ 2 := by
  have hg : (0 : ℝ) < g := by exact_mod_cast i.pos
  have hne : (i : ℤ) ≠ (j : ℤ) := by
    intro h
    exact hij (Fin.ext (by exact_mod_cast h.symm))
  have h1 : (1 : ℝ) ≤ (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 := by
    have : (1 : ℤ) ≤ ((i : ℤ) - (j : ℤ)) ^ 2 := by
      have h0 : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.2 hne
      have := sq_pos_of_ne_zero h0 |> Int.add_one_le_of_lt
      simpa using this
    exact_mod_cast this
  have e : holeCentre g i - holeCentre g j = 2 * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / g := by
    unfold holeCentre
    field_simp
    ring
  rw [e]
  unfold holeRadius
  rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (g : ℝ), sq_pos_of_pos hg]

/-- Membership in the standard surface, in terms of the centres and the radius of the holes. -/
theorem mem_standard_iff {g : ℕ} (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ standard g ↔ q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) *
      ∏ j : Fin g, ((q 0 - holeCentre g j) ^ 2 + q 1 ^ 2 - holeRadius g ^ 2) :=
  Iff.rfl

/-- A point of the plane `z = 0` on the boundary circle of the `i`-th hole lies on the standard
surface. -/
theorem mem_standard_of_hole {g : ℕ} (i : Fin g) {q : EuclideanSpace ℝ (Fin 3)} (h2 : q 2 = 0)
    (hi : (q 0 - holeCentre g i) ^ 2 + q 1 ^ 2 = holeRadius g ^ 2) : q ∈ standard g := by
  rw [mem_standard_iff, h2, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, sub_self])]
  simp

/-- No point of the standard surface lies over the centre of a hole. -/
theorem standard_ne_holeCentre {g : ℕ} (i : Fin g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ standard g) : ¬ (q 0 = holeCentre g i ∧ q 1 = 0) := by
  rintro ⟨h0, h1⟩
  rw [mem_standard_iff, h0, h1] at hq
  have hr := holeRadius_pos i
  have hc := holeCentre_sq_lt_one i
  have hprod : 0 < ∏ j ∈ Finset.univ.erase i,
      ((holeCentre g i - holeCentre g j) ^ 2 + (0 : ℝ) ^ 2 - holeRadius g ^ 2) := by
    refine Finset.prod_pos fun j hj => ?_
    have := holeRadius_sq_lt_dist_sq (Finset.ne_of_mem_erase hj)
    nlinarith
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hq
  have hneg : (1 - holeCentre g i ^ 2 - (0 : ℝ) ^ 2) *
      (((holeCentre g i - holeCentre g i) ^ 2 + (0 : ℝ) ^ 2 - holeRadius g ^ 2) *
        ∏ j ∈ Finset.univ.erase i,
          ((holeCentre g i - holeCentre g j) ^ 2 + (0 : ℝ) ^ 2 - holeRadius g ^ 2)) < 0 := by
    have h1 : (holeCentre g i - holeCentre g i) ^ 2 + (0 : ℝ) ^ 2 - holeRadius g ^ 2 < 0 := by
      nlinarith
    have h2 : 0 < 1 - holeCentre g i ^ 2 - (0 : ℝ) ^ 2 := by nlinarith
    exact mul_neg_of_pos_of_neg h2 (mul_neg_of_neg_of_pos h1 hprod)
  nlinarith [sq_nonneg (q 2)]

/-- The point of `ℝ³` on the boundary circle of the `i`-th hole at the angle `z`. -/
def holeParam (g : ℕ) (i : Fin g) (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[holeCentre g i + holeRadius g * (z : ℂ).re, holeRadius g * (z : ℂ).im, 0]

theorem holeParam_mem (g : ℕ) (i : Fin g) (z : Circle) : holeParam g i z ∈ standard g := by
  refine mem_standard_of_hole i rfl ?_
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    nlinarith [h]
  show (holeCentre g i + holeRadius g * (z : ℂ).re - holeCentre g i) ^ 2 +
    (holeRadius g * (z : ℂ).im) ^ 2 = holeRadius g ^ 2
  nlinarith [hz]

theorem continuous_holeParam (g : ℕ) (i : Fin g) : Continuous (holeParam g i) := by
  unfold holeParam
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one]
    fun_prop
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    fun_prop

/-- The boundary circle of the `i`-th hole of the standard surface of genus `g`, parametrised by
the unit circle: `z ↦ (c + r Re z, r Im z, 0)`, where `(c, 0)` is the centre and `r` the radius
of the hole. -/
def holeLoop (g : ℕ) (i : Fin g) : C(Circle, standard g) :=
  ⟨fun z => ⟨holeParam g i z, holeParam_mem g i z⟩, (continuous_holeParam g i).subtype_mk _⟩

theorem holeLoop_injective (g : ℕ) (i : Fin g) : Function.Injective (holeLoop g i) := by
  intro z w h
  have hr := holeRadius_pos i
  have h' : holeParam g i z = holeParam g i w := congrArg Subtype.val h
  have h0 : holeCentre g i + holeRadius g * (z : ℂ).re = holeCentre g i + holeRadius g * (w : ℂ).re :=
    congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h') 0
  have h1 : holeRadius g * (z : ℂ).im = holeRadius g * (w : ℂ).im :=
    congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h') 1
  apply Circle.ext
  apply Complex.ext
  · exact mul_left_cancel₀ hr.ne' (by linarith)
  · exact mul_left_cancel₀ hr.ne' h1

/-- The boundary circle of a hole is an embedded circle on the standard surface. -/
theorem isEmbedding_holeLoop (g : ℕ) (i : Fin g) : IsEmbedding (holeLoop g i) :=
  ((holeLoop g i).continuous.isClosedEmbedding (holeLoop_injective g i)).isEmbedding

/-- The position of a point of the standard surface relative to the centre of the `i`-th hole,
as a nonzero complex number. -/
def holeVector (g : ℕ) (i : Fin g) (q : standard g) : ℂ :=
  ⟨(q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g i, (q : EuclideanSpace ℝ (Fin 3)) 1⟩

theorem holeVector_ne_zero (g : ℕ) (i : Fin g) (q : standard g) : holeVector g i q ≠ 0 := by
  intro h
  refine standard_ne_holeCentre i q.2 ⟨?_, ?_⟩
  · have := congrArg Complex.re h
    simp only [holeVector, Complex.zero_re] at this
    linarith
  · have := congrArg Complex.im h
    simpa [holeVector] using this

theorem continuous_holeVector (g : ℕ) (i : Fin g) : Continuous (holeVector g i) := by
  have h0 : Continuous fun q : standard g => (q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g i := by
    fun_prop
  have h1 : Continuous fun q : standard g => (q : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  exact (Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1))

theorem norm_holeVector_div (g : ℕ) (i : Fin g) (q : standard g) :
    ‖holeVector g i q / (‖holeVector g i q‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 (holeVector_ne_zero g i q))]

theorem continuous_holeVector_div (g : ℕ) (i : Fin g) :
    Continuous fun q : standard g => holeVector g i q / (‖holeVector g i q‖ : ℂ) := by
  have h1 : Continuous fun q : standard g => (‖holeVector g i q‖ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_holeVector g i))
  refine (continuous_holeVector g i).div h1 fun q => ?_
  have h := norm_ne_zero_iff.2 (holeVector_ne_zero g i q)
  exact_mod_cast h

/-- The angle of a point of the standard surface around the centre of the `i`-th hole. -/
def holeAngle (g : ℕ) (i : Fin g) : C(standard g, Circle) :=
  ⟨fun q => ⟨holeVector g i q / (‖holeVector g i q‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (norm_holeVector_div g i q)⟩,
    (continuous_holeVector_div g i).subtype_mk _⟩

/-- The angle around the centre of a hole restricts to the identity on its boundary circle. -/
theorem holeAngle_holeLoop (g : ℕ) (i : Fin g) (z : Circle) :
    holeAngle g i (holeLoop g i z) = z := by
  have hr := holeRadius_pos i
  have hv : holeVector g i (holeLoop g i z) = (holeRadius g : ℂ) * (z : ℂ) := by
    apply Complex.ext
    · show holeCentre g i + holeRadius g * (z : ℂ).re - holeCentre g i = _
      simp
    · show holeRadius g * (z : ℂ).im = _
      simp
  apply Circle.ext
  show holeVector g i (holeLoop g i z) / (‖holeVector g i (holeLoop g i z)‖ : ℂ) = z
  rw [hv, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le,
    mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]

/-- The boundary circle of a hole is not null-homotopic on the standard surface. -/
theorem not_nullhomotopic_holeLoop (g : ℕ) (i : Fin g) : ¬ (holeLoop g i).Nullhomotopic :=
  Circle.not_nullhomotopic_of_comp_eq_id (holeLoop g i) (holeAngle g i) (holeAngle_holeLoop g i)

end Surface
