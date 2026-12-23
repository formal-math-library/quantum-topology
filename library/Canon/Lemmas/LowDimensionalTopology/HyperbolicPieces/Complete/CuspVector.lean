/-
The null vector of a chart of a cusp and the translations fixing it.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Translations
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryFilter

/-!
# Null vectors of cusp charts

In the hyperboloid the point at infinity of the upper half-space is a null direction, and the
Lorentz product with a suitable vector of it is the inverse of the height.  So the horoballs of a
chart are cut out by one null vector, whose stabiliser is the group of the isometries that keep
the heights, and horizontal translations act on it by the unipotents `LowDimensionalTopology.translate`.

## Main definitions

* `LowDimensionalTopology.infinityVector`, `LowDimensionalTopology.cuspVector`.

## Main results

* `LowDimensionalTopology.level_cuspVector`: the level is a multiple of the inverse height in the chart.
* `LowDimensionalTopology.linearRep_cuspVector`: isometries keeping the heights fix the vector.
* `LowDimensionalTopology.isTranslation_cuspVector`: horizontal translations are translations at the vector.
-/

open Real Set Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

variable {d : ℕ}

/-- Vectors with the same level at every point are equal. -/
theorem eq_of_forall_level_eq {m n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (h : ∀ x : HalfSpaceModel d, level x m = level x n) : m = n := by
  refine sub_eq_zero.1 (isModel_coord.eq_zero_of_forall_lorentzProd_lift isOpen_univ
    ⟨mk' 0 1 one_pos, trivial⟩ fun x _ => ?_)
  rw [lorentzProd_comm, map_sub, sub_eq_zero]
  exact h x

theorem level_smul (x : HalfSpaceModel d) (c : ℝ) (n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : level
    x (c • n) = c * level x n := by
  simp [level]

/-- The null vector of the point at infinity whose level is the inverse height. -/
def infinityVector (d : ℕ) : ℝ × EuclideanSpace ℝ (Fin (d + 1)) :=
  (1, EuclideanSpace.single (Fin.last d) 1)

theorem isFutureNull_infinityVector : IsFutureNull (infinityVector d) := by
  refine ⟨?_, one_pos⟩
  rw [lorentzProd_apply, infinityVector]
  simp

/-- The level at infinity is the inverse height. -/
theorem level_infinityVector (x : HalfSpaceModel d) : level x (infinityVector d) = x.height⁻¹ := by
  have hx : x.height ≠ 0 := (height_pos' x).ne'
  rw [level, lorentzProd_apply, infinityVector, hyperboloid, HyperboloidCoord.lift,
    time_coord, EuclideanSpace.inner_single_right]
  simp only [coord, Fin.snoc_last, conj_trivial, one_mul, mul_one]
  field_simp
  ring

/-- The null vector of the chart `a`, scaled by `c`. -/
def cuspVector (a : HalfSpaceModel d ≃ᵢ HalfSpaceModel d) (c : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin (d + 1))) :=
  linearRep a⁻¹ (c • infinityVector d)

theorem isFutureNull_cuspVector (a : HalfSpaceModel d ≃ᵢ HalfSpaceModel d) {c : ℝ} (hc : 0 < c) :
    IsFutureNull (cuspVector a c) := by
  refine IsFutureNull.map ?_ _
  exact ⟨by simp [isFutureNull_infinityVector.1], by simp [infinityVector, hc]⟩

theorem linearRep_apply_inv_apply (g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d)
    (z : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) :
    linearRep g (linearRep g⁻¹ z) = z := by
  simpa using linearRep_inv_apply g⁻¹ z

/-- The level of the vector of a chart is a multiple of the inverse height there. -/
theorem level_cuspVector (a : HalfSpaceModel d ≃ᵢ HalfSpaceModel d) (c : ℝ) (x : HalfSpaceModel d) :
    level x (cuspVector a c) = c / (a x).height := by
  rw [← level_apply_linearRep a x, cuspVector, linearRep_apply_inv_apply, level_smul,
    level_infinityVector, div_eq_mul_inv]

/-- An isometry that keeps the heights of a chart fixes its vector. -/
theorem linearRep_cuspVector {a g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d}
    (h : ∀ x, (a (g x)).height = (a x).height) (c : ℝ) :
    linearRep g (cuspVector a c) = cuspVector a c := by
  refine eq_of_forall_level_eq fun x => ?_
  obtain ⟨y, rfl⟩ := g.surjective x
  rw [level_apply_linearRep, level_cuspVector, level_cuspVector, h]

/-- An isometry moves the unipotents along with their vectors. -/
theorem linearRep_translate (g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d)
    (n b z : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) :
    linearRep g (translate n b z) = translate (linearRep g n) (linearRep g b) (linearRep g z) := by
  simp only [translate, map_add, map_sub, map_smul, lorentzProd_linearRep]

theorem translate_linearMap (n b : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) :
    ∃ T : (ℝ × EuclideanSpace ℝ (Fin (d + 1))) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (d + 1))), ∀ z, T z
        = translate n b z :=
  ⟨LinearMap.id + (lorentzProd.flip n).smulRight b -
    ((lorentzProd.flip b) + (lorentzProd b b / 2) • lorentzProd.flip n).smulRight n, fun z => by
      simp [translate]
      module⟩

/-- An isometry is a translation if it is one on the hyperboloid. -/
theorem isTranslation_of_forall_hyperboloid {n b : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    {g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d}
    (h : ∀ x, hyperboloid (g x) = translate n b (hyperboloid x)) : IsTranslation n b g := by
  obtain ⟨T, hT⟩ := translate_linearMap n b
  intro z
  rw [← hT]
  refine LinearMap.congr_fun (LinearMap.ext_on (span_range_hyperboloid (n := d))
    (f := (linearRep g).toLinearMap) (g := T) ?_) z
  rintro _ ⟨x, rfl⟩
  rw [hT]
  exact (linearRep_hyperboloid g x).trans (h x)

/-- The vector of a horizontal displacement. -/
def horizontalVector (v : EuclideanSpace ℝ (Fin d)) : (ℝ × EuclideanSpace ℝ (Fin (d + 1))) :=
  (0, joinCoord v 0)

theorem lorentzProd_horizontalVector (v w : EuclideanSpace ℝ (Fin d)) :
    lorentzProd (horizontalVector v) (horizontalVector w) = -⟪v, w⟫ := by
  simp [lorentzProd_apply, horizontalVector, PiLp.inner_apply, Fin.sum_univ_castSucc]

theorem lorentzProd_horizontalVector_infinityVector (v : EuclideanSpace ℝ (Fin d)) :
    lorentzProd (horizontalVector v) (infinityVector d) = 0 := by
  simp [lorentzProd_apply, horizontalVector, infinityVector, EuclideanSpace.inner_single_right]

theorem hyperboloid_eq_horiz (x : HalfSpaceModel d) :
    hyperboloid x = ((‖x.1‖ ^ 2 + 1) / (2 * x.height),
      joinCoord (x.height⁻¹ • horiz x) ((‖x.1‖ ^ 2 - 1) / (2 * x.height))) := by
  refine Prod.ext (time_coord x) ?_
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [hyperboloid, HyperboloidCoord.lift, coord]
  · simp [hyperboloid, HyperboloidCoord.lift, coord, horiz, div_eq_inv_mul]

theorem norm_sq_eq_horiz (x : HalfSpaceModel d) : ‖x.1‖ ^ 2 = ‖horiz x‖ ^ 2 + x.height ^ 2 := by
  rw [norm_sq_eq_sum, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- A horizontal translation of the upper half-space is the unipotent at infinity. -/
theorem hyperboloid_similarity_one {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin d))
    (x : HalfSpaceModel d) :
    hyperboloid (similarity 1 one_pos (.refl ℝ _) v x) =
      translate (c • infinityVector d) (c⁻¹ • horizontalVector v) (hyperboloid x) := by
  have hx : x.height ≠ 0 := (height_pos' x).ne'
  have hl : lorentzProd (hyperboloid x) (infinityVector d) = x.height⁻¹ := level_infinityVector x
  have hw : lorentzProd (hyperboloid x) (horizontalVector v) =
      -(x.height⁻¹ * ⟪horiz x, v⟫) := by
    rw [hyperboloid_eq_horiz]
    simp [lorentzProd_apply, horizontalVector, PiLp.inner_apply, Fin.sum_univ_castSucc,
      Finset.mul_sum, mul_left_comm]
  simp only [translate, map_smul, LinearMap.smul_apply, smul_eq_mul, hl, hw,
    lorentzProd_horizontalVector, real_inner_self_eq_norm_sq]
  rw [hyperboloid_eq_horiz, hyperboloid_eq_horiz, norm_sq_eq_horiz, norm_sq_eq_horiz]
  simp only [horiz_similarity, height_similarity, one_mul, one_smul,
    LinearIsometryEquiv.coe_refl, id_eq]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, horizontalVector, infinityVector,
      smul_eq_mul, norm_add_sq_real]
    field_simp
    ring
  · ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, horizontalVector, infinityVector,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, joinCoord_last, smul_eq_mul,
        PiLp.single_apply, if_true, norm_add_sq_real]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, horizontalVector, infinityVector,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, joinCoord_castSucc, smul_eq_mul,
        PiLp.single_apply, Fin.castSucc_ne_last, if_false, mul_zero, sub_zero]
      field_simp

/-- A horizontal translation in a chart is a translation at the vector of the chart. -/
theorem isTranslation_cuspVector {a g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d} {c : ℝ} (hc : 0 < c)
    {v : EuclideanSpace ℝ (Fin d)}
    (h : ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x)) :
    IsTranslation (cuspVector a c) (linearRep a⁻¹ (c⁻¹ • horizontalVector v)) g := by
  refine isTranslation_of_forall_hyperboloid fun x => ?_
  have hinj := Function.LeftInverse.injective (linearRep_inv_apply a)
  refine hinj ?_
  rw [linearRep_hyperboloid, h, hyperboloid_similarity_one hc.ne', linearRep_translate,
    cuspVector, linearRep_apply_inv_apply, linearRep_apply_inv_apply, linearRep_hyperboloid]

theorem lorentzProd_translationVector_cuspVector (a : HalfSpaceModel d ≃ᵢ HalfSpaceModel d) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    lorentzProd (linearRep a⁻¹ (c⁻¹ • horizontalVector v)) (cuspVector a c) = 0 := by
  simp [cuspVector, lorentzProd_linearRep, lorentzProd_horizontalVector_infinityVector]

theorem lorentzProd_translationVector (a : HalfSpaceModel d ≃ᵢ HalfSpaceModel d) (c : ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    lorentzProd (linearRep a⁻¹ (c⁻¹ • horizontalVector v))
      (linearRep a⁻¹ (c⁻¹ • horizontalVector w)) = -(⟪v, w⟫ / c ^ 2) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, lorentzProd_linearRep,
    lorentzProd_horizontalVector]
  ring

/-- Independent displacements give independent translation vectors. -/
theorem gram_translationVector_pos (a : HalfSpaceModel d ≃ᵢ HalfSpaceModel d) {c : ℝ} (hc : 0 < c)
    {v w : EuclideanSpace ℝ (Fin d)} (h : LinearIndependent ℝ ![v, w]) :
    0 < gram (linearRep a⁻¹ (c⁻¹ • horizontalVector v))
      (linearRep a⁻¹ (c⁻¹ • horizontalVector w)) := by
  have hv : v ≠ 0 := by simpa using h.ne_zero 0
  have hlt : |⟪v, w⟫| < ‖v‖ * ‖w‖ := by
    refine (abs_real_inner_le_norm v w).lt_of_ne fun he => ?_
    have hw : w ≠ 0 := by simpa using h.ne_zero 1
    have h1 : |⟪v, w⟫| / (‖v‖ * ‖w‖) = 1 := by
      rw [he, div_self (mul_ne_zero (norm_ne_zero_iff.2 hv) (norm_ne_zero_iff.2 hw))]
    obtain ⟨-, r, -, hr⟩ := abs_real_inner_div_norm_mul_norm_eq_one_iff v w |>.1
      (by rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < ‖v‖ * ‖w‖)]; exact h1)
    exact (LinearIndependent.pair_iff' hv).1 h r hr.symm
  have h2 : ⟪v, w⟫ ^ 2 < ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
  simp only [gram, lorentzProd_translationVector, real_inner_self_eq_norm_sq]
  rw [← sub_pos] at h2
  have : 0 < (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫ ^ 2) / c ^ 4 := by positivity
  convert this using 1
  ring

end LowDimensionalTopology
