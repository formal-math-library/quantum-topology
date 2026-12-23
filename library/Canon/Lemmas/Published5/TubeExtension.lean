/-
Tubes of finite radius as open embeddings of the product of the circle and the plane.
-/
import Canon.Knot.Quandle
import Canon.Lemmas.Published5.TubeExterior

/-!
# Extension of a tube to the plane

A tube around a knot is a map on `S¹ × ℂ` that is a homeomorphism from the part `|w| < R` onto an
open set, for some `R > 1`.  A change of the radius turns it into an open embedding of `S¹ × ℂ` with
the same open solid torus `|w| < 1` and the same boundary torus.

## Main definitions and results

* `Published5.IsTube.extension`: the open embedding.
* `Published5.IsTube.isOpenEmbedding_extension`, `Published5.IsTube.extension_coe`,
  `Published5.IsTube.image_extension`: its properties.
* `Published5.IsTube.exteriorHomeomorph`: the exterior does not change.
-/

open Set Topology

noncomputable section

namespace Published5

/-- A homeomorphism of the plane onto the disc of radius `R > 1` that keeps the unit disc and fixes
the unit circle. -/
def shrink (R : ℝ) (w : ℂ) : ℂ := ((R / (‖w‖ + (R - 1)) : ℝ) : ℂ) * w

/-- The inverse of this homeomorphism. -/
def stretch (R : ℝ) (w : ℂ) : ℂ := (((R - 1) / (R - ‖w‖) : ℝ) : ℂ) * w

variable {R : ℝ}

theorem norm_shrink (hR : 1 < R) (w : ℂ) : ‖shrink R w‖ = R / (‖w‖ + (R - 1)) * ‖w‖ := by
  have h := norm_nonneg w
  rw [shrink, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_shrink_lt (hR : 1 < R) (w : ℂ) : ‖shrink R w‖ < R := by
  have h := norm_nonneg w
  rw [norm_shrink hR, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

theorem norm_shrink_lt_one_iff (hR : 1 < R) (w : ℂ) : ‖shrink R w‖ < 1 ↔ ‖w‖ < 1 := by
  have h := norm_nonneg w
  rw [norm_shrink hR, div_mul_eq_mul_div, div_lt_one (by linarith)]
  constructor <;> intro h1 <;> nlinarith

theorem stretch_shrink (hR : 1 < R) (w : ℂ) : stretch R (shrink R w) = w := by
  have h := norm_nonneg w
  have h1 : ‖w‖ + (R - 1) ≠ 0 := by linarith
  have h2 : R ≠ 0 := by linarith
  have h3 : R - 1 ≠ 0 := by linarith
  have h4 : (R - 1) / (R - R / (‖w‖ + (R - 1)) * ‖w‖) * (R / (‖w‖ + (R - 1))) = 1 := by
    have h5 : R - R / (‖w‖ + (R - 1)) * ‖w‖ = R * (R - 1) / (‖w‖ + (R - 1)) := by
      field_simp
      ring
    rw [h5]
    field_simp
  rw [stretch, norm_shrink hR, shrink, ← mul_assoc, ← Complex.ofReal_mul, h4, Complex.ofReal_one,
    one_mul]

theorem shrink_stretch (hR : 1 < R) {w : ℂ} (hw : ‖w‖ < R) : shrink R (stretch R w) = w := by
  have h := norm_nonneg w
  have h1 : R - ‖w‖ ≠ 0 := by linarith
  have h2 : R ≠ 0 := by linarith
  have h3 : R - 1 ≠ 0 := by linarith
  have h0 : ‖stretch R w‖ = (R - 1) / (R - ‖w‖) * ‖w‖ := by
    rw [stretch, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
  have h4 : R / ((R - 1) / (R - ‖w‖) * ‖w‖ + (R - 1)) * ((R - 1) / (R - ‖w‖)) = 1 := by
    have h5 : (R - 1) / (R - ‖w‖) * ‖w‖ + (R - 1) = R * (R - 1) / (R - ‖w‖) := by
      field_simp
      ring
    rw [h5]
    field_simp
  rw [shrink, h0, stretch, ← mul_assoc, ← Complex.ofReal_mul, h4, Complex.ofReal_one, one_mul]

theorem shrink_coe (hR : 1 < R) (w : Circle) : shrink R w = w := by
  rw [shrink, Circle.norm_coe, add_sub_cancel, div_self (by linarith), Complex.ofReal_one, one_mul]

/-- The product of the circle and the plane as the part `|w| < R` of itself. -/
def shrinkHomeomorph (hR : 1 < R) : Circle × ℂ ≃ₜ {p : Circle × ℂ | ‖p.2‖ < R} where
  toFun p := ⟨(p.1, shrink R p.2), norm_shrink_lt hR p.2⟩
  invFun p := (p.1.1, stretch R p.1.2)
  left_inv p := Prod.ext rfl (stretch_shrink hR p.2)
  right_inv p := Subtype.ext (Prod.ext rfl (shrink_stretch hR p.2))
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
    refine (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun p => ?_)).mul
      continuous_snd
    have := norm_nonneg p.2
    linarith
  continuous_invFun := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
    refine (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun p => ?_)).mul
      (by fun_prop)
    exact (sub_pos.2 p.2).ne'

namespace IsTube

variable {M : Type*} [TopologicalSpace M] {e : Circle × ℂ → M}

/-- The tube with its part `|w| < R` stretched over the plane. -/
def extension (e : Circle × ℂ → M) (R : ℝ) (p : Circle × ℂ) : M := e (p.1, shrink R p.2)

variable (he : IsTube e R)
include he

/-- The extension of a tube is an open embedding. -/
theorem isOpenEmbedding_extension : IsOpenEmbedding (extension e R) := by
  have hopen : IsOpen {p : Circle × ℂ | ‖p.2‖ < R} := isOpen_lt (by fun_prop) continuous_const
  have h1 : IsLocalHomeomorph fun p : {p : Circle × ℂ | ‖p.2‖ < R} => e p := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact he.isLocalHomeomorphOn.comp
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1
        hopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      fun p _ => p.2
  exact (h1.isOpenEmbedding_of_injective fun p q h => Subtype.ext (he.injOn p.2 q.2 h)).comp
    (shrinkHomeomorph he.one_lt).isOpenEmbedding

/-- The extension has the same boundary torus. -/
theorem extension_coe (z w : Circle) : extension e R (z, w) = e (z, w) := by
  rw [extension, shrink_coe he.one_lt]

/-- The extension has the same open solid torus. -/
theorem image_extension : extension e R '' {p | ‖p.2‖ < 1} = openTube e := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, (norm_shrink_lt_one_iff he.one_lt p.2).2 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have h1 := shrink_stretch he.one_lt (lt_trans hp he.one_lt)
    refine ⟨(p.1, stretch R p.2), (norm_shrink_lt_one_iff he.one_lt _).1 ?_, ?_⟩
    · rw [h1]
      exact hp
    · rw [extension, h1]

/-- The exterior of the tube is the exterior of its extension. -/
def exteriorHomeomorph : Exterior e ≃ₜ Knot.neighbourhoodExterior (extension e R) :=
  .setCongr (congrArg compl he.image_extension.symm)

theorem coe_exteriorHomeomorph_torus (p : Circle × Circle) :
    (he.exteriorHomeomorph (he.torus p) : M) = extension e R (p.1, p.2) :=
  (he.extension_coe p.1 p.2).symm

end IsTube

end Published5
