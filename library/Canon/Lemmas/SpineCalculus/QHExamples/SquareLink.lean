/-
The square of the doubled tetrahedron is a great circle up to a homeomorphism.
-/
import Canon.Lemmas.SpineCalculus.DoubledSphere
import Canon.Lemmas.SpineCalculus.TameKnot
import Canon.Lemmas.SpineCalculus.TameLinkImage
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Stereographic

/-!
# The square as the round unknot

A piecewise linear homeomorphism of the 3-sphere carries the square of edges of the doubled
tetrahedron onto the great circle of the first two coordinates, which is the round unknot.  In
particular the square is a tame link.

## Main results

* `SpineCalculus.image_link_squareHomeomorph`: the image of the square.
* `SpineCalculus.isTameLink_link`: the square is a tame link.
-/

noncomputable section

open Set Metric TuraevViro QuantumHyperbolic
open scoped Manifold Classical

namespace SpineCalculus

open DoubledSphere

/-- The piecewise linear map of `ℝ⁴` which straightens the square: in barycentric coordinates
`(x₀ - x₂, x₁ - x₃, min (x₀, x₂) - min (x₁, x₃), ± least x)`. -/
def squareMap (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-v 1, v 0 - v 2, min 0 (v 1) - min (v 0) (v 2), v 3]

/-- The inverse of `squareMap`. -/
def squareInverse (w : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[min 0 (-(w 0)) - w 2 + max (w 1) 0, -(w 0), min 0 (-(w 0)) - w 2 + max (-(w 1)) 0, w 3]

/-- `squareInverse` is a left inverse of `squareMap`. -/
theorem squareInverse_squareMap (v : EuclideanSpace ℝ (Fin 4)) :
    squareInverse (squareMap v) = v := by
  ext i
  fin_cases i <;> simp [squareMap, squareInverse] <;>
    rcases le_total (v 0) (v 2) with h | h <;> simp [h]

/-- `squareInverse` is a right inverse of `squareMap`. -/
theorem squareMap_squareInverse (w : EuclideanSpace ℝ (Fin 4)) :
    squareMap (squareInverse w) = w := by
  ext i
  fin_cases i <;> simp [squareMap, squareInverse]
  all_goals rcases le_total (w 1) 0 with h | h <;> simp [h]

/-- `squareMap` commutes with non-negative scalars. -/
theorem squareMap_smul {k : ℝ} (hk : 0 ≤ k) (v : EuclideanSpace ℝ (Fin 4)) :
    squareMap (k • v) = k • squareMap v := by
  ext i
  fin_cases i <;> simp [squareMap, mul_sub, mul_min_of_nonneg _ _ hk]

/-- `squareInverse` commutes with non-negative scalars. -/
theorem squareInverse_smul {k : ℝ} (hk : 0 ≤ k) (w : EuclideanSpace ℝ (Fin 4)) :
    squareInverse (k • w) = k • squareInverse w := by
  ext i
  fin_cases i <;>
    simp [squareInverse, mul_add, mul_sub, mul_min_of_nonneg _ _ hk, mul_max_of_nonneg _ _ hk]

/-- `squareMap` is continuous. -/
theorem continuous_squareMap : Continuous squareMap := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- `squareInverse` is continuous. -/
theorem continuous_squareInverse : Continuous squareInverse := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- A map of `ℝ⁴` that vanishes only at `0`, followed by the radial projection, as a map of the
sphere. -/
def radialMap (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hF : ∀ v, F v = 0 → v = 0) (p : S3) : S3 :=
  ⟨‖F p.1‖⁻¹ • F p.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 fun h => ne_zero_of_mem_unit_sphere p (hF _ h))⟩

/-- A continuous map gives a continuous radial map. -/
theorem continuous_radialMap {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hF : ∀ v, F v = 0 → v = 0) (hc : Continuous F) : Continuous (radialMap F hF) :=
  Continuous.subtype_mk (((hc.comp continuous_subtype_val).norm.inv₀ fun p =>
    norm_ne_zero_iff.2 fun h => ne_zero_of_mem_unit_sphere p (hF _ h)).smul
      (hc.comp continuous_subtype_val)) _

/-- A homogeneous left inverse gives a left inverse of the radial map. -/
theorem radialMap_radialMap {F G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hF : ∀ v, F v = 0 → v = 0) (hG : ∀ v, G v = 0 → v = 0) (hGF : ∀ v, G (F v) = v)
    (hs : ∀ {k : ℝ}, 0 ≤ k → ∀ v, G (k • v) = k • G v) (p : S3) :
    radialMap G hG (radialMap F hF p) = p := by
  have hn : ‖F p.1‖ ≠ 0 :=
    norm_ne_zero_iff.2 fun h => ne_zero_of_mem_unit_sphere p (hF _ h)
  refine Subtype.ext ?_
  simp only [radialMap]
  rw [hs (inv_nonneg.2 (norm_nonneg _)), hGF, norm_smul, norm_inv, norm_norm,
    mem_sphere_zero_iff_norm.1 p.2, mul_one, inv_inv, smul_inv_smul₀ hn]

/-- `squareMap` vanishes only at `0`. -/
theorem eq_zero_of_squareMap {v : EuclideanSpace ℝ (Fin 4)} (h : squareMap v = 0) : v = 0 := by
  rw [← squareInverse_squareMap v, h]
  ext i
  fin_cases i <;> simp [squareInverse]

/-- `squareInverse` vanishes only at `0`. -/
theorem eq_zero_of_squareInverse {w : EuclideanSpace ℝ (Fin 4)} (h : squareInverse w = 0) :
    w = 0 := by
  rw [← squareMap_squareInverse w, h]
  ext i
  fin_cases i <;> simp [squareMap]

/-- The homeomorphism of the 3-sphere which carries the square to a great circle. -/
def squareHomeomorph : S3 ≃ₜ S3 where
  toFun := radialMap squareMap fun _ => eq_zero_of_squareMap
  invFun := radialMap squareInverse fun _ => eq_zero_of_squareInverse
  left_inv := radialMap_radialMap _ _ squareInverse_squareMap squareInverse_smul
  right_inv := radialMap_radialMap _ _ squareMap_squareInverse squareMap_smul
  continuous_toFun := continuous_radialMap _ continuous_squareMap
  continuous_invFun := continuous_radialMap _ continuous_squareInverse

/-- A point of the doubled tetrahedron goes to the great circle exactly when it lies on the
square. -/
theorem squareHomeomorph_toSphere_mem_iff (t : Bool) (x : stdSimplex ℝ (Fin 4)) :
    ((squareHomeomorph (toSphere t x)).1 2 = 0 ∧ (squareHomeomorph (toSphere t x)).1 3 = 0) ↔
      (x.1 0 = 0 ∨ x.1 2 = 0) ∧ (x.1 1 = 0 ∨ x.1 3 = 0) := by
  set v := vec t x.1 with hv
  have hn : 0 < ‖v‖ := norm_pos_iff.2 (vec_ne_zero t x.2)
  have hFv : squareMap v ≠ 0 := fun h => vec_ne_zero t x.2 (eq_zero_of_squareMap h)
  have hk : ‖squareMap (‖v‖⁻¹ • v)‖⁻¹ * ‖v‖⁻¹ ≠ 0 := by
    rw [squareMap_smul (inv_nonneg.2 hn.le), norm_smul]
    simp [hn.ne', hFv]
  have hval : (squareHomeomorph (toSphere t x)).1 =
      (‖squareMap (‖v‖⁻¹ • v)‖⁻¹ * ‖v‖⁻¹) • squareMap v := by
    rw [mul_smul, ← squareMap_smul (inv_nonneg.2 hn.le)]
    rfl
  have hA : min 0 (x.1 2 - x.1 0) = min (x.1 0) (x.1 2) - x.1 0 := by
    rcases le_total (x.1 0) (x.1 2) with h | h <;> simp [h]
  have hB : min (x.1 1 - x.1 0) (x.1 3 - x.1 0) = min (x.1 1) (x.1 3) - x.1 0 :=
    min_sub_sub_right (x.1 1) (x.1 3) (x.1 0)
  have hl : least x.1 = min (min (x.1 0) (x.1 2)) (min (x.1 1) (x.1 3)) :=
    min_min_min_comm (x.1 0) (x.1 1) (x.1 2) (x.1 3)
  have h2 : squareMap v 2 = min (x.1 0) (x.1 2) - min (x.1 1) (x.1 3) := by
    simp [squareMap, hv, vec, hA, hB]
  have h3 : squareMap v 3 = DoubledSphere.sign t * least x.1 := by simp [squareMap, hv, vec]
  have hs : DoubledSphere.sign t ≠ 0 := by cases t <;> simp [DoubledSphere.sign]
  have hmin : ∀ a b : Fin 4, min (x.1 a) (x.1 b) = 0 ↔ x.1 a = 0 ∨ x.1 b = 0 := fun a b =>
    ⟨fun h => (min_choice (x.1 a) (x.1 b)).imp (fun e => e.symm.trans h) fun e => e.symm.trans h,
      fun h => le_antisymm (h.elim (fun e => (min_le_left _ _).trans e.le)
        fun e => (min_le_right _ _).trans e.le) (le_min (x.2.1 a) (x.2.1 b))⟩
  rw [hval, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, h2, h3, hl]
  simp only [mul_eq_zero, hk, hs, false_or, sub_eq_zero, ← hmin]
  constructor
  · rintro ⟨h, h'⟩
    rw [h, min_self] at h'
    exact ⟨h.trans h', h'⟩
  · rintro ⟨h, h'⟩
    rw [h, h', min_self]
    exact ⟨rfl, rfl⟩

/-- The square goes onto the great circle. -/
theorem image_link_squareHomeomorph :
    squareHomeomorph '' link = {w : S3 | w.1 2 = 0 ∧ w.1 3 = 0} := by
  have hsides : ∀ (a b : Fin 4) (hab : ({a, b} : Finset (Fin 4)).card = 2),
      DoubledSphere.charge false ⟨{a, b}, hab⟩ = 0 →
        ((0 ≠ a ∧ 0 ≠ b) ∨ (2 ≠ a ∧ 2 ≠ b)) ∧ ((1 ≠ a ∧ 1 ≠ b) ∨ (3 ≠ a ∧ 3 ≠ b)) := by decide
  refine subset_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨_, ⟨t, a, b, hab, hH, s, rfl⟩, rfl⟩
    obtain ⟨h0, h1⟩ := hsides a b hab ((edge_mem_square_iff t _).1 hH)
    refine (squareHomeomorph_toSphere_mem_iff t _).2 ⟨?_, ?_⟩
    · exact h0.imp (fun h => by simp [h.1, h.2]) fun h => by simp [h.1, h.2]
    · exact h1.imp (fun h => by simp [h.1, h.2]) fun h => by simp [h.1, h.2]
  · obtain ⟨t, x, hx⟩ := surjective_toSphere (squareHomeomorph.symm w)
    refine ⟨squareHomeomorph.symm w, ?_, squareHomeomorph.apply_symm_apply w⟩
    have hw' : (squareHomeomorph (toSphere t x)).1 2 = 0 ∧
        (squareHomeomorph (toSphere t x)).1 3 = 0 := by
      rw [hx, squareHomeomorph.apply_symm_apply]
      exact hw
    have side : ∀ (a b : Fin 4), a ≠ b → (∀ c, c ≠ a → c ≠ b → x.1 c = 0) →
        ∀ hab : ({a, b} : Finset (Fin 4)).card = 2,
          DoubledSphere.charge false ⟨{a, b}, hab⟩ = 0 → squareHomeomorph.symm w ∈ link := by
      intro a b hne h0 hab hc
      refine ⟨t, a, b, hab, (edge_mem_square_iff t _).2 hc, ⟨x.1 b,
        x.2.1 b, (Finset.single_le_sum (fun i _ => x.2.1 i) (Finset.mem_univ b)).trans x.2.2.le⟩,
        ?_⟩
      have hsum : x.1 a + x.1 b = 1 := by
        rw [← x.2.2, ← Finset.sum_pair hne]
        exact Finset.sum_subset (Finset.subset_univ _) fun c _ hc => h0 c
          (fun e => hc (by simp [e])) fun e => hc (by simp [e])
      rw [← hx]
      refine congrArg (toSphere t) (Subtype.ext (funext fun c => ?_))
      show (1 - x.1 b) * (Pi.single a 1 : Fin 4 → ℝ) c +
        x.1 b * (Pi.single b 1 : Fin 4 → ℝ) c = x.1 c
      by_cases hca : c = a
      · subst hca
        simp [hne]
        linarith
      by_cases hcb : c = b
      · subst hcb
        simp [hca]
      simp [hca, hcb, h0 c hca hcb]
    obtain ⟨h | h, h' | h'⟩ := (squareHomeomorph_toSphere_mem_iff t x).1 hw'
    · exact side 2 3 (by decide) (fun c _ _ => by fin_cases c <;> simp_all) (by decide) (by decide)
    · exact side 2 1 (by decide) (fun c _ _ => by fin_cases c <;> simp_all) (by decide) (by decide)
    · exact side 0 3 (by decide) (fun c _ _ => by fin_cases c <;> simp_all) (by decide) (by decide)
    · exact side 0 1 (by decide) (fun c _ _ => by fin_cases c <;> simp_all) (by decide) (by decide)

/-- The round unknot in the 3-sphere is that great circle. -/
theorem carrier_toSphere_unknot_eq :
    Knot.unknot.toSphere.carrier = {w : S3 | w.1 2 = 0 ∧ w.1 3 = 0} := by
  rw [Knot.Link.carrier_toSphere]
  refine subset_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := Knot.mem_carrier_unknot_iff.1 hp
    have hn : ‖p‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Knot.norm_sq_eq_sum_three, h2]
      linarith
    simp [Knot.stereoInv_of_norm_eq_one hn, h2]
  · obtain ⟨h2, h3⟩ := hw
    have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 := by
      have h := Knot.norm_sq_eq_sum_four w.1
      rw [mem_sphere_zero_iff_norm.1 w.2, h2, h3] at h
      linarith
    refine ⟨!₂[w.1 0, w.1 1, 0], Knot.mem_carrier_unknot_iff.2 (by simp [hsq]), Subtype.ext ?_⟩
    have hn : ‖(!₂[w.1 0, w.1 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Knot.norm_sq_eq_sum_three]
      simpa using hsq
    rw [Knot.stereoInv_of_norm_eq_one hn]
    ext i
    fin_cases i <;> simp [h2, h3]

/-- The square of the doubled tetrahedron is a tame link. -/
theorem isTameLink_link : IsTameLink link := by
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere Knot.unknot.toSphere
  have h := isTameLink_image_homeomorph
    (isTameLink_of_isTube (Manifold3.isTube_tubeSolidTorus T)) squareHomeomorph.symm
  rwa [← show squareHomeomorph '' link = Knot.unknot.toSphere.carrier from
    image_link_squareHomeomorph.trans carrier_toSphere_unknot_eq.symm,
    Homeomorph.image_symm, Homeomorph.preimage_image] at h

end SpineCalculus

end
