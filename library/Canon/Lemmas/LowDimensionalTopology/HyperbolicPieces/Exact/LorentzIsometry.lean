/-
Isometries of the half-space from linear maps that keep the Lorentz product and the future.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.LinearRep
import Canon.Lemmas.Hyperbolic.Rigidity.HyperboloidLength

/-!
# Isometries from Lorentz maps

A linear map that keeps the Lorentz product and sends the time vector to one of positive time
carries the hyperboloid to itself, so it is the linear representation of an isometry.  A
certificate with exact matrices defines a representation in this way.

## Main results

* `LowDimensionalTopology.exists_isometry_of_lorentz`.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

variable {d : ℕ}

/-- A vector of the hyperboloid with positive time is a lift. -/
theorem eq_lift_of_lorentzProd_eq_one {z : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (h : lorentzProd z z = 1) (h0 : 0 < z.1) :
    z = lift z.2 := by
  refine Prod.ext ?_ rfl
  rw [lorentzProd_apply, real_inner_self_eq_norm_sq] at h
  refine (sq_eq_sq₀ h0.le (time_pos _).le).1 ?_
  rw [time_sq]
  linarith

/-- A unit vector with positive product against a future unit vector is future. -/
theorem pos_of_lorentzProd_pos {z w : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (hz : lorentzProd z z = 1) (hw : lorentzProd w w = 1)
    (hw0 : 0 < w.1) (h : 0 < lorentzProd z w) : 0 < z.1 := by
  rw [lorentzProd_apply, real_inner_self_eq_norm_sq] at hz hw
  rw [lorentzProd_apply] at h
  by_contra hneg
  push Not at hneg
  have h1 : ‖z.2‖ ≤ -z.1 :=
    (abs_le_of_sq_le_sq' (by nlinarith) (neg_nonneg.2 hneg)).2
  have h2 : ‖w.2‖ ≤ w.1 := (abs_le_of_sq_le_sq' (by nlinarith) hw0.le).2
  have h3 := mul_le_mul h1 h2 (norm_nonneg _) (neg_nonneg.2 hneg)
  linarith [(abs_le.1 (abs_real_inner_le_norm z.2 w.2)).1]

/-- **A Lorentz map that keeps the future is the representation of an isometry.** -/
theorem exists_isometry_of_lorentz (T : (ℝ × EuclideanSpace ℝ (Fin (d + 1))) →L[ℝ] (ℝ ×
    EuclideanSpace ℝ (Fin (d + 1))))
    (hT : ∀ z w, lorentzProd (T z) (T w) = lorentzProd z w) (hfut : 0 < (T (1, 0)).1) :
    ∃ g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d, linearRep g = T := by
  have he : lorentzProd ((1, 0) : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) (1, 0) = 1 := by simp
      [lorentzProd_apply]
  have hpt : ∀ z : (ℝ × EuclideanSpace ℝ (Fin (d + 1))), lorentzProd z z = 1 → 0 < z.1 → ∃ x :
      HalfSpaceModel d, hyperboloid x = z := by
    intro z hz h0
    obtain ⟨x, hx⟩ := isModel_coord.surjective z.2
    exact ⟨x, by rw [hyperboloid, hx, ← eq_lift_of_lorentzProd_eq_one hz h0]⟩
  have hhyp : ∀ x : HalfSpaceModel d, lorentzProd (hyperboloid x) (hyperboloid x) = 1 := fun x => by
    rw [lorentzProd_hyperboloid, dist_self, cosh_zero]
  have hpos : ∀ x : HalfSpaceModel d, 0 < lorentzProd (hyperboloid x)
      ((1, 0) : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) := fun x => by
    simpa [lorentzProd_apply, hyperboloid, lift] using time_pos (coord x)
  have himg : ∀ x : HalfSpaceModel d, ∃ y : HalfSpaceModel d, hyperboloid y = T (hyperboloid x) :=
      fun x =>
    hpt _ (by rw [hT, hhyp]) (pos_of_lorentzProd_pos (by rw [hT, hhyp]) (by rw [hT, he]) hfut
      (by rw [hT]; exact hpos x))
  choose f hf using himg
  have hcosh : ∀ x y, cosh (dist (f x) (f y)) = cosh (dist x y) := fun x y => by
    rw [← lorentzProd_hyperboloid, hf, hf, hT, lorentzProd_hyperboloid]
  have hiso : Isometry f := Isometry.of_dist_eq fun x y => by
    refine le_antisymm ?_ ?_
    · simpa [cosh_le_cosh, abs_of_nonneg dist_nonneg] using (hcosh x y).le
    · simpa [cosh_le_cosh, abs_of_nonneg dist_nonneg] using (hcosh x y).ge
  have hinj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun z hz =>
    (isModel_coord (n := d)).eq_zero_of_forall_lorentzProd_lift isOpen_univ
      ⟨mk' 0 1 one_pos, trivial⟩ fun u _ => by
        rw [← hT, hz, map_zero, LinearMap.zero_apply]
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective (f := T.toLinearMap) hinj (hyperboloid y)
    have hz : T z = hyperboloid y := hz
    have h1 : lorentzProd z z = 1 := by rw [← hT, hz, hhyp]
    obtain ⟨z₀, hz₀⟩ := LinearMap.surjective_of_injective (f := T.toLinearMap) hinj
      ((1, 0) : (ℝ × EuclideanSpace ℝ (Fin (d + 1))))
    have hz₀ : T z₀ = (1, 0) := hz₀
    have h0 : 0 < lorentzProd z₀ ((1, 0) : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) := by
      rw [← hT, hz₀, lorentzProd_apply]
      simpa using hfut
    have hz01 : lorentzProd z₀ z₀ = 1 := by rw [← hT, hz₀, he]
    obtain ⟨x, hx⟩ := hpt z h1 (pos_of_lorentzProd_pos h1 hz01
      (by simpa [lorentzProd_apply] using h0) (by rw [← hT, hz, hz₀]; exact hpos y))
    exact ⟨x, isModel_coord.injective (congrArg Prod.snd (show hyperboloid (f x) = hyperboloid y by
      rw [hf, hx, hz]))⟩
  exact ⟨⟨Equiv.ofBijective f ⟨hiso.injective, hsurj⟩, hiso⟩,
    linearMap_eq_of_apply_hyperboloid fun x => by rw [linearRep_hyperboloid, ← hf]; rfl⟩

end LowDimensionalTopology
