/-
The lens space surgeries on torus knots, proved.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.LensSurgery
import Canon.Lemmas.Manifold3.TorusKnotSurgery.OrientedLens
import Canon.Manifold3.TorusKnotSurgery.Statements

/-!
# The lens space surgeries on torus knots

The proof of `Manifold3.torusKnot_surgery_homeomorph_lensSpace`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- The lens space case of Moser's theorem.

Route: the source takes the result from Moser's paper. Here the coefficient is moved to the
untwisted invariant tube (`TorusKnotSurgery.isDehnSurgery_tube_zero`), where it is `± 1 / q`. An
explicit twist map of the 3-sphere presents the lens space as the filling of the exterior along the
shifted meridian (`TorusKnotSurgery.exists_gluing_lensSpace`,
`TorusKnotSurgery.isDehnSurgery_lensSpace`), and a surgery is determined by its slope
(`IsDehnSurgery.nonempty_homeomorph`).

For the orientation the complement of an axis is carried into the oriented surgery by a motion
along the orbits of the circle action (`TorusKnotLens.exists_complementMap`), which shows it as the
surgery of coefficient `p / (q r²)` on the great circle
(`TorusKnotLens.isOrientedDehnSurgery_tube_zero`), an oriented lens space
(`TorusKnotLens.isOrientedLensSpace`).

Departure: Moser fills the Seifert fibration of the exterior, so that the surgery has at most two
exceptional fibres and is a union of two solid tori; of the fibration only the circle action on the
3-sphere is used here, and the twist map takes the place of the two solid tori. -/
theorem torusKnot_surgery_homeomorph_lensSpace_proved (r s : ℤ) (hr : 2 ≤ |r|) (hs : 2 ≤ |s|)
    (hrs : Int.gcd s r = 1) (T : Knot.Tube (Knot.torusKnot s r hrs))
    (hT : T.IsZeroFramed) (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (p q : ℤ) (hpq : IsCoprime p q) (hd : |r * s * q - p| = 1)
    (W : Type*) [TopologicalSpace W] (hW : IsDehnSurgery T ![p] ![q] W) :
    IsCoprime p (q * s ^ 2) ∧ Nonempty (W ≃ₜ LensSpace p.natAbs (q * s ^ 2)) ∧
      ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
        (oW : Manifold.Orientation (𝓡 3) W),
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oW →
          IsOrientedLensSpace p.natAbs (-(p.sign * q * s ^ 2)) oW := by
  have hps : IsCoprime p s := by
    obtain h | h := (abs_eq zero_le_one).1 hd
    · exact ⟨-1, r * q, by linarith⟩
    · exact ⟨1, -(r * q), by linarith⟩
  have hp : p ≠ 0 := by
    rintro rfl
    have h : |r| * |s| * |q| = 1 := by rw [← abs_mul, ← abs_mul, ← sub_zero (r * s * q), hd]
    obtain rfl | hq := eq_or_ne q 0
    · simp at h
    · have : 1 ≤ |q| := Int.one_le_abs hq
      nlinarith [mul_le_mul hr hs (by norm_num) (abs_nonneg r)]
  have hd' : |s * r * q - p| = 1 := by rwa [mul_comm s r]
  exact ⟨hpq.mul_right hps.pow_right,
    TorusKnotSurgery.nonempty_homeomorph_lensSpace hrs hT hT' hd' hp
      (by simpa [funext fun i : Fin 1 => Matrix.cons_val_fin_one p ![] i,
        funext fun i : Fin 1 => Matrix.cons_val_fin_one q ![] i] using hW),
    fun oW hoW => TorusKnotLens.isOrientedLensSpace hrs hT hd hp hoW⟩

end Manifold3
