/-
An annulus of the torus as a framed link of the torus, and its class in the skein algebra.
-/
import Canon.Lemmas.Skein.TorusAnnulusBand
import Canon.Lemmas.Skein.TorusLinkClass

/-!
# An annulus of the torus

The annulus of the points `(w, exp (i θ))`, `-1 ≤ θ ≤ 1`, of the torus `S¹ × S¹` is a
neighbourhood of the curve of slope `(1, 0)`.  It is a framed link of the torus, a surface; at
the height `0` of the thickened torus it is a framed link whose class in the skein algebra of the
torus is the threaded element `(1, 0)_T`.

## Main results

* `Skein.mk_torus_annulus_prod_zero`: its flat copy at the height `0` has the class `(1, 0)_T`.
-/

open Set Function Real
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The annulus of the points `(w, exp (i θ))`, `-1 ≤ θ ≤ 1`, of the level torus of height `0`
has the class `(1, 0)_T` in the skein algebra of the torus. -/
theorem mk_torus_annulus_prod_zero
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : (L : Set ((Circle × Circle) × ℝ)) =
      (range fun x : Circle × Icc (-1 : ℝ) 1 => (x.1, Circle.exp x.2)) ×ˢ {(0 : ℝ)}) :
    SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
      torusThreaded R A (1, 0) := by
  have hc : IsCoprime (1 : ℤ) 0 := isCoprime_one_left
  rw [← mk_ofSet_torusCurve_prod_Icc R A hc (by norm_num : (-1 : ℝ) < 1)]
  refine SkeinModule.mk_eq_of_isotopic _ R A (isotopicB_torusCurve_prod_Icc_level
    (p := 1) (q := 0) (r := 0) (s := 1) (by norm_num)
    (coe_ofSet_torusCurve_prod_Icc hc (by norm_num)) ?_).symm
  rw [hL]
  congr 2
  funext x
  simp

end Skein
