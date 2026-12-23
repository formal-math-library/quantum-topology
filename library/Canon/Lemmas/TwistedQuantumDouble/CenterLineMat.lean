/-
The matrices at lines of central objects of Vec_G^ω multiply with the scalars of D^ω G.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.CenterLines
import Canon.Lemmas.TwistedQuantumDouble.Cocycle

/-!
# Matrices at lines and the scalars of the twisted quantum double

For a normalized 3-cocycle `ω` the matrices `M g` of the half-braiding of a central object of
`Vec_G^ω` at the lines of degrees `g` vanish at `(i, j)` unless `deg i * g = g * deg j`, are the
identity at `g = 1`, and satisfy `(M g * M h) i j = θ_{deg i}(g, h) * M (g * h) i j` for the
scalar `θ` of the product of `D^ω G` (`TwistedQuantumDouble.centerLineMat_mul_centerLineMat`).
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology
open TensorCat TensorCat.VecG TensorCat.DrinfeldCenter

namespace TwistedQuantumDouble

variable {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- A 3-cocycle as a function of a triple. -/
abbrev tripleFun : G × G × G → kˣ :=
  fun p => ω.1 p.1 p.2.1 p.2.2

variable {ω} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- The matrix of a central object at the line of degree `g` vanishes between degrees that `g`
does not conjugate into one another. -/
theorem centerLineMat_eq_zero (X : DrinfeldCenter (VecG k ω)) {g : G} {i j : centerι X}
    (h : centerDeg X i * g ≠ g * centerDeg X j) : centerLineMat X g i j = 0 :=
  mat_eq_zero (halfBraiding X (single k ω g)).hom (i := (i, PUnit.unit)) (j := (PUnit.unit, j)) h

/-- The hexagon at two lines. -/
theorem centerLineMat_mul_apply (X : DrinfeldCenter (VecG k ω)) (g h : G) (i j : centerι X) :
    centerLineMat X (g * h) i j =
      ∑ a, ((ω.1 (centerDeg X i) g h)⁻¹ * ω.1 g (centerDeg X a) h *
          (ω.1 g h (centerDeg X j))⁻¹ : kˣ) * (centerLineMat X g i a * centerLineMat X h a j) := by
  classical
  have e := congrArg (fun f => mat f (i, (PUnit.unit, PUnit.unit))
    ((PUnit.unit, PUnit.unit), j)) (halfBraiding_tensor X (single k ω g) (single k ω h))
  have hl := mat_halfBraiding X (single k ω g ⊗ single k ω h) i (PUnit.unit, PUnit.unit)
    (PUnit.unit, PUnit.unit) j
  simp only [if_true] at hl
  refine (hl.symm.trans e).trans ?_
  refine (mat_associator_inv_comp _ _ _ _ _ _).trans ?_
  refine (congrArg (_ * ·) (mat_comp_tensor₃_apply (single k ω g)
    ((forget (VecG k ω)).obj X) (single k ω h) _ _ _ _)).trans ?_
  simp only [Fintype.sum_unique, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (congrArg (_ * ·) (congrArg (_ * ·) (mat_associator_hom_comp _ _ _ _ _ _))).trans ?_
  refine (congrArg (_ * ·) (congrArg (_ * ·) (congrArg (_ * ·)
    (mat_comp_associator_inv _ _ _ _ _ _)))).trans ?_
  refine (congrArg (_ * ·) (congrArg₂ (· * ·)
    (mat_whiskerRight_single (halfBraiding X (single k ω g)).hom h (i, PUnit.unit)
      (PUnit.unit, a) _ _)
    (congrArg (_ * ·) (congrArg (· * _)
      (mat_single_whiskerLeft g (halfBraiding X (single k ω h)).hom _ _ (a, PUnit.unit)
        (PUnit.unit, j)))))).trans ?_
  change ((((ω.1 (centerDeg X i) g h)⁻¹ : kˣ) : k)) * (centerLineMat X g i a *
    ((ω.1 g (centerDeg X a) h : k) * (centerLineMat X h a j *
      (((ω.1 g h (centerDeg X j))⁻¹ : kˣ) : k)))) = _
  push_cast
  ring

/-- The matrices at lines multiply with the scalar of the product of `D^ω G`. -/
theorem centerLineMat_mul_centerLineMat (X : DrinfeldCenter (VecG k ω)) (g h : G)
    (i j : centerι X) :
    (centerLineMat X g * centerLineMat X h) i j =
      (theta (tripleFun ω) (centerDeg X i) g h : k) * centerLineMat X (g * h) i j := by
  rw [centerLineMat_mul_apply, Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hg : centerDeg X i * g = g * centerDeg X a
  swap
  · simp [centerLineMat_eq_zero X hg]
  by_cases hh : centerDeg X a * h = h * centerDeg X j
  swap
  · simp [centerLineMat_eq_zero X hh]
  have ha : g⁻¹ * centerDeg X i * g = centerDeg X a := by rw [mul_assoc, hg]; group
  have hj : (g * h)⁻¹ * centerDeg X i * (g * h) = centerDeg X j := by
    rw [show (g * h)⁻¹ * centerDeg X i * (g * h) = h⁻¹ * (g⁻¹ * centerDeg X i * g) * h by group,
      ha, mul_assoc, hh]
    group
  rw [← mul_assoc, ← Units.val_mul]
  refine (one_mul _).symm.trans (congrArg (· * _) ?_)
  rw [← Units.val_one]
  refine congrArg Units.val ?_
  simp only [theta, tripleFun, ha, hj]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

include hω

/-- The normalisation scalar of a normalized cocycle is trivial. -/
theorem lineNorm_eq_one (g : G) : lineNorm ω g = 1 := by
  exact (congrArg₂ (· * ·) (hω.2 1 g) (hω.2 g 1)).trans (one_mul 1)

/-- The matrix at the unit line is the identity. -/
theorem centerLineMat_one_eq_one (X : DrinfeldCenter (VecG k ω)) :
    centerLineMat X 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [centerLineMat_one_apply, lineNorm_eq_one hω, Units.val_one, Matrix.one_apply]

/-- The matrices at lines of the unit are the identity. -/
theorem centerLineMat_tensorUnit (g : G)
    (i j : centerι (𝟙_ (DrinfeldCenter (VecG k ω)))) :
    centerLineMat (𝟙_ (DrinfeldCenter (VecG k ω))) g i j = 1 := by
  refine (congrArg (fun f => mat f (i, PUnit.unit) (PUnit.unit, j))
    (congrArg Iso.hom (halfBraiding_unit (C := VecG k ω) (single k ω g)))).trans ?_
  refine (mat_leftUnitor_hom_comp (single k ω g) _ _ _).trans ?_
  refine (congrArg (_ * ·) ((mat_rightUnitor_inv (single k ω g) _ _).trans (if_pos rfl))).trans ?_
  rw [← Units.val_mul, ← mul_inv]
  exact (congrArg (fun u : kˣ => ((u⁻¹ : kˣ) : k)) (lineNorm_eq_one hω g)).trans (by simp)

end TwistedQuantumDouble
