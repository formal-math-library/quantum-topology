/-
The skein algebra of a surface over formal power series at the parameter `-exp (i ħ / 4)`: the
classical limit, and the torus.
-/
import Canon.Lemmas.Skein.AlgebraCoeffChange
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.FormalParameterConj
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TorusPowerBasis
import Canon.Lemmas.Skein.TorusThreaded

/-!
# Skein modules over formal power series at the parameter `-exp (i ħ / 4)`

The constant term `ℂ[[ħ]] → ℂ` sends the formal Kauffman parameter `A = -exp (i ħ / 4)` to
`-1`, so the change of coefficients along it maps the skein module over `ℂ[[ħ]]` at `A` to the
skein module over `ℂ` at `-1`, the classical limit `ħ = 0`.  Followed by the augmentation at
`-1`, which sends a framed link with `k` components to `(-2) ^ k`, it shows that a multiple
`c • [L]` of the class of a framed link of a Hausdorff manifold vanishes only if `c` has
constant term zero.

In the skein algebra of the torus at `A` the classes of the curves of slopes `(1, 0)` and
`(0, 1)` do not commute.

## Main definitions and statements

* `Skein.FormalSkein.classicalLimit`: the change of coefficients along the constant term.
* `Skein.FormalSkein.constantCoeff_eq_zero_of_smul_mk_eq_zero`.
* `Skein.FormalSkein.curveClass_torus_mul`, `Skein.FormalSkein.curveClass_torus_mul_swap`,
  `Skein.FormalSkein.curveClass_torus_mul_ne`: two classes of the torus that do not commute.
-/

open scoped Manifold ContDiff
open PowerSeries

noncomputable section

namespace Skein.FormalSkein

section ClassicalLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- The constant term of the formal Kauffman parameter is the unit `-1` of the complex
numbers. -/
theorem constantCoeff_formalParameter_eq :
    (constantCoeff : PowerSeries ℂ →+* ℂ) (formalParameter : PowerSeries ℂ) = ((-1 : ℂˣ) : ℂ) := by
  rw [FormalConj.constantCoeff_formalParameter, Units.val_neg, Units.val_one]

/-- The classical limit `ħ = 0` of the skein module over `ℂ[[ħ]]` at the parameter
`-exp (i ħ / 4)`: the map to the skein module over `ℂ` at `-1`, semilinear along the constant
term, which keeps the framed links. -/
def classicalLimit : SkeinModule o (PowerSeries ℂ) formalParameter →ₛₗ[
    (constantCoeff : PowerSeries ℂ →+* ℂ)] SkeinModule o ℂ (-1) :=
  SkeinModule.coeffChange (A := formalParameter) (A' := (-1 : ℂˣ)) o
    (constantCoeff : PowerSeries ℂ →+* ℂ) constantCoeff_formalParameter_eq

/-- The classical limit sends the class of a framed link to the class of the same framed link. -/
theorem classicalLimit_mk (L : FramedLink I M) :
    classicalLimit o (SkeinModule.mk o (PowerSeries ℂ) formalParameter L) =
      SkeinModule.mk o ℂ (-1) L :=
  SkeinModule.coeffChange_mk (A := formalParameter) (A' := (-1 : ℂˣ)) o
    (constantCoeff : PowerSeries ℂ →+* ℂ) constantCoeff_formalParameter_eq L

/-- In the skein module of a Hausdorff manifold over `ℂ[[ħ]]` at the parameter
`-exp (i ħ / 4)`, a multiple `c • [L]` of the class of a framed link vanishes only if the
constant term of `c` is zero. -/
theorem constantCoeff_eq_zero_of_smul_mk_eq_zero [T2Space M] {c : PowerSeries ℂ}
    {L : FramedLink I M}
    (h : c • SkeinModule.mk o (PowerSeries ℂ) formalParameter L = 0) : constantCoeff c = 0 := by
  have hA : (((-1 : ℂˣ) : ℂ)) ^ 3 = -1 := by
    rw [Units.val_neg, Units.val_one]
    norm_num
  have h1 := congrArg (fun x => SkeinModule.augmentation o ℂ (-1) hA (classicalLimit o x)) h
  simp only [map_smulₛₗ, classicalLimit_mk, SkeinModule.augmentation_mk, map_zero,
    smul_eq_mul, RingHom.id_apply] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact h2
  · exfalso
    refine pow_ne_zero _ ?_ h2
    rw [inv_neg_one, Units.val_neg, Units.val_one]
    norm_num

end ClassicalLimit

section Torus

open Surface

/-- In the skein algebra of the torus over `ℂ[[ħ]]` at the parameter `A = -exp (i ħ / 4)`, the
class of the curve of slope `(1, 0)` times the class of the curve of slope `(0, 1)` is
`A [(1, 1)] + A⁻¹ [(1, -1)]`. -/
theorem curveClass_torus_mul :
    curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 0) *
        curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 0 1) =
      (formalParameter : PowerSeries ℂ) •
          curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 1) +
        ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
          curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 (-1)) := by
  have h := curveClass_torusCurve_mul_of_det_eq_one (PowerSeries ℂ) formalParameter
    (p := 1) (q := 0) (r := 0) (s := 1) (by norm_num)
  norm_num at h
  exact h

/-- In the skein algebra of the torus over `ℂ[[ħ]]` at the parameter `A = -exp (i ħ / 4)`, the
class of the curve of slope `(0, 1)` times the class of the curve of slope `(1, 0)` is
`A [(1, -1)] + A⁻¹ [(1, 1)]`. -/
theorem curveClass_torus_mul_swap :
    curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 0 1) *
        curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 0) =
      (formalParameter : PowerSeries ℂ) •
          curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 (-1)) +
        ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
          curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 1) := by
  have h := curveClass_torusCurve_mul_of_det_eq_one (PowerSeries ℂ) formalParameter
    (p := 0) (q := 1) (r := -1) (s := 0) (by norm_num)
  have e1 : torusCurve (-1) 0 = torusCurve 1 0 := by
    have := torusCurve_neg_neg 1 0
    rwa [neg_zero] at this
  have e2 : torusCurve (-1) 1 = torusCurve 1 (-1) := by
    have := torusCurve_neg_neg 1 (-1)
    rwa [neg_neg] at this
  norm_num at h
  rw [e1, e2] at h
  exact h

/-- The formal Kauffman parameter is not its own inverse. -/
theorem formalParameter_sub_inv_ne_zero :
    (formalParameter : PowerSeries ℂ) - ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ≠
      0 := by
  intro h
  refine FormalConj.formalParameter_pow_ne_one 2 (by norm_num) ?_
  have h1 : (formalParameter : PowerSeries ℂ) =
      ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := sub_eq_zero.1 h
  rw [pow_two]
  nth_rewrite 2 [h1]
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- **The skein algebra of the torus over `ℂ[[ħ]]` at the parameter `-exp (i ħ / 4)` is not
commutative**: the classes of the curves of slopes `(1, 0)` and `(0, 1)` do not commute. -/
theorem curveClass_torus_mul_ne :
    curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 0) *
        curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 0 1) ≠
      curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 0 1) *
        curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 0) := by
  intro h
  rw [curveClass_torus_mul, curveClass_torus_mul_swap] at h
  have hli := linearIndependent_one_pow_curveClass_torusCurve (PowerSeries ℂ) formalParameter
  let i : Option ({u : ℤ × ℤ // TorusProductToSum.IsRep u ∧ IsCoprime u.1 u.2} × ℕ) :=
    some (⟨(1, 1), Or.inl (by norm_num), isCoprime_one_left⟩, 0)
  let j : Option ({u : ℤ × ℤ // TorusProductToSum.IsRep u ∧ IsCoprime u.1 u.2} × ℕ) :=
    some (⟨(1, -1), Or.inl (by norm_num), isCoprime_one_left⟩, 0)
  have hij : i ≠ j := by
    intro e
    have := congrArg (fun w => w.map fun v => v.1.1.2) e
    simp [i, j] at this
  have h2 : LinearIndependent (PowerSeries ℂ)
      ![curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 1),
        curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 (-1))] := by
    have h3 := hli.comp ![i, j] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd hab hij | exact absurd hab.symm hij)
    convert h3 using 1
    · ext k
      fin_cases k <;> simp [i, j]
    · rfl
  have h4 : ((formalParameter : PowerSeries ℂ) -
        ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) •
        curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 1) +
      (((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) -
        (formalParameter : PowerSeries ℂ)) •
        curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 (-1)) = 0 := by
    rw [sub_smul, sub_smul, ← sub_eq_zero.2 h]
    abel
  exact formalParameter_sub_inv_ne_zero (LinearIndependent.pair_iff.1 h2 _ _ h4).1

end Torus

end Skein.FormalSkein
