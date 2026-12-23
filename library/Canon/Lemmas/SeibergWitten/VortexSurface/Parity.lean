/-
Slow and fast parts of fields near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode

/-!
# Slow and fast parts

Near a holomorphic curve the variations of a connection and a spinor have a slow part, to which the
translations of vortices belong, and a fast part. The values of the linearised equations split in
the same way. The quadratic part of the equations takes two slow parts to a fast value, and a slow
and a fast part to a slow value.

The unit quaternion `m` stands for the tangent planes of the curve: `m * star w = star w * v` for
the normal vectors `w`.

## Main definitions

* `SeibergWitten.VortexSurface.pathQuadratic`: the quadratic part of the equations.
* `SeibergWitten.VortexSurface.slowPart`, `SeibergWitten.VortexSurface.slowValue`: the slow parts.
* `SeibergWitten.VortexSurface.windowMean`, `SeibergWitten.VortexSurface.windowFour`,
  `SeibergWitten.VortexSurface.pathFour`: norms on intervals of unit length, with exponents two and
  four.

## Main result

* `SeibergWitten.VortexSurface.slowValue_pathQuadratic`: the slow part of the quadratic part.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable (v m n : Fin 3 → ℝ) (V W : SpinorPair)

/-- The quadratic part of the Seiberg-Witten equations on the product, for two variations. -/
def pathQuadratic : SpinorPair :=
  WithLp.toLp 2 (-(1 / 4 : ℝ) • (V.snd * imQ n * star W.snd + W.snd * imQ n * star V.snd),
    (1 / 2 : ℝ) • ((V.fst * W.snd + W.fst * V.snd) * imQ n))

/-- The slow part of a variation. -/
def slowPart : SpinorPair := WithLp.toLp 2 (alphaPart m v V.fst, alphaPart v n V.snd)

/-- The slow part of a value of the linearised equations. -/
def slowValue : SpinorPair := WithLp.toLp 2 (betaPart v v V.fst, betaPart m n V.snd)

section Norm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) {E : Type*} [NormedAddCommGroup E]

/-- The norm in mean square of a path of functions on the interval of unit length from `s`. -/
def windowMean (f : ℝ → Y → E) (s : ℝ) : ℝ :=
  √(∫ p in Set.Icc s (s + 1) ×ˢ Set.univ, ‖f p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)))

/-- The norm with exponent four of a path of functions on the interval of unit length from `s`. -/
def windowFour (f : ℝ → Y → E) (s : ℝ) : ℝ :=
  √√(∫ p in Set.Icc s (s + 1) ×ˢ Set.univ, ‖f p.1 p.2‖ ^ 4 ∂(volume.prod (frameVolume e)))

/-- The norm with exponent four of a path of functions on intervals of unit length, in mean square
over the intervals. -/
def pathFour (f : ℝ → Y → E) : ℝ := √(∫ s, windowFour e f s ^ 2)

end Norm

variable {v m n V W}

/-- **The slow part of the quadratic part** contains one slow and one fast factor. -/
theorem slowValue_pathQuadratic (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    slowValue v m n (pathQuadratic n V W) =
      pathQuadratic n (slowPart v m n V) (W - slowPart v m n W) +
        pathQuadratic n (V - slowPart v m n V) (slowPart v m n W) := by
  obtain ⟨a, b⟩ := V
  obtain ⟨a', b'⟩ := W
  have hv' : ∀ x : ℍ[ℝ], imQ v * (imQ v * x) = -x := fun x => by
    rw [← mul_assoc, imQ_mul_self_of_dotProduct_self hv, neg_one_mul]
  have hn' : ∀ x : ℍ[ℝ], imQ n * (imQ n * x) = -x := fun x => by
    rw [← mul_assoc, imQ_mul_self_of_dotProduct_self hn, neg_one_mul]
  have hvs : star (imQ v) = -imQ v := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have hns : star (imQ n) = -imQ n := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change betaPart v v (-(1 / 4 : ℝ) • (b * imQ n * star b' + b' * imQ n * star b)) =
      -(1 / 4 : ℝ) • (alphaPart v n b * imQ n * star (b' - alphaPart v n b') +
        (b' - alphaPart v n b') * imQ n * star (alphaPart v n b)) +
      -(1 / 4 : ℝ) • ((b - alphaPart v n b) * imQ n * star (alphaPart v n b') +
        alphaPart v n b' * imQ n * star (b - alphaPart v n b))
    simp only [alphaPart, betaPart, star_sub, star_mul, Quaternion.star_smul, hvs, hns, mul_sub,
      sub_mul, mul_add, add_mul, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc,
      neg_mul, mul_neg, smul_neg, hn']
    module
  · change betaPart m n ((1 / 2 : ℝ) • ((a * b' + a' * b) * imQ n)) =
      (1 / 2 : ℝ) • ((alphaPart m v a * (b' - alphaPart v n b') +
        (a' - alphaPart m v a') * alphaPart v n b) * imQ n) +
      (1 / 2 : ℝ) • (((a - alphaPart m v a) * alphaPart v n b' +
        alphaPart m v a' * (b - alphaPart v n b)) * imQ n)
    have hn2 : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hn
    simp only [alphaPart, betaPart, mul_sub, sub_mul, mul_add, add_mul, smul_sub, smul_add,
      mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, mul_neg, smul_neg, hv', hn2, mul_one]
    module

end SeibergWitten.VortexSurface
