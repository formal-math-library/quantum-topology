/-
Flat coordinates of a triangle in a vector space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.InnerComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Turn
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Coordinates of a triangle

An ordered affinely independent triple is the image of the standard triangle of the plane by an
affine map with an affine left inverse.

## Main definitions and results

* `LowDimensionalTopology.Tower.triMap`, `LowDimensionalTopology.Tower.exists_triCoord`,
  `LowDimensionalTopology.Tower.image_triMap`.
-/

open Set Complex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The affine map of the plane that takes `0`, `1`, `I` to `a`, `b`, `c`. -/
def triMap (a b c : V) : ℂ →ᵃ[ℝ] V :=
  (Complex.reLm.smulRight (b - a) + Complex.imLm.smulRight (c - a)).toAffineMap +
    AffineMap.const ℝ ℂ a

/-- The formula. -/
theorem triMap_apply (a b c : V) (z : ℂ) :
    triMap a b c z = a + z.re • (b - a) + z.im • (c - a) := by
  simp [triMap]
  abel

/-- The first side. -/
theorem triMap_ofReal (a b c : V) (s : ℝ) : triMap a b c s = AffineMap.lineMap a b s := by
  simp [triMap_apply, AffineMap.lineMap_apply_module']
  abel

/-- The second side. -/
theorem triMap_second_side (a b c : V) (s : ℝ) :
    triMap a b c (((1 - s : ℝ) : ℂ) + s * I) = AffineMap.lineMap b c s := by
  simp [triMap_apply, AffineMap.lineMap_apply_module', sub_smul, smul_sub]
  abel

/-- The third side. -/
theorem triMap_third_side (a b c : V) (s : ℝ) :
    triMap a b c (((1 - s : ℝ) : ℂ) * I) = AffineMap.lineMap c a s := by
  simp [triMap_apply, AffineMap.lineMap_apply_module', sub_smul, smul_sub]
  abel

/-- The standard triangle is the hull of its corners. -/
theorem planeTriangle_eq : planeTriangle = convexHull ℝ ({0, 1, I} : Set ℂ) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · intro z hz
    obtain ⟨h1, h2, h3⟩ := hz
    have := Convex.sum_mem (convex_convexHull ℝ ({0, 1, I} : Set ℂ))
      (w := ![1 - z.re - z.im, z.re, z.im]) (z := ![0, 1, I]) (t := Finset.univ)
      (fun i _ => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    simpa [Fin.sum_univ_three, Complex.real_smul, Complex.re_add_im] using this
  · rintro z (rfl | rfl | rfl) <;> simp [planeTriangle]
  · rintro x ⟨a, b, c⟩ y ⟨a', b', c'⟩ r r' hr hr' hrr
    simp only [planeTriangle, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    refine ⟨by positivity, by positivity, ?_⟩
    calc r * x.re + r' * y.re + (r * x.im + r' * y.im)
        = r * (x.re + x.im) + r' * (y.re + y.im) := by ring
      _ ≤ r * 1 + r' * 1 := add_le_add (mul_le_mul_of_nonneg_left c hr)
          (mul_le_mul_of_nonneg_left c' hr')
      _ = 1 := by rw [mul_one, mul_one, hrr]

/-- The image of the standard triangle is the triangle. -/
theorem image_triMap (a b c : V) :
    triMap a b c '' planeTriangle = convexHull ℝ ({a, b, c} : Set V) := by
  rw [planeTriangle_eq, AffineMap.image_convexHull]
  simp [image_insert_eq, triMap_apply]

/-- A point of the standard triangle is taken into the triangle. -/
theorem triMap_mem (a b c : V) {z : ℂ} (hz : z ∈ planeTriangle) :
    triMap a b c z ∈ convexHull ℝ ({a, b, c} : Set V) :=
  image_triMap a b c ▸ mem_image_of_mem _ hz

variable [FiniteDimensional ℝ V]

/-- The coordinates: an affine left inverse. -/
theorem exists_triCoord [DecidableEq V] {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hind : AffineIndependent ℝ ((↑) : ({a, b, c} : Finset V) → V)) :
    ∃ μ : V →ᵃ[ℝ] ℂ, ∀ z, μ (triMap a b c z) = z := by
  obtain ⟨ℓb, hb⟩ := exists_weight hind {b}
  obtain ⟨ℓc, hc⟩ := exists_weight hind {c}
  let μ : V →ᵃ[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toLinearEquiv.toLinearMap.toAffineMap.comp (ℓb.prod ℓc)
  have hμ : ∀ v, μ v = ⟨ℓb v, ℓc v⟩ := fun v => rfl
  refine ⟨μ, fun z => congrFun (congrArg DFunLike.coe
    (AffineMap.ext (f := μ.comp (triMap a b c)) (g := AffineMap.id ℝ ℂ) fun w => ?_)) z⟩
  have h0 : μ a = 0 := by
    rw [hμ]
    exact Complex.ext (by simp [hb a (by simp), hab]) (by simp [hc a (by simp), hac])
  have h1 : μ b = 1 := by
    rw [hμ]
    exact Complex.ext (by simp [hb b (by simp)]) (by simp [hc b (by simp), hbc])
  have h2 : μ c = I := by
    rw [hμ]
    exact Complex.ext (by simp [hb c (by simp), hbc.symm]) (by simp [hc c (by simp)])
  show μ (triMap a b c w) = w
  rw [triMap_apply, show a + w.re • (b - a) + w.im • (c - a) =
    (w.re • (b - a) + w.im • (c - a)) +ᵥ a by rw [vadd_eq_add]; abel, AffineMap.map_vadd, map_add,
    map_smul, map_smul, ← vsub_eq_sub b, ← vsub_eq_sub c, AffineMap.linearMap_vsub,
    AffineMap.linearMap_vsub, h0, h1, h2]
  simp [Complex.real_smul, Complex.re_add_im]

end LowDimensionalTopology.Tower
