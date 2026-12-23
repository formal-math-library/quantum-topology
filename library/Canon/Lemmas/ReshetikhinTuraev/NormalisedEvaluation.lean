/-
Turaev's form of the normalisation of refined surgery values.
-/
import Canon.ReshetikhinTuraev.Refined

/-!
# The normalisation of refined values

* `ReshetikhinTuraev.normalisedEvaluation_one`: with the scalar `1` the normalisation is the one by
  the two unknots.
* `ReshetikhinTuraev.normalisedEvaluation_eq_gaussSum_zpow`: for `Δ₊ Δ₋ = D²` it is Turaev's
  `Δ₋ ^ σ * D ^ (-σ - m - 1) * F`.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory
open scoped Manifold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)

/-- With the scalar `1` the normalisation is the one by the two unknots. -/
theorem normalisedEvaluation_one (F : k) :
    normalisedEvaluation k θ 1 L F = stabilisedEvaluation k θ L F := by
  simp [normalisedEvaluation]

/-- For `Δ₊ Δ₋ = D²` the normalisation is Turaev's, by `D` and the signature. -/
theorem normalisedEvaluation_eq_gaussSum_zpow (D F : k) (hD : D ≠ 0)
    (h : TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) = D ^ 2) :
    normalisedEvaluation k θ D L F = TensorCat.gaussSum k θ (-1) ^
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature *
      D ^ (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature - (m : ℤ) - 1) *
        F := by
  have h0 : TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) ≠ 0 := by
    rw [h]; exact pow_ne_zero 2 hD
  have hq := right_ne_zero_of_mul h0
  have hp : TensorCat.gaussSum k θ 1 = D ^ 2 / TensorCat.gaussSum k θ (-1) := by
    rw [← h, mul_div_cancel_right₀ _ hq]
  unfold normalisedEvaluation stabilisedEvaluation
  rw [Matrix.signature, hp]
  generalize ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia = a
  generalize ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia = b
  generalize TensorCat.gaussSum k θ (-1) = q at hq
  simp only [zpow_sub₀ hq, zpow_sub₀ hD, zpow_add₀ hD, zpow_natCast, zpow_one, neg_sub, div_pow]
  field_simp
  ring

end ReshetikhinTuraev
