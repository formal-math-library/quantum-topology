/-
The directions of moving fields where two copies of a manifold are exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeUnit

/-!
# Directions of moving fields

Two copies of a manifold exchange the fields near the zeros of an aligned field. Elsewhere the
fields are turned by the direction of a moving field. We compare it with the direction of the
aligned field, and with the unit field that continues it to the zeros.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.dotProduct_nonneg`: a moving field is never
  opposite to the aligned field.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.field_eq`: where something is exchanged, it does
  not move.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exchangeUnit_eq_unit`: elsewhere its
  direction is the unit field, off the set in which nothing moves.
-/

open Manifold Metric Set
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The direction of the field is the same in all handles with zeros of one sign. -/
theorem exchangeUnit_handle {i j : Fin g ⊕ Fin g} (h : zeroSign i = zeroSign j)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
    N.exchangeUnit N.field (N.handle i p) = N.exchangeUnit N.field (N.handle j p) := by
  simp only [exchangeUnit, zeroCutoff, N.coreFunction_handle hp, (N.isScaled _).field_apply p hp, h]

/-- **Fields that are never opposite** have such directions. -/
theorem dotProduct_exchangeUnit_nonneg {v v' : M → Fin 3 → ℝ} {x : M} (h : 0 ≤ v x ⬝ᵥ v' x) :
    0 ≤ N.exchangeUnit v x ⬝ᵥ N.exchangeUnit v' x := by
  rw [exchangeUnit, exchangeUnit, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, div_mul_div_comm]
  exact mul_nonneg (div_nonneg (mul_self_nonneg _) (by positivity)) h

section Guided

variable {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
  (h : N.IsGuided K κ ℓ η q G ξ V)

include h

/-- A moving field is never opposite to the aligned field. -/
theorem IsGuided.dotProduct_nonneg (t : ℝ) (x : M) : 0 ≤ N.field x ⬝ᵥ (G t).field x := by
  obtain h1 | ⟨-, h1⟩ := h.field_eq_or t x
  · exact h1 ▸ Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  · rw [dotProduct_comm]
    linarith

/-- **In the cores** a moving field does not move. -/
theorem IsGuided.field_eq [T2Space M] (hμ : 0 < μ) (hB : H.radius 0 < B) {s : FineScale w d}
    (hs : s.right + s.room ≤ H.radius 0) {x : M} (hx : Real.cos (N.exchangeAngle s x) ≠ 0) (t : ℝ) :
    (G t).field x = N.field x := by
  obtain ⟨j, h1⟩ := mem_iUnion.1 (N.tsupport_cos_exchangeAngle_subset s (hs.trans hB.le)
    (subset_tsupport _ hx))
  have h2 := (N.core _ j).map_target h1
  rw [N.source_core (hs.trans hB.le)] at h2
  replace h2 := ball_subset_closedBall (ball_subset_ball hs h2)
  rw [← (N.core _ j).right_inv h1]
  refine (h.eventually_field_eq hμ fun i p hp _ h3 => ?_).self_of_nhds t
  obtain rfl | hij := eq_or_ne i j
  · exact N.line_notMem i p hp ⟨_, h2, h3.symm⟩
  · exact disjoint_left.1 (N.disjoint hij) (.inr ⟨p, hp, rfl⟩) (h3 ▸ .inl
      ((N.handle j).map_source ((N.isScaled j).source_eq ▸ closedBall_subset_ball hB h2)))

end Guided

section Surface

variable [MeasurableSpace M] [BorelSpace M] {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) {y : M} (hy : y ∉ interior R.still.carrier) (t : ℝ)

include hy

/-- **Off the set in which nothing moves** the unit field is the direction of the moving field. -/
theorem SolvableSurface.unit_eq : R.unit t y =
    (√((R.field t).field y ⬝ᵥ (R.field t).field y))⁻¹ • (R.field t).field y := by
  have h1 := R.isFilled t
  rw [h1.field_eq y fun h3 => hy (R.hasSurface.subset_interior h3), smul_dotProduct,
    dotProduct_smul, h1.dotProduct_self, smul_eq_mul, smul_eq_mul, mul_one,
    Real.sqrt_mul_self (h1.pos y).le, inv_smul_smul₀ (h1.pos y).ne']

/-- So the fields are turned by the unit field there, if `y` is not near the zeros. -/
theorem SolvableSurface.exchangeUnit_eq_unit (h : N.zeroCutoff y = 1) :
    N.exchangeUnit (R.field t).field y = R.unit t y := by
  rw [R.unit_eq hy, exchangeUnit, h, one_div]

end Surface

end SeibergWitten.HeegaardPlug.AlignedField
