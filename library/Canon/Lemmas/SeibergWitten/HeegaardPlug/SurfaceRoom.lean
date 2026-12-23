/-
The sets where nothing moves end before the barriers.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformSurface

/-!
# Surfaces with room for a barrier

Along the surface of a moving field nothing moves near the zeros of the field. The rays of the
handles have barriers, and this set ends before them.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom R s`: there is room for the
  barriers of the scale `s`.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsUniform.hasRoom`: surfaces of discs.
-/

open Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

/-- The set where nothing moves along the surface `R` meets the surface in the first parts of the
rays of the handles, before the barriers of the scale `s`, and it is explicit near the zeros. The
functions that cut off the zeros are one on these parts. -/
structure AlignedField.SolvableSurface.HasRoom (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)
    (s : FineScale w d) : Prop where
  isRayChart (j : Fin g ⊕ Fin g) : IsRayChart (R.still.chart j) (N.handle j) H.speed (zeroSign j) μ
    (s.start + s.room + 3 / 2) (1 / 8)
  spinor_eq (j : Fin g ⊕ Fin g) : (R.still.chart j).spinor = N.axisSpinor (direction he u) j
  hasBoxes : R.still.HasBoxes fun j =>
    rayBox (zeroSign j) μ (-1 / 8) (s.start + s.room / 2 + 9 / 8) (1 / 10)
  eventually_eq (j : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p.1.re ∈ Icc (-1 / 2) (s.right + 3 * s.room / 4 + 1 / 4))
    (hp' : p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16) :
    ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)),
      let a := N.axisSection (direction he u) j y
      (∀ t, (R.field t).field y = N.field y) ∧ (y ∉ R.ends → ∀ t, R.σ t y = (2 * μ) • a) ∧
        R.still.vacuum y = (√√(N.field y ⬝ᵥ N.field y) / ‖a‖) • a
  exists_isOpen : ∃ W, IsOpen W ∧ R.still.carrier ⊆ W ∧ ∀ p ∈ R.surface, p.2 ∈ W →
    ∃ j, ∃ r ∈ Icc 0 (s.start + s.room / 2 + 3 / 2), N.handle j (spacePoint (r, 0)) = p.2
  cutoff_eq_one (j : Fin g ⊕ Fin g) (r : ℝ) (hr : r ∈ Icc 0 (s.start + 3 * s.room / 4 + 5 / 4)) :
    ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), R.cutoff j y = 1

/-- The uniform surfaces of discs have this room. -/
theorem AlignedField.RigidSurface.IsUniform.hasRoom {K κ ℓ η : ℝ} {C : ℕ → ℝ}
    {q : ℂ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g} {σ₀ : Option ℂ}
    {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀} {s : FineScale w d}
    {e' : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (h : R.IsUniform s e') : R.toSolvable.HasRoom s where
  isRayChart := h.isRayChart
  spinor_eq := h.spinor_eq
  hasBoxes := h.hasBoxes
  eventually_eq := h.eventually_eq
  exists_isOpen := h.exists_isOpen.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  cutoff_eq_one := h.cutoff_eq_one

end SeibergWitten.HeegaardPlug
