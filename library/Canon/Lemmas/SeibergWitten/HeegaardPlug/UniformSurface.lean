/-
Rigid surfaces with bounds that are fixed before the height of the barriers.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisSpinor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLines
import Canon.Lemmas.SeibergWitten.VortexEnd.StillSetExists

/-!
# Uniform surfaces

The surface of a disc runs into the handles, where it passes a barrier. We collect what holds for
the surfaces of a disc with bounds that do not depend on the height of the barrier.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsUniform R s e`: the surface `R` of a disc
  with the edges `e` is uniform for the scale `s`.
-/

open Filter Metric Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}

/-- The surface `R` of a disc with the edges `e` has the bound of the scale `s`, also at its ends.
The set where nothing moves is before the barriers on the rays of the handles, and it is explicit
near the zeros. The field does not move near the rays, and the section is explicit there. The
functions that cut off the zeros are one where the surface meets the set where nothing moves, and
they vanish before the barriers. -/
structure AlignedField.RigidSurface.IsUniform
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) (s : FineScale w d)
    (e : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) : Prop where
  isInvertibleWith : R.still.IsInvertibleWith R.cutoff R.unit (fun _ : Unit => R.tube)
    (fun _ => k) (fun _ => k) (fun _ => m) R.σ R.weight R.test s.bound
  isInvertibleWith_end (τ : ℤˣ) (v : M → Fin 3 → ℝ) (σ : M → ℍ[ℝ])
    (h : ∀ y, Tendsto (fun t => R.unit ((τ : ℤ) * t) y) atTop (𝓝 (v y)) ∧
      Tendsto (fun t => R.σ ((τ : ℤ) * t) y) atTop (𝓝 (σ y))) :
    let k' : Unit → ℕ := if τ = 1 then fun _ => m else fun _ => k
    R.still.IsInvertibleWith R.cutoff (fun _ => v) (fun _ : Unit => R.tube) k' k' k' (fun _ => σ)
      ![] ![] s.bound
  isRayChart (j : Fin g ⊕ Fin g) : IsRayChart (R.still.chart j) (N.handle j) H.speed (zeroSign j) μ
    (s.start + s.room + 3 / 2) (1 / 8)
  spinor_eq (j : Fin g ⊕ Fin g) :
    (R.still.chart j).spinor = N.axisSpinor (direction N.isFrame u) j
  hasBoxes : R.still.HasBoxes fun j =>
    rayBox (zeroSign j) μ (-1 / 8) (s.start + s.room / 2 + 9 / 8) (1 / 10)
  eventually_eq (j : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p.1.re ∈ Icc (-1 / 2) (s.right + 3 * s.room / 4 + 1 / 4))
    (hp' : p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16) :
    ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)),
      let a := N.axisSection (direction N.isFrame u) j y
      (∀ t, (R.field t).field y = N.field y) ∧ (y ∉ R.ends → ∀ t, R.σ t y = (2 * μ) • a) ∧
        R.still.vacuum y = (√√(N.field y ⬝ᵥ N.field y) / ‖a‖) • a
  exists_isOpen : ∃ W, IsOpen W ∧ R.still.carrier ⊆ W ∧
    (∀ p ∈ N.surfaceWith q R.curve σ₀, p.2 ∈ W →
      ∃ j, ∃ r ∈ Icc 0 (s.start + s.room / 2 + 3 / 2), N.handle j (spacePoint (r, 0)) = p.2) ∧
    ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      (σ₀ = none ∨ x.1 ∉ c.symm '' closedBall 0 1) → F.page x ∉ W
  cutoff_eq_one (j : Fin g ⊕ Fin g) (r : ℝ) (hr : r ∈ Icc 0 (s.start + 3 * s.room / 4 + 5 / 4)) :
    ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), R.cutoff j y = 1
  curve_eq (j : Fin g ⊕ Fin g) (t r : ℝ) (hr : r ∈ Ioc (-ℓ) 0) :
    R.curve j (t, r) = e j (t / (1 - 2 * ε + 2 * μ), (μ - r) / (1 - 2 * ε + 2 * μ))

end SeibergWitten.HeegaardPlug
