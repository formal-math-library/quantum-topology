/-
Strips of lines that do not move, on the axes of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillStrip

/-!
# Still strips on the axes

The strip of a constant disc lies between two handles. At the point of the page where their curves
meet, the frames of the two collars differ by a number. On the axes of the handles the strip is
given by the functions that all discs have in common.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsCorner`: the frames of two collars at a common point.
* `SeibergWitten.HeegaardPlug.AlignedField.FollowsAxis`: strips with given functions on an axis.

## Main result

* `SeibergWitten.HeegaardPlug.EdgeAxis.IsCommon.exists_point_eq`: the axis contains the ray.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace Topology
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The curves of the handles `.inl i` and `.inr j` meet at the points `x`, in different directions.
The number `u` takes the frame of the collar `.inr j` to that of the collar `.inl i`. -/
structure IsCorner (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ)
    (x : Fin g ⊕ Fin g → ℝ) (i j : Fin g) (u : ℂ) : Prop where
  eq : P (.inl i) (x (.inl i)) = P (.inr j) (x (.inr j))
  im_ne_zero : u.im ≠ 0
  frame (b : ℂ) : let φ := chartAt ℂ (P (.inl i) (x (.inl i)))
    fderiv ℝ (fun z => φ (P (.inl i) z)) (x (.inl i))
        (collarFrame (ν (.inl i)) (x (.inl i)) (u * b)) =
      fderiv ℝ (fun z => φ (P (.inr j) z)) (x (.inr j)) (collarFrame (ν (.inr j)) (x (.inr j)) b)

/-- Behind the edge at the handle `k`, up to the place `x`, a strip follows the axis of the handle:
its points, its normal vectors and its walls are those of `Γ`. The number `u` turns the normal
vectors. -/
def AlignedField.FollowsAxis (N : AlignedField F A H P ν ε δ μ B) (Γ : EdgeAxis w d)
    (k : Fin g ⊕ Fin g) (u : ℂ) (x : ℝ) (F₁ : ℂ → ℝ × M) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ])
    (m c' : ℂ → ℝ) : Prop :=
  ∀ z : ℂ, x < (edgeCoord (zeroSign k) z).re → N.neckTime k z ≤ 0 → let τ := N.neckTime k z
    F₁ z = ((1 - 2 * ε) * z.im, N.handle k (spacePoint (Γ.point τ, 0))) ∧
      m z = (1 - 2 * ε) / μ * Γ.mass H τ ∧
      c' z = -zeroSign k * ((1 - 2 * ε) / μ * Γ.shear H τ) ∧ ∀ b : ℂ,
        tangentVector N.frame (F₁ z) (E z b) = let b' := Γ.frame H τ ((μ⁻¹ : ℝ) * (u * b))
          ((0, mfderiv (𝓡 3) (𝓡 3) (N.handle k) (spacePoint (Γ.point τ, 0))
            (spacePoint (b'.re * I, b'.im))) : ℝ × EuclideanSpace ℝ (Fin 3))

/-- **The axis contains the ray** of the handle. -/
theorem EdgeAxis.IsCommon.exists_point_eq {Γ : EdgeAxis w d} {a₀ a₁ b₁ r : ℝ} {k : Fin g ⊕ Fin g}
    (h : Γ.IsCommon o ι a b c T L H a₀ a₁ b₁ k) (hr : r ≤ H.tubeLength - 1 / 2) :
    ∃ τ, Γ.point τ = r := by
  obtain ⟨τ, -, hτ⟩ := h.exists_point
  refine ⟨τ + (r - (H.tubeLength - 1 / 2)), ?_⟩
  rw [(h.ray (.refl H a₁ b₁) τ hτ.le).2.2.2 _ (by linarith), hτ]
  ring

end SeibergWitten.HeegaardPlug
