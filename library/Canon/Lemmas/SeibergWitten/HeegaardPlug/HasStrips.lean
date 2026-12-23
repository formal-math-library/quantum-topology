/-
Surfaces of solutions that consist of strips between two handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripAxis
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSheets

/-!
# Surfaces that consist of strips

The lines of a generator that slide slowly in a neck are a surface of solutions of the equations. It
consists of strips between two handles, with walls behind their edges. On the axes of the handles
the strips are those of all discs, so the curves near the surface can be compared with those of
discs.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips`: the surface consists of
  strips.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.neckTime_nonpos_iff`: the places on the axis.
-/

open Complex HeegaardFloer Manifold Metric SeibergWitten.VortexSurface Set
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The places of a strip that are on the axis of a handle. -/
theorem AlignedField.neckTime_nonpos_iff (hμ : 0 < μ) (hε : ε < 1 / 2) {k : Fin g ⊕ Fin g} {z : ℂ} :
    N.neckTime k z ≤ 0 ↔ (edgeCoord (zeroSign k) z).re ≤ N.axisPlace 0 k := by
  rw [neckTime, axisPlace, div_le_iff₀ hμ, le_div_iff₀ (by linarith), Pi.zero_apply]
  constructor <;> intro h <;> linarith

variable [MeasurableSpace M] [BorelSpace M] {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

/-- The solvable surface `R` consists of the strips `F₁ i` between the handles `.inr (τ i)` and
`.inl i`, with walls behind their edges. Over the pages they are holomorphic. On the axes of the
handles the points, the frames and the walls are those of all discs with the scale `s`. -/
structure AlignedField.SolvableSurface.HasStrips (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)
    (s : FineScale w d) (K κ h : ℝ) (τ : Fin g ≃ Fin g) (v : Fin g → ℂ) (F₁ : Fin g → ℂ → ℝ × M)
    (E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (B₁ : Fin g → Set ℝ) (m₁ c₁ : Fin g → ℂ → ℝ)
    (A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ) : Prop
    extends AreStrips he R.unit K κ h (4 * μ) τ (fun i => conj (v i) / v i)
      (edgePlaces (N.axisPlace 0)) (edgePlaces (N.rayPlace s s.right))
      (edgePlaces (N.rayPlace s s.strip)) F₁ E B₁ m₁ c₁ A₁ A₁' Q where
  ne_zero (i : Fin g) : v i ≠ 0
  mem_surface (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (N.rayPlace s s.strip (.inr (τ i)) - 8 * μ)
      (1 - N.rayPlace s s.strip (.inl i) + 8 * μ)) :
    F₁ i z ∈ R.surface ∧ (F₁ i z).1 = (1 - 2 * ε) * z.im ∧ ‖F.winding (F₁ i z).2‖ = 1 ∧
      ∀ j, (F₁ i z).2 ∉ N.handle j '' closedBall 0 (s.start + s.room / 2 + 3 / 2)
  notMem_handle (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (N.rayPlace s s.right (.inr (τ i)))
      (1 - N.rayPlace s s.right (.inl i))) (j : Fin g ⊕ Fin g) :
    (F₁ i z).2 ∉ N.handle j '' closedBall 0 s.right
  notMem_closedBall (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (N.axisPlace 0 (.inr (τ i)))
      (1 - N.axisPlace 0 (.inl i))) (j : Fin g ⊕ Fin g) :
    (F₁ i z).2 ∉ N.handle j '' closedBall 0 (H.radius 0)
  exists_eq (p : ℝ × M) (hp : p ∈ R.surface)
      (hp' : ∀ j, p.2 ∉ N.handle j '' closedBall 0 s.strip) :
    ∃ i z, z.re ∈ Ioo (N.rayPlace s s.strip (.inr (τ i))) (1 - N.rayPlace s s.strip (.inl i)) ∧
      F₁ i z = p
  mem_slab (i : Fin g) (z : ℂ) (hz : z.re ∈ Icc 0 1) :
    let t := 2 - ε - (1 - 2 * ε) * z.re
    (F₁ i z).2 ∈ F.slab t t
  term_eq_zero (i : Fin g) (z : ℂ) (hz : z.re ∈ Icc 0 1) : Q i z = 0
  abs_le (i : Fin g) (z : ℂ) (hz : z.re ∈ Icc (N.rayPlace s s.right (.inr (τ i)))
      (1 - N.rayPlace s s.right (.inl i))) : |m₁ i z| ≤ K / (4 * μ) ∧ |c₁ i z| ≤ K / (4 * μ)
  frame_eq (j : Fin g ⊕ Fin g) (r : ℝ) (hr : r ∈ Icc 0 (H.radius 0)) (k : Fin 3) :
    e k (N.handle j (spacePoint (r, 0))) = N.frame k (N.handle j (spacePoint (r, 0)))
  followsAxis (i : Fin g) (j : Fin g ⊕ Fin g) (hj : j = .inl i ∨ j = .inr (τ i)) :
    N.FollowsAxis (s.axis o ι a b c T L j) j (j.elim (fun _ => v i) fun _ => 1)
      (N.rayPlace s s.strip j - 8 * μ) (F₁ i) (E i) (m₁ i) (c₁ i)

end SeibergWitten.HeegaardPlug
