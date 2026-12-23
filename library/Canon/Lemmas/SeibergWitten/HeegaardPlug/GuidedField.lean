/-
Moving fields that follow the surface of a holomorphic disc behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BentField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingField

/-!
# Fields that follow a disc

The surface of a holomorphic disc of a Heegaard diagram ends at the curves of the diagram. It is
continued along the lines of an aligned field, which run into the zeros. The points at the edges of
the disc move with the time, but the lines have to arrive on the axis of the handle. So the field
turns them in the neck, and it moves, too.

## Main definitions

* `SeibergWitten.HeegaardPlug.narrowDisc`: the disc between the pages of an aligned field.
* `SeibergWitten.HeegaardPlug.AlignedField.surface`: the surface of a disc.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided`: fields that follow a disc.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStill`: fields that lead given lines to the handles.
-/

open Complex HeegaardFloer Manifold Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A map of the strip `0 ≤ re ζ ≤ 1`, made narrower. Its edges are the lines `re ζ = ε - μ` and
`re ζ = 1 - ε + μ`. -/
def narrowDisc {X : Type*} (ε μ : ℝ) (q : ℂ → X) (ζ : ℂ) : X :=
  q ((ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ))

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

/-- From the time `μ` on the quarter turn about the lines takes `1` to `I` times this number. -/
def height (j : Fin g ⊕ Fin g) : ℝ → ℝ := neckHeight H.stretch μ (N.delay j)

/-- The quarter turn about the lines takes `1` to these numbers. -/
def turn (j : Fin g ⊕ Fin g) : ℂ × ℝ → ℂ := stripTurn μ (ν j) (N.height j)

/-- The lines behind the pages that are near those of the curves of the diagram. -/
def strip (η : ℝ) (j : Fin g ⊕ Fin g) : Set (ℂ × ℝ) := guideStrip η (N.delay j) (N.height j)

/-- The surface of the disc `q`: between the pages, at the points `ξ j (s, t)` of the lines behind
them, and on the axes of the handles. -/
def surface (q : ℂ → SymmetricProductSpace S g) (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) : Set (ℝ × M) :=
  {x | ∃ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) ∧ ∃ p ∈ points (narrowDisc ε μ q ζ), p ≠ c.symm 0 ∧
    discMap F.height F.page (ζ, p) = x} ∪
  {x | ∃ j, ∃ t ∈ Ico 0 (N.delay j), N.line j (ξ j (x.1, t), t) = x.2} ∪
  {x | ∃ j, ∃ r ∈ Icc 0 (H.radius 0), N.handle j (spacePoint (r, 0)) = x.2}

/-- All points but those on the axes at which the field is shorter than one. -/
def offAxes : Set (ℝ × M) :=
  {x | ∀ j, ∀ r : ℝ, 0 ≤ r → H.speed r < 1 → N.handle j (spacePoint (r, 0)) ≠ x.2}

/-- The moving field `G` follows the surface of the disc `q`. Behind the pages the surface consists
of the points `ξ j (s, t)` of the lines, and in their coordinates the field has the components `V`.
In the pages, up to the distance `ℓ` from their ends, `ξ` gives the points of the disc in the
collars. -/
structure IsGuided (K κ ℓ η : ℝ) (q : ℂ → SymmetricProductSpace S g) (G : ℝ → ExactField o)
    (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ) : Prop where
  mul_lt : 2 * K * μ < η
  mem_lineDomain (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (ht : p.2 ∈ Ioo 0 (N.delay j))
    (hp : |p.1.im| ≤ η * N.height j p.2) : p ∈ lineDomain δ μ (-δ) (N.delay j)
  im_turn_pos (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p ∈ N.strip η j) : 0 < (N.turn j p).im
  isLineMap (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p ∈ N.strip η j) :
    N.IsLineMap (-zeroSign j) (N.turn j p) (N.line j) p
  isGuide (j : Fin g ⊕ Fin g) : IsGuide (zeroSign j) K κ ℓ η μ d (N.delay j) (N.turn j)
    (N.height j) (ξ j) (V j)
  frame_eq (s : ℝ) : (G s).frame = N.frame
  form_eq (s : ℝ) (x : M) (hx : ∀ j, ∀ p ∈ N.strip η j, p.2 ∈ Ioo (μ / 16) (N.delay j - μ) →
    N.line j p ≠ x) : (G s).form x = N.form x
  points_eq (j : Fin g ⊕ Fin g) (s t : ℝ) (ht : t ∈ Ioc (-ℓ) 0) (p : S) :
    p ∈ points (narrowDisc ε μ q ⟨1 / 2 + zeroSign j * (1 / 2 - ε + t), s⟩) ↔
      ∃ i, zeroSign i = zeroSign j ∧ p = P i (ξ i (s, t))
  vector_field (j : Fin g ⊕ Fin g) (s : ℝ) (p : ℂ × ℝ) (hp : p ∈ N.strip η j) :
    (G s).vector ((G s).field (N.line j p)) (N.line j p) =
      -zeroSign j • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p (V j (s, p))

/-- The field `G` does not move. Its lines lead the points `x j` of the curves to the axes of the
handles. -/
def IsStill (η : ℝ) (x : Fin g ⊕ Fin g → ℝ) (G : ExactField o) : Prop :=
  N.IsBent N.line (N.strip η) (fun j p => (edgeGuide w (zeroSign j) μ d (N.delay j) (ν j)
    (N.height j) fun _ => x j).cutForm (fun t => η * N.height j t / 2) (0, p)) G

end AlignedField

end SeibergWitten.HeegaardPlug
