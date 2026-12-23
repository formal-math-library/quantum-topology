/-
The flow on the blow-up with a gauge condition, as a semilinear flow in a Hilbert space.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Points
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SliceTerm

/-!
# The flow on the blow-up in Coulomb gauge

A point `(a, r, φ)` of the blow-up is recorded by the pair of `a` and the spinor `(1 + r) φ`.  The
gauge is fixed by a function `ξ`, whose derivative in the time is minus `div a / 2`.  Then the flow
on the blow-up is a semilinear flow on the completion of the smooth triples `(ξ, a, (1 + r) φ)`, and
only the constant gauge transformations are left, an action of the circle.

Inside the boundary the radius may as well decay by itself.  So there is one flow for each number
`s`: the radius changes by `- Λ r` for `s = 1` and by `- r` for `s = 0`.

## Main definitions

* `MonopoleFloer.BlownUp.toPair c`: the pair which records a point.
* `MonopoleFloer.coulombField he u s q`: the vector field on triples.
* `MonopoleFloer.IsCoulombFlow hT b lam J s q N`: the semilinear flows of a family of perturbations.
* `MonopoleFloer.IsCoulombPath u γ θ v`: the triples of a path on the blow-up after the gauge
  transformations `exp (i θ)`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- The pair of the form and the spinor `(1 + r) φ` of the point `(a, r, φ)`. -/
def BlownUp.toPair {Y : Type*} (c : BlownUp Y) : Field Y :=
  (c.form, (1 + c.radius) • c.spinor)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The point which the pair `x` records, if its spinor is not zero. -/
def pairPoint (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (x : Field Y) : BlownUp Y :=
  ⟨x.1, (blowUp e x).radius - 1, (blowUp e x).spinor⟩

/-- The vector field on the triples `(ξ, a, (1 + r) φ)`: that on the blow-up, with the direction of
the gauge orbit given by `ξ`. -/
def coulombField {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (s : ℝ) (q : Field Y → Field Y) (w : Extended Y) :
    Extended Y :=
  let c := pairPoint e w.2
  let v := blownGradient he u q c
  (fun y => orbitAdjoint he u 0 w.2 y + ∫ z, w.1 z ∂frameVolume e,
    (v.1, (1 + c.radius) • v.2.2 + (s * v.2.1 + (1 - s) * c.radius) • c.spinor) +
      orbitDirection he u w.2 w.1)

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The triples `v` belong to the path `γ` after the gauge transformations `exp (i θ)`. -/
structure IsCoulombPath (γ : ℝ → BlownUp Y) (θ : ℝ → Y → ℝ)
    (v : ℝ → FrameFields e.isFrame SpinorPair) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2
  coe_eq (t : ℝ) : ⇑(v t) = extendedSection (fun y => -deriv (fun s => θ s y) t,
    ((γ t).gauge e.isFrame u fun y => Complex.exp (θ t y * Complex.I)).toPair)

variable {u} [CompactSpace Y] {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}

/-- In the basis `b` of eigenvectors of the free operator, the maps `N n ε` are what the vector
field of the perturbation `q ε` adds to it in the order `n + 2`, and `J` generates the constant
gauge transformations. -/
structure IsCoulombFlow (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) {ι P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))) (lam : ι → ℝ)
    (J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)) (s : ℝ) (q : P → Field Y → Field Y)
    (N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)) : Prop where
  exists_eigenvector (k : ι) : ∃ v : FrameFields e.isFrame SpinorPair,
    b k = v ∧ freeOperator hn v = -lam k • v
  exists_finset (r : ℝ) : ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|
  exists_phase (v : FrameFields e.isFrame SpinorPair) : ∃ w : FrameFields e.isFrame SpinorPair,
    ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
      ∀ n, J (hT.embed n v) = hT.embed n w
  contDiffOn (n : ℕ) : ContDiffOn ℝ ∞ (fun p : P × Completion (FrameFields e.isFrame SpinorPair) =>
    N n p.1 p.2) (univ ×ˢ {x | J x ≠ 0})
  exists_value (ε : P) (v : FrameFields e.isFrame SpinorPair) :
    (extendedSection.symm ⇑v).2.2 ≠ 0 → ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (coulombField e.isFrame u s (q ε) (extendedSection.symm ⇑v)) ∧
        ∀ n, N n ε (hT.embed (n + 2) v) = hT.embed (n + 2) (w + freeOperator hn v)

end MonopoleFloer
