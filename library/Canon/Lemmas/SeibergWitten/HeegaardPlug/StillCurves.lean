/-
The curves of lines that do not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideRegion

/-!
# Curves of lines at rest

The lines of a static field are a holomorphic curve that does not move. We say what its functions on
the wide strip are, also if the lines have moved in the necks of the handles, so that the curves of
discs, of slides and of static fields can be compared.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve`
-/

open Complex FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric SeibergWitten.DiscSurface
open SeibergWitten.VortexSurface Set SymmetricProductSpace
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The curve of lines at rest.** The wide curve `X` consists of the pages over the tuple `x`, of
the lines behind them, and of the axes of the handles, and the field `G` has the direction of the
curve. Over the pages the functions are the motions of the tuple in the frame `W`. Behind the edge
at the handle `j` the lines have the real places `ξ j`: they begin at a point of the tuple and end
on the axis. The numbers `h j` scale the frames of their normal planes. On the axes the functions
are those of all discs. -/
structure AlignedField.IsStillCurve {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
    {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
    {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d) (G : ExactField o)
    (x : SymmetricProductSpace S g) (W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x)
    (ξ h : Fin g ⊕ Fin g → ℝ → ℝ) (X : WideCurve M g) : Prop where
  contDiffOn (j : Fin g ⊕ Fin g) : ContDiffOn ℝ ∞ (ξ j) (Ico 0 (N.delay j))
  mem_points (j : Fin g ⊕ Fin g) : P j (ξ j 0) ∈ points x
  eventually_eq_zero (j : Fin g ⊕ Fin g) : ∀ᶠ t in 𝓝[<] (N.delay j), ξ j t = 0
  pos (j : Fin g ⊕ Fin g) (t : ℝ) : 0 < h j t
  page (z : ℝ) (hz : z ∈ Icc 0 1) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {y : ℂ} {r : ℝ} (hy : closedBall y r ⊆ φ.target)
    (hx : x ∈ onePoint φ y r g) :
    let f (y : ℂ) : M := (F.pageMap (ε + (1 - 2 * ε) * z, φ.symm y)).2
    let y₀ := y + coordinate φ y r x
    X.σ 0 (f y₀) = 0 ∧ X.π (0, f y₀) = z ∧ ∀ b : EuclideanSpace ℂ (Fin g),
      X.L (0, f y₀) b = fderiv ℝ (fun y => X.σ 0 (f y)) y₀
        (mfderiv 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ y r) x (W (discPlace ε μ z).re b))
  line (j : Fin g ⊕ Fin g) (z : ℝ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (N.axisPlace 0 j) 0) :
    let i : Fin g := j.elim id id
    let c₁ : ℝ := 1 - 2 * ε
    let p := edgeCoord (zeroSign j) z
    let t := -c₁ * p.re
    let f (y : ℂ) : M := N.line j (y, t)
    X.σ 0 (f (ξ j t)) = 0 ∧ X.π (0, f (ξ j t)) = z ∧ (∀ t' : ℝ,
      X.m i (z, t') = -zeroSign j * edgeMass c₁ d μ (N.delay j) (N.turn j) (fun q => ξ j q.2)
        (fun q => (0, h j q.2.2)) p ∧
      X.c i (z, t') = -zeroSign j * edgeShear c₁ (N.turn j) (fun q => ξ j q.2) p) ∧
      ∀ b : EuclideanSpace ℂ (Fin g), X.L (0, f (ξ j t)) b =
        fderiv ℝ (fun y => X.σ 0 (f y)) (ξ j t)
          (turnFrame (N.turn j (ξ j t, t)) ((b i).re / h j t + (b i).im * I))
  axis (j : Fin g ⊕ Fin g) (z : ℝ)
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j)) :
    let i : Fin g := j.elim id id
    let Γ := s.axis o ι a b c T L j
    let τ := N.neckTime j z
    let p := spacePoint (Γ.point τ, 0)
    X.σ 0 (N.handle j p) = 0 ∧ X.π (0, N.handle j p) = z ∧ (∀ t' : ℝ,
      X.m i (z, t') = -zeroSign j * ((1 - 2 * ε) / μ * Γ.mass H τ) ∧
      X.c i (z, t') = -zeroSign j * ((1 - 2 * ε) / μ * Γ.shear H τ)) ∧
      ∀ b : EuclideanSpace ℂ (Fin g), let b' := Γ.frame H τ ((μ⁻¹ : ℝ) * b i)
        X.L (0, N.handle j p) b = fderiv ℝ (fun q => X.σ 0 (N.handle j q)) p
          (spacePoint (b'.re * I, b'.im))
  field_eq {y : M} (h0 : X.σ 0 y = 0) (hL : X.L (0, y) ≠ 0 ∨ X.L' (0, y) ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ G.field y = k • X.v 0 y
  cases {y : M} (h0 : X.σ 0 y = 0) (hL : X.L (0, y) ≠ 0 ∨ X.L' (0, y) ≠ 0) :
    (∃ z ∈ Icc (0 : ℝ) 1, ∃ p ∈ points x, (F.pageMap (ε + (1 - 2 * ε) * z, p)).2 = y) ∨
    ∃ (j : Fin g ⊕ Fin g) (z : ℝ), let p := edgeCoord (zeroSign j) z
      p.re ∈ Ioo (N.axisPlace 0 j) 0 ∧
        N.line j (ξ j (-(1 - 2 * ε) * p.re), -(1 - 2 * ε) * p.re) = y ∨
      p.re ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j) ∧
        N.handle j (spacePoint ((s.axis o ι a b c T L j).point (N.neckTime j z), 0)) = y

end SeibergWitten.HeegaardPlug
