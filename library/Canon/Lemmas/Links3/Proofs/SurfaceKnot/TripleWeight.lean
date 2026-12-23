import Canon.Lemmas.SurfaceKnot.OfKnotColouring

/-!
# The weights of triple points

The proof of the invariance of state sums colours the legs of a surface in four-space, the paths
that leave it upwards, and `SurfaceKnot.Family.tripleWeight` is the weight of a triple point for
such a colouring.  Officially the sheets of the diagram are coloured, and
`SurfaceKnot.Colouring.weight` is the weight.  For every surface-knot with a generic projection the
two sorts of colourings correspond, with the same colours, and then the weights agree.

## Main results

* `exists_colouringEquiv_weight_eq`: the weights agree along the moving surface-knots to which the
  proof applies its families.
-/

open scoped Manifold ContDiff

open SurfaceKnot

namespace Published3.Links.TripleWeight

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
  [CompactSpace M] [T2Space M]

/-- Let a surface-knot move in four-space and have a generic projection at the time `s`.  The
colourings of the legs of its surface at that time are, colour by colour, the colourings of its
diagram, and the weight of a triple point is the same for both. -/
theorem exists_colouringEquiv_weight_eq (K : SurfaceKnot M) {ψ : ℝ → E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4}
    (hψ : ContDiff ℝ ∞ fun p : ℝ × E4 => ψ p.1 p.2) {s : ℝ}
    (hgen : (K.moved (ψ s)).HasGenericProjection) {R : ℝ}
    (hR : ∀ a, (K.movingFamily hψ).level s a ≤ R) {X : Type*} [Quandle X] [Nonempty X] :
    ∃ E : (K.movingFamily hψ).Colouring s R X ≃ (K.moved (ψ s)).Colouring X,
      (∀ C a, (E C).colour a = C.colour a) ∧
      ∀ {G : Type*} [CommGroup G] (θ : X → X → X → G) C (τ : (K.moved (ψ s)).TriplePoint),
        (K.movingFamily hψ).tripleWeight θ C ![τ.bottom, τ.middle, τ.top] = (E C).weight θ τ := by
  have h := K.isRegularAt_movingFamily hψ hgen
  refine ⟨(h.colouringEquivGerm (K.movingAmbient hψ) hR (K.finite_branch hψ hgen)).trans
    (colouringEquivGerm K hψ hgen).symm, fun C a => rfl, fun θ C τ => ?_⟩
  simp only [Family.tripleWeight, Family.tripleSign, Colouring.weight, TriplePoint.sign,
    normal_movingFamily]
  rfl

end Published3.Links.TripleWeight
