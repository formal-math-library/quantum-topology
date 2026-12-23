/-
The elements of curves, and of collections of arcs and loops, on surfaces without punctures.
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.ClosedLoopElement
import Canon.Lemmas.FurtherTheory.MarkedSurface.PathElement
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopElement
import Canon.Lemmas.MarkedSurface.SnakeGraph.ArcValueUnique
import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingSequence
import Canon.Lemmas.MarkedSurface.SnakeGraph.Matchings
import Canon.MarkedSurface.BandGraph.Collection
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# The elements of curves and of collections

For an ideal triangulation of a bordered surface without punctures every generalized arc and every
closed loop has exactly one element, whatever the crossing sequence by which it is computed. So the
bangle element of a compatible collection is defined. A collection of arcs and bracelets has the
product of the elements of its members, `FurtherTheorems.SurfaceBases.braceletProduct`.

## Main definitions

* `MarkedSurface.curveElement`: the element `x_c`.
* `MarkedSurface.bangleElement`: the elements of collections of arcs and loops.
* `MarkedSurface.EssentialLoop.bracelet`: the closed loop that runs `k` times along a loop.

## Main results

* `MarkedSurface.existsUnique_isCurveElement`: every curve has exactly one element.
-/

open scoped Manifold

noncomputable section

namespace MarkedSurface

section Unpunctured

open ClusterAlgebra Cluster
open scoped Classical ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T) (hB : S₀.B = R.matrix)

include hS hbd hT hTri hB in
/-- **Every curve has exactly one element.** On a bordered surface without punctures, for the
triangles of an ideal triangulation and a seed with its signed adjacency matrix, every generalized
arc and every closed loop has a crossing sequence, and all of them give one element. -/
theorem existsUnique_isCurveElement (c) : ∃! z, IsCurveElement R S₀ c z := by
  rcases c with (γ | ⟨⟨a, b, γ⟩ | ζ, k⟩) | ℓ
  · by_cases hγ : γ ∈ Set.range T
    · obtain ⟨i, hi⟩ := hγ
      refine ⟨S₀.x i, ⟨hbd, Or.inl ⟨i, hi, rfl⟩⟩, ?_⟩
      rintro z ⟨-, ⟨i', hi', e⟩ | ⟨hne, -⟩⟩
      · exact e.trans (congrArg S₀.x (hT (hi'.trans hi.symm)))
      · exact absurd ⟨i, hi⟩ hne
    · obtain ⟨z, hz⟩ :=
        exists_forall_sum_perfectMatchings_eq (S₀ := S₀) hS hbd hT hTri R hB hγ
      obtain ⟨d, q, hq⟩ := exists_isCrossingSequence (R := R) hγ
      obtain ⟨Pmin, hmin, -⟩ := q.existsUnique_isMinimalMatching (hq.one_le hγ)
      choose! J hJ using fun Q (hQ : q.IsPerfectMatching Q) =>
        (q.existsUnique_isHeightSet hmin hQ).exists
      obtain ⟨s, hs, -, hsum⟩ := hz d q hq Pmin J hmin hJ
      refine ⟨z, ⟨hbd, Or.inr ⟨hγ, d, q, Pmin, J, s, hq, hmin, hJ, hs, hsum⟩⟩, ?_⟩
      rintro z' ⟨-, ⟨i, hi, -⟩ | ⟨-, d', q', Pmin', J', s', hq', hmin', hJ', hs', hsum'⟩⟩
      · exact absurd ⟨i, hi⟩ hγ
      obtain ⟨s'', hs'', hne, hsum''⟩ := hz d' q' hq' Pmin' J' hmin' hJ'
      obtain rfl : s' = s'' := WithZero.coe_inj.1 (hs'.trans hs''.symm)
      exact mul_left_cancel₀ hne (hsum'.trans hsum''.symm)
  · exact FurtherTheory.existsUnique_isCurveElement_path hS hbd hT hTri R hB a b γ k
  · obtain ⟨z, hz, huniq⟩ := FurtherTheory.existsUnique_isLoopElement_closedLoop hbd R S₀ ζ k
    exact ⟨z, ⟨hbd, hz⟩, fun w hw => huniq w hw.2⟩
  · obtain ⟨d, c, hc⟩ := ℓ.exists_runsAround R
    obtain ⟨z, hz, huniq⟩ := existsUnique_isLoopElement (S₀ := S₀) hS hbd hT hTri R hB hc
    exact ⟨z, ⟨hbd, hz⟩, fun w hw => huniq w hw.2⟩

/-- The element `x_c` of a generalized arc or closed loop `c` of a surface without punctures, in
the seed of an ideal triangulation `T` with triangles `R`: the one element with `IsCurveElement`.
It is the variable for an arc of `T`, `0` for a curve that cuts out a contractible monogon and `-2`
for a contractible loop, and a contractible kink changes the sign. Otherwise it is the sum of
`x(P) y(P)` over the perfect matchings of the snake graph of an arc, or over the good matchings of
the band graph of a loop, divided by the crossing monomial and by the sum of the `y(P)` in the
semifield.

See more: msw-bases-cluster-algebras p.20
See more: msw-bases-cluster-algebras p.19
See more: msw-bases-cluster-algebras p.35
Convention: curves are given as in `IsCurveElement`: arcs, essential loops, and homotopy classes with a number of contractible kinks; each such pair is an immersed curve. Any semifield: p.35's separation of additions. Unique, so independent of the crossing sequence, by `existsUnique_isCurveElement`. -/
def curveElement (c : (Arc (𝓡∂ 2) M ⊕
    ((Σ a b : M, Path (a : S) b) ⊕ C(Circle, {x : S // x ∉ (↑M : Set S)})) × ℕ) ⊕
      EssentialLoop (𝓡∂ 2) M) : F :=
  (existsUnique_isCurveElement hS hbd hT hTri R hB c).exists.choose

/-- The element `x_C = ∏ x_c` of a collection read with *bangles*: the product, with
multiplicities, of the elements of its arcs and loops, `1` for the empty collection.

See more: msw-bases-cluster-algebras p.20
Convention: a collection with `k` copies of a loop is the bangle of that multiplicity. The seed may have coefficients in any semifield; at principal coefficients each factor is the plain sum over matchings divided by the crossing monomial, as in p.20's algebra. -/
def bangleElement (μ : CompatibleCollection (𝓡∂ 2) M) : F :=
  μ.bangleProd (fun γ => curveElement hS hbd hT hTri R hB (Sum.inl γ))
    (fun ℓ => curveElement hS hbd hT hTri R hB (Sum.inr ℓ))

/-- The *bracelet* `Brac_k ℓ`, the closed loop that runs `k` times along the essential loop `ℓ`. -/
def EssentialLoop.bracelet (ℓ : EssentialLoop (𝓡∂ 2) M) (k : ℕ) :
    C(Circle, {x : S // x ∉ (↑M : Set S)}) :=
  ℓ.exists_isParametrisation.choose.comp ⟨fun u => u ^ k, continuous_pow k⟩

end Unpunctured

end MarkedSurface

end
