/-
The sign function of a normal curve with an even vector.
-/
import Canon.Lemmas.Surface.NormalSign.Colouring
import Canon.Lemmas.Surface.NormalSign.Fill
import Canon.Lemmas.Surface.NormalSign.SignOfColouring

/-!
# The sign function of a normal curve with an even vector

Let a subset `C` of a surface be in normal position for an ideal triangulation, and suppose that
its edge numbers come from corner numbers `x f j` (the edge number of the side `j` of the face
`f` is `x f j + x f (j + 1)`) which agree modulo `2`, up to a colour `c f` of the faces, across
every edge.  Then the complement of `C` can be coloured with two colours which change across
`C`, and so `C` is the zero set of a continuous function which takes both signs near every point
of `C`.

## Main results

* `Surface.IdealTriangulation.IsNormalCurve.isCompact`: a subset in normal position is compact.
* `Surface.IdealTriangulation.IsNormalCurve.exists_continuous_sign_of_metrizable`: the sign
  function on a metrizable triangulated surface.
* `Surface.IdealTriangulation.IsNormalCurve.exists_continuous_sign`: the sign function on the
  surface obtained by filling finitely many punctures of the triangulated surface.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}

/-- A subset of a surface in normal position for an ideal triangulation is compact: it is swept
out by finitely many closed curves. -/
theorem IsNormalCurve.isCompact {lam : IdealTriangulation S F E} {C : Set S} {k : E → ℤ}
    (hC : lam.IsNormalCurve C k) : IsCompact C := by
  obtain ⟨n, γ, hn, rfl, -⟩ := hC
  refine isCompact_iUnion fun i => ?_
  rw [← (hn.periodic i).image_Icc one_pos 0]
  exact isCompact_Icc.image (hn.contMDiff i).continuous

/-- **The sign function of a normal curve with an even vector.**  Let `C` be a subset in normal
position for a smooth ideal triangulation of a metrizable surface, with edge numbers
`k (side f j) = x f j + x f (j + 1)` for corner numbers `x`, and let `c` be a colouring of the
faces with `c f + x f j = c g + x g (l + 1)` whenever the side `j` of `f` and the side `l` of `g`
are two different sides with the same edge.  Then `C` is the zero set of a continuous function
which takes positive and negative values in every neighbourhood of every point of `C`. -/
theorem IsNormalCurve.exists_continuous_sign_of_metrizable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    [TopologicalSpace.MetrizableSpace S] {lam : IdealTriangulation S F E}
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {C : Set S} {k : E → ℤ}
    (hC : lam.IsNormalCurve C k) (x : F → Fin 3 → ℕ)
    (hk : ∀ f j, k (lam.side f j) = x f j + x f (j + 1)) (c : F → ZMod 2)
    (hc : ∀ f j g l, (f, j) ≠ (g, l) → lam.side f j = lam.side g l →
      c f + x f j = c g + x g (l + 1)) :
    ∃ σ : S → ℝ, Continuous σ ∧ C = σ ⁻¹' {0} ∧
      ∀ p ∈ C, ∀ W ∈ 𝓝 p, (∃ q ∈ W, 0 < σ q) ∧ ∃ q ∈ W, σ q < 0 := by
  obtain ⟨ε, hε, hε1, hflip⟩ := hC.exists_colouring h x hk c hc
  exact exists_continuous_sign_of_colouring hC.isCompact.isClosed hε hε1 hflip

/-- **The sign function of a normal curve with an even vector, on the filled surface.**  Let `U`
be an open subset with finite complement of a Hausdorff surface `S` without boundary with a
countable basis, and let `C` be a subset of `U` in normal position for a smooth ideal
triangulation of `U`, with edge numbers `k (side f j) = x f j + x f (j + 1)` for corner numbers
`x`, and `c` a colouring of the faces with `c f + x f j = c g + x g (l + 1)` whenever the side
`j` of `f` and the side `l` of `g` are two different sides with the same edge.  Then `C` is the
zero set of a continuous function on `S` which takes positive and negative values in every
neighbourhood of every point of `C`. -/
theorem IsNormalCurve.exists_continuous_sign [IsManifold (𝓡∂ 2) ∞ S]
    [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] [SecondCountableTopology S]
    {U : TopologicalSpace.Opens S} (hU : ((U : Set S)ᶜ).Finite)
    {lam : IdealTriangulation U F E} {o : Manifold.Orientation (𝓡∂ 2) U}
    (h : lam.IsSmooth (𝓡∂ 2) o) {C : Set U} {k : E → ℤ} (hC : lam.IsNormalCurve C k)
    (x : F → Fin 3 → ℕ) (hk : ∀ f j, k (lam.side f j) = x f j + x f (j + 1)) (c : F → ZMod 2)
    (hc : ∀ f j g l, (f, j) ≠ (g, l) → lam.side f j = lam.side g l →
      c f + x f j = c g + x g (l + 1)) :
    ∃ σ : S → ℝ, Continuous σ ∧ (Subtype.val '' C : Set S) = σ ⁻¹' {0} ∧
      ∀ p ∈ (Subtype.val '' C : Set S), ∀ W ∈ 𝓝 p, (∃ q ∈ W, 0 < σ q) ∧ ∃ q ∈ W, σ q < 0 := by
  obtain ⟨ε, hε, hε1, hflip⟩ := hC.exists_colouring h x hk c hc
  obtain ⟨ε', hε', hε1', hεε⟩ := exists_extension_of_finite_compl hU hC.isCompact hε hε1
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  have : TopologicalSpace.MetrizableSpace S :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable S
  have hnot : ∀ q : U, q ∉ C → (q : S) ∉ (Subtype.val '' C : Set S) := by
    rintro q hq ⟨q₂, hq₂, he⟩
    exact hq (Subtype.ext he ▸ hq₂)
  refine exists_continuous_sign_of_colouring (hC.isCompact.image continuous_subtype_val).isClosed
    hε' hε1' ?_
  rintro _ ⟨p, hp, rfl⟩ W hW
  obtain ⟨⟨q, hq, hq1⟩, q', hq', hq1'⟩ :=
    hflip p hp _ (continuous_subtype_val.continuousAt hW)
  exact ⟨⟨q, ⟨hq.1, hnot q hq.2⟩, (hεε q hq.2).trans hq1⟩,
    q', ⟨hq'.1, hnot q' hq'.2⟩, (hεε q' hq'.2).trans hq1'⟩

end IdealTriangulation

end Surface
