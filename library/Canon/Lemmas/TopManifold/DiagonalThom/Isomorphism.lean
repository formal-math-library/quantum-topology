/-
The Thom isomorphism of the diagonal, modulo two.
-/
import Canon.Lemmas.OpenCochains.ExcisionTransfer
import Canon.Lemmas.OpenCochains.QuadClassModTwo
import Canon.Lemmas.TopManifold.DiagonalThom.Chart
import Canon.Lemmas.TopManifold.DiagonalThom.Local

/-!
# The Thom isomorphism of the diagonal, modulo two

Let `M` be a Hausdorff second countable space that is locally homeomorphic to `ℝ⁴`, and let `u` be
a relative cocycle of degree `4` modulo two of `M × M` and the points off the diagonal, whose
restriction to the fibre over `x` is not a coboundary of the pair `(M, M \ {x})`, for every `x`.
Then `φ ↦ p^* φ ⌣ u` is an isomorphism from the cohomology of `M` modulo two to that of the pair,
shifted by `4`, where `p` is the first projection.

Over a subset of the domain of a chart this is the Thom isomorphism of the trivial bundle with fibre
`ℂ × ℂ`, by excision; the passage to `M` is the gluing of exactness.

## Main results

* `TopManifold.isExactAt_cone_diagonal`.
-/

open AlgebraicTopology OpenCochains Set Topology

namespace TopManifold

variable {M : Type} [TopologicalSpace M]

/-- The fibre of `M × M` over `x`. -/
def fibreAt (x : M) : C(M, M × M) := ⟨fun y => (x, y), by fun_prop⟩

/-- The points of the fibre over `x` different from `x` are off the diagonal. -/
theorem mapsTo_fibreAt (x : M) : MapsTo (fibreAt x) ({x}ᶜ : Set M) (offDiagonal M) :=
  fun _ hy h => hy (Eq.symm h)

variable [T2Space M] (u : relativeCocycles (ZMod 2) (M × M) (ZMod 2) (offDiagonal M) 4)
  (hu : ∀ x, singularCochainMap (ZMod 2) (ZMod 2) 4 (fibreAt x) u.1 ∉
    relativeCoboundaries (ZMod 2) M (ZMod 2) ({x}ᶜ : Set M) 4)

include hu in
/-- The Thom isomorphism of the diagonal over a subset of the domain of a chart. -/
theorem isExactAt_cone_firstProj_of_subset {U : Set M} {j : ↥U × (ℂ × ℂ) → M}
    (hj : IsOpenEmbedding fun p : ↥U × (ℂ × ℂ) => ((p.1, j p) : ↥U × M))
    (h0 : ∀ x, j (x, 0) = x) {W : Set M} (hW : W ⊆ U) (n : ℕ) :
    (CochainSystem.cone (quadHom (firstProj M) u)).IsExactAt W n := by
  have hm : MapsTo (diagonalChart hj hW) (offDouble ↥W)
      (Subtype.val ⁻¹' offDiagonal M : Set ↥(firstProj M ⁻¹' W)) := by
    rw [preimage_diagonalChart hj h0 hW]
    exact mapsTo_preimage _ _
  let η := relativeCocycleMap (ZMod 2) (ZMod 2) 4 (diagonalChart hj hW) hm
    (restrictCocycle (firstProj M) W u)
  refine isExactAt_quadHom_of_restrict (firstProj M) (isExactAt_quadHom_of_injective
    (f' := doubleProj ↥W) (η' := η) (diagonalChart hj hW) hm (fun _ => rfl)
    (fun m => (bijective_map_diagonalChart hj h0 hW (ZMod 2) m hm).1) rfl
    (isExactAt_cone_double η (eq_of_forall_doubleFibre _ _ fun b => ?_)) n)
  rw [map_doubleFibre_doubleClass]
  refine (eq_zero_or_eq_quadClass _).resolve_left fun h => hu b.1 ?_
  have hb : MapsTo (fibreChart hj ⟨b.1, hW b.2⟩) offQuad ({b.1}ᶜ : Set M) := by
    rw [preimage_fibreChart hj h0 ⟨b.1, hW b.2⟩]
    exact mapsTo_preimage _ _
  let χ := relativeCocycleMap (ZMod 2) (ZMod 2) 4 (fibreAt b.1) (mapsTo_fibreAt b.1) u
  refine (relativeCohomology.mk_eq_zero_iff χ).1
    ((bijective_map_fibreChart hj h0 (ZMod 2) 4 ⟨b.1, hW b.2⟩ hb).1 ?_)
  rw [map_zero]
  exact h

include hu in
/-- **The Thom isomorphism of the diagonal, modulo two.**  The cone of the products with a relative
cocycle that is not a coboundary on any fibre is exact. -/
theorem isExactAt_cone_diagonal [SecondCountableTopology M]
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)), x ∈ e.source) (n : ℕ) :
    (CochainSystem.cone (quadHom (firstProj M) u)).IsExactAt univ n := by
  obtain ⟨U, hU, hcover, hchart⟩ := DiagonalThom.exists_diagonal_charts M h
  refine CochainSystem.isExactAt_univ hU hcover (n := n) (fun i W _ hW m _ => ?_) n le_rfl
  obtain ⟨j, hj, h0⟩ := hchart i
  exact isExactAt_cone_firstProj_of_subset u hu hj h0 hW m

end TopManifold
