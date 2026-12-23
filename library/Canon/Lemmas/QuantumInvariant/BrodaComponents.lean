/-
The generalized Broda invariant of a connected manifold as a product over its components.
-/
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Topology.OpensConnectedClosed
import Canon.QuantumInvariant.Broda.Componentwise

/-!
# The product over the components of a connected manifold

The only subset of a connected manifold that is connected, open and closed is the manifold, so the
product over the components is the generalized Broda invariant of the source.

## Main results

* `Broda.isComponentwiseInvariant_iff_isInvariant`.
-/

universe w v u

open CategoryTheory MonoidalCategory TopologicalSpace
open scoped ContDiff

namespace Broda

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- **On a connected manifold** the invariants taken as products over the components are the
generalized Broda invariants of the source. -/
theorem isComponentwiseInvariant_iff_isInvariant [IsManifold I ∞ W] [ConnectedSpace W]
    (θ : 𝟭 C ≅ 𝟭 C) (x : k) (o : Manifold.Orientation I W) (z : k) :
    IsComponentwiseInvariant k θ x W o z ↔ IsInvariant k θ x W o z := by
  have key (U : Opens W) : IsConnected (U : Set W) ∧ IsClosed (U : Set W) ↔ U = ⊤ :=
    ⟨fun h => Opens.eq_top_of_isConnected_of_isClosed h.1 h.2,
      fun h => h ▸ Opens.isConnected_isClosed_top⟩
  have top : IsInvariant k θ x (⊤ : Opens W) (o.restrictOpens ⊤) z ↔ IsInvariant k θ x W o z := by
    let F := Manifold.diffeomorphOpensTop I W ∞
    constructor <;> rintro ⟨h4, hx, hS, n, w, m, L, e, d, hw, hL, hz⟩
    · exact ⟨h4, hx, hS, n, w, m, L, e, d, hw,
        hL.of_diffeomorphic ⟨F.symm, o.restrictOpens_preserves ⊤⟩, hz⟩
    · exact ⟨h4, hx, hS, n, w, m, L, e, d, hw,
        hL.of_diffeomorphic ⟨F, o.preserves_diffeomorphOpensTop⟩, hz⟩
  refine ⟨fun ⟨_, _, s, v, hs, hv, hz⟩ => top.1 ?_, fun h => ⟨h.1, h.2.1, {⊤}, fun _ => z, ?_⟩⟩
  · obtain rfl : s = {⊤} := Finset.ext fun U => by rw [hs, key, Finset.mem_singleton]
    simpa [hz] using hv
  · simpa [key] using top.2 h

end Broda
