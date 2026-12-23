import Canon.Lyubashenko.RenormalizedInvariant
import Canon.TensorCat.DistinguishedInvertible
import Canon.TensorCat.FiniteTensorCategory
import Canon.TensorCat.ThreeModular
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The renormalised Lyubashenko invariant of admissible closed 3-manifolds

The invariant of De Renzi, Gainutdinov, Geer, Patureau-Mirand and Runkel of a closed 3-manifold
with a coloured ribbon graph that has an edge of projective colour.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

universe v u

namespace Lyubashenko

/-- **The renormalised Lyubashenko invariant.** Let `C` be a unimodular finite ribbon category
over an algebraically closed field. It has a coend `F`, with product, counit and twist `θ_F`.
Let `Λ ≠ 0` be a two-sided integral and assume `Δ₊ Δ₋ ≠ 0` for `Δ± = ε θ_F^{±1} Λ`. Fix
`D² = Δ₊ Δ₋`, put `δ = D / Δ₋` and fix a modified trace on the projective objects. For a closed
connected oriented 3-manifold `M` and a `C`-coloured ribbon
graph `T` with an edge of projective colour, `D^(-1-n) δ^(-σ(K)) F'_Λ(K ∪ T)` exists for every
such edge colour, and it depends neither on the presentation `K`, the orientations, the edge or
the cut, nor on `(M, T)` within its class up to orientation-preserving diffeomorphism.

Catalogue: qt-thm-w-dggpr-renormalised-lyubashenko-invariant-of-admi
Convention: `T` is C-coloured, as the result says; red components occur only as `K`. The coend is of `X ⊗ X∨` with `X∨ = ᘁX`; unimodular: `𝟙` is the socle of its projective cover, for finite tensor categories that the cover is an injective hull of `𝟙`; objects in `Type (v + 1)`, losing no case.
First proved or stated (we believe): De Renzi, Gainutdinov, Geer, Patureau-Mirand, Runkel (2019), 3-Dimensional TQFTs From Non-Semisimple Modular Categories. -/
theorem renormalized_invariant {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
    (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C)) :
    (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (hF : TensorCat.IsDualCoend (𝟭 C) F i)
        (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (θF : F ≅ F),
      TensorCat.IsDualCoendMul (𝟭 C) hF m ∧ TensorCat.IsCoendCounit (𝟭 C) F i ε ∧
        ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) ∧
    ∀ {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    {m : F ⊗ F ⟶ F} (_hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (_hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (_hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    {Λ : 𝟙_ C ⟶ F} (_hΛ : Λ ≠ 0) (_hΛi : TensorCat.IsTwoSidedIntegral m ε Λ) {dp dm : k}
    (_hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (_hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (_hd : dp * dm ≠ 0) {D : k} (_hD : D ^ 2 = dp * dm)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (_ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (T : RibbonGraphB.InManifold C o)
    (_hT : ∃ e ∈ T.strands, Projective e.2.2.2),
    (∀ e ∈ T.strands, Projective e.2.2.2 →
      ∃ z : k, IsRenormalizedValueAt k θ hF Λ t D (D / dm) T e.2.2.2 z) ∧
    ∀ (M' : Type u) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
      [IsManifold (𝓡 3) ∞ M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
      (o' : Manifold.Orientation (𝓡 3) M') (T' : RibbonGraphB.InManifold C o')
      (f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'), IsPairDiffeomorphism f T T' →
      ∀ (V V' : C) (z z' : k), IsRenormalizedValueAt k θ hF Λ t D (D / dm) T V z →
        IsRenormalizedValueAt k θ hF Λ t D (D / dm) T' V' z' → z = z' := by
  sorry

end Lyubashenko
