import Canon.ClassicalLanglands.AssociatedBundlePullback
import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedPairing
import Canon.Lemmas.ClassicalLanglands.SquareRoot.LocallyBijective

/-!
# The bundle of a dual representation and pullback

Along an equivariant map of spaces with action, the identifications of the bundle of `V'` with
the dual of that of `V` are compatible with the comparison maps.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands.SquareRoot

open _root_.ClassicalLanglands _root_.ClassicalLanglands.SquareRoot

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

variable {Y Y₁ P P₁ : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (f₁ : Y₁ ⟶ Spec (.of k))
  (π : P ⟶ Y) (π₁ : P₁ ⟶ Y₁)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
  (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ g)
  (hequiv : α₁ ≫ q = productMap f f₁ π π₁ g hg q hq ≫ α)
  (hfix : ∀ (U : Y.Opens) (a : totalSections f π U),
    projMap (H := H) f π U a = actMap f π α hα U a → ∃! r : Γ(Y, U), toTotal f π U r = a)
  (hfix₁ : ∀ (U : Y₁.Opens) (a : totalSections f₁ π₁ U),
    projMap (H := H) f₁ π₁ U a = actMap f₁ π₁ α₁ hα₁ U a →
      ∃! r : Γ(Y₁, U), toTotal f₁ π₁ U r = a)

variable {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

lemma totalPullback_toTotal (U : Y.Opens) (r : Γ(Y, U)) :
    totalPullback f f₁ π π₁ g hg q hq U (toTotal f π U r) =
      toTotal f₁ π₁ (g ⁻¹ᵁ U) ((g.app U).hom r) :=
  totalPullback_app f f₁ π π₁ g hg q hq U r

/-- The pairing of sections commutes with pullback. -/
theorem sectionPairing_equivariantPullback (U : Y.Opens)
    (s' : equivariantSections f π α hα V' U) (s : equivariantSections f π α hα V U) :
    (g.app U).hom (sectionPairing f π α hα B hB hfix U s' s) =
      sectionPairing f₁ π₁ α₁ hα₁ B hB hfix₁ (g ⁻¹ᵁ U)
        (equivariantPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V' U s')
        (equivariantPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V U s) := by
  refine app_injective f₁ π₁ α₁ hα₁ hfix₁ (g ⁻¹ᵁ U) ?_
  rw [app_sectionPairing, ← totalPullback_toTotal f f₁ π π₁ g hg q hq U, app_sectionPairing]
  exact (pairTensor_rTensor B (totalPullback f f₁ π π₁ g hg q hq U) s'.1 s.1).symm

end SatakeTheory.RankOne.ClassicalLanglands.SquareRoot
