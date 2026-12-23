import Canon.Lemmas.MainEquivalence.Push.PairAtlas
import Canon.Lemmas.MainEquivalence.Push.PushPrestack

/-!
# Coordinates of free atlases of the bundles with a given push

Let `V₀` be the push of a bundle `V` for `M` along a section of a line, with a free atlas of the
bundles of type `V₀`. If the bundles of type `V` have a free atlas that is an affine space over the
base of `V`, then so have the bundles of type `V` with a push to the given atlas.

## Main result

* `MainEquivalence.TypePush.exists_pairAtlas`: free atlases with coordinates over the base.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsTheory.BunPicard
open BunUnipotent (IsFreeExtension)

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
  {c : Contraction P} {c' : Contraction M} {V V₁ : BunPoint X M}

/-- **Free atlases of the bundles of a type with a push** to a free atlas are affine spaces over the
base of the type, if the bundles of this type have such an atlas. -/
theorem TypePush.exists_pairAtlas (hc : c.IsCompatible c' π) (t : TypePush c' V V₁)
    {E₁ : BundlesOfType X π V₁} (hE₁ : IsFreeAtlas (BundlesOfType.toAlgebra X π V₁) E₁)
    {b : BundlesOfType X π V} (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) {n : ℕ}
    {y : Fin n → b.right.algebra} (hy : IsFreeExtension b.hom.map y) :
    ∃ (z : (t.pushPrestack c E₁).obj) (N : ℕ) (x : Fin N → z.1.right.algebra),
      IsFreeAtlas (t.pushPrestack c E₁).p z ∧ IsFreeAtlas (BundlesOfType.toAlgebra X π V) z.1 ∧
        IsFreeExtension z.1.hom.map x := by
  obtain ⟨z, m, N, x, hz, hz', hx⟩ := t.exists_isFreeAtlas_pushes hc hE₁ hb
  have h := hy.trans hx
  rw [show b.hom.map ≫ m.right.map = z.1.hom.map from
    congrArg BunPoint.Hom.map (StructuredArrow.w m)] at h
  exact ⟨z, _, _, hz, hz', h⟩

end MainEquivalence
