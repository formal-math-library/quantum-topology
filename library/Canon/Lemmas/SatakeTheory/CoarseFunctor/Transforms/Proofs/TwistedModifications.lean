import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals

/-!
# Tensor products of crystals given by modifications

The tensor product of a crystal that is given by modifications with a crystal on the scheme of types
is given by the same modifications.

## Main definitions

* `SatakeTheory.Transforms.LocalModification.tensor`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory
open AlgebraicGeometry (Spec)

namespace SatakeTheory.Transforms.LocalModification

variable {k : Type u} [Field k] [CharZero k] {Γ : Over (Spec (.of k))} {E B Z : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory} {A : Type u} [CommRing A]
  [Algebra k A] {N : Crystals B} {P : Crystals E} {ν : A →ₐ[k] End N} {π : A →ₐ[k] End P}
  {U : Γ.left.Opens} {K : Crystals (schemePoints (openPart U))}
  (M : LocalModification s t ν π U K) (L : Crystals (schemePoints Γ))

/-- Tensor products with crystals on the types are given by the same modifications. -/
theorem isModified_tensor : IsModified M.forget M.type M.result ((openPull U).obj L ⊗ K) ν
    (mapAction (Crystals.pull M.inclusion) (tensorAction ((Crystals.pull t).obj L) π)) where
  isFormallySmooth := M.isModified.isFormallySmooth
  isDetermined := M.isModified.isDetermined
  exists_iso e he p := by
    obtain ⟨w, f, hf, hp, (h : ActionIso _ _)⟩ := M.isModified.exists_iso e he p
    have h₀ : Crystals.pull t ⋙ Crystals.pull M.inclusion = openPull U ⋙ Crystals.pull M.type :=
      (Crystals.pull_comp _ _).symm.trans
        ((congrArg Crystals.pull M.inclusion_comp).trans (Crystals.pull_comp _ _))
    have h₁ : Crystals.pull M.type ⋙ atPoint M.forget w = atPoint (M.forget.comp M.type) w :=
      (Crystals.pull_comp _ _).symm
    have i : (atPoint M.forget w).obj ((Crystals.pull M.inclusion).obj ((Crystals.pull t).obj L)) ≅
        (atPoint (M.forget.comp M.type) w).obj ((openPull U).obj L) :=
      (atPoint M.forget w).mapIso (eqToIso (Functor.congr_obj h₀ L)) ≪≫
        eqToIso (Functor.congr_obj h₁ _)
    have h₂ := ((actionIso_pull_tensor M.inclusion ((Crystals.pull t).obj L) π).map
      (atPoint M.forget w)).trans (actionIso_pull_tensor _ _ _)
    exact ⟨w, f, hf, hp, (h₂.trans (h.tensor i)).trans ((actionIso_tensor_tensor _ _ _).trans
      (.tensor (Functor.Monoidal.μIso (atPoint (M.forget.comp M.type) w) _ _) (.refl _)))⟩

/-- **Tensor products** of crystals given by modifications with crystals on the types. -/
def tensor : LocalModification s t ν (tensorAction ((Crystals.pull t).obj L) π) U
    ((openPull U).obj L ⊗ K) where
  part := M.part
  points := M.points
  inclusion := M.inclusion
  type := M.type
  isProduct := M.isProduct
  inclusion_comp := M.inclusion_comp
  forget := M.forget
  result := M.result
  isModified := M.isModified_tensor L

end SatakeTheory.Transforms.LocalModification

end
