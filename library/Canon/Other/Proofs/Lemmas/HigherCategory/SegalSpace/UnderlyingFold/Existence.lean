import Canon.Other.Proofs.HigherCategory.SegalSpace.UnderlyingNFold
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.SliceSpread
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Step

/-!
# Underlying fold Segal spaces of diagrams of uple Segal spaces

An injectively fibrant diagram of `n`-uple Segal spaces is made constant above one direction after
another. The result is a diagram of `n`-fold Segal spaces whose values are the underlying ones of
those of the given diagram, with the Segal conditions along lines and the contractible values kept.

## Main results

* `Canon.vertexProducts.exists_underlying`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace Canon.vertexProducts

open MultiSimplicialSpace

variable {D : Type} [SmallCategory D] {n : ℕ} {X : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- The diagram generated at one index by an `n`-fold Segal space is constant above every
direction. -/
theorem isConstantAbove_sliceSpread {W : MultiSimplicialSpace.{u} n}
    (hW : W.IsNFoldSegalSpace) (d : D) (i : Fin n) :
    IsConstantAbove (sliceSpread d W) i := by
  rintro ⟨⟨d', ⟨v⟩⟩, hv⟩
  change IsWeakEquivalence
    ((Functor.const SimplexCategoryᵒᵖ).map
      (↾fun φ : ULift.{u} (d ⟶ d') ↦ ULift.up.{u} (φ.down ≫ 𝟙 d')) ⊗ₘ
      W.map (toZeroAbove i v).op)
  refine IsWeakEquivalence.tensorHom ?_ (hW.essentiallyConstant i v hv)
  have e : (↾fun φ : ULift.{u} (d ⟶ d') ↦ ULift.up.{u} (φ.down ≫ 𝟙 d')) = 𝟙 _ := by
    ext φ
    exact Category.comp_id φ.down
  rw [e, CategoryTheory.Functor.map_id]
  exact IsWeakEquivalence.id _

/-- An injectively fibrant diagram of `n`-uple Segal spaces receives a map from a diagram of their
underlying `n`-fold Segal spaces which keeps the Segal conditions along lines and contractible
values, and which is universal among diagrams constant above every direction. -/
theorem exists_underlying (hX : IsInjectivelyFibrant X)
    (hS : ∀ d, IsNUpleSegalSpace (Prod.sectR d _ ⋙ X)) :
    ∃ (U : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (η : U ⟶ X), IsInjectivelyFibrant U ∧
      (∀ d, IsUnderlyingNFold (Functor.whiskerLeft (Prod.sectR d _) η)) ∧
      (∀ L₁ : SimplexCategoryᵒᵖ ⥤ D,
        (∀ v, SimplicialSpace.IsSegalSpace (L₁ ⋙ Prod.sectL D v ⋙ X)) →
          ∀ v, SimplicialSpace.IsSegalSpace (L₁ ⋙ Prod.sectL D v ⋙ U)) ∧
      (∀ d, (∀ v, IsWeakEquivalence (terminal.from (X.obj (d, v)))) →
        ∀ v, IsWeakEquivalence (terminal.from (U.obj (d, v)))) ∧
      ∀ W, (∀ i, IsConstantAbove W i) → IsWeakEquivalence (mapSpace.postcomp W η) := by
  suffices ∀ m ≤ n, ∃ (U : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (η : U ⟶ X),
      IsInjectivelyFibrant U ∧ (∀ i : Fin n, (i : ℕ) < m → IsConstantAbove U i) ∧
      (∀ W, (∀ i, IsConstantAbove W i) → IsWeakEquivalence (mapSpace.postcomp W η)) ∧
      (∀ d, IsNUpleSegalSpace (Prod.sectR d _ ⋙ U)) ∧
      (∀ L₁ : SimplexCategoryᵒᵖ ⥤ D,
        (∀ v, SimplicialSpace.IsSegalSpace (L₁ ⋙ Prod.sectL D v ⋙ X)) →
          ∀ v, SimplicialSpace.IsSegalSpace (L₁ ⋙ Prod.sectL D v ⋙ U)) ∧
      ∀ d, (∀ v, IsWeakEquivalence (terminal.from (X.obj (d, v)))) →
        ∀ v, IsWeakEquivalence (terminal.from (U.obj (d, v))) by
    obtain ⟨U, η, hU, hc, hu, hs, hl, hp⟩ := this n le_rfl
    exact ⟨U, η, hU, fun d ↦
      { isNFold := ⟨hs d, fun i v hv ↦ hc i i.isLt ⟨(d, op v), hv⟩⟩
        fibrant_source := hU.sectR d
        fibrant_target := hX.sectR d
        universal := fun W hW ↦ (mapSpace.isWeakEquivalence_postcomp_sectR_iff W η).2
          (hu _ fun i ↦ isConstantAbove_sliceSpread hW d i) }, hl, hp, hu⟩
  intro m
  induction m with
  | zero =>
    exact fun _ ↦ ⟨X, 𝟙 X, hX, fun i h ↦ absurd h (Nat.not_lt_zero _),
      fun W _ ↦ (mapSpace.postcomp_id W X).symm ▸ IsWeakEquivalence.id _, hS,
      fun _ h ↦ h, fun _ h ↦ h⟩
  | succ m ih =>
    intro hm
    obtain ⟨U, η, hU, hc, hu, hs, hl, hp⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨U', ε, hU', -, -, hi, hlow, hu', hs', hl', hp'⟩ := exists_step hU (⟨m, hm⟩ : Fin n)
    refine ⟨U', ε ≫ η, hU', fun i h ↦ ?_, fun W hW ↦ ?_, hs' hs,
      fun L₁ h ↦ hl' L₁ (hl L₁ h), fun d h ↦ hp' d (hp d h)⟩
    · obtain h | h := (Nat.lt_succ_iff.1 h).lt_or_eq
      · exact hlow i h (hc i h)
      · exact (Fin.ext h : i = ⟨m, hm⟩) ▸ hi
    · rw [mapSpace.postcomp_comp]
      exact (hu' W (hW _)).comp (hu W hW)

end Canon.vertexProducts
