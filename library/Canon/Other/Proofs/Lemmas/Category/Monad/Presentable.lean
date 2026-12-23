import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Algebras over cocontinuous monads on locally presentable categories

The category of algebras over a cocontinuous monad on a locally presentable category is locally
presentable: the free algebras on a presentable strong generator are one such generator.

Original citation: Adámek, Rosický, Locally presentable and accessible categories.
See more: Groth, A short course on ∞-categories, arXiv:1007.2925, Examples 3.4 (vi).
-/

universe v u

namespace Canon

open CategoryTheory Limits

/-- The category of algebras over a cocontinuous monad on a locally presentable category is locally
presentable. -/
theorem isLocallyPresentable_algebra {C : Type u} [Category.{v} C] [IsLocallyPresentable.{v} C]
    (T : Monad C) [PreservesColimitsOfSize.{v, v} (T : C ⥤ C)] :
    IsLocallyPresentable.{v} T.Algebra := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} C
  have : HasColimitsOfSize.{v, v} C := IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  have : HasColimitsOfSize.{v, v} T.Algebra :=
    hasColimits_of_hasColimits_createsColimits T.forget
  obtain ⟨P, _, hP, hPκ⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C κ).1 inferInstance
  let Q : ObjectProperty T.Algebra := ObjectProperty.ofObj fun G : Subtype P ↦ T.free.obj G.1
  have : T.forget.IsCardinalAccessible κ := ⟨fun J _ _ ↦ inferInstance⟩
  have hQ : ObjectProperty.Small.{v} Q := inferInstance
  refine ⟨κ, inferInstance,
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator T.Algebra κ).2
      ⟨Q, hQ, ObjectProperty.isStrongGenerator_iff.2 ⟨fun X Y f g h ↦ ?_, fun X Y i _ h ↦ ?_⟩, ?_⟩⟩
  · refine T.forget.map_injective (hP.isSeparating _ _ fun G hG x ↦ ?_)
    have hx := congrArg (T.adj.homEquiv G Y) (h _ ⟨⟨G, hG⟩⟩ ((T.adj.homEquiv G X).symm x))
    rwa [T.adj.homEquiv_naturality_right, T.adj.homEquiv_naturality_right,
      Equiv.apply_symm_apply] at hx
  · have := (ObjectProperty.isStrongGenerator_iff.1 hP).2 (T.forget.map i) fun G hG x ↦ by
      obtain ⟨l, hl⟩ := h _ ⟨⟨G, hG⟩⟩ ((T.adj.homEquiv G Y).symm x)
      exact ⟨T.adj.homEquiv G X l, (T.adj.homEquiv_naturality_right l i).symm.trans
        ((congrArg _ hl).trans (Equiv.apply_symm_apply _ _))⟩
    exact isIso_of_reflects_iso i T.forget
  · rintro _ ⟨G, hG⟩
    have : IsCardinalPresentable G κ := hPκ _ hG
    exact T.adj.isCardinalPresentable_leftAdjoint_obj κ G

end Canon
