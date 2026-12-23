import Canon.Lemmas.HigherCat.InvertibleComponent
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Invertible arrows of discrete nerves

An arrow of a category is invertible in the discrete nerve of the category if and only if it is an
isomorphism (`isInvertible_nerve_iff`). In every simplicial space the restriction of an invertible
arrow is invertible (`isInvertible_restrict`).
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published3

/-- The restriction of an invertible arrow along a map from `⦋1⦌` to `⦋1⦌` is invertible: it is the
arrow itself or an identity. -/
theorem isInvertible_restrict {Y : SimplicialObject SSet.{u}} {f : (Y _⦋1⦌) _⦋0⦌}
    (hf : IsInvertible Y f) (θ : ⦋1⦌ ⟶ ⦋1⦌) :
    IsInvertible Y ((Y.map θ.op).app (op ⦋0⦌) f) := by
  by_cases hθ : Function.Injective θ.toOrderHom
  · have : Mono θ := SimplexCategory.mono_iff_injective.2 hθ
    rwa [SimplexCategory.eq_id_of_mono θ, op_id, Y.map_id]
  · obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [op_comp, Y.map_comp]
    exact isInvertible_degenerate Y _

variable {C : Type u} [Category.{v} C]

/-- An arrow of a category is invertible in the discrete nerve of the category if and only if it is
an isomorphism. -/
theorem isInvertible_nerve_iff {x y : C} (f : x ⟶ y) :
    IsInvertible (nerve C ⋙ SimplicialObject.const _)
      (show ((nerve C ⋙ SimplicialObject.const _) _⦋1⦌) _⦋0⦌ from ComposableArrows.mk₁ f) ↔
      IsIso f := by
  have key {a b a' b' : C} (p : a ⟶ b) (q : a' ⟶ b')
      (h : ComposableArrows.mk₁ p = ComposableArrows.mk₁ q) : Arrow.mk p = Arrow.mk q :=
    congrArg ComposableArrows.arrowEquiv h
  rw [← HoArrow.isIso_ofEdge_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, h, hh⟩
    rw [HoArrow.isComposite_iff_exists_triangle (hasConstantPaths_discrete _)] at hg hh
    obtain ⟨s, hs, -, hs'⟩ := hg
    obtain ⟨t, -, ht, ht'⟩ := hh
    rw [HoArrow.id_eq_ofEdge] at hs' ht'
    replace hs := HoArrow.ofEdge_injective_discrete _ hs
    replace hs' := HoArrow.ofEdge_injective_discrete _ hs'
    replace ht := HoArrow.ofEdge_injective_discrete _ ht
    replace ht' := HoArrow.ofEdge_injective_discrete _ ht'
    obtain ⟨x₀, x₁, x₂, a, b, rfl⟩ := ComposableArrows.mk₂_surjective s
    obtain ⟨y₀, y₁, y₂, c, d, rfl⟩ := ComposableArrows.mk₂_surjective t
    have e₁ := key _ _ (hs.trans (nerve.δ₂_mk₂_eq a b))
    have e₂ := key _ _ (ht.trans (nerve.δ₀_mk₂_eq c d))
    have e₃ := key _ _ ((nerve.σ₀_mk₀_eq x).symm.trans (hs'.trans (nerve.δ₁_mk₂_eq a b)))
    have e₄ := key _ _ ((nerve.σ₀_mk₀_eq y).symm.trans (ht'.trans (nerve.δ₁_mk₂_eq c d)))
    cases e₁
    cases e₂
    obtain rfl : x = x₂ := congrArg Comma.right e₃
    obtain rfl : y = y₀ := congrArg Comma.left e₄
    rw [Arrow.mk_inj] at e₃ e₄
    have := IsSplitMono.mk' ⟨b, e₃.symm⟩
    have := IsSplitEpi.mk' ⟨c, e₄.symm⟩
    exact isIso_of_mono_of_isSplitEpi f
  · intro hf
    have h {a b c : C} (p : a ⟶ b) (q : b ⟶ c) :
        HoArrow.IsComposite (X := nerve C ⋙ SimplicialObject.const _)
          (HoArrow.ofEdge (ComposableArrows.mk₁ p)) (HoArrow.ofEdge (ComposableArrows.mk₁ q))
          (HoArrow.ofEdge (ComposableArrows.mk₁ (p ≫ q))) := by
      rw [← nerve.δ₂_mk₂_eq p q, ← nerve.δ₀_mk₂_eq p q, ← nerve.δ₁_mk₂_eq p q]
      exact HoArrow.isComposite_of_triangle (X := nerve C ⋙ SimplicialObject.const _)
        (ComposableArrows.mk₂ p q)
    have h₁ := h f (inv f)
    have h₂ := h (inv f) f
    rw [IsIso.hom_inv_id, ← nerve.σ₀_mk₀_eq] at h₁
    rw [IsIso.inv_hom_id, ← nerve.σ₀_mk₀_eq] at h₂
    exact ⟨⟨_, (congrArg (HoArrow.IsComposite _ _) (HoArrow.id_eq_ofEdge _)).mpr h₁⟩, _,
      (congrArg (HoArrow.IsComposite _ _) (HoArrow.id_eq_ofEdge _)).mpr h₂⟩

end Published3
