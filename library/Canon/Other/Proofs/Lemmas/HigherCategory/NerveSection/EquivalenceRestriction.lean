import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence

/-!
# Restriction of equivalences of sections

Equivalent sections stay equivalent pulled back along a map over the index and pushed along a map
of diagrams.

## Main results

* `Canon.NerveSection.IsEquivalentTo.pullback`, `Canon.NerveSection.IsEquivalentTo.push`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

/-- Equivalent sections stay equivalent pulled back along a map. -/
theorem NerveSection.IsEquivalentTo.pullback {I : Type} [SmallCategory I] {X X' : SSet.{0}}
    {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}} {s : NerveSection p F}
    {t : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (F.obj (NerveSection.chain p x).right).obj m}
    (h : s.IsEquivalentTo t) (φ : X' ⟶ X) :
    (s.pullback φ).IsEquivalentTo fun {m} x ↦ t (φ.app m x) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine ⟨{
    app := fun {m} x ↦ H.app ((φ ▷ (Δ[1] : SSet.{0})).app m x)
    compat := fun {m m'} g x ↦ (H.pullback (φ ▷ (Δ[1] : SSet.{0}))).compat g x },
    fun x ↦ h₀ _, fun x ↦ h₁ _, fun x ↦ ?_⟩
  have key : ∀ {y y' : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌}, y = y' →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌) y')) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌) y)) := by
    rintro y _ rfl hy
    exact hy
  refine key ?_ (hH (φ.app _ x))
  refine Prod.ext ?_ rfl
  show φ.app _ (X'.map _ x) = X.map _ (φ.app _ x)
  exact NatTrans.naturality_apply φ _ x

/-- Equivalent sections stay equivalent pushed along a map of diagrams. -/
theorem NerveSection.IsEquivalentTo.push {I : Type} [SmallCategory I] {X : SSet.{0}}
    {p : X ⟶ nerve I} {F F' : I ⥤ SSet.{u}} {s : NerveSection p F}
    {t : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (F.obj (NerveSection.chain p x).right).obj m}
    (h : s.IsEquivalentTo t) (φ : F ⟶ F') :
    (s.push φ).IsEquivalentTo fun {m} x ↦ (φ.app _).app m (t x) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  exact ⟨H.push φ, fun x ↦ congrArg _ (h₀ x), fun x ↦ congrArg _ (h₁ x),
    fun x ↦ SSet.isEquivalenceEdge_mk'_app (hH x) _⟩

end Canon
