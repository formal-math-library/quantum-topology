import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Weak equivalences satisfy two out of six

If two composites of three maps of simplicial sets in a row are weak equivalences, the middle map
is one, hence so are the outer two.

## Main results

* `Canon.IsWeakEquivalence.of_comp_comp`
-/

open CategoryTheory MonoidalCategory

universe u

namespace Canon.IsWeakEquivalence

/-- If both composites of three maps in a row are weak equivalences, the first map is one. -/
theorem of_comp_comp {X Y Z W : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W}
    (hfg : IsWeakEquivalence (f ≫ g)) (hgh : IsWeakEquivalence (g ≫ h)) : IsWeakEquivalence f := by
  refine (comp_iff_left (g := g) fun K hK ↦ ?_).1 hfg
  have comp : ∀ {A B C : SSet.{u}} (a : A ⟶ B) (b : B ⟶ C),
      SSet.mapπ₀ ((MonoidalClosed.pre (a ≫ b)).app K) =
        SSet.mapπ₀ ((MonoidalClosed.pre a).app K) ∘ SSet.mapπ₀ ((MonoidalClosed.pre b).app K) :=
    fun {_ _ _} a b ↦ funext fun x ↦ by simp
  have h₁ := hfg K hK
  have h₂ := hgh K hK
  rw [comp] at h₁ h₂
  exact ⟨h₁.1.of_comp, h₂.2.of_comp⟩

end Canon.IsWeakEquivalence
