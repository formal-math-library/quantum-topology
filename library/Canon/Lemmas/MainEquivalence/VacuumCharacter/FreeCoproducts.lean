import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras

/-!
# Points with free coproducts

Let a point `a₀` of a prestack have a coproduct with every point `a`, over a free extension of the
algebra of `a`: the pairs of `a₀` and `a` form an affine space. Then `a₀` lifts along surjections.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_comp_eq_id`: a point that contains `a₀` maps to it.
-/

universe u

open CategoryTheory BunUnipotent

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {a₀ : X.obj} {N : ℕ}

/-- Morphisms of points factor uniquely when the maps of their algebras do. -/
theorem existsUnique_comp_eq {a b c : X.obj} (m : a ⟶ b) (n : a ⟶ c) (f : X.p.obj b ⟶ X.p.obj c)
    (h : X.p.map n = X.p.map m ≫ f) : ∃! t : b ⟶ c, X.p.map t = f ∧ m ≫ t = n := by
  have := X.isStronglyCocartesian m
  have := IsHomLift.map X.p n
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ :=
    Functor.IsStronglyCocartesian.universal_property X.p (X.p.map m) m f (X.p.map n) h n
  exact ⟨t, ⟨(IsHomLift.eq_of_isHomLift X.p f t).symm, ht'⟩, fun t' ⟨h₁, h₂⟩ ↦
    hu t' ⟨h₁ ▸ IsHomLift.map X.p t', h₂⟩⟩

/-- **Points with free coproducts lift along surjections.** -/
theorem exists_comp_eq_id
    (h : ∀ a : X.obj, ∃ (b : X.obj) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin N → X.p.obj b),
      IsFreeExtension (X.p.map m₁) x ∧ ∀ {y : X.obj} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
        ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)
    {a : X.obj} (ε : a ⟶ a₀) (hε : Function.Surjective (X.p.map ε)) :
    ∃ φ : a₀ ⟶ a, φ ≫ ε = 𝟙 a₀ := by
  obtain ⟨b, m₁, m₀, x, hx, hb⟩ := h a
  obtain ⟨t, ⟨h₁, h₀⟩, -⟩ := hb ε (𝟙 a₀)
  choose z hz using fun i ↦ hε (X.p.map t (x i))
  obtain ⟨σ, ⟨hσ, hσx⟩, -⟩ := hx _ (𝟙 _) z
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := existsUnique_comp_eq m₁ (𝟙 a) σ ((X.p.map_id a).trans hσ.symm)
  have hmap : X.p.map m₁ ≫ X.p.map t = X.p.map ε := by rw [← X.p.map_comp, h₁]
  have hst : s ≫ ε = t := by
    refine (existsUnique_comp_eq m₁ ε (X.p.map t) hmap.symm).unique ⟨?_, ?_⟩ ⟨rfl, h₁⟩
    · refine (hx _ (X.p.map ε) fun i ↦ X.p.map t (x i)).unique ⟨?_, fun i ↦ ?_⟩
        ⟨hmap, fun i ↦ rfl⟩
      · rw [← X.p.map_comp, ← Category.assoc, hs', Category.id_comp]
      · rw [X.p.map_comp, hs]
        exact (congrArg (X.p.map ε) (hσx i)).trans (hz i)
    · rw [← Category.assoc, hs', Category.id_comp]
  exact ⟨m₀ ≫ s, by rw [Category.assoc, hst, h₀]⟩

end DerivedGeometry.ClassicalPrestack
