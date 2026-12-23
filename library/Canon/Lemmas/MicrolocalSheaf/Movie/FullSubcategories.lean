import Canon.Lemmas.MicrolocalSheaf.Transform.ModelEquivalence

/-!
# Equivalences between classes of sheaves as equivalences of full subcategories

A functor that is an equivalence between two classes of objects restricts to an equivalence of the
full subcategories. The class of the objects with micro-support in a given set of covectors is
stable under shifts.

## Main statements

* `CategoryTheory.Functor.IsEquivalenceOn.isEquivalence`.
* `MicrolocalSheaf.isStableUnderShift_microClass`.
-/

universe w u

open CategoryTheory

noncomputable section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] {F : C ⥤ D}
  {P : ObjectProperty C} {Q : ObjectProperty D}

/-- An equivalence between two classes of objects is an equivalence of the full subcategories. -/
theorem IsEquivalenceOn.isEquivalence (h : F.IsEquivalenceOn P Q) :
    (Q.lift (P.ι ⋙ F) fun X ↦ h.mapsTo X.1 X.2).IsEquivalence where
  faithful := ⟨fun {X Y} f g hfg ↦ P.ι.map_injective
    ((h.isHomBijective X.1 Y.1 X.2 Y.2).map_bijective.1 (congrArg Q.ι.map hfg))⟩
  full := ⟨fun {X Y} f ↦ by
    obtain ⟨g, hg⟩ := (h.isHomBijective X.1 Y.1 X.2 Y.2).map_bijective.2 (Q.ι.map f)
    exact ⟨P.homMk g, Q.ι.map_injective hg⟩⟩
  essSurj := ⟨fun Y ↦ by
    obtain ⟨X, hX, ⟨e⟩⟩ := h.exists_obj Y.1 Y.2
    exact ⟨⟨X, hX⟩, ⟨Q.isoMk e⟩⟩⟩

end CategoryTheory.Functor

namespace MicrolocalSheaf

variable {k : Type u} [Ring k]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))]

/-- The bounded objects with micro-support in a set of covectors are stable under shifts. -/
instance isStableUnderShift_microClass (Γ : Set (Manifold.CotangentBundle I M)) :
    (microClass (k := k) I Γ).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift F hF := ⟨hF.1.shift n, by rw [microSupport_shift]; exact hF.2⟩ }

end MicrolocalSheaf
