import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick

/-!
# Coproducts under a fully faithful right adjoint

Let an exact functor `L` preserve coproducts and have a fully faithful right adjoint `R`.  Then `L`
kills the cone of the comparison map `∐ R E ⟶ R (∐ E)`.  If the cone is zero, and all maps from an
object `M` to `∐ R E` factor through finitely many summands, then so do those from `L M` to `∐ E`.

## Main results

* `SatakeTheory.MainEquivalence.isIso_sigmaComparison_of_isZero`
* `SatakeTheory.MainEquivalence.exists_sigmaRestrict_eq_of_adjunction`
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] {D : Type u'} [Category.{v'} D]
  [HasCoproducts.{w} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {J : Type w} (E : J → D)

include adj

/-- A functor that preserves coproducts inverts the comparison maps of a fully faithful right
adjoint. -/
theorem isIso_map_sigmaComparison [IsIso adj.counit]
    [PreservesColimit (Discrete.functor fun j => R.obj (E j)) L] :
    IsIso (L.map (sigmaComparison R E)) := by
  have h : sigmaComparison L (fun j => R.obj (E j)) ≫ L.map (sigmaComparison R E) ≫
      adj.counit.app (∐ E) = Limits.Sigma.map fun j => adj.counit.app (E j) := by
    refine Sigma.hom_ext _ _ fun j => ?_
    rw [ι_comp_sigmaComparison_assoc, ← L.map_comp_assoc, ι_comp_sigmaComparison, Sigma.ι_map]
    exact adj.counit.naturality (Sigma.ι E j)
  have h₁ : IsIso (sigmaComparison L (fun j => R.obj (E j)) ≫ L.map (sigmaComparison R E) ≫
      adj.counit.app (∐ E)) := h ▸ inferInstance
  have h₂ := IsIso.of_isIso_comp_left (sigmaComparison L fun j => R.obj (E j))
    (L.map (sigmaComparison R E) ≫ adj.counit.app (∐ E))
  exact IsIso.of_isIso_comp_right _ (adj.counit.app (∐ E))

variable [Preadditive C] [Preadditive D]

/-- **Maps to a coproduct that the right adjoint preserves** factor through finitely many summands,
if the corresponding maps do. -/
theorem exists_sigmaRestrict_eq_of_adjunction [R.Additive] [IsIso (sigmaComparison R E)] {M : C}
    (h : ∀ f : M ⟶ ∐ fun j => R.obj (E j), ∃ s, f ≫ sigmaRestrict _ s = f)
    (f : L.obj M ⟶ ∐ E) : ∃ s, f ≫ sigmaRestrict E s = f := by
  obtain ⟨s, hs⟩ := h (adj.homEquiv _ _ f ≫ inv (sigmaComparison R E))
  have key : sigmaComparison R E ≫ R.map (sigmaRestrict E s) =
      sigmaRestrict (fun j => R.obj (E j)) s ≫ sigmaComparison R E := by
    refine Sigma.hom_ext _ _ fun j => ?_
    rw [ι_comp_sigmaComparison_assoc, ← R.map_comp, ← Category.assoc]
    by_cases hj : j ∈ s
    · rw [ι_sigmaRestrict_of_mem _ hj, ι_sigmaRestrict_of_mem _ hj, ι_comp_sigmaComparison]
    · rw [ι_sigmaRestrict_of_notMem _ hj, ι_sigmaRestrict_of_notMem _ hj, R.map_zero, zero_comp]
  refine ⟨s, (adj.homEquiv _ _).injective ?_⟩
  rw [adj.homEquiv_naturality_right, (IsIso.eq_inv_comp _).2 key, ← Category.assoc,
    ← Category.assoc, hs]
  simp

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **A fully faithful right adjoint preserves a coproduct** if the left adjoint does not kill the
cone of the comparison map, unless it is zero. -/
theorem isIso_sigmaComparison_of_isZero [IsIso adj.counit] [L.CommShift ℤ] [L.IsTriangulated]
    [PreservesColimit (Discrete.functor fun j => R.obj (E j)) L]
    (h : ∀ (Z : C) (g : R.obj (∐ E) ⟶ Z) (δ : Z ⟶ (∐ fun j => R.obj (E j))⟦(1 : ℤ)⟧),
      Triangle.mk (sigmaComparison R E) g δ ∈ distTriang C → IsZero (L.obj Z) → IsZero Z) :
    IsIso (sigmaComparison R E) := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle (sigmaComparison R E)
  have := isIso_map_sigmaComparison adj E
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (h Z g δ hT
    ((Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hT)).2 this))

end SatakeTheory.MainEquivalence
