/-
A natural transformation between two right adjoints of the same functor that is compatible
with the units is invertible.
-/
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Comparing two right adjoints

Let `π ⊣ η`, `Λ ⊣ Ψ` and `Λ ⋙ π ⊣ R` be adjunctions. Then `η ⋙ Ψ` and `R` are both right
adjoint to `Λ ⋙ π`, hence isomorphic.

* `CategoryTheory.Adjunction.isIso_app_comp_map_counit`: a natural transformation
  `σ : Ψ ⟶ π ⋙ R` that takes the unit of `Λ ⊣ Ψ` to the unit of `Λ ⋙ π ⊣ R` induces this
  isomorphism: the composites `Ψ (η b) ⟶ R (π (η b)) ⟶ R b` of `σ` and the counit of `π ⊣ η`
  are invertible.
-/

namespace CategoryTheory.Adjunction

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {G : Type u₁} [Category.{v₁} G] {B : Type u₂} [Category.{v₂} B]
  {N : Type u₃} [Category.{v₃} N]

/-- Let `π ⊣ η`, `Λ ⊣ Ψ` and `Λ ⋙ π ⊣ R` be adjunctions and let `σ : Ψ ⟶ π ⋙ R` be a natural
transformation that takes the unit of `Λ ⊣ Ψ` to the unit of `Λ ⋙ π ⊣ R`. Then for every
object `b` the composite `Ψ (η b) ⟶ R (π (η b)) ⟶ R b` of `σ` and the counit of `π ⊣ η` is an
isomorphism: it is the component at `b` of the canonical isomorphism between the two right
adjoints `η ⋙ Ψ` and `R` of `Λ ⋙ π`. -/
theorem isIso_app_comp_map_counit {π : G ⥤ B} {η : B ⥤ G} (adjπ : π ⊣ η) {Λ : N ⥤ G}
    {Ψ : G ⥤ N} (adjA : Λ ⊣ Ψ) {R : B ⥤ N} (adjP : Λ ⋙ π ⊣ R) (σ : Ψ ⟶ π ⋙ R)
    (hσ : ∀ n : N, adjA.unit.app n ≫ σ.app (Λ.obj n) = adjP.unit.app n) (b : B) :
    IsIso (σ.app (η.obj b) ≫ R.map (adjπ.counit.app b)) := by
  have claim : ∀ z : G, π.map (Λ.map (σ.app z)) ≫ adjP.counit.app (π.obj z) =
      π.map (adjA.counit.app z) := by
    intro z
    apply (adjP.homEquiv _ _).injective
    have h1 := σ.naturality (adjA.counit.app z)
    have h2 := adjA.right_triangle_components z
    have h3 := adjP.right_triangle_components (π.obj z)
    have h4 := adjP.unit.naturality (σ.app z)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h1 h3 h4
    have lhs : adjP.unit.app (Ψ.obj z) ≫
        R.map (π.map (Λ.map (σ.app z)) ≫ adjP.counit.app (π.obj z)) = σ.app z := by
      rw [Functor.map_comp, ← reassoc_of% h4, h3, Category.comp_id]
    have rhs : adjP.unit.app (Ψ.obj z) ≫ R.map (π.map (adjA.counit.app z)) = σ.app z := by
      rw [← hσ, Category.assoc, ← h1, reassoc_of% h2]
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact lhs.trans rhs.symm
  have key : σ.app (η.obj b) ≫ R.map (adjπ.counit.app b) =
      ((adjA.comp adjπ).rightAdjointUniq adjP).hom.app b := by
    apply (adjP.homEquiv _ _).symm.injective
    have h1 := adjP.counit.naturality (adjπ.counit.app b)
    have h2 := Adjunction.rightAdjointUniq_hom_app_counit (adjA.comp adjπ) adjP b
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h1 h2
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, Category.assoc,
      Functor.id_obj]
    rw [h1, reassoc_of% claim (η.obj b), h2]
    simp
  rw [key]
  infer_instance

end CategoryTheory.Adjunction
