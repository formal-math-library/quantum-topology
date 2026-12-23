import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

universe u

namespace Canon.Models.CoherentNerve

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra SSet
open SSet.modelCategoryQuillen

/-- An anodyne extension has the left lifting property against the map from a Kan complex to
the point, so every map from its source into a Kan complex extends along it. -/
theorem exists_extension_of_anodyne {A B Z : SSet.{u}} {j : A ⟶ B}
    (hj : anodyneExtensions j) [KanComplex Z] (f : A ⟶ Z) :
    ∃ g : B ⟶ Z, j ≫ g = f := by
  have hp : Fibration (terminal.from Z) := inferInstance
  rw [HomotopicalAlgebra.fibration_iff] at hp
  have := hj _ hp
  have sq : CommSq f j (terminal.from Z) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- The open box `A × Δ[1] ∪ X × Λ[1, k]` inside `X ⊗ Δ[1]` (an arbitrary subcomplex `A`, the
face `Λ[1, k]` of `Δ[1]` kept) is an anodyne extension: the key step of HTT 1.1.5.10. -/
theorem anodyneExtensions_openBox {X : SSet.{u}} (A : X.Subcomplex) (k : Fin 2) :
    anodyneExtensions (A.unionProd Λ[1, k]).ι :=
  anodyneExtensions_unionProd_ι A _ (anodyneExtensions.horn_ι k)

/-- Every map from an open box `A × Δ[1] ∪ X × Λ[1, k]` into a Kan complex extends to the
cube `X ⊗ Δ[1]`: the extension step of HTT 1.1.5.10. -/
theorem exists_extension_openBox {X Z : SSet.{u}} [KanComplex Z] (A : X.Subcomplex)
    (k : Fin 2) (f : (A.unionProd Λ[1, k] : SSet.{u}) ⟶ Z) :
    ∃ g : X ⊗ Δ[1] ⟶ Z, (A.unionProd Λ[1, k]).ι ≫ g = f :=
  exists_extension_of_anodyne (anodyneExtensions_openBox A k) f

end Canon.Models.CoherentNerve
