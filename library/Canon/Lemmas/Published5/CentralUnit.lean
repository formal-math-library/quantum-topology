/-
The part of degree one of a central extension as a module category.
-/
import Canon.Lemmas.Published5.CentralComponent
import Canon.Lemmas.TensorCat.GradedExtension.Invertible

/-!
# The part of degree one of a central extension

* `Published5.CentralStructure.unitFunctor`: the embedding of `C`, as a functor of bimodule
  categories from `C` to the part of degree one with the right action given by the braiding.
-/

noncomputable section

namespace Published5.CentralStructure

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  [BraidedCategory C.carrier] {E : GradedExtension C G} (s : CentralStructure E.incl)

/-- The embedding of `C` as a functor from `C` to the part of degree one. It commutes with the left
actions by its tensorator, and with the right actions by its tensorator and the half-braiding. -/
def unitFunctor : FinBimodCat.regular C ⟶ (moduleComponent E 1).revBimod where
  toFunctor := E.ι
  leftLinear :=
    { μₗ := fun c d => ObjectProperty.homMk (μ E.incl c d)
      δₗ := fun c d => ObjectProperty.homMk (δ E.incl c d)
      μₗ_naturality_left := E.ιBimod.leftLinear.μₗ_naturality_left
      μₗ_naturality_right := E.ιBimod.leftLinear.μₗ_naturality_right
      μₗ_associativity := E.ιBimod.leftLinear.μₗ_associativity
      μₗ_unitality := E.ιBimod.leftLinear.μₗ_unitality
      δₗ_naturality_left := E.ιBimod.leftLinear.δₗ_naturality_left
      δₗ_naturality_right := E.ιBimod.leftLinear.δₗ_naturality_right
      δₗ_associativity := E.ιBimod.leftLinear.δₗ_associativity
      δₗ_unitality_inv := E.ιBimod.leftLinear.δₗ_unitality_inv
      μₗ_comp_δₗ := E.ιBimod.leftLinear.μₗ_comp_δₗ
      δₗ_comp_μₗ := E.ιBimod.leftLinear.δₗ_comp_μₗ }
  rightLinear :=
    { μᵣ := fun d c =>
        ObjectProperty.homMk ((s.halfBraiding c (E.incl.obj d)).hom ≫ μ E.incl d c)
      δᵣ := fun d c =>
        ObjectProperty.homMk (δ E.incl d c ≫ (s.halfBraiding c (E.incl.obj d)).inv)
      μᵣ_naturality_left := (E.ιBimod ≫ s.ofComponent 1).rightLinear.μᵣ_naturality_left
      μᵣ_naturality_right := (E.ιBimod ≫ s.ofComponent 1).rightLinear.μᵣ_naturality_right
      μᵣ_associativity := (E.ιBimod ≫ s.ofComponent 1).rightLinear.μᵣ_associativity
      μᵣ_unitality := (E.ιBimod ≫ s.ofComponent 1).rightLinear.μᵣ_unitality
      δᵣ_naturality_left := (E.ιBimod ≫ s.ofComponent 1).rightLinear.δᵣ_naturality_left
      δᵣ_naturality_right := (E.ιBimod ≫ s.ofComponent 1).rightLinear.δᵣ_naturality_right
      δᵣ_associativity := (E.ιBimod ≫ s.ofComponent 1).rightLinear.δᵣ_associativity
      δᵣ_unitality_inv := (E.ιBimod ≫ s.ofComponent 1).rightLinear.δᵣ_unitality_inv
      μᵣ_comp_δᵣ := (E.ιBimod ≫ s.ofComponent 1).rightLinear.μᵣ_comp_δᵣ
      δᵣ_comp_μᵣ := (E.ιBimod ≫ s.ofComponent 1).rightLinear.δᵣ_comp_μᵣ }
  isRightExactLinear := E.ιBimod.isRightExactLinear
  middle (c d e : C.carrier) := ObjectProperty.hom_ext _ (s.δ_halfBraiding c d e)

end Published5.CentralStructure

end
