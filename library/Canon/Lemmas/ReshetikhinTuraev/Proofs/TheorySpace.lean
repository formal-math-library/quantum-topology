import Canon.DefectTQFT.AGS.MappingClassAction.Proofs
import Canon.Lemmas.AGS.CoendExistence
import Canon.ReshetikhinTuraev.StateSpace.Proofs

/-!
# The space of a closed surface in a Reshetikhin–Turaev theory

`ReshetikhinTuraev.stateSpace k C g` is defined as a space of morphisms of the modular category
`C`.  Every Reshetikhin–Turaev theory of `C`, a functor on the bordisms with ribbon graphs, gives
the closed surfaces of genus `g` without marked points this space, up to linear isomorphism.

## Main results

* `ReshetikhinTuraev.nonempty_stateSpace_equiv_obj`: the isomorphism.
* `ReshetikhinTuraev.natCast_finrank_obj`: the Verlinde formula for the dimension of the space that
  the theory gives to a closed surface.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat (IsFusion IsModular premodularDim ribbonScalarDim)

namespace ReshetikhinTuraev

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [HasFiniteBiproducts C] [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ}

/-- **A Reshetikhin–Turaev theory gives a closed surface of genus `g` the state space of genus
`g`**, whatever its Lagrangian subspace is. -/
theorem nonempty_stateSpace_equiv_obj [RightRigidCategory C] [Finite (TensorCat.SimpleClass C)]
    (hθ : IsModular ℂ θ) (hD : D ^ 2 = premodularDim ℂ θ) (Z : DefectTQFT.RTTheory ℂ θ D)
    (S : DGGPR.DecoratedSurface C) (hS : S.marks = ∅) {g : ℕ}
    (hg : Surface.IsOfType S.surface.carrier g 0 0) :
    Nonempty (stateSpace ℂ C g ≃ₗ[ℂ] Z.obj S) := by
  obtain ⟨F⟩ := AGS.nonempty_coendAlgebra_of_isFusion (k := ℂ) (C := C)
  obtain ⟨_, h⟩ := DefectTQFT.AGS.acts_of_isModular hθ F
  obtain ⟨⟨π, hπ⟩, h⟩ := h g
  obtain ⟨⟨e⟩, h⟩ := h π hπ S hS hg
  obtain ⟨-, _, _, -, -, -, -, h⟩ := h e
  obtain ⟨L, -⟩ := (h D hD).2 Z
  exact ⟨L⟩

/-- **The Verlinde formula in a Reshetikhin–Turaev theory**: the space of a closed surface of
genus `g` has dimension `∑ (D / d(a)) ^ (2 g - 2)`, the sum running over the classes `a` of simple
objects. -/
theorem natCast_finrank_obj [RigidCategory C] [Fintype (TensorCat.SimpleClass C)]
    (hθ : IsModular ℂ θ) (hD : D ^ 2 = premodularDim ℂ θ) (Z : DefectTQFT.RTTheory ℂ θ D)
    (S : DGGPR.DecoratedSurface C) (hS : S.marks = ∅) {g : ℕ}
    (hg : Surface.IsOfType S.surface.carrier g 0 0) :
    (Module.finrank ℂ (Z.obj S) : ℂ) =
      ∑ a : TensorCat.SimpleClass C, (D / ribbonScalarDim ℂ θ a.out) ^ (2 * (g : ℤ) - 2) := by
  obtain ⟨L⟩ := nonempty_stateSpace_equiv_obj hθ hD Z S hS hg
  rw [← L.finrank_eq]
  exact (natCast_finrank_stateSpace_proved θ hθ D hD g).2.2.2.1

end ReshetikhinTuraev
