/-
The system of 6j-symbols of a relative spherical category.
-/
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Orthonormality
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Splitting
import Canon.Lemmas.RelativeModular.StateSum.SixJSystem
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Orthonormality
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Splitting

/-!
# The 6j-system of a relative spherical category

A relative spherical category with a weight of state sums gives a
`RelativeModular.SixJSystem`: its colours are the generic coloured ends, its sets of colours the
complete systems and its symbol is the modified 6j-symbol.

## Main definitions

* `RelativeModular.IsAmbidextrousSpherical.sixJSystem`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w v u

namespace RelativeModular

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d b : C → k}

/-- The data and laws of the 6j-symbols of a relative spherical category with a weight. -/
noncomputable def IsAmbidextrousSpherical.sixJSystem (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hb : IsStateSumWeight k 𝒞 X b) : SixJSystem.{u, v} k G X where
  Colour := GenericEnd k 𝒞 X
  flip := GenericEnd.flip
  flip_flip := GenericEnd.flip_flip
  deg := GenericEnd.deg
  deg_flip := GenericEnd.deg_flip
  deg_notMem x := x.deg_notMem hC
  dim x := d x.1.1
  weight x := b x.1.1
  dim_flip _ := rfl
  weight_flip _ := rfl
  dim_ne_zero x := hC.dim_ne_zero _ x.2
  IsSystem g S := g ∉ X ∧ IsCompleteSystem k 𝒞 X g S
  deg_eq h := h.2.1
  exists_isSystem g hg := (hC.exists_isCompleteSystem hg).imp fun _ h => ⟨hg, h⟩
  isSystem_flip h := ⟨hC.small.neg_notMem h.1, h.2.flip hC⟩
  Vec := TriangleVectors k 𝒞 X
  rot := turnTriangles k 𝒞 X
  rot_rot_rot := turnTriangles_three
  pairing := trianglePairing hC
  rank := triangleRank hC
  vec := triangleVec hC
  covec := triangleCovec hC
  pairing_vec := trianglePairing_vec hC
  pairing_swap := trianglePairing_swap hC
  pairing_rot := trianglePairing_turn hC
  pairing_expand := trianglePairing_expand hC
  rank_rot := triangleRank_turn hC
  rank_swap := triangleRank_swap hC
  deg_add_eq_zero := deg_add_eq_zero_of_triangleRank_ne_zero hC
  copairing_swap := copairing_swap hC
  copairing_rot := copairing_turn hC
  symbol := tetraSymbol hC
  symbol_congr := tetraSymbol_congr hC
  symbol_relabel := tetraSymbol_relabel hC
  biedenharnElliott c hc := fun hS hdeg =>
    tetraSymbol_biedenharnElliott hC c hc hS.2 hS.1 hdeg
  orthonormality c hc := fun hS hS₀ hdeg e he e' he' _ => by
    classical
    intro A A' B B'
    convert tetraSymbol_orthonormality hC c hc hS.2 hS.1 hS₀.2 hdeg he he' A A' B B'
  weight_fusion h₁ h₂ x hx := triangleRank_fusion hC hb h₁.2 h₂.2 h₁.1 h₂.1 x hx
  Good := IsGoodEnd b
  good_of_weight_ne_zero := IsGoodEnd.of_weight_ne_zero hC hb
  good_flip := IsGoodEnd.flip hC hb
  good_of_rank_ne_zero := IsGoodEnd.of_triangleRank_ne_zero hC hb
  exists_rank_ne_zero h₁ h₂ _ hx hd :=
    IsGoodEnd.exists_triangleRank_ne_zero hC hb hx h₁.2 h₂.2 h₁.1 h₂.1 hd

end RelativeModular
