import Canon.Lemmas.TensorCat.InvolutionEmbedding
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Two embeddings of `sVec` with isomorphic fermions are monoidally isomorphic

A linear monoidal functor out of the category `TensorCat.SVec` of super vector spaces is
determined, up to monoidal natural isomorphism, by the image of the fermion.

## Main results

* `TensorCat.SVec.nonempty_decomposition_simples`: every super vector space is a finite direct
  sum of copies of the unit object and of the fermion.
* `TensorCat.SVec.exists_monoidal_natIso`: two additive linear monoidal functors from `SVec`
  to a linear monoidal category whose unit object has scalar endomorphisms, with isomorphic
  images of the fermion, are isomorphic by a monoidal natural isomorphism.
-/

noncomputable section

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple
namespace SVec

/-- The two simple super vector spaces: the unit object for `false`, the fermion for
`true`. -/
def simples : Bool → SVec.1
  | false => 𝟙_ SVec.1
  | true => fermion

/-- There is no non-zero morphism from the unit object to the fermion. -/
theorem hom_unit_fermion_eq_zero (u : 𝟙_ SVec.1 ⟶ fermion) : u = 0 := by
  by_contra h
  have := isIso_of_hom_simple h
  exact not_nonempty_fermion_iso_unit ⟨(asIso u).symm⟩

/-- There is no non-zero morphism from the fermion to the unit object. -/
theorem hom_fermion_unit_eq_zero (u : fermion ⟶ 𝟙_ SVec.1) : u = 0 := by
  by_contra h
  have := isIso_of_hom_simple h
  exact not_nonempty_fermion_iso_unit ⟨asIso u⟩

/-- Every endomorphism of a simple super vector space is a scalar. -/
theorem exists_eq_smul_id_of_simple (X : SVec.1) [Simple X] (u : X ⟶ X) :
    ∃ c : ℂ, u = c • 𝟙 X := by
  have : FiniteDimensional ℂ (X ⟶ X) := isFusion.finite_hom X X
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ u
  exact ⟨c, hc.symm⟩

/-- Every super vector space is a finite direct sum of copies of the unit object and of the
fermion. -/
theorem nonempty_decomposition_simples (Z : SVec.1) : Nonempty (Decomposition simples Z) := by
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ Z
  have h : ∀ a : SimpleClass SVec.1, ∃ s, Nonempty (a.out ≅ simples s) := fun a => by
    rcases nonempty_iso_unit_or_fermion_of_simple a.out with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose σ hσ using h
  exact ⟨D.mapIso σ fun a => (hσ a).some⟩

/-- **Embeddings of `sVec` are determined by the image of the fermion.**  Let `M` be a linear
monoidal category over `ℂ` whose unit object has scalar endomorphisms, and `G₁`, `G₂` two
additive linear monoidal functors from the category of super vector spaces to `M`.  If the
images of the fermion under `G₁` and `G₂` are isomorphic, then `G₁` and `G₂` are isomorphic
by a monoidal natural isomorphism.

This is `TensorCat.exists_monoidal_natIso_of_involution` for the fermion. -/
theorem exists_monoidal_natIso {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear ℂ M] [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M]
    (hend : ∀ f : 𝟙_ M ⟶ 𝟙_ M, ∃ c : ℂ, f = c • 𝟙 _) (G₁ G₂ : SVec.1 ⥤ M)
    [G₁.Monoidal] [G₂.Monoidal] [G₁.Additive] [G₂.Additive] [G₁.Linear ℂ] [G₂.Linear ℂ]
    (i : G₁.obj SVec.fermion ≅ G₂.obj SVec.fermion) :
    ∃ e : G₁ ≅ G₂, NatTrans.IsMonoidal e.hom := by
  obtain ⟨φ⟩ := nonempty_fermion_tensor_fermion_iso_unit
  refine exists_monoidal_natIso_of_involution φ (fun Z => ?_)
    (exists_eq_smul_id_of_simple _) (exists_eq_smul_id_of_simple _) hom_unit_fermion_eq_zero
    hom_fermion_unit_eq_zero hend G₁ G₂ i
  obtain ⟨D⟩ := nonempty_decomposition_simples Z
  exact ⟨D.mapIso id fun s => by cases s <;> exact Iso.refl _⟩

end SVec

end TensorCat
