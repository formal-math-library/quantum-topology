/-
Transport of a commuting square through two families of comparison isomorphisms.
-/
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Functor.Category

/-!
# Transport of squares through comparison isomorphisms

A diagram chase in arbitrary categories, in two forms, used to show that the equivalence between two
presentations of a horizontal composite of centered bimodule categories commutes with the
actions.

* `PrTensorLemmas.transport_comparison_square`: let `E : 𝒬 ⥤ 𝒬'`, `A : 𝒬 ⥤ 𝒬` and
  `A' : 𝒬' ⥤ 𝒬'` be functors, let `L : P ≅ A R` in `𝒬` and `L' : P' ≅ A' R'` in `𝒬'` be
  comparison isomorphisms at two places, and let `φ : E P ≅ P'`, `φ : E R ≅ R'` identify the
  places. If a map `u` between the objects `R` is covered by a map `v` between the objects
  `P`, and likewise `u'` by `v'`, and `φ` takes `u` to `u'` and `v` to `v'`, then the
  isomorphisms `E (A R) ≅ E P ≅ P' ≅ A' R' ≅ A' (E R)` are natural for `u`.
* `PrTensorLemmas.transport_comparison_square_of_three`: the same when the covering map is a
  composite of three maps.
-/

universe v₁ v₂ u₁ u₂

namespace PrTensorLemmas

open CategoryTheory

variable {𝒬 : Type u₁} [Category.{v₁} 𝒬] {𝒬' : Type u₂} [Category.{v₂} 𝒬']

/-- Transport of a square through comparison isomorphisms: the composite isomorphisms
`E (A R) ≅ E P ≅ P' ≅ A' R' ≅ A' (E R)` at two places are natural for a map `u : R₁ ⟶ R₂`,
when `u` is covered by `v : P₁ ⟶ P₂` through the comparison isomorphisms `L` (`ha`), its
image `u'` is covered by `v'` through the comparison isomorphisms `L'` (`hd`), and the
identifications `φ` take `u` to `u'` (`hb`) and `v` to `v'` (`hc`). -/
theorem transport_comparison_square (E : 𝒬 ⥤ 𝒬') (A : 𝒬 ⥤ 𝒬) (A' : 𝒬' ⥤ 𝒬')
    {P₁ P₂ R₁ R₂ : 𝒬} {P₁' P₂' R₁' R₂' : 𝒬'}
    (L₁ : P₁ ≅ A.obj R₁) (L₂ : P₂ ≅ A.obj R₂) (L₁' : P₁' ≅ A'.obj R₁') (L₂' : P₂' ≅ A'.obj R₂')
    (φP₁ : E.obj P₁ ≅ P₁') (φP₂ : E.obj P₂ ≅ P₂') (φR₁ : E.obj R₁ ≅ R₁')
    (φR₂ : E.obj R₂ ≅ R₂') (u : R₁ ⟶ R₂) (v : P₁ ⟶ P₂) (u' : R₁' ⟶ R₂') (v' : P₁' ⟶ P₂')
    (ha : v ≫ L₂.hom = L₁.hom ≫ A.map u) (hb : E.map u ≫ φR₂.hom = φR₁.hom ≫ u')
    (hc : E.map v ≫ φP₂.hom = φP₁.hom ≫ v') (hd : v' ≫ L₂'.hom = L₁'.hom ≫ A'.map u') :
    E.map (A.map u) ≫ (E.mapIso L₂.symm ≪≫ φP₂ ≪≫ L₂' ≪≫ A'.mapIso φR₂.symm).hom =
      (E.mapIso L₁.symm ≪≫ φP₁ ≪≫ L₁' ≪≫ A'.mapIso φR₁.symm).hom ≫ A'.map (E.map u) := by
  have ha' : A.map u ≫ L₂.inv = L₁.inv ≫ v := by
    rw [Iso.comp_inv_eq, Category.assoc, ha, Iso.inv_hom_id_assoc]
  have hb' : u' ≫ φR₂.inv = φR₁.inv ≫ E.map u := by
    rw [Iso.comp_inv_eq, Category.assoc, hb, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← E.map_comp_assoc, ha', E.map_comp_assoc, reassoc_of% hc, reassoc_of% hd,
    ← A'.map_comp, hb', A'.map_comp]

/-- Transport of a square through comparison isomorphisms, when the covering map is a
composite of three maps `x₁`, `x₂`, `x₃`, each of which the identifications take to the
corresponding map `x₁'`, `x₂'`, `x₃'` (`h₁`, `h₂`, `h₃`). The hypotheses `ha` and `hd` have
the form of the balancing clauses of a horizontal composite. -/
theorem transport_comparison_square_of_three (E : 𝒬 ⥤ 𝒬') (A : 𝒬 ⥤ 𝒬) (A' : 𝒬' ⥤ 𝒬')
    {P₁ S₂ S₃ P₂ R₁ R₂ : 𝒬} {P₁' S₂' S₃' P₂' R₁' R₂' : 𝒬'}
    (L₁ : P₁ ≅ A.obj R₁) (L₂ : P₂ ≅ A.obj R₂) (L₁' : P₁' ≅ A'.obj R₁') (L₂' : P₂' ≅ A'.obj R₂')
    (φP₁ : E.obj P₁ ≅ P₁') (φS₂ : E.obj S₂ ⟶ S₂') (φS₃ : E.obj S₃ ⟶ S₃')
    (φP₂ : E.obj P₂ ≅ P₂') (φR₁ : E.obj R₁ ≅ R₁') (φR₂ : E.obj R₂ ≅ R₂') (u : R₁ ⟶ R₂)
    (x₁ : P₁ ⟶ S₂) (x₂ : S₂ ⟶ S₃) (x₃ : S₃ ⟶ P₂) (u' : R₁' ⟶ R₂') (x₁' : P₁' ⟶ S₂')
    (x₂' : S₂' ⟶ S₃') (x₃' : S₃' ⟶ P₂')
    (ha : L₁.hom ≫ A.map u = x₁ ≫ x₂ ≫ x₃ ≫ L₂.hom)
    (hb : E.map u ≫ φR₂.hom = φR₁.hom ≫ u') (h₁ : E.map x₁ ≫ φS₂ = φP₁.hom ≫ x₁')
    (h₂ : E.map x₂ ≫ φS₃ = φS₂ ≫ x₂') (h₃ : E.map x₃ ≫ φP₂.hom = φS₃ ≫ x₃')
    (hd : L₁'.hom ≫ A'.map u' = x₁' ≫ x₂' ≫ x₃' ≫ L₂'.hom) :
    E.map (A.map u) ≫ (E.mapIso L₂.symm ≪≫ φP₂ ≪≫ L₂' ≪≫ A'.mapIso φR₂.symm).hom =
      (E.mapIso L₁.symm ≪≫ φP₁ ≪≫ L₁' ≪≫ A'.mapIso φR₁.symm).hom ≫ A'.map (E.map u) := by
  refine transport_comparison_square E A A' L₁ L₂ L₁' L₂' φP₁ φP₂ φR₁ φR₂ u (x₁ ≫ x₂ ≫ x₃) u'
    (x₁' ≫ x₂' ≫ x₃') ?_ hb ?_ ?_
  · rw [ha]
    simp only [Category.assoc]
  · simp only [Functor.map_comp, Category.assoc]
    rw [h₃, reassoc_of% h₂, reassoc_of% h₁]
  · rw [hd]
    simp only [Category.assoc]

end PrTensorLemmas
