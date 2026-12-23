/-
The isomorphisms that isotopies induce, in terms of the values of data at paths of embeddings.
-/
import Canon.Lemmas.Published5.IsotopyValue
import Canon.Published5.IsotopyIsomorphism

/-!
# Isomorphisms induced by isotopies

* `Published5.isInducedByIsotopy_iff`: the isomorphism induced by an isotopy, in terms of the values
  of data.
* `Published5.existsUnique_isInducedByIsotopy`: an isotopy induces exactly one isomorphism.
-/

universe w

open CategoryTheory Simplicial Opposite
open FactorizationHomology FactorizationHomology.MarkedPointSurface FactorizationHomology.Bridge
open InfinityCat InfinityCat.OperadicNerve PrTensor CellMap

noncomputable section

namespace Published5

variable {k : Type w} [CommRing k] {A B B' C : Families.{w + 1}} {F : A ⟶ B} {G : B ⟶ C}
  {F' : A ⟶ B'} {G' : B' ⟶ C}

/-- The isomorphism induced by an isotopy, in terms of the values of data. -/
theorem isInducedByIsotopy_iff (D : CellMap k (Mkd2Op.{w + 1}).1) (hF : CoversMarks F)
    (hG : CoversMarks G) (hF' : CoversMarks F') (hG' : CoversMarks G') (γ : Path (F ≫ G) (F' ≫ G'))
    (α : embeddingValue D hF ≫ embeddingValue D hG ⟶ embeddingValue D hF' ≫ embeddingValue D hG') :
    IsInducedByIsotopy D.toHom γ _ _ _ _ α ↔ compositeValue D hF hG ≫ α =
      isotopyValue D (coversMarks_comp hF hG) (coversMarks_comp hF' hG') γ ≫
        compositeValue D hF' hG' := by
  let σ := liftPath (F := ⟨F ≫ G, coversMarks_comp hF hG⟩)
    (F' := ⟨F' ≫ G', coversMarks_comp hF' hG'⟩) γ
  have key := readCell_eq (P := coveringPart) D (X := ⟨⟨A⟩, trivial⟩) (Y := ⟨⟨B'⟩, trivial⟩)
    (Z := ⟨⟨C⟩, trivial⟩) (f := ⟨F', hF'⟩) (g := ⟨G', hG'⟩) rfl σ σ (Path.Homotopic.refl σ)
  constructor
  · rintro ⟨s, s', e, a, hs, hs', h, h'⟩
    obtain rfl : s = (partTriangle (P := coveringPart) (X := ⟨⟨A⟩, trivial⟩) (Y := ⟨⟨B⟩, trivial⟩)
      (Z := ⟨⟨C⟩, trivial⟩) ⟨F, hF⟩ ⟨G, hG⟩ (Path.refl _)).simplex := Subtype.ext hs
    obtain rfl : s' = (partTriangle (P := coveringPart) (X := ⟨⟨A⟩, trivial⟩)
      (Y := ⟨⟨B'⟩, trivial⟩) (Z := ⟨⟨C⟩, trivial⟩) ⟨F', hF'⟩ ⟨G', hG'⟩ σ).simplex := Subtype.ext hs'
    have h₁ := (D.toHom_app_triangle _).symm.trans h
    have h₂ := (D.toHom_app_triangle _).symm.trans h'
    obtain rfl : _ = e := PrOp.edge_injective ((PrOp.δ_one_triangle _ _ _).symm.trans
      ((congrArg _ h₁).trans (PrOp.δ_one_triangle _ _ a)))
    exact (congrArg (· ≫ α) (PrOp.triangle_injective _ _ h₁)).trans
      ((PrOp.triangle_injective _ _ h₂).symm.trans key)
  · intro h
    exact ⟨_, _, _, _, rfl, rfl, D.toHom_app_triangle (partTriangle (P := coveringPart) _ _ _),
      (D.toHom_app_triangle (partTriangle (P := coveringPart) _ _ _)).trans
        (congrArg _ (key.trans h.symm))⟩

/-- Between the composites of the values of a map on marked surfaces an isotopy induces exactly one
isomorphism. -/
theorem existsUnique_isInducedByIsotopy {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
    {X Y Y' Z : PrOp.Fam.{w} k} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    (hF : CoversMarks F) (hG : CoversMarks G) (hF' : CoversMarks F') (hG' : CoversMarks G')
    (hf : 𝔾.app _ ⟨edge F, Mkd2Op.edge_mem F hF⟩ = PrOp.edge f)
    (hg : 𝔾.app _ ⟨edge G, Mkd2Op.edge_mem G hG⟩ = PrOp.edge g)
    (hf' : 𝔾.app _ ⟨edge F', Mkd2Op.edge_mem F' hF'⟩ = PrOp.edge f')
    (hg' : 𝔾.app _ ⟨edge G', Mkd2Op.edge_mem G' hG'⟩ = PrOp.edge g')
    (γ : Path (F ≫ G) (F' ≫ G')) : ∃! α, IsInducedByIsotopy 𝔾 γ f g f' g' α := by
  obtain ⟨D, rfl⟩ : ∃ D : CellMap k (Mkd2Op.{w + 1}).1, D.toHom = 𝔾 := ⟨ofHom 𝔾, toHom_ofHom 𝔾⟩
  obtain ⟨rfl, rfl, h₁⟩ := Arr.mk.inj (arr_embeddingValue hF hf)
  obtain ⟨-, rfl, h₂⟩ := Arr.mk.inj (arr_embeddingValue hG hg)
  obtain ⟨-, rfl, h₃⟩ := Arr.mk.inj (arr_embeddingValue hF' hf')
  obtain ⟨-, -, h₄⟩ := Arr.mk.inj (arr_embeddingValue hG' hg')
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  simp only [isInducedByIsotopy_iff]
  exact ⟨inv (compositeValue D hF hG) ≫ _, IsIso.hom_inv_id_assoc _ _,
    fun _ hβ => (IsIso.eq_inv_comp _).2 hβ⟩

end Published5
