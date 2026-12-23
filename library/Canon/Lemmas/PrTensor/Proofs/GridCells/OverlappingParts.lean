import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.PrescribedParts

/-!
# Transformations of diagrams with prescribed restrictions to overlapping parts

The restrictions of a transformation of diagrams in a bicategory to some parts of the shape can be
replaced by isomorphic ones without changing those to other parts, if the isomorphisms are
identities where the parts overlap.  So two transformations to one diagram that agree on some parts
of the shape differ by one that is an identity there, if the second one is an equivalence.

## Main results

* `PrTensor.exists_restrictMap_eq_relative`: prescribed restrictions without changes on other parts.
* `PrTensor.exists_restrictMap_eq_eqToHom`: transformations that are identities on some parts.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Diagrams

namespace PrTensor

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {X Y Z : Diagrams K B} {I : Type*}
  {A : I → SSet.{u}} (g : ∀ i, A i ⟶ K)

/-- The 1-cells of an isomorphism are identities over a part of the shape if its restriction there
is one. -/
theorem isoApp_heq_refl {A' : SSet.{u}} {m : A' ⟶ K} {σ τ : X ⟶ Y} {α : σ ≅ τ}
    (h : ∃ h, (restrictFunctor m X Y).map α.hom = eqToHom h) (x : A' _⦋0⦌) :
    τ.app (m.app _ x) = σ.app (m.app _ x) ∧
      isoApp α (m.app _ x) ≍ Iso.refl (σ.app (m.app _ x)) := by
  obtain ⟨h, hα⟩ := h
  have key : ∀ {X' Y' : Diagrams A' B} {σ' τ' : X' ⟶ Y'} (h : σ' = τ') {β : σ' ≅ τ'}
      (_ : β.hom = eqToHom h), τ'.app x = σ'.app x ∧ isoApp β x ≍ Iso.refl (σ'.app x) := by
    rintro X' Y' σ' _ rfl β hβ
    obtain rfl : β = Iso.refl σ' := Iso.ext hβ
    exact ⟨rfl, HEq.rfl⟩
  exact key h (β := (restrictFunctor m X Y).mapIso α) hα

/-- The restrictions of a transformation to some parts of the shape can be replaced by isomorphic
ones without changing those to other parts, if the isomorphisms are identities where the parts
overlap. -/
theorem exists_restrictMap_eq_relative {J : Type*} {A' : J → SSet.{u}} (f : ∀ j, A' j ⟶ K)
    (σ : X ⟶ Y) (τ : ∀ i, restrictObj (g i) X ⟶ restrictObj (g i) Y)
    (α : ∀ i, restrictMap (g i) σ ≅ τ i)
    (h : ∀ i j (x : (A i) _⦋0⦌) (y : (A j) _⦋0⦌), (g i).app _ x = (g j).app _ y →
      (τ i).app x ≍ (τ j).app y ∧ isoApp (α i) x ≍ isoApp (α j) y)
    (h' : ∀ i j (x : (A i) _⦋0⦌) (y : (A' j) _⦋0⦌), (g i).app _ x = (f j).app _ y →
      (τ i).app x = σ.app ((g i).app _ x) ∧
        isoApp (α i) x ≍ Iso.refl (σ.app ((g i).app _ x))) :
    ∃ (σ' : X ⟶ Y) (_ : σ ≅ σ'), (∀ i, restrictMap (g i) σ' = τ i) ∧
      ∀ j, restrictMap (f j) σ' = restrictMap (f j) σ := by
  have hσ {x y : K _⦋0⦌} (e : x = y) : σ.app x ≍ σ.app y ∧
      Iso.refl (σ.app x) ≍ Iso.refl (σ.app y) := by
    subst e
    exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨σ', e, hσ'⟩ := exists_restrictMap_eq_of_agree (I := I ⊕ J) (A := Sum.elim A A')
    (fun | .inl i => g i | .inr j => f j) σ (fun | .inl i => τ i | .inr j => restrictMap (f j) σ)
    (fun | .inl i => α i | .inr j => Iso.refl _) (by
      rintro (i | i) (j | j) x y hxy
      · exact h i j x y hxy
      · obtain ⟨h₁, h₂⟩ := h' i j x y hxy
        exact ⟨(heq_of_eq h₁).trans (hσ hxy).1, h₂.trans (hσ hxy).2⟩
      · obtain ⟨h₁, h₂⟩ := h' j i y x hxy.symm
        exact ⟨(hσ hxy).1.trans (heq_of_eq h₁).symm, (hσ hxy).2.trans h₂.symm⟩
      · exact hσ hxy)
  exact ⟨σ', e, fun i => hσ' (.inl i), fun j => hσ' (.inr j)⟩

/-- Two transformations to one diagram that are equal on some parts of the shape differ by one that
is an identity there, if the second one is an equivalence. -/
theorem exists_restrictMap_eq_eqToHom (φ : X ⟶ Z) {ψ : Y ⟶ Z} {ψ' : Z ⟶ Y} (u : ψ ≫ ψ' ≅ 𝟙 Y)
    (h : ∀ i, restrictObj (g i) X = restrictObj (g i) Y)
    (hφ : ∀ i, restrictMap (g i) φ ≍ restrictMap (g i) ψ) :
    ∃ (σ : X ⟶ Y) (_ : φ ≫ ψ' ≅ σ), ∀ i, restrictMap (g i) σ = eqToHom (h i) := by
  have key (i) : ∃ α : restrictMap (g i) (φ ≫ ψ') ≅ eqToHom (h i), ∀ x : (A i) _⦋0⦌,
      Trans.app (eqToHom (h i)) x ≍ 𝟙 (Y.as.obj ((g i).app _ x)) ∧
        isoApp α x ≍ isoApp u ((g i).app _ x) := by
    have aux : ∀ {X' Y' Z' : Diagrams (A i) B} (h : X' = Y') {φ' : X' ⟶ Z'} {θ : Y' ⟶ Z'}
        {θ' : Z' ⟶ Y'} (_ : φ' ≍ θ) (u' : θ ≫ θ' ≅ 𝟙 Y'), ∃ α : φ' ≫ θ' ≅ eqToHom h,
          ∀ x, Trans.app (eqToHom h) x ≍ 𝟙 (Y'.as.obj x) ∧ isoApp α x ≍ isoApp u' x := by
      rintro X' _ Z' rfl φ' _ θ' ⟨⟩ u'
      exact ⟨u', fun x => ⟨HEq.rfl, HEq.rfl⟩⟩
    exact aux (h i) (θ' := restrictMap (g i) ψ') (hφ i) ((restrictFunctor (g i) _ _).mapIso u)
  choose α hα using key
  refine exists_restrictMap_eq_of_agree g _ _ α fun i j x y hxy => ?_
  have h' {x y : K _⦋0⦌} (e : x = y) : 𝟙 (Y.as.obj x) ≍ 𝟙 (Y.as.obj y) ∧
      isoApp u x ≍ isoApp u y := by
    subst e
    exact ⟨HEq.rfl, HEq.rfl⟩
  exact ⟨(hα i x).1.trans ((h' hxy).1.trans (hα j y).1.symm),
    (hα i x).2.trans ((h' hxy).2.trans (hα j y).2.symm)⟩

end PrTensor
