import Canon.Other.Proofs.Lemmas.Category.Mat.Diagonal
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# Functoriality of the idempotent completion of the additive envelope

An additive equivalence of preadditive categories extends to their additive idempotent completions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace CategoryTheory

universe v

variable {C D : Type*} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]

namespace Mat_

/-- An isomorphism of formal direct summands given summand by summand. -/
def karoubiDiagonalIso {ι : Type} [Fintype ι] {X Y : ι → D}
    {p : ({ ι := ι, X := X } : Mat_ D) ⟶ { ι := ι, X := X }}
    {q : ({ ι := ι, X := Y } : Mat_ D) ⟶ { ι := ι, X := Y }} {hp : p ≫ p = p} {hq : q ≫ q = q}
    (e : ∀ i, X i ≅ Y i) (h : ∀ i j, p i j ≫ (e j).hom = (e i).hom ≫ q i j) :
    (⟨{ ι := ι, X := X }, p, hp⟩ : Karoubi (Mat_ D)) ≅ ⟨{ ι := ι, X := Y }, q, hq⟩ := by
  have h₁ : p ≫ (diagonalIso e).hom = (diagonalIso e).hom ≫ q := by
    ext i j
    exact (comp_diagonal (fun a => (e a).hom) p i j).trans
      ((h i j).trans (diagonal_comp (fun a => (e a).hom) q i j).symm)
  have h₂ : (diagonalIso e).inv ≫ p = q ≫ (diagonalIso e).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h₁
  exact
    { hom := ⟨p ≫ (diagonalIso e).hom, by
        show p ≫ (p ≫ (diagonalIso e).hom) ≫ q = p ≫ (diagonalIso e).hom
        rw [Category.assoc, ← h₁, reassoc_of% hp, reassoc_of% hp]⟩
      inv := ⟨q ≫ (diagonalIso e).inv, by
        show q ≫ (q ≫ (diagonalIso e).inv) ≫ p = q ≫ (diagonalIso e).inv
        rw [Category.assoc, h₂, reassoc_of% hq, reassoc_of% hq]⟩
      hom_inv_id := Karoubi.hom_ext _ _ (by
        show (p ≫ (diagonalIso e).hom) ≫ q ≫ (diagonalIso e).inv = p
        rw [Category.assoc, ← reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id, hp])
      inv_hom_id := Karoubi.hom_ext _ _ (by
        show (q ≫ (diagonalIso e).inv) ≫ p ≫ (diagonalIso e).hom = q
        rw [h₁, Category.assoc, Iso.inv_hom_id_assoc, hq]) }

/-- An isomorphism of formal direct summands given summand by summand along a bijection of the
index sets. -/
def karoubiReindexIso {ι κ : Type} [Fintype ι] [Fintype κ] {X : ι → D} {Y : κ → D}
    {p : ({ ι := ι, X := X } : Mat_ D) ⟶ { ι := ι, X := X }}
    {q : ({ ι := κ, X := Y } : Mat_ D) ⟶ { ι := κ, X := Y }} {hp : p ≫ p = p} {hq : q ≫ q = q}
    (e : ι ≃ κ) (a : ∀ i, X i ≅ Y (e i))
    (h : ∀ i j, p i j ≫ (a j).hom = (a i).hom ≫ q (e i) (e j)) :
    (⟨{ ι := ι, X := X }, p, hp⟩ : Karoubi (Mat_ D)) ≅ ⟨{ ι := κ, X := Y }, q, hq⟩ :=
  let q' : ({ ι := ι, X := Y ∘ e } : Mat_ D) ⟶ { ι := ι, X := Y ∘ e } :=
    fun i j => q (e i) (e j)
  have hsum : ∀ k l : κ, ∑ i, q k (e i) ≫ q (e i) l = q k l := fun k l => by
    rw [e.sum_comp fun m => q k m ≫ q m l, ← comp_apply q q k l, hq]
  have hsum' : ∀ k l : κ, ∑ m, q k m ≫ q m l = q k l := fun k l => by
    rw [← comp_apply q q k l, hq]
  have hq' : q' ≫ q' = q' := by
    ext i j
    exact (comp_apply q' q' i j).trans (hsum _ _)
  let u : ({ ι := ι, X := Y ∘ e } : Mat_ D) ⟶ { ι := κ, X := Y } := fun i l => q (e i) l
  let v : ({ ι := κ, X := Y } : Mat_ D) ⟶ { ι := ι, X := Y ∘ e } := fun l i => q l (e i)
  have hu : q' ≫ u ≫ q = u := by
    have h1 : u ≫ q = u := by ext i l; exact (comp_apply u q i l).trans (hsum' _ _)
    rw [h1]; ext i l; exact (comp_apply q' u i l).trans (hsum _ _)
  have hv : q ≫ v ≫ q' = v := by
    have h1 : v ≫ q' = v := by ext l i; exact (comp_apply v q' l i).trans (hsum _ _)
    rw [h1]; ext l i; exact (comp_apply q v l i).trans (hsum' _ _)
  karoubiDiagonalIso (Y := Y ∘ e) (q := q') (hq := hq') a h ≪≫
    { hom := ⟨u, hu⟩
      inv := ⟨v, hv⟩
      hom_inv_id := Karoubi.hom_ext _ _ (by
        ext i j
        exact (comp_apply u v i j).trans (hsum' _ _))
      inv_hom_id := Karoubi.hom_ext _ _ (by
        ext l m
        exact (comp_apply v u l m).trans (hsum _ _)) }

/-- An isomorphism of formal direct summands whose summands and entries agree along a bijection of
the index sets. -/
def karoubiReindexEqIso {ι κ : Type} [Fintype ι] [Fintype κ] {X : ι → D} {Y : κ → D}
    {p : ({ ι := ι, X := X } : Mat_ D) ⟶ { ι := ι, X := X }}
    {q : ({ ι := κ, X := Y } : Mat_ D) ⟶ { ι := κ, X := Y }} {hp : p ≫ p = p} {hq : q ≫ q = q}
    (e : ι ≃ κ) (hX : ∀ i, X i = Y (e i)) (h : ∀ i j, p i j ≍ q (e i) (e j)) :
    (⟨{ ι := ι, X := X }, p, hp⟩ : Karoubi (Mat_ D)) ≅ ⟨{ ι := κ, X := Y }, q, hq⟩ :=
  karoubiReindexIso e (fun i => eqToIso (hX i)) fun i j => by
    rw [(conj_eqToHom_iff_heq _ _ (hX i) (hX j)).2 (h i j)]
    simp

end Mat_

/-- Isomorphic additive functors extend to isomorphic functors of matrix categories. -/
def Functor.mapMatIso {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.mapMat_ ≅ G.mapMat_ :=
  NatIso.ofComponents (fun M => Mat_.diagonalIso fun i => e.app (M.X i)) fun {M N} f => by
    ext i j
    exact (Mat_.comp_diagonal (fun a => e.hom.app (N.X a)) (F.mapMat_.map f) i j).trans
      ((e.hom.naturality (f i j)).trans
        (Mat_.diagonal_comp (fun a => e.hom.app (M.X a)) (G.mapMat_.map f) i j).symm)

/-- An additive functor extends to the additive idempotent completions. -/
abbrev Functor.mapKaroubiMat (F : C ⥤ D) [F.Additive] : Karoubi (Mat_ C) ⥤ Karoubi (Mat_ D) :=
  (functorExtension₂ _ _).obj F.mapMat_

instance (F : C ⥤ D) [F.Additive] : F.mapKaroubiMat.Additive where
  map_add {_ _ f g} := by
    refine Karoubi.hom_ext _ _ ?_
    show F.mapMat_.map (f.f + g.f) = F.mapMat_.map f.f + F.mapMat_.map g.f
    ext i j
    exact F.map_add

/-- The extension to additive idempotent completions of a composite is the composite of the
extensions. -/
def Functor.mapKaroubiMatCompIso {E : Type*} [Category.{v} E] [Preadditive E] (F : C ⥤ D)
    [F.Additive] (G : D ⥤ E) [G.Additive] :
    (F ⋙ G).mapKaroubiMat ≅ F.mapKaroubiMat ⋙ G.mapKaroubiMat :=
  (functorExtension₂ _ _).mapIso (Functor.mapMatComp F G) ≪≫ Iso.refl _

/-- An additive equivalence extends to the additive idempotent completions. -/
def Equivalence.mapKaroubiMat (e : C ≌ D) [e.functor.Additive] :
    Karoubi (Mat_ C) ≌ Karoubi (Mat_ D) :=
  Equivalence.mk e.functor.mapKaroubiMat e.inverse.mapKaroubiMat
    ((functorExtension₂ _ _).mapIso ((Functor.mapMatId).symm ≪≫ Functor.mapMatIso e.unitIso) ≪≫
      Functor.mapKaroubiMatCompIso e.functor e.inverse)
    ((Functor.mapKaroubiMatCompIso e.inverse e.functor).symm ≪≫
      (functorExtension₂ _ _).mapIso (Functor.mapMatIso e.counitIso ≪≫ Functor.mapMatId))

instance (e : C ≌ D) [e.functor.Additive] : e.mapKaroubiMat.functor.Additive :=
  inferInstanceAs e.functor.mapKaroubiMat.Additive

end CategoryTheory
