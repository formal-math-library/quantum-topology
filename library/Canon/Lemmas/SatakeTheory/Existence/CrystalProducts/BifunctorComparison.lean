import Canon.Lemmas.Algebra.Homology.MapTotal
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.CategoryTheory.Whiskering

/-!
# Total complexes and maps of bifunctors

Let `F` and `F'` be additive bifunctors and `G₁`, `G₂`, `H` be additive functors.  A natural map
from `F' (G₁ a) (G₂ b)` to `H (F a b)` gives one of total complexes, which is an isomorphism if it
is one on all terms and `H` keeps direct sums.

## Main definitions and results

* `SatakeTheory.totalComparison`, with `SatakeTheory.ι_totalComparison` and
  `SatakeTheory.totalComparison_naturality`.
* `SatakeTheory.isIso_totalComparison`.
-/

open CategoryTheory Limits HomologicalComplex
open ComplexShape (up)

noncomputable section

namespace SatakeTheory

variable {C₁ C₂ D C₁' C₂' D' : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* C₁']
  [Category* C₂'] [Category* D'] [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  [Preadditive C₁'] [Preadditive C₂'] [Preadditive D']
  {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  {F' : C₁' ⥤ C₂' ⥤ D'} [F'.Additive] [∀ X, (F'.obj X).Additive]
  {G₁ : C₁ ⥤ C₁'} [G₁.Additive] {G₂ : C₂ ⥤ C₂'} [G₂.Additive] {H : D ⥤ D'} [H.Additive]
  (τ : G₁ ⋙ F' ⋙ (Functor.whiskeringLeft _ _ _).obj G₂ ⟶
    F ⋙ (Functor.whiskeringRight _ _ _).obj H)

/-- The map of bicomplexes of a map of bifunctors. -/
def bicomplexComparison (A : CochainComplex C₁ ℤ) (B : CochainComplex C₂ ℤ) :
    ((F'.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
        ((G₁.mapHomologicalComplex (up ℤ)).obj A)).obj ((G₂.mapHomologicalComplex (up ℤ)).obj B) ⟶
      HomologicalComplex₂.mapEntries H
        (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj A).obj B) :=
  HomologicalComplex₂.homMk (fun pq : ℤ × ℤ => (τ.app (A.X pq.1)).app (B.X pq.2))
    (fun _ _ _ _ => (NatTrans.naturality_app τ _ _).symm)
    (fun _ _ _ _ => ((τ.app _).naturality _).symm)

variable [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ D' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- The map of total complexes of a map of bifunctors. -/
def totalComparison (A : CochainComplex C₁ ℤ) (B : CochainComplex C₂ ℤ) :
    mapBifunctor ((G₁.mapHomologicalComplex (up ℤ)).obj A)
        ((G₂.mapHomologicalComplex (up ℤ)).obj B) F' (up ℤ) ⟶
      (H.mapHomologicalComplex (up ℤ)).obj (mapBifunctor A B F (up ℤ)) :=
  HomologicalComplex₂.total.map (bicomplexComparison τ A B) (up ℤ) ≫
    HomologicalComplex₂.totalMapComparison H _

/-- The map of total complexes on a summand. -/
theorem ι_totalComparison (A : CochainComplex C₁ ℤ) (B : CochainComplex C₂ ℤ) (p q n : ℤ)
    (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p, q) = n) :
    ιMapBifunctor ((G₁.mapHomologicalComplex (up ℤ)).obj A)
        ((G₂.mapHomologicalComplex (up ℤ)).obj B) F' (up ℤ) p q n h ≫ (totalComparison τ A B).f n =
      (τ.app (A.X p)).app (B.X q) ≫ H.map (ιMapBifunctor A B F (up ℤ) p q n h) := by
  refine (HomologicalComplex₂.ιTotal_map_assoc _ _ (bicomplexComparison τ A B) (up ℤ) p q n h
    _).trans ?_
  exact congrArg (_ ≫ ·) (HomologicalComplex₂.ι_totalMapComparison_f H _ p q n h)

/-- The map of total complexes is natural. -/
theorem totalComparison_naturality {A A' : CochainComplex C₁ ℤ} {B B' : CochainComplex C₂ ℤ}
    (f : A ⟶ A') (g : B ⟶ B') :
    mapBifunctorMap ((G₁.mapHomologicalComplex (up ℤ)).map f)
        ((G₂.mapHomologicalComplex (up ℤ)).map g) F' (up ℤ) ≫ totalComparison τ A' B' =
      totalComparison τ A B ≫
        (H.mapHomologicalComplex (up ℤ)).map (mapBifunctorMap f g F (up ℤ)) := by
  refine HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => ?_
  have e₁ : (F'.map (G₁.map (f.f p))).app (G₂.obj (B.X q)) ≫ (τ.app (A'.X p)).app (B.X q) =
      (τ.app (A.X p)).app (B.X q) ≫ H.map ((F.map (f.f p)).app (B.X q)) :=
    NatTrans.naturality_app τ (B.X q) (f.f p)
  have e₂ : (F'.obj (G₁.obj (A'.X p))).map (G₂.map (g.f q)) ≫ (τ.app (A'.X p)).app (B'.X q) =
      (τ.app (A'.X p)).app (B.X q) ≫ H.map ((F.obj (A'.X p)).map (g.f q)) :=
    (τ.app (A'.X p)).naturality (g.f q)
  have e₃ : H.map (ιMapBifunctor A B F (up ℤ) p q n h) ≫
      H.map ((mapBifunctorMap f g F (up ℤ)).f n) =
      H.map ((F.map (f.f p)).app (B.X q)) ≫ H.map ((F.obj (A'.X p)).map (g.f q)) ≫
        H.map (ιMapBifunctor A' B' F (up ℤ) p q n h) := by
    rw [← H.map_comp, ι_mapBifunctorMap, H.map_comp, H.map_comp]
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ι_mapBifunctorMap_assoc,
    ι_totalComparison, ← Category.assoc (ιMapBifunctor _ _ _ _ _ _ _ _), ι_totalComparison]
  exact ((congrArg (_ ≫ ·) ((reassoc_of% e₂) _)).trans ((reassoc_of% e₁) _)).trans
    ((congrArg (_ ≫ ·) e₃.symm).trans (Category.assoc _ _ _).symm)

/-- If the maps are isomorphisms on the terms, so are those of total complexes. -/
theorem isIso_totalComparison [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]
    (A : CochainComplex C₁ ℤ) (B : CochainComplex C₂ ℤ)
    (h : ∀ p q, IsIso ((τ.app (A.X p)).app (B.X q))) : IsIso (totalComparison τ A B) := by
  have : ∀ p, IsIso ((bicomplexComparison τ A B).f p) := fun p =>
    have : ∀ q, IsIso (((bicomplexComparison τ A B).f p).f q) := h p
    HomologicalComplex.Hom.isIso_of_components _
  have : IsIso (bicomplexComparison τ A B) := HomologicalComplex.Hom.isIso_of_components _
  exact IsIso.comp_isIso' (HomologicalComplex₂.total.mapIso (asIso (bicomplexComparison τ A B))
    (up ℤ)).isIso_hom inferInstance

end SatakeTheory

end
