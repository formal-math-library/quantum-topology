import Canon.Lemmas.HigherCat.HomotopyLanPaths
import Canon.Lemmas.PointedMorita.Proofs.MaximalFibre

/-!
# The faces of cells with moving hyperplanes

A map `α : K ⟶ R.index` of multi-indices chooses intervals of a cover `R` of the axes.  It induces a
map between the spaces of cells with moving hyperplanes.  On the factorization algebras over `R`
this map is the push-forward along the collapse of the gaps between the chosen intervals, up to a
path.  So the source and the target of a cell are its restrictions to the two sides of a hyperplane,
and a composite is the push-forward along the collapse of everything between two hyperplanes.

## Main result

* `FactorizationHomology.homotopyClass_ι_movingSpaces_map`
-/

universe u

open CategoryTheory HigherCat Opposite InfinityCat

namespace FactorizationHomology

variable {n m : ℕ}

/-- In a homotopy left Kan extension along the functor from covers to multi-indices, the map induced
by `α` is on the value at a cover `R` the map to the value at the restriction of `R`, up to a
path. -/
theorem ClosedCover.homotopyClass_ι_map (G : ClosedCover n m ⥤ SSet.{u}) (R : ClosedCover n m)
    {K : Fin (n + 1 + m) → SimplexCategory} (α : K ⟶ R.index) :
    HomotopyClass.mk ((uliftHomotopyLan.ι.{u} G (𝟙 ((toIndex n m).obj R)) :
        _ ⟶ ((uliftHomotopyLan.{u} (toIndex n m)).obj G).obj (op R.index)) ≫
          ((uliftHomotopyLan.{u} (toIndex n m)).obj G).map α.op) =
      HomotopyClass.mk (G.map (R.toRestrict α) ≫
        (uliftHomotopyLan.ι.{u} G (𝟙 ((toIndex n m).obj (R.restrict α))) :
          _ ⟶ ((uliftHomotopyLan.{u} (toIndex n m)).obj G).obj (op K))) := by
  have e : (toIndex n m).map (R.toRestrict α) ≫ 𝟙 _ = 𝟙 _ ≫ α.op :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  exact ((uliftHomotopyLan.homotopyClass_map_ι.{u} G (R.toRestrict α) (𝟙 _)).trans
    (congrArg (fun f => HomotopyClass.mk (uliftHomotopyLan.ι.{u} G f)) e)).symm

/-- **Faces of cells with moving hyperplanes are push-forwards along collapse maps**, up to a path:
the map induced by `α` takes the factorization algebras over a cover `R` to their push-forwards
along the map from `R` to its restriction, which collapses the gaps between the intervals that `α`
chooses. -/
theorem homotopyClass_ι_movingSpaces_map {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {𝒯 : Set (Set (Fin n))}
    {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))} (k : SegalGamma) (R : ClosedCover n m)
    {K : Fin (n + 1 + m) → SimplexCategory} (α : K ⟶ R.index) :
    HomotopyClass.mk
        ((uliftHomotopyLan.ι.{u} (coverSpaces π 𝒯 h k) (𝟙 ((ClosedCover.toIndex n m).obj R)) :
          _ ⟶ ((movingSpaces π 𝒯 h).obj k).obj (op R.index)) ≫
            ((movingSpaces π 𝒯 h).obj k).map α.op) =
      HomotopyClass.mk ((coverSpaces π 𝒯 h k).map (R.toRestrict α) ≫
        (uliftHomotopyLan.ι.{u} (coverSpaces π 𝒯 h k)
          (𝟙 ((ClosedCover.toIndex n m).obj (R.restrict α))) :
            _ ⟶ ((movingSpaces π 𝒯 h).obj k).obj (op K))) :=
  ClosedCover.homotopyClass_ι_map (coverSpaces π 𝒯 h k) R α

end FactorizationHomology
