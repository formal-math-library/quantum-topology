import Canon.Lemmas.PointedMorita.Stratification

/-!
# Moving hyperplanes

The positions that the hyperplanes of a stratification with a given multi-index can take form a
category: the maps are the collapse maps over the identity of the multi-index, which move the
hyperplanes but neither remove nor join them.

## Main definitions

* `FactorizationHomology.Stratification.Positions`: the positions of the hyperplanes.
* `FactorizationHomology.Stratification.Positions.over`: the positions, as a part of the
  stratifications over a multi-index.
-/

open CategoryTheory Opposite

noncomputable section

namespace FactorizationHomology.Stratification

variable {n m : ℕ}

/-- The positions of the hyperplanes of a stratification with the multi-index `K`. -/
structure Positions (K : Fin (n + 1 + m) → SimplexCategory) where
  /-- The coordinates of the hyperplanes perpendicular to the axis `d`. -/
  cut : ∀ d : Fin n, Fin (K (Fin.castAdd m d.castSucc)).len → ℝ
  strictMono_cut : ∀ d, StrictMono (cut d)

namespace Positions

variable {K : Fin (n + 1 + m) → SimplexCategory}

/-- The stratification with the given positions of the hyperplanes. -/
def toStratification (s : Positions K) : Stratification n m :=
  ⟨K, s.cut, s.strictMono_cut⟩

/-- The maps between positions are the collapse maps over the identity of the multi-index. -/
instance : Category (Positions K) where
  Hom s t := {f : s.toStratification ⟶ t.toStratification // f.index = 𝟙 K}
  id s := ⟨𝟙 _, rfl⟩
  comp f g := ⟨f.1 ≫ g.1, (congrArg₂ (· ≫ ·) g.2 f.2).trans (Category.comp_id _)⟩

/-- The positions of the hyperplanes for a multi-index, as stratifications over it. -/
def over (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) :
    Positions K.unop ⥤ CostructuredArrow (toIndex n m) K where
  obj s := CostructuredArrow.mk (Y := s.toStratification)
    (𝟙 K : (toIndex n m).obj s.toStratification ⟶ K)
  map f := CostructuredArrow.homMk f.1 ((Category.comp_id _).trans (congrArg Quiver.Hom.op f.2))

end Positions

end FactorizationHomology.Stratification
