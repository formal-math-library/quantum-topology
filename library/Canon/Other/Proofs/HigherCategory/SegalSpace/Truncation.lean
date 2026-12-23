import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom

/-!
# Truncation and extension

Truncating an `(∞, n + 1)`-category discards its non-invertible `(n + 1)`-morphisms, which for
complete Segal spaces is restriction to the last index `0`; extension regards an `(∞, n)`-category
as an `(∞, n + 1)`-category constant in the last index, and is mapped to the original by degeneracy.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ}

/-- The first `n` indices of an `(n + 1)`-fold multi-simplex. -/
def firstIndices (n : ℕ) : MultiSimplex (n + 1) ⥤ MultiSimplex n where
  obj v i := v i.castSucc
  map f i := f i.castSucc

/-- Append the index `[0]`. -/
def snocZero (n : ℕ) : MultiSimplex n ⥤ MultiSimplex (n + 1) :=
  Functor.pi' fun j ↦ Fin.lastCases ((Functor.const _).obj ⦋0⦌)
    (fun i ↦ Pi.eval (fun _ : Fin n ↦ SimplexCategory) i) j

theorem snocZero_obj_last (v : MultiSimplex n) : (snocZero n).obj v (Fin.last n) = ⦋0⦌ := by
  simp [snocZero, Functor.pi']

theorem snocZero_obj_castSucc (v : MultiSimplex n) (i : Fin n) :
    (snocZero n).obj v i.castSucc = v i := by
  simp [snocZero, Functor.pi']

/-- Forgetting the last index and appending `[0]`: the projection to the last vertex. -/
def toSnocZero (v : MultiSimplex (n + 1)) : v ⟶ (snocZero n).obj ((firstIndices n).obj v) :=
  Fin.lastCases (SimplexCategory.const _ ⦋0⦌ 0 ≫ eqToHom (snocZero_obj_last _).symm)
    fun i ↦ eqToHom (snocZero_obj_castSucc ((firstIndices n).obj v) i).symm

theorem toSnocZero_naturality {v w : MultiSimplex (n + 1)} (g : v ⟶ w) :
    g ≫ toSnocZero w = toSnocZero v ≫ (snocZero n).map ((firstIndices n).map g) := by
  funext j
  refine SimplexCategory.Hom.ext _ _ ?_
  induction j using Fin.lastCases with
  | last =>
    have : Subsingleton (Fin (((snocZero n).obj ((firstIndices n).obj w) (Fin.last n)).len + 1)) := by
      rw [snocZero_obj_last]; exact inferInstanceAs (Subsingleton (Fin 1))
    exact OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim _ _)
  | cast i =>
    have h := Functor.congr_hom (show snocZero n ⋙ Pi.eval _ i.castSucc =
        Pi.eval (fun _ : Fin n ↦ SimplexCategory) i by
      rw [snocZero, Functor.pi'_eval, Fin.lastCases_castSucc]) ((firstIndices n).map g)
    refine congrArg SimplexCategory.Hom.toOrderHom ?_
    simp only [Functor.comp_map, Pi.eval_map] at h
    simp only [Pi.comp_apply, toSnocZero, Fin.lastCases_castSucc, h]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

end MultiSimplex

namespace GammaSpace

variable {n : ℕ}

/-- The truncation of a symmetric monoidal `(∞, n + 1)`-category: the value at last index `[0]`.


-/
def truncate (A : GammaSpace.{u} (n + 1)) : GammaSpace.{u} n :=
  (𝟭 SegalGamma).prod (MultiSimplex.snocZero n).op ⋙ A

/-- The extension of a symmetric monoidal `(∞, n)`-category: constant in the last index.

-/
def extend (A : GammaSpace.{u} n) : GammaSpace.{u} (n + 1) :=
  (𝟭 SegalGamma).prod (MultiSimplex.firstIndices n).op ⋙ A

/-- Extension of maps. -/
def extendMap {A B : GammaSpace.{u} n} (F : A ⟶ B) : A.extend ⟶ B.extend :=
  Functor.whiskerLeft _ F

/-- The canonical map from the extension of the truncation, by degeneracies in the last index.

-/
def fromTruncate (A : GammaSpace.{u} (n + 1)) : A.truncate.extend ⟶ A where
  app p := A.map (𝟙 p.1, (MultiSimplex.toSnocZero p.2.unop).op)
  naturality p q g := by
    change A.map _ ≫ A.map _ = A.map _ ≫ A.map _
    rw [← A.map_comp, ← A.map_comp]
    refine congrArg A.map (Prod.ext ?_ ?_)
    · exact (Category.comp_id g.1).trans (Category.id_comp g.1).symm
    · exact (congrArg Quiver.Hom.op (MultiSimplex.toSnocZero_naturality g.2.unop)).symm

/-- A functor `F : B → τ A` into the truncation, regarded as a functor to the ambient
`(n + 1)`-category: the composite `ε B → ε (τ A) → A` with the canonical map.


-/
def intoAmbient {B : GammaSpace.{u} n} {A : GammaSpace.{u} (n + 1)} (F : B ⟶ A.truncate) :
    B.extend ⟶ A :=
  extendMap F ≫ A.fromTruncate

end GammaSpace

end Canon
