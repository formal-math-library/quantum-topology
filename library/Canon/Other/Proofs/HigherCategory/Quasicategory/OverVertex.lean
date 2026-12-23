import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Full simplicial subsets and slices over a vertex

A property of vertices cuts out a full simplicial subset. The slice over a vertex has as simplices
the simplices of one dimension more ending at it, and projects to the simplicial set by forgetting
that vertex; the projection has a tautological natural transformation to the constant map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {X : SSet.{u}}

/-- The full simplicial subset spanned by the vertices with a property.

-/
def fullSubcomplex_o (X : SSet.{u}) (P : X _⦋0⦌ → Prop) : X.Subcomplex where
  obj a := {σ | ∀ i : Fin (a.unop.len + 1), P (X.map (SimplexCategory.const ⦋0⦌ a.unop i).op σ)}
  map {a b} g σ hσ i := by
    rw [← Functor.map_comp_apply]
    exact hσ (g.unop.toOrderHom i)

namespace overVertex

/-- The extension of a monotone map by a last vertex sent to the last vertex. -/
def extendLast {a b : SimplexCategory} (f : a ⟶ b) : ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (Fin.last (b.len + 1)) fun i ↦ (f.toOrderHom i).castSucc
      monotone' := fun i j hij ↦ by
        induction j using Fin.lastCases with
        | last => simpa using Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
          | cast i => simpa using f.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 hij) }

theorem extendLast_last {a b : SimplexCategory} (f : a ⟶ b) :
    (extendLast f).toOrderHom (Fin.last (a.len + 1)) = Fin.last (b.len + 1) :=
  Fin.lastCases_last (motive := fun _ ↦ Fin (b.len + 2))

theorem extendLast_castSucc {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 1)) :
    (extendLast f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin (b.len + 2)) i

/-- The inclusion of the vertices other than the last one. -/
def initialFace (a : SimplexCategory) : a ⟶ ⦋a.len + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.castSucc, fun _ _ h ↦ h⟩

/-- The map `i ↦ i` where `t i = 0` and `i ↦ last` where `t i = 1`. -/
def collapseMap (a : SimplexCategory) (t : a ⟶ ⦋1⦌) : a ⟶ ⦋a.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦ if t.toOrderHom i = 0 then i.castSucc else Fin.last _
      monotone' := fun i j hij ↦ by
        dsimp only
        split_ifs with hi hj hj
        · exact Fin.castSucc_le_castSucc_iff.2 hij
        · exact Fin.le_last _
        · exact absurd (le_antisymm (hj ▸ t.toOrderHom.monotone hij) (Fin.zero_le _)) hi
        · rfl }

end overVertex

open overVertex

/-- The slice over a vertex: an `m`-simplex is an `(m + 1)`-simplex whose last vertex is the given
one.


-/
def overVertex (x : X _⦋0⦌) : SSet.{u} where
  obj a := {σ : X _⦋a.unop.len + 1⦌ //
    X.map (SimplexCategory.const ⦋0⦌ ⦋a.unop.len + 1⦌ (Fin.last _)).op σ = x}
  map {a b} g := ↾fun σ ↦ ⟨X.map (extendLast g.unop).op σ.1, by
    rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp, extendLast_last]
    exact σ.2⟩
  map_id a := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (by
    have h : extendLast (𝟙 a.unop) = 𝟙 _ := by
      ext i : 3
      induction i using Fin.lastCases with
      | last => exact extendLast_last _
      | cast i => exact extendLast_castSucc _ i
    show X.map _ σ.1 = σ.1
    rw [unop_id, h, op_id]
    exact X.map_id_apply _ _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (by
    have h : extendLast (g.unop ≫ f.unop) = extendLast g.unop ≫ extendLast f.unop := by
      ext i : 3
      induction i using Fin.lastCases with
      | last =>
        refine (extendLast_last _).trans ?_
        exact ((congrArg (extendLast f.unop).toOrderHom (extendLast_last _)).trans
          (extendLast_last _)).symm
      | cast i =>
        refine (extendLast_castSucc _ i).trans ?_
        exact ((congrArg (extendLast f.unop).toOrderHom (extendLast_castSucc _ i)).trans
          (extendLast_castSucc _ _)).symm
    show X.map _ σ.1 = X.map _ (X.map _ σ.1)
    rw [unop_comp, h, op_comp]
    exact X.map_comp_apply _ _ _)

namespace overVertex

/-- The projection forgetting the last vertex.

-/
def forget (x : X _⦋0⦌) : overVertex x ⟶ X where
  app a := ↾fun σ ↦ X.map (initialFace a.unop).op σ.1
  naturality a b g := ConcreteCategory.hom_ext _ _ fun σ ↦ by
    show X.map _ (X.map _ σ.1) = X.map g (X.map _ σ.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    refine congrArg (fun k ↦ X.map k σ.1) (Quiver.Hom.unop_inj ?_)
    ext i : 3
    exact extendLast_castSucc g.unop i

/-- The tautological natural transformation from the projection to the constant map at the
vertex, which extends a simplex by its last vertex.

-/
noncomputable def toConst (x : X _⦋0⦌) : Homotopy (forget x) (SSet.const x) where
  h :=
    { app := fun a ↦ ↾fun p ↦
        X.map (collapseMap a.unop (stdSimplex.objEquiv p.2)).op p.1.1
      naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        show X.map _ (X.map _ p.1.1) = X.map g (X.map _ p.1.1)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        refine congrArg (fun k ↦ X.map k p.1.1) (Quiver.Hom.unop_inj ?_)
        ext i : 3
        show (extendLast g.unop).toOrderHom
            (if (stdSimplex.objEquiv p.2).toOrderHom (g.unop.toOrderHom i) = 0 then i.castSucc
              else Fin.last _) =
          if (stdSimplex.objEquiv p.2).toOrderHom (g.unop.toOrderHom i) = 0 then
            (g.unop.toOrderHom i).castSucc else Fin.last _
        split_ifs
        · exact extendLast_castSucc g.unop i
        · exact extendLast_last g.unop }
  h₀ := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    congrArg (fun k ↦ X.map k σ.1) (Quiver.Hom.unop_inj (by
      ext i : 3
      show (if (0 : Fin 2) = 0 then i.castSucc else Fin.last _) = i.castSucc
      exact if_pos rfl)))
  h₁ := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    show X.map _ σ.1 = X.map (SimplexCategory.const _ _ 0).op x
    conv_rhs => rw [← σ.2, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
    refine congrArg (fun k ↦ X.map k σ.1) (Quiver.Hom.unop_inj ?_)
    ext i : 3
    show (if (1 : Fin 2) = 0 then i.castSucc else Fin.last _) = Fin.last _
    exact if_neg (by decide))
  rel := NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun p ↦ p.1.2.elim)

end overVertex

end SSet
