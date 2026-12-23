import Canon.Lemmas.PointedMorita.BasicFamily
import Canon.Lemmas.PointedMorita.BasicTuples

/-!
# The cells of aligned families of basic boxes

Let `Q` be a category with a functor `e` to tuples of basic boxes.  The aligned families in `Q` have
families of basic cells.  Those over an object `b` that forget no box fall into the parts in the
members of `b`, which are families of basic cells as well.

## Main definitions and results

* `FactorizationHomology.BoxTuple.alignedCells`: the cells of the aligned families in `Q`.
* `FactorizationHomology.BoxTuple.overToBasic`: families of cells over a basic box are basic.
* `FactorizationHomology.BoxTuple.toMember`: the map to the cells in one member.
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory}

instance : (CellFamily.index.{u} K).Faithful where
  map_injective h := CellFamily.hom_ext h

namespace BoxTuple

variable {s : ∀ d, Fin (K d).len → ℝ} {T : BoxTuple n} {j : Fin T.card}

/-- The families of cells over a basic box are basic. -/
def overToBasic (hT : (T.box j).IsBasic s) :
    Over (memberCell.{u} s j) ⥤ (CellFamily.IsBasic.{u} (K := K)).FullSubcategory :=
  ObjectProperty.lift _ (Over.forget _ ⋙ wideSubcategoryInclusion _) fun x a d => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (x.hom.2 a)
    have h := x.hom.1.2.1 a b hb d
    exact (Fin.le_def.1 h.2).trans ((hT d).trans (Nat.succ_le_succ h.1))

/-- The map of pointed finite sets of the cells in a member. -/
theorem index_map_rho (S : AlignedOver T) (j : Fin T.card) :
    ((toOpenFam.{u} n ⋙ OpenFam.index _).map S.obj.hom ≫ FinPtd.rho.{u} T.card j :
      FinPtd.of S.obj.left.obj.card ⟶ FinPtd.of 1) =
      (CellFamily.index K).map ((toMemberFamily s j).app S) ≫
        (CellFamily.index K).map ((member s j).obj S).hom.1 := by
  let i := memberEmb S j
  let f : Fin S.obj.left.obj.card → Option (Fin 1) := fun a =>
    ((((toCellFamily.{u} s).obj S.obj.left).proj i).1 a).bind fun _ => some (0 : Fin 1)
  have hf (a b) : (((toCellFamily.{u} s).obj S.obj.left).proj i).1 a = some b ↔ i b = a :=
    CellFamily.proj_apply _ _ _ _
  change (fun a => (S.obj.hom.1 a).bind (FinPtd.rho.{u} T.card j)) = f
  refine funext fun a => ?_
  by_cases ha : S.obj.hom.1 a = some j
  · obtain ⟨c, hc⟩ := mem_range_fibreEmb.2 ha
    simp only [f, (hf a c).2 hc, ha, Option.bind_some]
    exact if_pos rfl
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (S.property a)
    simp only [f, hk, Option.bind_some, Option.eq_none_iff_forall_ne_some.2 fun c hc =>
      ha (mem_range_fibreEmb.1 ⟨c, (hf a c).1 hc⟩)]
    exact if_neg fun h => ha (hk.trans (congrArg some h))

variable {Q : Type u} [Category.{0} Q] (e : Q ⥤ BoxTuple n) (hb : ∀ b, IsBasic s (e.obj b))

/-- The cells of the aligned families. -/
def alignedCells : (IsAligned.inverseImage e).FullSubcategory ⥤
    (CellFamily.IsBasic.{u} (K := K)).FullSubcategory :=
  ObjectProperty.lift _ (IsAligned.lift ((IsAligned.inverseImage e).ι ⋙ e)
    (fun x => x.property) ⋙ toCellFamily s) fun x => isBasic_toCellFamily (hb x.obj)

/-- The map from the cells of an aligned family to those in one member. -/
def toMember (b : Q) (j : Fin (e.obj b).card) :
    (totalBelow e b).ι ⋙ CostructuredArrow.proj _ _ ⋙ alignedCells.{u} e hb ⟶
      toAlignedOver e b ⋙ member s j ⋙ overToBasic (hb b j) where
  app x := ObjectProperty.homMk ((toMemberFamily s j).app ((toAlignedOver e b).obj x))
  naturality _ _ f := ObjectProperty.hom_ext _
    ((toMemberFamily s j).naturality ((toAlignedOver e b).map f))

end BoxTuple

end FactorizationHomology
