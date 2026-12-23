import Canon.Lemmas.Supplements.CobordismAction.PictureBase
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedBoxes
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedPaths

/-!
# Faces with empty pictures

The points of a picture avoid the intervals of the first two directions of the bordism.  So the
picture is empty over the faces with only one vertex in one of these directions.

## Main results

* `Supplements.PictureTuple.eq_empty_of_constant`: where the intervals of one of the first two
  directions coincide the picture is empty.
* `Supplements.exists_comp_emptyPicture`: the looped faces of a bordism with a picture as bordisms
  with empty pictures.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion CobordismSingularities
open CobordismLow.Local
open CobordismLow.Slices (elementMap)

noncomputable section

namespace Supplements

/-- The bordisms with empty pictures are a part of those with pictures. -/
instance mono_emptyPicture (J : PictureCell) : Mono (Functor.uncurry.map (emptyPicture.app J)) := by
  have h : emptyPicture.app J ≫ forgetPicture.app J = 𝟙 _ :=
    NatTrans.congr_app emptyPicture_forgetPicture J
  exact mono_of_mono_fac (h := 𝟙 _) ((Functor.map_comp _ _ _).symm.trans
    ((congrArg Functor.uncurry.map h).trans (Functor.uncurry.map_id _)))

variable {J : Cell} {l : ℕ}

/-- Where the intervals of one of the first two directions coincide the picture is empty. -/
theorem PictureTuple.eq_empty_of_constant {m : ℕ} {k : Fin 3 → ℕ} (q : PictureTuple J m k l)
    {i : Fin 3} (hi : i ∈ Set.Iic (1 : Fin 3))
    (h : ∀ s, (q.1.2.1.1.1 i).b 0 s = (q.1.2.1.1.1 i).b (Fin.last (k i)) s) (β : Fin m) :
    q.1.2.2 β = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  have hc : InCut q.1.2.1.1.1 i z.1 :=
    ⟨0, (q.mem_box hz i).1.le, ((q.mem_box hz i).2.trans_eq (h _).symm).le⟩
  match i, hi with
  | 0, _ => exact ((q.2 β).avoids z hz).1 hc
  | 1, _ => exact ((q.2 β).avoids z hz).2 hc

/-- Over the faces with only one vertex in one of the first two directions, or without label, the
pictures are empty. -/
theorem exists_emptyPicture_eq (J : Cell) {c : Fin 3 → SimplexCategory} {d : Index 3}
    (f : Index.mk 1 c ⟶ d) (hf : face f ∈ loopedFaces (Set.Iic 1) c) {l : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj (pictureGamma J)).obj (Index.mk 1 c)).obj l) :
    ∃ y, ((Functor.uncurry.map (emptyPicture.app (PictureCell.mk J))).app d).app l y =
      ((Functor.uncurry.obj (pictureGamma J)).map f).app l p := by
  let q : PictureTuple J d.1 (fun i => (d.2.unop i).len) l.unop.len :=
    ((Functor.uncurry.obj (pictureGamma J)).map f).app l p
  have h : ∀ β, q.1.2.2 β = ∅ := fun β => by
    by_cases hl : (0 : Fin 1) ∈ labels f
    · obtain ⟨i, hi, hc⟩ := hf hl
      refine q.eq_empty_of_constant hi (fun s => ?_) β
      exact congrArg (fun x => (p.1.2.1.1.1 i).b x s) (Finset.card_le_one.1 hc _
        (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last _))))
    · refine Set.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨β', h⟩ := Set.mem_iUnion.1 hz.1
      obtain ⟨h, -⟩ := Set.mem_iUnion.1 h
      obtain rfl := Fin.fin_one_eq_zero β'
      exact hl (mem_labels.2 fun h' => Fin.succ_ne_zero β (h.symm.trans h'))
  exact ⟨((Functor.uncurry.map (forgetPicture.app (PictureCell.mk J))).app d).app l q,
    PictureTuple.ext rfl rfl (funext fun β => (h β).symm)⟩

/-- **The looped faces of a bordism with a picture** are bordisms with empty pictures. -/
theorem exists_comp_emptyPicture {c : Fin 3 → SimplexCategory}
    (x : ((Functor.uncurry.obj (pictureGamma J)).obj (Index.mk 1 c)) _⦋0⦌) :
    ∃ s, s ≫ Functor.uncurry.map (emptyPicture.app (PictureCell.mk J)) =
      (part (loopedFaces (Set.Iic 1) c)).ι ≫ elementMap x :=
  exists_comp_eq_of_mono _ _ fun {_ _} y => exists_emptyPicture_eq J y.1 y.2 _

end Supplements

end
