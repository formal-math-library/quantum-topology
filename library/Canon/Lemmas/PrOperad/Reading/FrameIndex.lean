/-
The index maps of the equivalences of frames and of readings.
-/
import Canon.Lemmas.PrOperad.Reading.Products

/-!
# Index maps

* `Frame.IsAligned`: the equivalence of the frame keeps the order of the members; so do those of
  the frames of members and of families.
* `IsOperadic.index_read`: between such frames the index map of a reading is that of its morphism
  of objects.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam CellMap

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : OperadicNerve.Fam U hC → Prop} {k : Type w} [CommRing k]
  {D : CellMap k (familyPart Q : SSet.{w + 2})} {M : C} {A : CategoryTheory.Pr.{w, w, w+1} k}

/-- The equivalence of the frame keeps the order of the members. -/
structure Frame.IsAligned (G : Frame D) : Prop where
  card : (readObj D G.pt).1 = G.pt.1.1
  card_fam : G.pt.1.1 = G.fam.1
  index : ∀ i, Hom.index G.lift i = some (Fin.cast card_fam (Fin.cast card i))

theorem exists_map_eq_eqToHom {X Y : PrOp.Fam.{w} k} (L : X ⟶ Y) (hc : X.1 = Y.1)
    (hi : ∀ i, Hom.index L i = some (Fin.cast hc i)) :
    ∃ e, (PrOp.Fam.indexFunctor k).map L = eqToHom e := by
  obtain ⟨m, X⟩ := X
  obtain ⟨n, Y⟩ := Y
  obtain rfl : m = n := hc
  exact ⟨rfl, funext hi⟩

theorem Frame.IsAligned.exists_map_eq {G : Frame D} (h : G.IsAligned) :
    ∃ e, (PrOp.Fam.indexFunctor k).map G.lift = eqToHom e :=
  exists_map_eq_eqToHom G.lift (h.card.trans h.card_fam) h.index

namespace IsOperadic

variable (h : IsOperadic D)
include h

theorem isAligned_member (a : MemberFrame D M A) : a.frame.IsAligned where
  card := h.card_readObj
  card_fam := rfl
  index i := by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (a.isEquiv.index_ne_none i)
    exact hm.trans (congrArg some (Subsingleton.elim _ _))

theorem isAligned_frame (X : {X : OperadicNerve.Fam U hC // Q X})
    {B : Fin X.1.1 → CategoryTheory.Pr.{w, w, w+1} k} (A : ∀ j, MemberFrame D (X.1.2 j) (B j)) :
    (h.frame X A).IsAligned where
  card := h.card_readObj
  card_fam := rfl
  index i := by
    refine (tupleIndex_eq_some_iff (Y := of B) (h.disjoint_lift X A)).2 ?_
    obtain ⟨m, hm, hm'⟩ := h.exists_proj_comp_lift X A (Fin.cast h.card_readObj i)
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 (hm'.index_ne_none 0)
    exact (congrFun (congrArg Hom.index hm.symm) i).trans ((Hom.index_comp _ m i).trans
      ((congrArg (Option.bind · (Hom.index m)) (Hom.index_proj_self (readObj D X) i)).trans
        (hl.trans (congrArg some (Subsingleton.elim _ _)))))

/-- The index map of a reading is that of its morphism of objects. -/
theorem index_read {G G' : Frame D} (hG : G.IsAligned) (hG' : G'.IsAligned) (r : G ⟶ G')
    (i : Fin G.pt.1.1) : Hom.index r.read (Fin.cast hG.card_fam i) =
      (OperadicNerve.Fam.Hom.index r.hom i).map (Fin.cast hG'.card_fam) := by
  obtain ⟨hX, hY, hi⟩ := h.exists_index_readHom r.hom
  let l : Fin (readObj D G.pt).1 := Fin.cast hG.card.symm i
  have e₁ : Hom.index (G.lift ≫ r.read) l = Hom.index r.read (Fin.cast hG.card_fam i) :=
    (Hom.index_comp _ _ l).trans (congrArg (Option.bind · (Hom.index r.read)) (hG.index l))
  have e₂ : Hom.index (readHom D r.hom ≫ G'.lift) l =
      (Hom.index (readHom D r.hom) l).bind (Hom.index G'.lift) := Hom.index_comp _ _ l
  refine e₁.symm.trans ((congrFun r.iso.2 (some l)).trans (e₂.trans ?_))
  have e₃ : (Hom.index (readHom D r.hom) l).map (Fin.cast hY) =
      OperadicNerve.Fam.Hom.index r.hom i := hi l
  rw [← e₃]
  cases Hom.index (readHom D r.hom) l with
  | none => rfl
  | some m => exact hG'.index m

end IsOperadic

end FactorizationHomology.Bridge

end
