/-
Frames for families whose members have frames.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveTuple
import Canon.Lemmas.PrOperad.Member
import Canon.Lemmas.PrOperad.Reading.Frames

/-!
# Frames of families

Data on a part of an operadic nerve are *operadic* when they lie over the finite pointed sets and
send the projections of the families to their members to coCartesian edges.  The category of a
family is then equivalent to the product of those of its members.

* `IsOperadic D`: the data are operadic.
* `MemberFrame D M B`: the category `B` is equivalent to the value at the one-member family of `M`.
* `IsOperadic.frame`: the frame of a family whose members have frames.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam CellMap

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : OperadicNerve.Fam U hC → Prop} {k : Type w} [CommRing k]
  {D : CellMap k (familyPart Q : SSet.{w + 2})}

/-- Data over the finite pointed sets that send the projections of families to their members to
coCartesian edges. -/
structure IsOperadic (D : CellMap k (familyPart Q : SSet.{w + 2})) : Prop where
  proj : D.toHom ≫ PrOp.proj k = (familyPart Q).ι ≫ OperadicNerve.proj U hC
  inert : ∀ {X : OperadicNerve.Fam U hC} (hX : Q X) (j : Fin X.1)
    (hj : Q (OperadicNerve.Fam.singleObj U hC (X.2 j))),
    IsCoCartesianEdge (PrOp.proj k)
      (PrOp.edge (readHom D (X := ⟨X, hX⟩) (Y := ⟨_, hj⟩) (OperadicNerve.Fam.memberHom X j)))

theorem exists_cast_of_mk₁_eq {a b a' b' : ℕ} {α : Fin a → Option (Fin b)}
    {β : Fin a' → Option (Fin b')}
    (h : ComposableArrows.mk₁ (X₀ := FinPtd.of.{w} a) (X₁ := FinPtd.of.{w} b) α =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{w} a') (X₁ := FinPtd.of.{w} b') β) :
    ∃ (ha : a = a') (hb : b = b'), ∀ i, (α i).map (Fin.cast hb) = β (Fin.cast ha i) := by
  have h' := congrArg (fun F : ComposableArrows FinPtd.{w} 1 =>
    (⟨F.obj 0, F.obj 1, F.map (homOfLE (Fin.zero_le (1 : Fin 2)))⟩ :
      Σ A B : FinPtd.{w}, A ⟶ B)) h
  obtain rfl : a = a' := congrArg (fun s : Σ A B : FinPtd.{w}, A ⟶ B => s.1.card) h'
  obtain rfl : b = b' := congrArg (fun s : Σ A B : FinPtd.{w}, A ⟶ B => s.2.1.card) h'
  have e : α = β := CoherentNerve.hom_eq_of_sigma_mk_eq h'
  exact ⟨rfl, rfl, fun i => by rw [e]; simp⟩

namespace IsOperadic

variable (h : IsOperadic D) {X Y : {X : OperadicNerve.Fam U hC // Q X}}
include h

/-- The index map of the value at a morphism is that of the morphism. -/
theorem exists_index_readHom (f : X.1 ⟶ Y.1) :
    ∃ (hX : (readObj D X).1 = X.1.1) (hY : (readObj D Y).1 = Y.1.1), ∀ i,
      (Hom.index (readHom D f) i).map (Fin.cast hY) =
        OperadicNerve.Fam.Hom.index f (Fin.cast hX i) :=
  exists_cast_of_mk₁_eq.{w + 2} ((PrOp.proj_app_edge (readHom D f)).symm.trans
    ((congrArg ((PrOp.proj k).app _) (D.toHom_app_edge (partEdge f)).symm).trans
      ((congrArg (fun G => G.app (op ⦋1⦌) (partEdge f).edge) h.proj).trans
        (OperadicNerve.proj_app_edge f))))

theorem card_readObj : (readObj D X).1 = X.1.1 :=
  (h.exists_index_readHom (𝟙 X.1)).1

/-- The value at the projection of a family to a member is a projection followed by an
equivalence. -/
theorem exists_isEquiv_memberHom (j : Fin X.1.1)
    (hj : Q (OperadicNerve.Fam.singleObj U hC (X.1.2 j))) :
    ∃ m : single ((readObj D X).2 (Fin.cast h.card_readObj.symm j)) ⟶ readObj D ⟨_, hj⟩,
      Hom.proj _ _ ≫ m = readHom D (Y := ⟨_, hj⟩) (OperadicNerve.Fam.memberHom X.1 j) ∧
        IsEquiv m := by
  refine exists_isEquiv_of_isCoCartesianEdge h.card_readObj (h.inert X.2 j hj) (fun i => ?_)
    (q := readHom D (X := ⟨_, hj⟩) (OperadicNerve.Fam.memberIncl X.1 j))
    (Groupoid.inv (readComp D _ _ _ (OperadicNerve.Fam.memberIncl_comp_memberHom X.1 j)) ≫
      eqToHom (readHom_id D))
  obtain ⟨hX, hY, hi⟩ := h.exists_index_readHom (Y := ⟨_, hj⟩)
    (OperadicNerve.Fam.memberHom X.1 j)
  rw [← Option.map_eq_none_iff (f := Fin.cast hY), hi, OperadicNerve.Fam.index_memberHom]
  have hij : Fin.cast hX i = j ↔ i = Fin.cast h.card_readObj.symm j :=
    ⟨fun e => e ▸ rfl, fun e => e ▸ rfl⟩
  rw [ite_eq_right_iff, hij]
  exact ⟨fun e h => Option.some_ne_none _ (e h), fun e h => absurd h e⟩

end IsOperadic

/-- A category equivalent to the value of data at a family with one member. -/
structure MemberFrame (D : CellMap k (familyPart Q : SSet.{w + 2})) (M : C)
    (B : CategoryTheory.Pr.{w, w, w+1} k) where
  mem : Q (OperadicNerve.Fam.singleObj U hC M)
  /-- The equivalence. -/
  lift : readObj D ⟨_, mem⟩ ⟶ single B
  isEquiv : IsEquiv lift

/-- The frame of a family with one member. -/
abbrev MemberFrame.frame {M : C} {B : CategoryTheory.Pr.{w, w, w+1} k} (A : MemberFrame D M B) :
    Frame D :=
  ⟨⟨_, A.mem⟩, single B, A.lift, A.isEquiv⟩

namespace IsOperadic

variable (h : IsOperadic D) (X : {X : OperadicNerve.Fam U hC // Q X})
  {B : Fin X.1.1 → CategoryTheory.Pr.{w, w, w+1} k} (A : ∀ j, MemberFrame D (X.1.2 j) (B j))
include h

theorem exists_proj_comp_lift (j : Fin X.1.1) :
    ∃ m : single ((readObj D X).2 (Fin.cast h.card_readObj.symm j)) ⟶ single (B j),
      Hom.proj _ _ ≫ m = readHom D (Y := ⟨_, (A j).mem⟩) (OperadicNerve.Fam.memberHom X.1 j) ≫
        (A j).lift ∧ IsEquiv m := by
  obtain ⟨m, hm, hm'⟩ := h.exists_isEquiv_memberHom (X := X) j (A j).mem
  exact ⟨m ≫ (A j).lift, by rw [← Category.assoc, hm], hm'.comp (A j).isEquiv⟩

theorem disjoint_lift (i : Fin (readObj D X).1) (j j' : Fin X.1.1)
    (hj : Hom.index (readHom D (Y := ⟨_, (A j).mem⟩) (OperadicNerve.Fam.memberHom X.1 j) ≫
        (A j).lift) i = some 0)
    (hj' : Hom.index (readHom D (Y := ⟨_, (A j').mem⟩) (OperadicNerve.Fam.memberHom X.1 j') ≫
        (A j').lift) i = some 0) : j = j' := by
  obtain ⟨m, hm, -⟩ := h.exists_proj_comp_lift X A j
  obtain ⟨m', hm', -⟩ := h.exists_proj_comp_lift X A j'
  rw [← hm] at hj
  rw [← hm'] at hj'
  exact Fin.cast_injective _ ((eq_of_index_proj_comp hj).symm.trans (eq_of_index_proj_comp hj'))

/-- The frame of a family whose members have frames. -/
def frame : Frame D where
  pt := X
  fam := of B
  lift := Hom.tuple (Y := of B) (fun j => readHom D (Y := ⟨_, (A j).mem⟩)
    (OperadicNerve.Fam.memberHom X.1 j) ≫ (A j).lift) (h.disjoint_lift X A)
  isEquiv := isEquiv_of_proj (Y := of B) h.card_readObj fun j => by
    obtain ⟨m, hm, hm'⟩ := h.exists_proj_comp_lift X A j
    exact ⟨m, (Hom.tuple_comp_proj (Y := of B) (h.disjoint_lift X A) j).trans hm.symm, hm'⟩

end IsOperadic

end FactorizationHomology.Bridge

end
