/-
Existence of frames and of readings of given morphisms.
-/
import Canon.Lemmas.PrOperad.Reading.Pairs

/-!
# Existence of readings

* `Frame.exists_hom_eq`: every morphism of objects has a reading.
* `IsOperadic.exists_memberFrame`: the value at a one-member family is equivalent to a category.
* `IsOperadic.nonempty_product`: a morphism from two copies of an object to the object that keeps
  both is a multiplication.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace PrTensor.PrOp.Fam

universe w

variable {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k} {A B E : CategoryTheory.Pr.{w, w, w+1} k}

/-- A morphism of families with an inverse discards no variable. -/
theorem IsEquiv.index_ne_none {L : X ⟶ Y} (h : IsEquiv L) (i : Fin X.1) : Hom.index L i ≠ none := by
  obtain ⟨M, ⟨c⟩, -⟩ := h
  intro hi
  have e : Hom.index (L ≫ M) i = some i := (congrFun c.2 (some i)).trans (Hom.index_id X i)
  rw [Hom.index_comp, hi] at e
  exact Option.some_ne_none _ e.symm

/-- Every member of the target of an equivalence depends on a variable. -/
theorem IsEquiv.exists_index_eq {L : X ⟶ Y} (h : IsEquiv L) (j : Fin Y.1) :
    ∃ i, Hom.index L i = some j := by
  obtain ⟨M, -, ⟨c⟩⟩ := h
  have e : Hom.index (M ≫ L) j = some j := (congrFun c.2 (some j)).trans (Hom.index_id Y j)
  rw [Hom.index_comp] at e
  obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 e
  exact ⟨i, hi⟩

/-- A family of two objects is determined by the objects. -/
def pairIso (A B : CategoryTheory.Pr.{w, w, w+1} k) :
    Functor.prod' (Pi.eval (fun i => (pair A B).cat i) (0 : Fin 2) : (pair A B).total ⥤ A.carrier)
      (Pi.eval (fun i => (pair A B).cat i) (1 : Fin 2) : (pair A B).total ⥤ B.carrier) ⋙
        pairFunctor A B ≅ 𝟭 (pair A B).total :=
  NatIso.pi' fun i => match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _

/-- The functor of two variables of a morphism determines the morphism. -/
def uncurryIso (f : pair A B ⟶ single E) : uncurry₂ (Hom.toBifunctor f) ≅ Hom.multi f :=
  Functor.isoWhiskerLeft _ (Functor.currying.counitIso.app (pairFunctor A B ⋙ Hom.multi f)) ≪≫
    Functor.isoWhiskerRight (pairIso A B) (Hom.multi f)

/-- The isomorphism of a morphism with that of its functor of two variables. -/
def ofUncurryHom (f : pair A B ⟶ single E) (hf : ∀ i, Hom.index f i = some 0)
    (h : IsCocontinuousMultilinear k (uncurry₂ (Hom.toBifunctor f))) :
    Hom.ofMulti (uncurry₂ (Hom.toBifunctor f)) h ⟶ f :=
  Hom.homMk (funext fun o => match o with
    | none => f.2.1.symm
    | some i => (hf i).symm) (NatIso.pi' (Fin.cases (uncurryIso f) fun i => i.elim0))

end PrTensor.PrOp.Fam

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam CellMap

universe w

section

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'} {k : Type w} [CommRing k] {D : CellMap k (P.sub : SSet.{w + 2})}

/-- Every morphism of objects has a reading. -/
theorem Frame.exists_hom_eq (F G : Frame D) (f : F.pt.1 ⟶ G.pt.1) : ∃ r : F ⟶ G, r.hom = f := by
  obtain ⟨M, ⟨c⟩, -⟩ := F.isEquiv
  exact ⟨⟨f, M ≫ readHom D f ≫ G.lift, whiskerRight c (readHom D f ≫ G.lift)⟩, rfl⟩

/-- The morphism of families of a reading may be replaced by an isomorphic one. -/
def Frame.Reading.replace {F G : Frame D} (r : F ⟶ G) {f : F.fam ⟶ G.fam} (c : f ⟶ r.read) :
    F ⟶ G :=
  ⟨r.hom, f, whiskerLeft F.lift c ≫ r.iso⟩

end

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : OperadicNerve.Fam U hC → Prop} {k : Type w} [CommRing k]
  {D : CellMap k (familyPart Q : SSet.{w + 2})} {M : C} {A : CategoryTheory.Pr.{w, w, w+1} k}

namespace IsOperadic

variable (h : IsOperadic D)
include h

theorem exists_memberFrame (hM : Q (OperadicNerve.Fam.singleObj U hC M)) :
    ∃ A, Nonempty (MemberFrame D M A) := by
  obtain ⟨A, hA⟩ : ∃ A, readObj D ⟨_, hM⟩ = PrOp.Fam.single A := by
    have e := h.card_readObj (X := ⟨_, hM⟩)
    generalize readObj D ⟨_, hM⟩ = Y at e
    obtain ⟨m, E⟩ := Y
    obtain rfl : m = 1 := e
    exact ⟨E 0, congrArg (Sigma.mk 1) (funext fun i => congrArg E (Subsingleton.elim i 0))⟩
  refine ⟨A, ⟨⟨hM, eqToHom hA, ?_⟩⟩⟩
  generalize readObj D ⟨_, hM⟩ = Y at hA
  subst hA
  exact isEquiv_id _

/-- The index map of a reading into the frame of a member of a morphism that keeps all members. -/
theorem index_read_eq {G : Frame D} {a : MemberFrame D M A} (r : G ⟶ a.frame)
    (hr : ∀ i, OperadicNerve.Fam.Hom.index r.hom i = some 0) (i : Fin G.fam.1) :
    Hom.index r.read i = some 0 := by
  obtain ⟨l, hl⟩ := G.isEquiv.exists_index_eq i
  obtain ⟨hX, hY, hi⟩ := h.exists_index_readHom r.hom
  obtain ⟨l', hl'⟩ : ∃ l', Hom.index (readHom D r.hom) l = some l' := by
    cases h' : Hom.index (readHom D r.hom) l with
    | none => exact absurd ((hi l).symm.trans (congrArg (Option.map (Fin.cast hY)) h')) (by
        rw [hr]
        exact Option.some_ne_none _)
    | some l' => exact ⟨l', rfl⟩
  have e : Hom.index r.read i = Hom.index a.lift l' :=
    (congrArg (Option.bind · (Hom.index r.read)) hl).symm.trans
      ((Hom.index_comp G.lift r.read l).symm.trans ((congrFun r.iso.2 (some l)).trans
        ((Hom.index_comp (readHom D r.hom) a.lift l).trans
          (congrArg (Option.bind · (Hom.index a.lift)) hl'))))
  rw [e]
  cases h' : Hom.index a.lift l' with
  | none => exact absurd h' (a.isEquiv.index_ne_none l')
  | some m => exact congrArg some (Subsingleton.elim _ _)

/-- A morphism of objects from two copies to one that keeps both is a multiplication. -/
theorem nonempty_product (a : MemberFrame D M A) (h₂ : Q (OperadicNerve.Fam.copies U hC 2 M))
    (m : OperadicNerve.Fam.copies U hC 2 M ⟶ OperadicNerve.Fam.singleObj U hC M)
    (hm : ∀ i, OperadicNerve.Fam.Hom.index m i = some 0) : Nonempty (h.Product a h₂ m) := by
  obtain ⟨r, rfl⟩ := Frame.exists_hom_eq (h.frame₂ a h₂) a.frame m
  have hr := h.index_read_eq r hm
  have hT := Hom.additive_linear_preservesColimits_toBifunctor (A := A) (B := A) r.read hr
  have hT' := isCocontinuousMultilinear_uncurry₂ _ hT.2 hT.1
  exact ⟨⟨Hom.toBifunctor (A := A) (B := A) r.read, hT',
    (r.replace (ofUncurryHom (A := A) (B := A) r.read hr hT')).iso⟩⟩

end IsOperadic

end FactorizationHomology.Bridge

end
