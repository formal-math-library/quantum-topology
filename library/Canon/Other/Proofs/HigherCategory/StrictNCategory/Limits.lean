import Canon.Other.Proofs.HigherCategory.StrictNCategory

/-!
# The point, the empty category and fibre products of strict `n`-categories

The strict `n`-category with one cell and the empty one, with their functors, and the fibre
product of two strict functors to the same strict `n`-category, formed cell by cell.
-/

open CategoryTheory

namespace Canon.StrictNCat

variable {n : ℕ} {C D E : StrictNCat n}

/-- The strict `n`-category with one cell. -/
def point (n : ℕ) : StrictNCat n where
  Cell := PUnit
  str :=
    { src := fun _ _ ↦ PUnit.unit
      tgt := fun _ _ ↦ PUnit.unit
      comp := fun _ _ _ _ ↦ PUnit.unit
      src_src_of_lt := by intros; rfl
      src_tgt_of_lt := by intros; rfl
      tgt_src_of_lt := by intros; rfl
      tgt_tgt_of_lt := by intros; rfl
      src_src_of_le := by intros; rfl
      tgt_src_of_le := by intros; rfl
      src_tgt_of_le := by intros; rfl
      tgt_tgt_of_le := by intros; rfl
      src_comp := by intros; rfl
      tgt_comp := by intros; rfl
      src_comp_of_lt := by intros; rfl
      tgt_comp_of_lt := by intros; rfl
      id_comp := by intros; rfl
      comp_id := by intros; rfl
      assoc := by intros; rfl
      interchange := by intros; rfl }

/-- The functor to the point. -/
def toPoint (C : StrictNCat n) : C ⟶ point n where
  toFun _ := PUnit.unit
  map_src _ _ := rfl
  map_tgt _ _ := rfl
  map_comp _ _ _ _ := rfl

/-- The empty strict `n`-category. -/
def empty (n : ℕ) : StrictNCat n where
  Cell := PEmpty
  str :=
    { src := fun _ a ↦ a.elim
      tgt := fun _ a ↦ a.elim
      comp := fun _ a _ _ ↦ a.elim
      src_src_of_lt := fun {_ _} _ a ↦ a.elim
      src_tgt_of_lt := fun {_ _} _ a ↦ a.elim
      tgt_src_of_lt := fun {_ _} _ a ↦ a.elim
      tgt_tgt_of_lt := fun {_ _} _ a ↦ a.elim
      src_src_of_le := fun {_ _} _ a ↦ a.elim
      tgt_src_of_le := fun {_ _} _ a ↦ a.elim
      src_tgt_of_le := fun {_ _} _ a ↦ a.elim
      tgt_tgt_of_le := fun {_ _} _ a ↦ a.elim
      src_comp := fun _ a ↦ a.elim
      tgt_comp := fun _ a ↦ a.elim
      src_comp_of_lt := fun {_ _} _ a ↦ a.elim
      tgt_comp_of_lt := fun {_ _} _ a ↦ a.elim
      id_comp := fun _ a ↦ a.elim
      comp_id := fun _ a ↦ a.elim
      assoc := fun _ a ↦ a.elim
      interchange := fun {_ _} _ a ↦ a.elim }

/-- The functor out of the empty strict `n`-category. -/
def fromEmpty (C : StrictNCat n) : empty n ⟶ C where
  toFun a := a.elim
  map_src _ a := a.elim
  map_tgt _ a := a.elim
  map_comp _ a := a.elim

/-- The fibre product of two functors to the same strict `n`-category, formed cell by cell. -/
def pullback (f : C ⟶ E) (g : D ⟶ E) : StrictNCat n where
  Cell := {p : C.Cell × D.Cell // f.toFun p.1 = g.toFun p.2}
  str :=
    { src := fun k p ↦ ⟨(C.str.src k p.1.1, D.str.src k p.1.2), by
        rw [f.map_src, g.map_src, p.2]⟩
      tgt := fun k p ↦ ⟨(C.str.tgt k p.1.1, D.str.tgt k p.1.2), by
        rw [f.map_tgt, g.map_tgt, p.2]⟩
      comp := fun k p q h ↦
        ⟨(C.str.comp k p.1.1 q.1.1 (congrArg (·.1.1) h),
          D.str.comp k p.1.2 q.1.2 (congrArg (·.1.2) h)), by
          simp only [f.map_comp, g.map_comp, p.2, q.2]⟩
      src_src_of_lt := fun h p ↦
        Subtype.ext (Prod.ext (C.str.src_src_of_lt h _) (D.str.src_src_of_lt h _))
      src_tgt_of_lt := fun h p ↦
        Subtype.ext (Prod.ext (C.str.src_tgt_of_lt h _) (D.str.src_tgt_of_lt h _))
      tgt_src_of_lt := fun h p ↦
        Subtype.ext (Prod.ext (C.str.tgt_src_of_lt h _) (D.str.tgt_src_of_lt h _))
      tgt_tgt_of_lt := fun h p ↦
        Subtype.ext (Prod.ext (C.str.tgt_tgt_of_lt h _) (D.str.tgt_tgt_of_lt h _))
      src_src_of_le := fun h p ↦
        Subtype.ext (Prod.ext (C.str.src_src_of_le h _) (D.str.src_src_of_le h _))
      tgt_src_of_le := fun h p ↦
        Subtype.ext (Prod.ext (C.str.tgt_src_of_le h _) (D.str.tgt_src_of_le h _))
      src_tgt_of_le := fun h p ↦
        Subtype.ext (Prod.ext (C.str.src_tgt_of_le h _) (D.str.src_tgt_of_le h _))
      tgt_tgt_of_le := fun h p ↦
        Subtype.ext (Prod.ext (C.str.tgt_tgt_of_le h _) (D.str.tgt_tgt_of_le h _))
      src_comp := fun k p q h ↦
        Subtype.ext (Prod.ext (C.str.src_comp k _ _ _) (D.str.src_comp k _ _ _))
      tgt_comp := fun k p q h ↦
        Subtype.ext (Prod.ext (C.str.tgt_comp k _ _ _) (D.str.tgt_comp k _ _ _))
      src_comp_of_lt := fun hkj p q h ↦
        Subtype.ext (Prod.ext (C.str.src_comp_of_lt hkj _ _ _) (D.str.src_comp_of_lt hkj _ _ _))
      tgt_comp_of_lt := fun hkj p q h ↦
        Subtype.ext (Prod.ext (C.str.tgt_comp_of_lt hkj _ _ _) (D.str.tgt_comp_of_lt hkj _ _ _))
      id_comp := fun k p ↦ Subtype.ext (Prod.ext (C.str.id_comp k _) (D.str.id_comp k _))
      comp_id := fun k p ↦ Subtype.ext (Prod.ext (C.str.comp_id k _) (D.str.comp_id k _))
      assoc := fun k p q r h h' ↦
        Subtype.ext (Prod.ext (C.str.assoc k _ _ _ _ _) (D.str.assoc k _ _ _ _ _))
      interchange := fun hjk p q r s h₁ h₂ h₃ h₄ h₅ h₆ ↦ Subtype.ext (Prod.ext
        (C.str.interchange hjk _ _ _ _ _ _ _ _ _ _)
        (D.str.interchange hjk _ _ _ _ _ _ _ _ _ _)) }

/-- The first projection of a fibre product. -/
def pullback.fst (f : C ⟶ E) (g : D ⟶ E) : pullback f g ⟶ C where
  toFun p := p.1.1
  map_src _ _ := rfl
  map_tgt _ _ := rfl
  map_comp _ _ _ _ := rfl

/-- The second projection of a fibre product. -/
def pullback.snd (f : C ⟶ E) (g : D ⟶ E) : pullback f g ⟶ D where
  toFun p := p.1.2
  map_src _ _ := rfl
  map_tgt _ _ := rfl
  map_comp _ _ _ _ := rfl

/-- The functor to a fibre product given by a commutative square. -/
def pullback.lift {f : C ⟶ E} {g : D ⟶ E} {B : StrictNCat n} (p : B ⟶ C) (q : B ⟶ D)
    (w : p ≫ f = q ≫ g) : B ⟶ pullback f g where
  toFun b := ⟨(p.toFun b, q.toFun b), congrArg (fun F ↦ F.toFun b) w⟩
  map_src k b := Subtype.ext (Prod.ext (p.map_src k b) (q.map_src k b))
  map_tgt k b := Subtype.ext (Prod.ext (p.map_tgt k b) (q.map_tgt k b))
  map_comp k a b h := Subtype.ext (Prod.ext (p.map_comp k a b h) (q.map_comp k a b h))

end Canon.StrictNCat
