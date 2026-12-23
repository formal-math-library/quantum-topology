import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.BarBoxes
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.SlottedGaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Factor

/-!
# The boxes are final over the bar index

A box system with a map from an object of the bar index is a system of gaps with slots. Joining a
tag of small intervals left of all other gaps shows that these have a contractible nerve, so that
the map from the boxes to the bar index is homotopy final.
-/

open CategoryTheory Limits Opposite Set

namespace Canon.Bordism.BarBoxes

variable {n : ℕ} {k : MultiSimplex n} {I : IntervalGrid (fun i ↦ (k i).len) 0}
  {φ : MultiSimplex.one n ⟶ k} (l : (MultiSimplex.BarIndex φ)ᵒᵖ)

/-- An object of the bar index as a chain of slots in each direction. -/
noncomputable def slotChain (i : Fin n) :
    SlotChain (k i).len (l.unop.obj.obj.left i).len (firstVertex φ i) (lastVertex φ i) where
  toOrderHom := (l.unop.obj.obj.hom i).toOrderHom
  map_zero := congrArg (fun h : MultiSimplex.one n ⟶ k ↦ (h i).toOrderHom 0) l.unop.property.2
  map_last := congrArg (fun h : MultiSimplex.one n ⟶ k ↦ (h i).toOrderHom 1) l.unop.property.2
  step := l.unop.property.1 i

variable (I) in
/-- The systems of gaps with slots in `l`. -/
def Slotted : Type := ∀ i, SlottedGaps (windows I i) (slotChain l i)

noncomputable instance : Preorder (Slotted I l) :=
  inferInstanceAs (Preorder (∀ i, SlottedGaps (windows I i) (slotChain l i)))

variable (I φ) in
/-- The tags in all directions. -/
def Tags : Type := ∀ i, GapTag (windows I i) (firstVertex φ i) (lastVertex φ i)

noncomputable instance : Preorder (Tags I φ) :=
  inferInstanceAs (Preorder (∀ i, GapTag (windows I i) (firstVertex φ i) (lastVertex φ i)))

variable (I) in
/-- The systems with slots together with a tag left of their gaps. -/
def Tagged : Type :=
  {q : Slotted I l × Tags I φ // ∀ i, SlottedGaps.IsLeftOf (q.2 i) (q.1 i)}

noncomputable instance : Preorder (Tagged I l) :=
  inferInstanceAs (Preorder
    {q : Slotted I l × Tags I φ // ∀ i, SlottedGaps.IsLeftOf (q.2 i) (q.1 i)})

variable {l}

/-- A system with slots as a system of boxes. -/
noncomputable def Slotted.boxes (q : Slotted I l) : BarBoxes I φ := fun i ↦ (q i).system

theorem Slotted.slot_rep_vert (q : Slotted I l) (i : Fin n) {x : ℝ}
    (hx : x ∈ (q i).system.gaps) :
    (q i).slot ((q i).system.rep ((q i).system.vert x)) = (q i).slot x := by
  rcases le_total ((q i).system.rep ((q i).system.vert x)) x with h | h
  · exact (q i).slot_const _ _ h
      ((q i).system.Icc_subset_of_vert_eq ((q i).system.rep_mem _) hx ((q i).system.vert_rep _))
  · exact ((q i).slot_const _ _ h
      ((q i).system.Icc_subset_of_vert_eq hx ((q i).system.rep_mem _)
        ((q i).system.vert_rep _).symm)).symm

/-- The map of indices given by the slots. -/
noncomputable def Slotted.indexHom (q : Slotted I l) : q.boxes.index ⟶ l.unop.obj.obj.left :=
  fun i ↦ SimplexCategory.Hom.mk
    { toFun := fun v ↦ (q i).slot ((q i).system.rep v)
      monotone' := fun _ _ h ↦ (q i).slot_mono _ ((q i).system.rep_mem _) _
        ((q i).system.rep_mem _) ((q i).system.rep_mono h) }

theorem Slotted.indexHom_comp_hom (q : Slotted I l) :
    q.indexHom ≫ l.unop.obj.obj.hom = q.boxes.over := by
  funext i
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ ?_))
  exact (q i).slot_label _ ((q i).system.rep_mem v)

theorem Slotted.isActive_indexHom (q : Slotted I l) : MultiSimplex.IsActive q.indexHom := by
  refine fun i ↦ ⟨?_, ?_⟩
  · show (q i).slot ((q i).system.rep 0) = 0
    rw [← (q i).system.vert_lo, q.slot_rep_vert i (q i).system.lo_mem, (q i).slot_lo]
  · show (q i).slot ((q i).system.rep (Fin.last _)) = Fin.last _
    rw [← (q i).system.vert_hi, q.slot_rep_vert i (q i).system.hi_mem, (q i).slot_hi]

/-- A system with slots as a box system under `l`. -/
noncomputable def Slotted.toArrow (q : Slotted I l) : StructuredArrow l (toBarIndex I φ) :=
  StructuredArrow.mk (Y := q.boxes) (Quiver.Hom.op
    (ObjectProperty.homMk ⟨Over.homMk q.indexHom q.indexHom_comp_hom, q.isActive_indexHom⟩ :
      q.boxes.barIndex ⟶ l.unop))

theorem Slotted.indexMap_comp_indexHom {q q' : Slotted I l} (h : q ≤ q') :
    indexMap (X := q.boxes) (Y := q'.boxes) (fun i ↦ SlottedGaps.system_le (h i)) ≫ q.indexHom =
      q'.indexHom := by
  funext i
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ ?_))
  exact (q.slot_rep_vert i ((h i).1 ((q' i).system.rep_mem v))).trans
    ((h i).2 _ ((q' i).system.rep_mem v))

variable (I l) in
/-- Systems with slots as box systems under `l`, functorially. -/
noncomputable def toArrows : Slotted I l ⥤ StructuredArrow l (toBarIndex I φ) where
  obj q := q.toArrow
  map f := StructuredArrow.homMk (homOfLE fun i ↦ SlottedGaps.system_le (leOfHom f i))
    (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
      (Over.OverMorphism.ext (Slotted.indexMap_comp_indexHom (leOfHom f))))))
  map_id _ := StructuredArrow.ext _ _ (Subsingleton.elim _ _)
  map_comp _ _ := StructuredArrow.ext _ _ (Subsingleton.elim _ _)

instance : (toArrows I l).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance : (toArrows I l).Full where
  map_surjective {q q'} f := by
    have hs : ∀ i, (q i).system ≤ (q' i).system := leOfHom f.right
    have hw : indexMap (X := q.boxes) (Y := q'.boxes) hs ≫ q.indexHom = q'.indexHom :=
      congrArg (fun h : l ⟶ (toBarIndex I φ).obj q'.boxes ↦ h.unop.hom.hom.left)
        (StructuredArrow.w f)
    refine ⟨homOfLE fun i ↦ ⟨hs i, fun x hx ↦ ?_⟩, StructuredArrow.ext _ _ (Subsingleton.elim _ _)⟩
    have hv := congrArg (fun h : q'.boxes.index ⟶ l.unop.obj.obj.left ↦
      (h i).toOrderHom ((q' i).system.vert x)) hw
    have hl : (q i).slot ((q i).system.rep (GapSystem.vertMap (hs i) ((q' i).system.vert x))) =
        (q' i).slot ((q' i).system.rep ((q' i).system.vert x)) := hv
    rwa [GapSystem.vertMap_vert (hs i) hx, q.slot_rep_vert i (hs i hx),
      q'.slot_rep_vert i hx] at hl

instance : (toArrows I l).EssSurj where
  mem_essImage Y := by
    let X : BarBoxes I φ := Y.right
    let α : X.barIndex ⟶ l.unop := Y.hom.unop
    let q : Slotted I l := fun i ↦
      { system := X i
        slot := fun x ↦ ((α.hom.hom.left) i).toOrderHom ((X i).vert x)
        slot_label := fun x hx ↦
          (congrArg (fun h : X.index ⟶ k ↦ (h i).toOrderHom ((X i).vert x))
            (Over.w α.hom.hom)).trans ((X i).vertLabel_vert hx)
        slot_mono := fun _ _ _ _ h ↦ (α.hom.hom.left i).toOrderHom.monotone ((X i).vert_mono h)
        slot_const := fun _ _ h h' ↦ congrArg _ ((X i).vert_eq_of_Icc_subset h h')
        slot_lo := (congrArg _ (X i).vert_lo).trans (α.hom.property i).1
        slot_hi := (congrArg _ (X i).vert_hi).trans (α.hom.property i).2 }
    refine ⟨q, ⟨StructuredArrow.isoMk (Iso.refl _) ?_⟩⟩
    refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
      (Over.OverMorphism.ext (funext fun i ↦ ?_))))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ ?_))
    show (α.hom.hom.left i).toOrderHom
      ((X i).vert ((X i).rep (GapSystem.vertMap (le_refl (X i)) v))) = _
    exact congrArg _ ((congrArg (fun w ↦ (X i).vert ((X i).rep w)) ((X i).vertMap_refl v)).trans
      ((X i).vert_rep v))

instance : (toArrows I l).IsEquivalence where

/-- Forgetting the tag. -/
noncomputable def forgetTag : Tagged I l ⥤ Slotted I l :=
  Monotone.functor (f := fun q ↦ q.1.1) fun _ _ h ↦ h.1

/-- Forgetting the tag is homotopy final. -/
theorem isWeakEquivalence_nerve_structuredArrow_forgetTag (e : Slotted I l) :
    IsWeakEquivalence (terminal.from
        (nerve (StructuredArrow e (forgetTag (I := I) (l := l))))) := by
  choose c hc using fun i ↦ (e i).exists_isLeftOf
  let K := StructuredArrow e (forgetTag (I := I) (l := l))
  let B := {Y : Slotted I l // e ≤ Y}
  have hB : IsWeakEquivalence (terminal.from (nerve B)) :=
    isWeakEquivalence_terminalFrom_nerve_of_subsingleton (fun _ ↦ (⟨e, le_rfl⟩ : B)) ⟨e, le_rfl⟩
      (fun _ _ ↦ inferInstance) (fun Y ↦ ⟨homOfLE Y.2⟩) (fun _ ↦ ⟨𝟙 _⟩) (fun _ ↦ ⟨𝟙 _⟩)
  have below (X : K) : e ≤ X.right.1.1 := leOfHom X.hom
  let mkK (Y : Slotted I l) (g : Tags I φ) (h : ∀ i, SlottedGaps.IsLeftOf (g i) (Y i))
      (he : e ≤ Y) : K :=
    StructuredArrow.mk (Y := (⟨(Y, g), h⟩ : Tagged I l)) (homOfLE he)
  have homK {X Y : K} (h : X.right ≤ Y.right) : X ⟶ Y :=
    StructuredArrow.homMk (homOfLE h) (Subsingleton.elim _ _)
  have thin (X Y : K) : Subsingleton (X ⟶ Y) :=
    ⟨fun _ _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _)⟩
  let G : K ⥤ K :=
    { obj := fun X ↦ mkK X.right.1.1 (fun i ↦ (X.right.1.2 i).hull (c i))
        (fun i ↦ (X.right.2 i).hull ((hc i).of_le (below X i))) (below X)
      map := fun f ↦ homK ⟨(leOfHom f.right).1,
        fun i ↦ GapTag.hull_mono ((leOfHom f.right).2 i) (c i)⟩
      map_id := fun _ ↦ (thin _ _).elim _ _
      map_comp := fun _ _ ↦ (thin _ _).elim _ _ }
  let pr : K ⥤ B :=
    { obj := fun X ↦ ⟨X.right.1.1, below X⟩
      map := fun f ↦ homOfLE (show _ ≤ _ from (leOfHom f.right).1) }
  let d : B ⥤ K :=
    { obj := fun Y ↦ mkK Y.1 c (fun i ↦ (hc i).of_le (Y.2 i)) Y.2
      map := fun f ↦ homK ⟨leOfHom f, le_rfl⟩
      map_id := fun _ ↦ (thin _ _).elim _ _
      map_comp := fun _ _ ↦ (thin _ _).elim _ _ }
  exact isWeakEquivalence_terminalFrom_nerve_of_factor (𝟭 K) G (IsWeakEquivalence.id _) pr d hB
    { app := fun X ↦ homK ⟨le_rfl, fun i ↦ GapTag.hull_le_left _ _⟩
      naturality := fun _ _ _ ↦ (thin _ _).elim _ _ }
    { app := fun X ↦ homK ⟨le_rfl, fun i ↦ GapTag.hull_le_right _ _⟩
      naturality := fun _ _ _ ↦ (thin _ _).elim _ _ }

/-- The systems with slots have a contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_slotted :
    IsWeakEquivalence (terminal.from (nerve (Slotted I l))) := by
  let adjoinTag : Tagged I l ⥤ Slotted I l :=
    Monotone.functor (f := fun q i ↦ SlottedGaps.adjoin (q.1.2 i) (q.2 i))
      fun q q' h i ↦ SlottedGaps.adjoin_mono _ (q.2 i) (q'.2 i) (h.1 i) (h.2 i)
  let onlyTag : Tags I φ ⥤ Slotted I l :=
    Monotone.functor (f := fun g i ↦
        SlottedGaps.ofTag (slotChain l i) (firstVertex_le_lastVertex φ i) (g i))
      fun g g' h i ↦ SlottedGaps.ofTag_mono _ _ (h i)
  refine isWeakEquivalence_terminalFrom_nerve_of_factor forgetTag adjoinTag
    (isWeakEquivalence_nerveMap_of_final _ isWeakEquivalence_nerve_structuredArrow_forgetTag)
    (Monotone.functor (f := fun q : Tagged I l ↦ q.1.2) fun _ _ h ↦ h.2) onlyTag ?_
    { app := fun q ↦ homOfLE fun i ↦ SlottedGaps.adjoin_le_self _ (q.2 i) }
    { app := fun q ↦ homOfLE fun i ↦
        SlottedGaps.adjoin_le_ofTag (firstVertex_le_lastVertex φ i) (q.2 i) }
  let M : Tags I φ := fun i ↦ GapTag.middle _ _ _
  let H : Tags I φ → Tags I φ := fun g i ↦ (g i).hull (M i)
  exact isWeakEquivalence_terminalFrom_nerve_of_subsingleton H M (fun _ _ ↦ inferInstance)
    (fun g ↦ ⟨homOfLE fun i ↦ GapTag.hull_le_left _ _⟩)
    (fun g ↦ ⟨homOfLE fun i ↦ GapTag.hull_le_right _ _⟩)
    (fun f ↦ ⟨homOfLE fun i ↦ GapTag.hull_mono (leOfHom f i) _⟩)

variable (l) in
/-- The map from the boxes to the bar index has contractible categories of structured arrows. -/
theorem isWeakEquivalence_nerve_structuredArrow_toBarIndex :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (toBarIndex I φ)))) :=
  isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (toArrows I l).inv
    isWeakEquivalence_terminalFrom_nerve_slotted

end Canon.Bordism.BarBoxes
