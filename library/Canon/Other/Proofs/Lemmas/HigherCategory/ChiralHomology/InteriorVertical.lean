import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxes
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Fibred
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalArrows

/-!
# Interior boxes as vertical data

Over every family of cut boxes the interior boxes with the same index inside it form a weakly
contractible category, final among all interior boxes inside it: any such boxes grow to boxes with
the same index, having gaps and containing a fixed core.

## Main results

* `Canon.Bordism.CutBoxes.isVerticalData_isInterior`
-/

open CategoryTheory Limits Opposite Simplicial Set

namespace Canon.Bordism.CutBoxes

variable {n : ℕ} {k : MultiSimplex n} {I : IntervalGrid (fun i ↦ (k i).len) 0}

/-- The arrows from interior boxes with invertible maps of indices. -/
def sameIndex : MorphismProperty (CutBoxes k I) := fun X _ f ↦ IsInterior X ∧ IsIso f.1

/-- A left end of a core of a box, inside the interval at its first vertex. -/
noncomputable def coreLeft (Y : CutBoxes k I) (i : Fin n) (γ : Fin (Y.index i).len) : ℝ :=
  (Y.left i γ + min (Y.right i γ) ((I i).hi ((Y.over i).toOrderHom γ.castSucc) point₀)) / 2

/-- A right end of a core of a box, inside the interval at its last vertex. -/
noncomputable def coreRight (Y : CutBoxes k I) (i : Fin n) (γ : Fin (Y.index i).len) : ℝ :=
  (max (coreLeft Y i γ) ((I i).lo ((Y.over i).toOrderHom γ.succ) point₀) + Y.right i γ) / 2

theorem core_bounds (Y : CutBoxes k I) (i : Fin n) (γ : Fin (Y.index i).len) :
    Y.left i γ < coreLeft Y i γ ∧
      coreLeft Y i γ < (I i).hi ((Y.over i).toOrderHom γ.castSucc) point₀ ∧
      coreLeft Y i γ < coreRight Y i γ ∧ coreRight Y i γ < Y.right i γ ∧
      (I i).lo ((Y.over i).toOrderHom γ.succ) point₀ < coreRight Y i γ := by
  have h₁ : Y.left i γ < min (Y.right i γ) ((I i).hi ((Y.over i).toOrderHom γ.castSucc) point₀) :=
    lt_min (Y.left_lt_right i γ) (Y.left_mem i γ).2
  have hl : coreLeft Y i γ < min (Y.right i γ)
      ((I i).hi ((Y.over i).toOrderHom γ.castSucc) point₀) := by
    unfold coreLeft; linarith
  have h₂ : max (coreLeft Y i γ) ((I i).lo ((Y.over i).toOrderHom γ.succ) point₀) < Y.right i γ :=
    max_lt (hl.trans_le (min_le_left _ _)) (Y.right_mem i γ).1
  have hr : max (coreLeft Y i γ) ((I i).lo ((Y.over i).toOrderHom γ.succ) point₀) <
      coreRight Y i γ := by
    unfold coreRight; linarith
  exact ⟨by unfold coreLeft; linarith, hl.trans_le (min_le_right _ _),
    (le_max_left _ _).trans_lt hr, by unfold coreRight; linarith,
    (le_max_right _ _).trans_lt hr⟩

theorem covers_id {a : SimplexCategory} {γ e : Fin a.len} :
    SegalGamma.Covers (𝟙 a) γ e ↔ γ = e :=
  ⟨fun h ↦ h.unique ⟨le_rfl, Nat.lt_succ_self _⟩,
    fun h ↦ h ▸ ⟨le_rfl, Nat.lt_succ_self _⟩⟩

/-- An edge covered along a composite is covered through an edge between. -/
theorem exists_covers_comp {a b c : SimplexCategory} (φ : a ⟶ b) (θ : b ⟶ c) {δ : Fin a.len}
    {e : Fin c.len} (h : SegalGamma.Covers (φ ≫ θ) δ e) :
    ∃ γ, SegalGamma.Covers φ δ γ ∧ SegalGamma.Covers θ γ e := by
  obtain ⟨γ, h₁, h₂, hγ⟩ := SegalGamma.exists_covers_of_between θ e _
    (φ.toOrderHom δ.castSucc) (φ.toOrderHom δ.succ)
    (Nat.add_sub_cancel' (φ.toOrderHom.monotone (Fin.castSucc_le_succ δ))).symm h.1 h.2
  exact ⟨γ, ⟨by simpa [Fin.le_def] using h₁, by simpa [Fin.le_def, Nat.succ_le_iff] using h₂⟩, hγ⟩

variable {Y : CutBoxes k I} (v : CostructuredArrow (IsInterior (k := k) (I := I)).ι Y)

/-- The edges of boxes inside `Y` in an edge of `Y`. -/
noncomputable def coveredEdges (i : Fin n) (γ : Fin (Y.index i).len) :
    Finset (Fin (v.left.obj.index i).len) :=
  Finset.univ.filter fun e ↦ SegalGamma.Covers (v.hom.1 i) γ e

theorem mem_coveredEdges {i : Fin n} {γ : Fin (Y.index i).len}
    {e : Fin (v.left.obj.index i).len} :
    e ∈ coveredEdges v i γ ↔ SegalGamma.Covers (v.hom.1 i) γ e := by
  simp [coveredEdges]

/-- The left end of the least box of the index of `Y` containing the core and the given boxes. -/
noncomputable def hullLeft (i : Fin n) (γ : Fin (Y.index i).len) : ℝ :=
  (coveredEdges v i γ).fold min (coreLeft Y i γ) (v.left.obj.left i)

/-- The right end of the least box of the index of `Y` containing the core and the given boxes. -/
noncomputable def hullRight (i : Fin n) (γ : Fin (Y.index i).len) : ℝ :=
  (coveredEdges v i γ).fold max (coreRight Y i γ) (v.left.obj.right i)

theorem hullLeft_le_core (i : Fin n) (γ : Fin (Y.index i).len) :
    hullLeft v i γ ≤ coreLeft Y i γ :=
  (Finset.fold_min_le _).2 (Or.inl le_rfl)

theorem core_le_hullRight (i : Fin n) (γ : Fin (Y.index i).len) :
    coreRight Y i γ ≤ hullRight v i γ :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem left_le_hullLeft (i : Fin n) (γ : Fin (Y.index i).len) :
    Y.left i γ ≤ hullLeft v i γ :=
  (Finset.le_fold_min _).2 ⟨(core_bounds Y i γ).1.le, fun e he ↦
    (v.hom.2.2 i e γ ((mem_coveredEdges v).1 he)).1⟩

theorem hullRight_le_right (i : Fin n) (γ : Fin (Y.index i).len) :
    hullRight v i γ ≤ Y.right i γ :=
  (Finset.fold_max_le _).2 ⟨(core_bounds Y i γ).2.2.2.1.le, fun e he ↦
    (v.hom.2.2 i e γ ((mem_coveredEdges v).1 he)).2⟩

theorem over_eq (i : Fin n) (j : Fin ((Y.index i).len + 1)) :
    (Y.over i).toOrderHom j = (v.left.obj.over i).toOrderHom ((v.hom.1 i).toOrderHom j) := by
  rw [← v.hom.2.1]
  rfl

theorem lo_lt_hullLeft (i : Fin n) (γ : Fin (Y.index i).len) :
    (I i).lo ((Y.over i).toOrderHom γ.castSucc) point₀ < hullLeft v i γ := by
  refine (Finset.lt_fold_min _).2 ⟨(Y.left_mem i γ).1.trans_lt (core_bounds Y i γ).1, fun e he ↦ ?_⟩
  refine lt_of_le_of_lt ?_ (v.left.property.1 i e)
  rw [over_eq v]
  exact (I i).monotone_lo _ ((v.left.obj.over i).toOrderHom.monotone
    (Fin.le_def.2 ((mem_coveredEdges v).1 he).1))

theorem hullRight_lt_hi (i : Fin n) (γ : Fin (Y.index i).len) :
    hullRight v i γ < (I i).hi ((Y.over i).toOrderHom γ.succ) point₀ := by
  refine (Finset.fold_max_lt _).2
    ⟨(core_bounds Y i γ).2.2.2.1.trans_le (Y.right_mem i γ).2, fun e he ↦ ?_⟩
  refine lt_of_lt_of_le (v.left.property.2.1 i e) ?_
  rw [over_eq v]
  exact (I i).monotone_hi _ ((v.left.obj.over i).toOrderHom.monotone
    (Fin.le_def.2 (Nat.succ_le_of_lt ((mem_coveredEdges v).1 he).2)))

theorem hull_gap (i : Fin n) {γ γ' : Fin (Y.index i).len} (h : γ < γ') :
    hullRight v i γ < hullLeft v i γ' := by
  have hY := Y.ordered i γ γ' h
  have hin := fun (δ : Fin (Y.index i).len) (e : Fin (v.left.obj.index i).len)
    (he : e ∈ coveredEdges v i δ) ↦ v.hom.2.2 i e δ ((mem_coveredEdges v).1 he)
  refine (Finset.fold_max_lt _).2 ⟨(Finset.lt_fold_min _).2 ⟨?_, fun e' he' ↦ ?_⟩,
    fun e he ↦ (Finset.lt_fold_min _).2 ⟨?_, fun e' he' ↦ ?_⟩⟩
  · exact (core_bounds Y i γ).2.2.2.1.trans (hY.trans_lt (core_bounds Y i γ').1)
  · exact ((core_bounds Y i γ).2.2.2.1.trans_le hY).trans_le (hin γ' e' he').1
  · exact ((hin γ e he).2.trans hY).trans_lt (core_bounds Y i γ').1
  · refine v.left.property.2.2 i e e' (Fin.lt_def.2 ?_)
    exact ((mem_coveredEdges v).1 he).2.trans_le
      ((Fin.le_def.1 ((v.hom.1 i).toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 h))).trans
        ((mem_coveredEdges v).1 he').1)

/-- The boxes of the index of `Y` with the given ends, as interior boxes inside it. -/
def ofEnds (Y : CutBoxes k I) (l r : ∀ i, Fin (Y.index i).len → ℝ)
    (hin : ∀ i γ, Y.left i γ ≤ l i γ ∧ r i γ ≤ Y.right i γ)
    (hlr : ∀ i γ, l i γ < r i γ)
    (hl : ∀ i γ, l i γ ∈ Ioo ((I i).lo ((Y.over i).toOrderHom γ.castSucc) point₀)
      ((I i).hi ((Y.over i).toOrderHom γ.castSucc) point₀))
    (hr : ∀ i γ, r i γ ∈ Ioo ((I i).lo ((Y.over i).toOrderHom γ.succ) point₀)
      ((I i).hi ((Y.over i).toOrderHom γ.succ) point₀))
    (hgap : ∀ i γ γ', γ < γ' → r i γ < l i γ') :
    (NerveSection.vertical (IsInterior (k := k) (I := I)).ι sameIndex Y).FullSubcategory :=
  let X : (IsInterior (k := k) (I := I)).FullSubcategory :=
    ⟨{
      index := Y.index
      over := Y.over
      left := l
      right := r
      left_lt_right := hlr
      left_mem := fun i γ ↦ ⟨(hl i γ).1.le, (hl i γ).2⟩
      right_mem := fun i γ ↦ ⟨(hr i γ).1, (hr i γ).2.le⟩
      ordered := fun i γ γ' h ↦ (hgap i γ γ' h).le },
      fun i γ ↦ (hl i γ).1, fun i γ ↦ (hr i γ).2, hgap⟩
  let θ : (IsInterior (k := k) (I := I)).ι.obj X ⟶ Y :=
    ⟨𝟙 Y.index, Category.id_comp _, fun i e γ h ↦ by
      obtain rfl := covers_id.1 h
      exact hin i γ⟩
  ⟨CostructuredArrow.mk θ, X.property, inferInstanceAs (IsIso (𝟙 Y.index))⟩

/-- The core of `Y`. -/
noncomputable def core (Y : CutBoxes k I) :
    (NerveSection.vertical (IsInterior (k := k) (I := I)).ι sameIndex Y).FullSubcategory :=
  ofEnds Y (coreLeft Y) (coreRight Y)
    (fun i γ ↦ ⟨(core_bounds Y i γ).1.le, (core_bounds Y i γ).2.2.2.1.le⟩)
    (fun i γ ↦ (core_bounds Y i γ).2.2.1)
    (fun i γ ↦ ⟨(Y.left_mem i γ).1.trans_lt (core_bounds Y i γ).1, (core_bounds Y i γ).2.1⟩)
    (fun i γ ↦ ⟨(core_bounds Y i γ).2.2.2.2,
      (core_bounds Y i γ).2.2.2.1.trans_le (Y.right_mem i γ).2⟩)
    (fun i γ γ' h ↦ (core_bounds Y i γ).2.2.2.1.trans
      ((Y.ordered i γ γ' h).trans_lt (core_bounds Y i γ').1))

/-- The least boxes of the index of `Y` containing its core and the given boxes inside it. -/
noncomputable def hull :
    (NerveSection.vertical (IsInterior (k := k) (I := I)).ι sameIndex Y).FullSubcategory :=
  ofEnds Y (hullLeft v) (hullRight v)
    (fun i γ ↦ ⟨left_le_hullLeft v i γ, hullRight_le_right v i γ⟩)
    (fun i γ ↦ (hullLeft_le_core v i γ).trans_lt
      ((core_bounds Y i γ).2.2.1.trans_le (core_le_hullRight v i γ)))
    (fun i γ ↦ ⟨lo_lt_hullLeft v i γ,
      (hullLeft_le_core v i γ).trans_lt (core_bounds Y i γ).2.1⟩)
    (fun i γ ↦ ⟨(core_bounds Y i γ).2.2.2.2.trans_le (core_le_hullRight v i γ),
      hullRight_lt_hi v i γ⟩)
    fun i _ _ h ↦ hull_gap v i h

/-- Boxes inside `Y` map to their hull. -/
noncomputable def toHull : v ⟶ (hull v).obj :=
  CostructuredArrow.homMk
    (ObjectProperty.homMk ⟨v.hom.1, v.hom.2.1, fun i e γ h ↦
      ⟨(Finset.fold_min_le _).2 (Or.inr ⟨e, (mem_coveredEdges v).2 h, le_rfl⟩),
        (Finset.le_fold_max _).2 (Or.inr ⟨e, (mem_coveredEdges v).2 h, le_rfl⟩)⟩⟩)
    (Subtype.ext (Category.id_comp _))

/-- The core maps to every hull. -/
noncomputable def coreToHull : (core Y) ⟶ hull v :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (ObjectProperty.homMk ⟨𝟙 Y.index, Category.id_comp _, fun i e γ h ↦ by
      obtain rfl := covers_id.1 h
      exact ⟨hullLeft_le_core v i γ, core_le_hullRight v i γ⟩⟩)
    (Subtype.ext (Category.id_comp _)))

/-- A map of boxes inside `Y` gives one of their hulls. -/
noncomputable def hullMap {w : CostructuredArrow (IsInterior (k := k) (I := I)).ι Y}
    (f : v ⟶ w) : hull v ⟶ hull w :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (ObjectProperty.homMk ⟨𝟙 Y.index, Category.id_comp _, fun i e γ h ↦ by
      obtain rfl := covers_id.1 h
      have hθ : w.hom.1 ≫ f.left.hom.1 = v.hom.1 := congrArg Subtype.val (CostructuredArrow.w f)
      show hullLeft w i γ ≤ hullLeft v i γ ∧ hullRight v i γ ≤ hullRight w i γ
      refine ⟨(Finset.le_fold_min _).2 ⟨hullLeft_le_core w i γ, fun e he ↦ ?_⟩,
        (Finset.fold_max_le _).2 ⟨core_le_hullRight w i γ, fun e he ↦ ?_⟩⟩
      all_goals
        have he' := (mem_coveredEdges v).1 he
        rw [← hθ] at he'
        obtain ⟨p, hp, hpe⟩ := exists_covers_comp _ _ he'
      · exact ((Finset.fold_min_le _).2 (Or.inr ⟨p, (mem_coveredEdges w).2 hp, le_rfl⟩)).trans
          (f.left.hom.2.2 i e p hpe).1
      · exact (f.left.hom.2.2 i e p hpe).2.trans
          ((Finset.le_fold_max _).2 (Or.inr ⟨p, (mem_coveredEdges w).2 hp, le_rfl⟩))⟩)
    (Subtype.ext (Category.id_comp _)))

/-- There is at most one map to boxes with the index of `Y`. -/
theorem subsingleton_hom
    (w : (NerveSection.vertical (IsInterior (k := k) (I := I)).ι sameIndex Y).FullSubcategory) :
    Subsingleton (v ⟶ w.obj) := by
  have : IsIso w.obj.hom.1 := w.property.2
  refine ⟨fun f g ↦ CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Subtype.ext ?_))⟩
  exact (cancel_epi w.obj.hom.1).1 ((congrArg Subtype.val (CostructuredArrow.w f)).trans
    (congrArg Subtype.val (CostructuredArrow.w g)).symm)

instance (x y : (NerveSection.vertical (IsInterior (k := k) (I := I)).ι sameIndex
    Y).FullSubcategory) :
    Subsingleton (x ⟶ y) :=
  ⟨fun f g ↦ ObjectProperty.hom_ext _ ((subsingleton_hom x.obj y).elim f.hom g.hom)⟩

/-- Interior boxes with the same index inside cut boxes are vertical data. -/
theorem isVerticalData_isInterior :
    NerveSection.IsVerticalData (IsInterior (k := k) (I := I)).ι sameIndex where
  source {x _} _ hf := ⟨⟨x, hf.1⟩, rfl⟩
  contractible d _ := by
    let H : (NerveSection.vertical (IsInterior (k := k) (I := I)).ι sameIndex d).FullSubcategory ⥤
        (NerveSection.vertical (IsInterior (k := k) (I := I)).ι sameIndex d).FullSubcategory :=
      { obj := fun v ↦ hull v.obj
        map := fun f ↦ hullMap _ f.hom
        map_id := fun _ ↦ Subsingleton.elim _ _
        map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
    refine isWeakEquivalence_terminalFrom_nerve_of_eqvGen (core d)
      ((Relation.EqvGen.rel (𝟭 _) H ⟨?_⟩).trans _ _ _ (Relation.EqvGen.rel _ H ⟨?_⟩).symm)
    · exact { app := fun v ↦ ObjectProperty.homMk (toHull v.obj)
              naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
    · exact { app := fun v ↦ coreToHull v.obj
              naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  final d _ x := by
    let S := StructuredArrow x
        (NerveSection.vertical (IsInterior (k := k) (I := I)).ι sameIndex d).ι
    have hS : ∀ p q : S, Subsingleton (p ⟶ q) := fun p q ↦
      ⟨fun f g ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _)⟩
    let H : S ⥤ S :=
      { obj := fun p ↦ StructuredArrow.mk (Y := hull p.right.obj) (p.hom ≫ toHull p.right.obj)
        map := fun {p q} f ↦ StructuredArrow.homMk (hullMap _ f.right.hom)
          ((subsingleton_hom x _).elim _ _)
        map_id := fun _ ↦ (hS _ _).elim _ _
        map_comp := fun _ _ ↦ (hS _ _).elim _ _ }
    let T : S := StructuredArrow.mk (Y := hull x) (toHull x)
    refine isWeakEquivalence_terminalFrom_nerve_of_eqvGen T
      ((Relation.EqvGen.rel (𝟭 S) H ⟨?_⟩).trans _ _ _ (Relation.EqvGen.rel _ H ⟨?_⟩).symm)
    · exact { app := fun p ↦ StructuredArrow.homMk (ObjectProperty.homMk (toHull p.right.obj)) rfl
              naturality := fun _ _ _ ↦ (hS _ _).elim _ _ }
    · exact { app := fun p ↦ StructuredArrow.homMk (hullMap x p.hom)
                ((subsingleton_hom x _).elim _ _)
              naturality := fun _ _ _ ↦ (hS _ _).elim _ _ }
  inverted d _ {x y} f := by
    have : IsIso y.obj.hom.1 := y.property.2
    have : IsIso x.obj.hom.1 := x.property.2
    refine ⟨x.obj.left.property, ?_⟩
    have h : y.obj.hom.1 ≫ f.hom.left.hom.1 = x.obj.hom.1 :=
      congrArg Subtype.val (CostructuredArrow.w f.hom)
    have : IsIso (y.obj.hom.1 ≫ f.hom.left.hom.1) := h.symm ▸ this
    exact IsIso.of_isIso_comp_left y.obj.hom.1 f.hom.left.hom.1

end Canon.Bordism.CutBoxes
