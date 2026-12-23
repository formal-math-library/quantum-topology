import Canon.Lemmas.PointedMorita.HyperplaneLabels

/-!
# Families of boxes with given cells

A family of cells prescribes the rows and the labels of a family of boxes.  The boxes that realize
families of cells are the aligned families of boxes, and a map of families of cells can be realized
by inclusions of boxes whenever boxes are given for its target.

## Main definitions

* `FactorizationHomology.CellFamily.Realization`: families of cells with boxes.
* `FactorizationHomology.CellFamily.Realization.toAligned`: their boxes, an equivalence with the
  aligned families.

## Main results

* `FactorizationHomology.CellFamily.Realization.exists_lift`: maps to realized families can be
  realized.
-/

universe u

open CategoryTheory

noncomputable section

namespace FactorizationHomology.CellFamily

variable {n : ℕ} {K : Fin n → SimplexCategory}

theorem lo_le_lo_of_row_le {T : CellFamily.{u} K} {a b : Fin T.card} {d : Fin n}
    (h : T.row a d ≤ T.row b d) : T.lo a d ≤ T.lo b d := by
  rcases h.eq_or_lt with h | h
  · exact (T.lo_eq a b d h).le
  · exact (T.lo_le_hi a d).trans (T.hi_le_lo a b d h)

theorem hi_le_hi_of_row_le {T : CellFamily.{u} K} {a b : Fin T.card} {d : Fin n}
    (h : T.row a d ≤ T.row b d) : T.hi a d ≤ T.hi b d := by
  rcases h.eq_or_lt with h | h
  · exact (T.hi_eq a b d h).le
  · exact (T.hi_le_lo a b d h).trans (T.lo_le_hi b d)

variable (s : ∀ d, Fin (K d).len → ℝ)

/-- A *realization* of a family of cells: a family of boxes that has these rows and labels. -/
structure Realization : Type u where
  /-- The family of cells. -/
  family : CellFamily.{u} K
  /-- The starts of the sides. -/
  lo : Fin family.card → Fin n → ℝ
  /-- The ends of the sides. -/
  hi : Fin family.card → Fin n → ℝ
  lo_lt_hi : ∀ a d, lo a d < hi a d
  startLabel_eq : ∀ a d, startLabel (s d) (lo a d) = family.lo a d
  stopLabel_eq : ∀ a d, stopLabel (s d) (hi a d) = family.hi a d
  ends_eq : ∀ a b d, family.row a d = family.row b d → lo a d = lo b d ∧ hi a d = hi b d
  hi_le_lo : ∀ a b d, family.row a d < family.row b d → hi a d ≤ lo b d

namespace Realization

variable {s}

/-- The morphisms of realizations are the maps of families of cells that are inclusions of boxes. -/
instance category : Category.{0} (Realization.{u} s) where
  Hom x y := {f : x.family ⟶ y.family //
    ∀ a b, f.1 a = some b → ∀ d, y.lo b d ≤ x.lo a d ∧ x.hi a d ≤ y.hi b d}
  id x := ⟨𝟙 x.family, fun a b h d => by
    obtain rfl := Option.some_injective _ h
    exact ⟨le_rfl, le_rfl⟩⟩
  comp f g := ⟨f.1 ≫ g.1, fun a c h d => by
    obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨(g.2 b c hc d).1.trans (f.2 a b hb d).1, (f.2 a b hb d).2.trans (g.2 b c hc d).2⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (s) in
/-- The functor that forgets the boxes. -/
def forget : Realization.{u} s ⥤ CellFamily.{u} K where
  obj x := x.family
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

variable (x : Realization.{u} s)

theorem lo_le_lo_iff {a b d} : x.lo a d ≤ x.lo b d ↔ x.family.row a d ≤ x.family.row b d := by
  refine ⟨fun h => not_lt.1 fun h' => ?_, fun h => ?_⟩
  · exact ((x.lo_lt_hi b d).trans_le (x.hi_le_lo b a d h')).not_ge h
  · rcases h.eq_or_lt with h | h
    · exact (x.ends_eq a b d h).1.le
    · exact (x.lo_lt_hi a d).le.trans (x.hi_le_lo a b d h)

/-- The boxes of a realization. -/
def box (a : Fin x.family.card) : RnBox n :=
  .ofEnds (x.lo a) (x.hi a) (x.lo_lt_hi a)

theorem lo_box (a : Fin x.family.card) : (x.box a).lo = x.lo a :=
  RnBox.lo_ofEnds _ _ (x.lo_lt_hi a)

theorem hi_box (a : Fin x.family.card) : (x.box a).hi = x.hi a :=
  RnBox.hi_ofEnds _ _ (x.lo_lt_hi a)

theorem box_le_box_iff {y : Realization.{u} s} {a b} :
    x.box a ≤ y.box b ↔ ∀ d, y.lo b d ≤ x.lo a d ∧ x.hi a d ≤ y.hi b d := by
  rw [RnBox.le_iff, lo_box, lo_box, hi_box, hi_box]

theorem box_injective : Function.Injective x.box := fun a b h => by
  have h' : x.lo a = x.lo b := by rw [← lo_box, h, lo_box]
  exact x.family.row_injective (funext fun d => le_antisymm (x.lo_le_lo_iff.1 (congrFun h' d).le)
    (x.lo_le_lo_iff.1 (congrFun h' d).ge))

/-- Different boxes of a realization are disjoint. -/
theorem disjoint_box {a b} (h : a ≠ b) : Disjoint (x.box a).set (x.box b).set := by
  obtain ⟨d, hd⟩ := Function.ne_iff.1 (x.family.row_injective.ne h)
  refine Set.disjoint_left.2 fun t ht ht' => ?_
  have h₁ := RnBox.mem_set.1 ht d
  have h₂ := RnBox.mem_set.1 ht' d
  rw [lo_box, hi_box] at h₁ h₂
  rcases hd.lt_or_gt with hd | hd
  · exact (h₁.2.trans_le (x.hi_le_lo a b d hd)).not_gt h₂.1
  · exact (h₂.2.trans_le (x.hi_le_lo b a d hd)).not_gt h₁.1

theorem isAligned_box : BoxTuple.IsAligned (.of x.box) := by
  refine ⟨x.box_injective, fun a b d => ?_⟩
  change (x.box a).lo d < (x.box b).hi d → (x.box b).lo d < (x.box a).hi d →
    (x.box a).lo d = (x.box b).lo d ∧ (x.box a).hi d = (x.box b).hi d
  rw [lo_box, lo_box, hi_box, hi_box]
  exact fun h₁ h₂ => x.ends_eq a b d (le_antisymm (not_lt.1 fun h => (x.hi_le_lo b a d h).not_gt h₁)
    (not_lt.1 fun h => (x.hi_le_lo a b d h).not_gt h₂))

variable (s) in
/-- The boxes of realizations, as aligned families. -/
def toAligned : Realization.{u} s ⥤ (BoxTuple.IsAligned (n := n)).FullSubcategory where
  obj x := ⟨.of x.box, x.isAligned_box⟩
  map {x _} f := ObjectProperty.homMk ⟨f.1.1, fun a b h => x.box_le_box_iff.2 (f.2 a b h),
    fun _ _ _ _ _ => x.disjoint_box⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (toAligned.{u} s).Faithful :=
  ⟨fun h => Subtype.ext (hom_ext (congrArg (fun f => f.hom.1) h))⟩

instance : (toAligned.{u} s).Full where
  map_surjective {x y} g := by
    have hg (a b) (h : g.hom.1 a = some b) := x.box_le_box_iff.1 (g.hom.2.1 a b h)
    refine ⟨⟨⟨g.hom.1, fun a b h d => ?_, fun a a' b b' h h' d hd => ?_⟩, hg⟩, rfl⟩
    · rw [← x.startLabel_eq, ← x.stopLabel_eq, ← y.startLabel_eq, ← y.stopLabel_eq]
      exact ⟨startLabel_mono _ (hg a b h d).1, stopLabel_mono _ (hg a b h d).2⟩
    · refine not_lt.1 fun hb => ?_
      exact ((hg a b h d).1.trans (x.lo_le_lo_iff.2 hd)).not_gt ((x.lo_lt_hi a' d).trans_le
        ((hg a' b' h' d).2.trans (y.hi_le_lo b' b d hb)))

variable (s) in
/-- An aligned family of boxes as a realization. -/
def ofAligned (U : (BoxTuple.IsAligned (n := n)).FullSubcategory) : Realization.{u} s where
  family := (BoxTuple.toCellFamily s).obj U
  lo a := (U.obj.box a).lo
  hi a := (U.obj.box a).hi
  lo_lt_hi a := (U.obj.box a).lo_lt_hi
  startLabel_eq _ _ := rfl
  stopLabel_eq _ _ := rfl
  ends_eq _ _ _ h := ⟨h, U.property.hi_eq h⟩
  hi_le_lo _ _ _ h := U.property.hi_le_lo h

theorem toAligned_ofAligned (U) : (toAligned.{u} s).obj (ofAligned s U) = U :=
  ObjectProperty.FullSubcategory.ext (congrArg (Sigma.mk U.obj.card) (funext fun a =>
    RnBox.ext_ends (lo_box (ofAligned s U) a) (hi_box (ofAligned s U) a)))

instance : (toAligned.{u} s).IsEquivalence where
  essSurj := ⟨fun U => ⟨ofAligned s U, ⟨eqToIso (toAligned_ofAligned U)⟩⟩⟩

theorem lo_toCellFamily (a : Fin x.family.card) (d) :
    ((BoxTuple.toCellFamily.{u} s).obj ((toAligned s).obj x)).lo a d = x.family.lo a d :=
  (congrArg (startLabel (s d)) (congrFun (x.lo_box a) d)).trans (x.startLabel_eq a d)

theorem hi_toCellFamily (a : Fin x.family.card) (d) :
    ((BoxTuple.toCellFamily.{u} s).obj ((toAligned s).obj x)).hi a d = x.family.hi a d :=
  (congrArg (stopLabel (s d)) (congrFun (x.hi_box a) d)).trans (x.stopLabel_eq a d)

theorem row_toCellFamily (a : Fin x.family.card) (d) :
    ((BoxTuple.toCellFamily.{u} s).obj ((toAligned s).obj x)).row a d = x.lo a d :=
  congrFun (x.lo_box a) d

variable (s) in
/-- The family of cells of the boxes of a realization. -/
def toAlignedCompIso : toAligned.{u} s ⋙ BoxTuple.toCellFamily s ≅ forget s :=
  NatIso.ofComponents (fun x => {
    hom := ⟨some, fun a b h d => by
      obtain rfl := Option.some_injective _ h
      exact ⟨(x.lo_toCellFamily a d).ge, (x.hi_toCellFamily a d).le⟩, fun a a' b b' h h' d hd => by
      obtain rfl := Option.some_injective _ h
      obtain rfl := Option.some_injective _ h'
      exact x.lo_le_lo_iff.1 ((x.row_toCellFamily a d).ge.trans
        (hd.trans (x.row_toCellFamily a' d).le))⟩
    inv := ⟨some, fun a b h d => by
      obtain rfl := Option.some_injective _ h
      exact ⟨(x.lo_toCellFamily a d).le, (x.hi_toCellFamily a d).ge⟩, fun a a' b b' h h' d hd => by
      obtain rfl := Option.some_injective _ h
      obtain rfl := Option.some_injective _ h'
      exact (x.row_toCellFamily a d).le.trans ((x.lo_le_lo_iff.2 hd).trans
        (x.row_toCellFamily a' d).ge)⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }) fun f => hom_ext (funext fun a => by
      change (f.1.1 a).bind some = f.1.1 a
      simp)

/-- Maps to the cells of a realization can be realized: the ends of the new boxes are chosen in the
order of the rows, in the boxes to which their cells are sent and between the right hyperplanes. -/
theorem exists_lift (hs : ∀ d, StrictMono (s d)) (y : Realization.{u} s) {T : CellFamily.{u} K}
    (f : T ⟶ y.family) : ∃ (x : Realization.{u} s) (e : x.family = T) (g : x ⟶ y),
      (forget s).map g = eqToHom e ≫ f := by
  classical
  let ρ (d : Fin n) (x : Fin T.card × Bool) : ℝ ×ₗ Bool := toLex (T.row x.1 d, x.2)
  let label (d : Fin n) (x : Fin T.card × Bool) := bif x.2 then T.hi x.1 d else T.lo x.1 d
  have hρ {d x z} (h : ρ d x ≤ ρ d z) : T.row x.1 d ≤ T.row z.1 d :=
    Prod.Lex.monotone_fst _ _ h
  have hlabel {d x z} (h : ρ d x ≤ ρ d z) : label d x ≤ label d z := by
    obtain ⟨a, _ | _⟩ := x <;> obtain ⟨b, _ | _⟩ := z
    · exact lo_le_lo_of_row_le (hρ h)
    · exact (lo_le_lo_of_row_le (hρ h)).trans (T.lo_le_hi b d)
    · refine T.hi_le_lo a b d ((Prod.Lex.toLex_le_toLex.1 h).resolve_right fun h' => ?_)
      exact (by decide : ¬ true ≤ false) h'.2
    · exact hi_le_hi_of_row_le (hρ h)
  have key (d : Fin n) : ∃ g : Fin T.card × Bool → ℝ, (∀ x,
      (∀ i, i.val < (label d x).val → s d i < g x) ∧ (∀ i, (label d x).val ≤ i.val → g x < s d i) ∧
        ∀ b, f.1 x.1 = some b → y.lo b d < g x ∧ g x < y.hi b d) ∧
      ∀ x z, (ρ d x = ρ d z → g x = g z) ∧ (ρ d x < ρ d z → g x < g z) := by
    let L x : Finset ℝ := (Finset.univ.filter fun i => i.val < (label d x).val).image (s d) ∪
      (Finset.univ.filter fun b => ∃ a, T.row a d ≤ T.row x.1 d ∧ f.1 a = some b).image (y.lo · d)
    let U x : Finset ℝ := (Finset.univ.filter fun i => (label d x).val ≤ i.val).image (s d) ∪
      (Finset.univ.filter fun b => ∃ a, T.row x.1 d ≤ T.row a d ∧ f.1 a = some b).image (y.hi · d)
    have mem_L {x r} : r ∈ L x ↔ (∃ i, i.val < (label d x).val ∧ s d i = r) ∨
        ∃ b, (∃ a, T.row a d ≤ T.row x.1 d ∧ f.1 a = some b) ∧ y.lo b d = r := by
      simp [L]
    have mem_U {x r} : r ∈ U x ↔ (∃ i, (label d x).val ≤ i.val ∧ s d i = r) ∨
        ∃ b, (∃ a, T.row x.1 d ≤ T.row a d ∧ f.1 a = some b) ∧ y.hi b d = r := by
      simp [U]
    refine (exists_between_finsets (ρ d) L U (fun x z h r hr => mem_L.2 ?_)
      (fun x z h r hr => mem_U.2 ?_) fun x l hl u hu => ?_).imp fun g ⟨hg, hg'⟩ =>
        ⟨fun x => ⟨fun i hi => (hg x).1 _ (mem_L.2 (.inl ⟨i, hi, rfl⟩)),
          fun i hi => (hg x).2 _ (mem_U.2 (.inl ⟨i, hi, rfl⟩)),
          fun b hb => ⟨(hg x).1 _ (mem_L.2 (.inr ⟨b, ⟨x.1, le_rfl, hb⟩, rfl⟩)),
            (hg x).2 _ (mem_U.2 (.inr ⟨b, ⟨x.1, le_rfl, hb⟩, rfl⟩))⟩⟩, hg'⟩
    · exact (mem_L.1 hr).imp (fun ⟨i, hi, e⟩ => ⟨i, hi.trans_le (hlabel h), e⟩)
        fun ⟨b, ⟨a, ha, hb⟩, e⟩ => ⟨b, ⟨a, ha.trans (hρ h), hb⟩, e⟩
    · exact (mem_U.1 hr).imp (fun ⟨i, hi, e⟩ => ⟨i, le_trans (Fin.le_def.1 (hlabel h)) hi, e⟩)
        fun ⟨b, ⟨a, ha, hb⟩, e⟩ => ⟨b, ⟨a, (hρ h).trans ha, hb⟩, e⟩
    · have hlab : T.lo x.1 d ≤ label d x ∧ label d x ≤ T.hi x.1 d := by
        obtain ⟨a, _ | _⟩ := x
        exacts [⟨le_rfl, T.lo_le_hi a d⟩, ⟨T.lo_le_hi a d, le_rfl⟩]
      rcases mem_L.1 hl with ⟨i, hi, rfl⟩ | ⟨b, ⟨a, ha, hb⟩, rfl⟩ <;>
        rcases mem_U.1 hu with ⟨j, hj, rfl⟩ | ⟨c, ⟨a', ha', hc⟩, rfl⟩
      · exact hs d (Fin.lt_def.2 (hi.trans_le hj))
      · refine (lt_iff_lt_stopLabel (hs d).monotone _ _).2 ?_
        rw [y.stopLabel_eq]
        exact hi.trans_le (hlab.2.trans ((hi_le_hi_of_row_le ha').trans (f.2.1 a' c hc d).2))
      · refine not_le.1 fun h => ?_
        have h' := (le_iff_lt_startLabel (hs d).monotone _ _).1 h
        rw [y.startLabel_eq] at h'
        exact (h'.trans_le (((f.2.1 a b hb d).1.trans (lo_le_lo_of_row_le ha)).trans
          hlab.1)).not_ge hj
      · exact (y.lo_le_lo_iff.2 (f.2.2 a a' b c hb hc d (ha.trans ha'))).trans_lt (y.lo_lt_hi c d)
  choose g hg hg' using key
  have hends {a b d} (h : T.row a d = T.row b d) (e : Bool) : g d (a, e) = g d (b, e) :=
    (hg' d _ _).1 (congrArg (fun r => toLex (r, e)) h)
  exact ⟨⟨T, fun a d => g d (a, false), fun a d => g d (a, true),
    fun a d => (hg' d _ _).2 (Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, Bool.false_lt_true⟩)),
    fun a d => startLabel_eq_of (hs d).monotone (fun i hi => ((hg d (a, false)).1 i hi).le)
      (hg d (a, false)).2.1,
    fun a d => stopLabel_eq_of (hs d).monotone (hg d (a, true)).1
      fun i hi => ((hg d (a, true)).2.1 i hi).le,
    fun a b d h => ⟨hends h _, hends h _⟩,
    fun a b d h => ((hg' d _ _).2 (Prod.Lex.toLex_lt_toLex.2 (.inl h))).le⟩, rfl,
    ⟨f, fun a b h d => ⟨((hg d (a, false)).2.2 b h).1.le, ((hg d (a, true)).2.2 b h).2.le⟩⟩, rfl⟩

end Realization

end FactorizationHomology.CellFamily
