/-
The colour of a sheet.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ReturnPath
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.SheetFlags

/-!
# The colour of a sheet

Let values at the corners of the lifted tetrahedra differ along every edge by the number of points
of one component of the lifted summand, vanish after counting at the points of the other
components, and be kept by the translations that keep the component.  Continued along the stacks
they colour the cells, and this colour changes exactly at the sheet over the component and is kept
with it.  Off the sheet it is one along each sheet, so it is zero at every other odd region.

## Main definitions

* `LowDimensionalTopology.Tower.Carried.componentPlaces`: the places of one component on an edge.

## Main results

* `LowDimensionalTopology.Tower.Carried.sideValue_eq_of_sheet`: off the sheet a colour is one along a sheet.
* `LowDimensionalTopology.Tower.Carried.exists_isReturning_of_corners`: **values at the corners give a
  returning colour**.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.Carried

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1}
  {col : Quotient (N.lift hκ).cellSetoid → ZMod 2} {a b z : Site G x}

open scoped Classical in
/-- The indicator of a sheet is even. -/
theorem isEvenParity_sheet (hz : Odd z.2) :
    (N.lift hκ).IsEvenParity fun a => if sheetSetoid N hκ z a then 1 else 0 := by
  refine isEvenParity_of_sides (fun a b h => if_congr
    ⟨fun h' => Setoid.trans' _ h' (sheet_of_patch h),
      fun h' => Setoid.trans' _ h' (Setoid.symm' _ (sheet_of_patch h))⟩ rfl rfl) fun p hp => ?_
  have hno : ∀ q : Site G x, ¬ sheetSetoid N hκ z (traceSide q false) := fun q h =>
    Bool.false_ne_true ((odd_traceSide q false).1 ((odd_iff_of_sheet h).1 hz))
  simp only [hno, if_false, zero_add]
  rw [if_congr ⟨fun h => Setoid.trans' _ h (sheet_twin hp),
    fun h => Setoid.trans' _ h (Setoid.symm' _ (sheet_twin hp))⟩ rfl rfl]
  exact CharTwo.add_self_eq_zero _

open scoped Classical in
/-- **Off the sheet the colour is one along each sheet.** -/
theorem sideValue_eq_of_sheet (hz : Odd z.2)
    (hchange : ∀ a : Site G x, (N.lift hκ).IsRegion a.1 a.2 →
      sideValue N hκ col a true + sideValue N hκ col a false =
        if sheetSetoid N hκ z a then 1 else 0)
    (hab : sheetSetoid N hκ a b) (hza : ¬ sheetSetoid N hκ z a)
    (har : (N.lift hκ).IsRegion a.1 a.2) :
    sideValue N hκ col a true = sideValue N hκ col b true := by
  suffices H : ((N.lift hκ).IsRegion a.1 a.2 ↔ (N.lift hκ).IsRegion b.1 b.2) ∧
      ((N.lift hκ).IsRegion a.1 a.2 → ¬ sheetSetoid N hκ z a →
        sideValue N hκ col a true = sideValue N hκ col b true) from H.2 har hza
  clear har hza
  have flat : ∀ {c : Site G x}, (N.lift hκ).IsRegion c.1 c.2 → ¬ sheetSetoid N hκ z c →
      ∀ up, sideValue N hκ col c up = sideValue N hκ col c true := fun {c} hc hzc up => by
    cases up
    · exact (sideValue_not hchange hc true).trans (by rw [if_neg hzc, add_zero])
    · rfl
  induction hab with
  | rel a b hab =>
    rcases hab with hab | ⟨q, hq, rfl, rfl⟩
    · refine ⟨(N.lift hκ).isRegion_iff_of_patch hab, fun har hza => ?_⟩
      obtain ⟨σ, hσ⟩ := exists_sideValue_patch hab
      rw [hσ col true]
      exact flat (((N.lift hκ).isRegion_iff_of_patch hab).1 har)
        (fun h => hza (Setoid.trans' _ h (Setoid.symm' _ (sheet_of_patch hab)))) _
    · have hq' := (N.lift hκ).isTrace_twin hq
      refine ⟨iff_of_true ((N.lift hκ).isRegion_traceSide hq true)
        ((N.lift hκ).isRegion_traceSide hq' true), fun har hza => ?_⟩
      have hzb : ¬ sheetSetoid N hκ z (traceSide ((N.lift hκ).twin q) true) := fun h =>
        hza (Setoid.trans' _ h (Setoid.symm' _ (sheet_twin hq)))
      have hodd : ¬ sheetSetoid N hκ z (traceSide ((N.lift hκ).twin q) false) := fun h =>
        Bool.false_ne_true ((odd_traceSide _ false).1 ((odd_iff_of_sheet h).1 hz))
      rw [← flat har hza (decide (q.2 % 2 = 0)), sideValue_middle hq, Bool.not_true,
        flat ((N.lift hκ).isRegion_traceSide hq' false) hodd,
        ← flat ((N.lift hκ).isRegion_traceSide hq' false) hodd
          (!decide (((N.lift hκ).twin q).2 % 2 = 0)), sideValue_outer false,
        flat ((N.lift hκ).isRegion_traceSide hq' true) hzb]
  | refl a => exact ⟨Iff.rfl, fun _ _ => rfl⟩
  | symm a b hab ih =>
    exact ⟨ih.1.symm, fun hb hzb =>
      (ih.2 (ih.1.2 hb) fun h => hzb (Setoid.trans' _ h hab)).symm⟩
  | trans a b d hab _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun ha hza => (ih.2 ha hza).trans
      (ih'.2 (ih.1.1 ha) fun h => hza (Setoid.trans' _ h (Setoid.symm' _ hab)))⟩

variable {y : τ × Fin 10 → ℕ}
  {hgy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)}
  {ψ₀ : CellFlag (liftCoordinates G y)}

variable (hgy hκ) in
/-- The places of a component of the lifted summand on an edge. -/
def componentPlaces (ψ₀ : CellFlag (liftCoordinates G y)) (o : OrientedEdge (τ × G)) (c : Fin 4)
    (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2) (j : ℕ) : Prop :=
  ∃ hj : j < edgeCount (liftCoordinates G y) o,
    wallSetoid hgy hκ ψ₀ (flagAt (liftCoordinates G y) o c hca hcb j hj)

section Count

variable (hy : N.IsSummand y) (hzψ : IsOver N hκ z ψ₀)
include hy hzψ

open scoped Classical in
/-- A point counts where its component is that of the sheet. -/
theorem columnParity_sheet (C : Column (τ × G)) {k : ℕ}
    (hk : k < edgeCount (liftCoordinates G x) C.edge) :
    (N.lift hκ).columnParity (fun a => if sheetSetoid N hκ z a then 1 else 0) C k
        (stackHeight ((N.lift hκ).columnNames C 2) k) =
      if (N.lift hκ).columnNames C 2 k = true ∧
          componentPlaces hκ hgy ψ₀ C.edge C.face C.face_ne_fst C.face_ne_snd
            (Nat.count (fun j => (N.lift hκ).columnNames C 2 j = true) k) then 1 else 0 := by
  have hy' := Naming.IsSummand.lift hκ hy
  rw [Naming.columnParity, dif_pos hk]
  have hh := (N.lift hκ).stackHeight_le C 2 hk
  have hp := ((N.lift hκ).flagHeight_flagAt C 2 hk).1
  have hT : (N.lift hκ).columnTotal C = edgeCount (liftCoordinates G y) C.edge :=
    hy'.count_names 2 C.edge C.face C.face_ne_fst C.face_ne_snd
  cases hn : (N.lift hκ).columnNames C 2 k
  · refine (if_neg fun h => ?_).trans (if_neg fun h => Bool.false_ne_true h.1).symm
    have ho := (odd_iff_of_sheet h).1 hzψ.1
    simp only [Naming.columnRegion, stackHeight, Nat.count_succ, hn, Bool.false_eq_true, if_false,
      Nat.odd_iff] at ho
    split_ifs at ho <;> omega
  set i := Nat.count (fun j => (N.lift hκ).columnNames C 2 j = true) k with hi
  have hs : stackHeight ((N.lift hκ).columnNames C 2) k = 2 * i + 1 := by
    rw [stackHeight, Nat.count_succ, ← hi, if_pos hn]
    omega
  rw [hs] at hp hh ⊢
  have hiT : i < edgeCount (liftCoordinates G y) C.edge := by omega
  have hreg : (N.lift hκ).IsRegion ((N.lift hκ).columnRegion C k hk (2 * i + 1)).1
      ((N.lift hκ).columnRegion C k hk (2 * i + 1)).2 :=
    hp ▸ (N.lift hκ).isRegion_flagHeight 2 _
  have ho : Odd ((N.lift hκ).columnRegion C k hk (2 * i + 1)).2 := by
    simp only [Naming.columnRegion, Nat.odd_iff]
    split_ifs <;> omega
  have hover : IsOver N hκ ((N.lift hκ).columnRegion C k hk (2 * i + 1))
      (flagAt (liftCoordinates G y) C.edge C.face C.face_ne_fst C.face_ne_snd i hiT) :=
    ⟨ho, hreg, hy'.half_lt hreg ho, summandFlag_columnRegion hy' C hk hiT _⟩
  exact if_congr ⟨fun h => ⟨rfl, hiT, (sheet_iff_wall hy hzψ hover).1 h⟩,
    fun ⟨_, _, h⟩ => (sheet_iff_wall hy hzψ hover).2 h⟩ rfl rfl

open scoped Classical in
/-- The sum along the points counts the points of the component. -/
theorem pathParity_sheet (C : Column (τ × G)) {k : ℕ}
    (hk : k ≤ edgeCount (liftCoordinates G x) C.edge) :
    pathParity ((N.lift hκ).columnParity (fun a => if sheetSetoid N hκ z a then 1 else 0) C)
        ((N.lift hκ).columnNames C 2) k =
      (Nat.count (componentPlaces hκ hgy ψ₀ C.edge C.face C.face_ne_fst C.face_ne_snd)
        (Nat.count (fun j => (N.lift hκ).columnNames C 2 j = true) k) : ZMod 2) := by
  induction k with
  | zero => simp [pathParity]
  | succ k ih =>
    rw [pathParity, Finset.sum_range_succ, ← pathParity, ih (by omega),
      columnParity_sheet (hgy := hgy) hy hzψ C hk]
    conv_rhs => simp only [Nat.count_succ]
    cases (N.lift hκ).columnNames C 2 k
    · simp
    · simp only [true_and, if_true]
      rw [Nat.count_succ, Nat.cast_add]
      split_ifs <;> simp

end Count

/-- A moved flag at an edge. -/
theorem flagAt_translate {w : τ × Fin 10 → ℕ} (t : G) (o : OrientedEdge (τ × G)) (c : Fin 4)
    (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2) (i : ℕ)
    (hi : i < edgeCount (liftCoordinates G w) o) :
    flagAt (liftCoordinates G w) ⟨((o.1.1.1, t * o.1.1.2), o.1.2), o.2⟩ c hca hcb i hi =
      translate t (flagAt (liftCoordinates G w) o c hca hcb i hi) := by
  by_cases hp : i < arcSum w (o.1.1.1, c) o.1.2.1
  · rw [flagAt_of_lt (x := liftCoordinates G w) ⟨((o.1.1.1, t * o.1.1.2), o.1.2), o.2⟩ c hca hcb i
        hi hp, flagAt_of_lt (x := liftCoordinates G w) o c hca hcb i hi hp]
    rfl
  · obtain ⟨_, e⟩ := flagAt_of_not_lt (x := liftCoordinates G w)
      ⟨((o.1.1.1, t * o.1.1.2), o.1.2), o.2⟩ c hca hcb i hi hp
    obtain ⟨_, e'⟩ := flagAt_of_not_lt (x := liftCoordinates G w) o c hca hcb i hi hp
    rw [e, e']
    rfl

/-- Regions move with their flags. -/
theorem IsOver.translate {a : Site G x} {ψ : CellFlag (liftCoordinates G y)}
    (ha : IsOver N hκ a ψ) (t : G) :
    IsOver N hκ (translateRegion t a) (Haken.translate t ψ) := by
  obtain ⟨ho, hr, h, rfl⟩ := ha
  exact ⟨ho, (N.isRegion_translate hκ t a).2 hr, h,
    flagAt_translate t a.1.edge a.1.face a.1.face_ne_corner a.1.face_ne_far (a.2 / 2) h⟩

/-- A moved column. -/
def translateColumn (t : G) (C : Column (τ × G)) : Column (τ × G) :=
  ⟨⟨((C.edge.1.1.1, t * C.edge.1.1.2), C.edge.1.2), C.edge.2⟩, C.face, C.face_ne_fst,
    C.face_ne_snd⟩

open scoped Classical in
/-- The colour of a moved node. -/
theorem nodeColour_translate {U : Site G x → ZMod 2} {u : τ × G → Fin 4 → ZMod 2} (t : G)
    (hU : ∀ a, U (translateRegion t a) = U a) (hu : ∀ T i, u (T.1, t * T.2) i = u T i)
    (C : Column (τ × G)) (n : ℕ × ℕ) :
    (N.lift hκ).nodeColour U u (translateColumn t C, n) =
      (N.lift hκ).nodeColour U u (C, n) := by
  have hnames : ∀ s, (N.lift hκ).columnNames (translateColumn t C) s =
      (N.lift hκ).columnNames C s := fun s => funext fun i => by
    have e : (N.lift hκ).names s = N.names s ∘ flagBelow := by fin_cases s <;> rfl
    unfold Naming.columnNames
    rw [e]
    exact (edgeStack_comp_flagBelow (N.names s) (translateColumn t C).edge _ _ _ i).trans
      (edgeStack_comp_flagBelow (N.names s) C.edge _ _ _ i).symm
  have hT : (N.lift hκ).columnTotal (translateColumn t C) = (N.lift hκ).columnTotal C := by
    unfold Naming.columnTotal
    rw [hnames]
    rfl
  have hW : (N.lift hκ).columnParity U (translateColumn t C) =
      (N.lift hκ).columnParity U C := funext fun k => funext fun v => by
    by_cases hk : k < edgeCount (liftCoordinates G x) C.edge
    · have hk' : k < edgeCount (liftCoordinates G x) (translateColumn t C).edge := hk
      rw [Naming.columnParity, Naming.columnParity, dif_pos hk', dif_pos hk,
        ← hU ((N.lift hκ).columnRegion C k hk v)]
      refine congrArg U (Prod.ext
        (flagAt_translate t C.edge C.face C.face_ne_fst C.face_ne_snd k hk) ?_)
      unfold Naming.columnRegion translateRegion
      rw [hT]
      rfl
    · have hk' : ¬ k < edgeCount (liftCoordinates G x) (translateColumn t C).edge := hk
      rw [Naming.columnParity, Naming.columnParity, dif_neg hk', dif_neg hk]
  unfold Naming.nodeColour
  dsimp only
  rw [hW, hT, hnames, show u (translateColumn t C).edge.1.1 (translateColumn t C).edge.1.2.1 =
    u C.edge.1.1 C.edge.1.2.1 from hu C.edge.1.1 C.edge.1.2.1]

open scoped Classical in
/-- **Values at the corners give a returning colour.** -/
theorem exists_isReturning_of_corners (hy : N.IsSummand y) (hzψ : IsOver N hκ z ψ₀)
    (u : τ × G → Fin 4 → ZMod 2)
    (hglue : ∀ f i, i ≠ f.2 →
      u ((liftGluing g κ hκ).partner f).1 ((liftGluing g κ hκ).vertexMap f i) = u f.1 i)
    (hedge : ∀ (o : OrientedEdge (τ × G)) c hca hcb, u o.1.1 o.1.2.1 + u o.1.1 o.1.2.2 =
      (Nat.count (componentPlaces hκ hgy ψ₀ o c hca hcb)
        (edgeCount (liftCoordinates G y) o) : ZMod 2))
    (hout : ∀ (o : OrientedEdge (τ × G)) c hca hcb i, i < edgeCount (liftCoordinates G y) o →
      ¬ componentPlaces hκ hgy ψ₀ o c hca hcb i →
        u o.1.1 o.1.2.1 + (Nat.count (componentPlaces hκ hgy ψ₀ o c hca hcb) i : ZMod 2) = 0)
    (hkeep : ∀ t, wallSetoid hgy hκ ψ₀ (Haken.translate t ψ₀) →
      ∀ T i, u (T.1, t * T.2) i = u T i) :
    ∃ col, IsReturning N hκ z col 1 := by
  have hy' := Naming.IsSummand.lift hκ hy
  set U : Site G x → ZMod 2 := fun a => if sheetSetoid N hκ z a then 1 else 0 with hUdef
  have hU : (N.lift hκ).IsEvenParity U := isEvenParity_sheet hzψ.1
  have hsum : ∀ C : Column (τ × G), (N.lift hκ).edgeSum U C =
      u C.edge.1.1 C.edge.1.2.1 + u C.edge.1.1 C.edge.1.2.2 := fun C => by
    rw [Naming.edgeSum, pathParity_sheet (hgy := hgy) hy hzψ C le_rfl,
      (N.lift hκ).count_columnNames, hedge C.edge C.face C.face_ne_fst C.face_ne_snd,
      ← hy'.count_names 2 C.edge C.face C.face_ne_fst C.face_ne_snd]
    rfl
  have hresp : ∀ m n, (N.lift hκ).cellSetoid m n →
      (N.lift hκ).nodeColour U u m = (N.lift hκ).nodeColour U u n := fun m n h => by
    induction h with
    | refl m => rfl
    | symm m n _ ih => exact ih.symm
    | trans m n r _ _ ih ih' => exact ih.trans ih'
    | rel m n h =>
      obtain ⟨C, i, v⟩ := m
      rcases h with ⟨⟨a, b, hg⟩, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hi, hg, rfl⟩ <;>
        dsimp only [Naming.nodeColour]
      · rw [(N.lift hκ).gapParity_reverse C hU hg, hsum C]
        exact (by decide : ∀ p q w : ZMod 2, p + w = q + (w + (p + q))) _ _ _
      · rw [(N.lift hκ).gapParity_side C hU hg]
        rfl
      · rw [(N.lift hκ).gapParity_sheet C hU hg]
        exact congrArg (· + _) (hglue (C.edge.1.1, C.face) _ (Ne.symm C.face_ne_fst)).symm
      · rw [(N.lift hκ).gapParity_otherEnd C hU hi hg]
        rfl
  let col : Quotient (N.lift hκ).cellSetoid → ZMod 2 :=
    Quotient.lift ((N.lift hκ).nodeColour U u) hresp
  have hchange : ∀ a : Site G x, (N.lift hκ).IsRegion a.1 a.2 →
      sideValue N hκ col a true + sideValue N hκ col a false =
        if sheetSetoid N hκ z a then 1 else 0 := by
    rintro ⟨φ, v⟩ hr
    obtain ⟨⟨s, hs⟩, t, ht⟩ := hr
    have hk : φ.index < edgeCount (liftCoordinates G x) (flagColumn φ).edge := φ.index_lt_edgeCount
    simp only [sideValue, col, Quotient.lift_mk, Naming.nodeColour, sideNode, if_true, if_false,
      Bool.false_eq_true]
    rw [gapParity_succ ((N.lift hκ).isEvenAtCurves_columnParity _ hU)
      ((N.lift hκ).count_columnNames _) hk
      (ht.trans ((N.lift hκ).stackHeight_le (flagColumn φ) t hk))
      ⟨s, hs⟩ ⟨t, ht⟩ 2, show (N.lift hκ).columnParity U (flagColumn φ) φ.index v = U (φ, v) by
        rw [Naming.columnParity, dif_pos hk, (N.lift hκ).columnRegion_flagColumn]]
    exact (by decide : ∀ p q w : ZMod 2, p + (q + w) + (p + q) = w) _ _ _
  refine ⟨col, hchange, fun a ha ho hza => ?_, fun t ht => ?_⟩
  · obtain ⟨χ, hχ⟩ := exists_over_region (y := y) hy ha ho
    obtain ⟨b, hb, hbp⟩ := exists_point_over (N := N) (hκ := hκ) hy χ
    have hab := hχ.sheet hy hb
    have hzb : ¬ sheetSetoid N hκ z b := fun h => hza (Setoid.trans' _ h (Setoid.symm' _ hab))
    obtain ⟨hob, hrb, hlt, -⟩ := hb
    have hflat : sideValue N hκ col b true = sideValue N hκ col b false :=
      (sideValue_not hchange hrb false).trans (by rw [if_neg hzb, add_zero])
    rw [sideValue_eq_of_sheet hzψ.1 hchange hab hza ha, hflat]
    obtain ⟨φ, v⟩ := b
    dsimp only at hbp hlt hob
    have hk : φ.index < edgeCount (liftCoordinates G x) φ.edge := φ.index_lt_edgeCount
    have hv : v = stackHeight ((N.lift hκ).columnNames (flagColumn φ) 2) φ.index := hbp
    have hnamed : (N.lift hκ).columnNames (flagColumn φ) 2 φ.index = true :=
      (odd_stackHeight_iff _ _).1 (hv ▸ hob)
    have hcount : Nat.count (fun j => (N.lift hκ).columnNames (flagColumn φ) 2 j = true)
        φ.index = v / 2 := by
      rw [hv, stackHeight, Nat.count_succ, if_pos hnamed]
      omega
    have hno : ¬ componentPlaces hκ hgy ψ₀ φ.edge φ.face φ.face_ne_corner φ.face_ne_far
        (v / 2) := fun ⟨_, h⟩ =>
      hzb ((sheet_iff_wall hy hzψ ⟨hob, hrb, hlt, rfl⟩).2 h)
    have hval : sideValue N hκ col (φ, v) false = u φ.tetrahedron φ.corner +
        (Nat.count (componentPlaces hκ hgy ψ₀ φ.edge φ.face φ.face_ne_corner φ.face_ne_far)
          (v / 2) : ZMod 2) := by
      simp only [sideValue, col, Quotient.lift_mk, Naming.nodeColour, sideNode, if_false,
        Bool.false_eq_true, gapParity, hcount]
      rw [pathParity_sheet (hgy := hgy) hy hzψ (flagColumn φ) φ.index_lt_edgeCount.le, hcount,
        show stripsBetween _ _ _ (v / 2) (v / 2) = 0 by simp [stripsBetween], add_zero]
      rfl
    rw [hval]
    exact fun e => zero_ne_one
      ((hout φ.edge φ.face φ.face_ne_corner φ.face_ne_far (v / 2) hlt hno).symm.trans e)
  · have hwall := (sheet_iff_wall (hgy := hgy) hy hzψ (hzψ.translate t)).1 ht
    have hinv : ∀ a : Site G x, U (translateRegion t a) = U a := fun a => by
      refine if_congr ⟨fun h => ?_, fun h =>
        Setoid.trans' _ ht (sheetSetoid_translate t h)⟩ rfl rfl
      have h' := sheetSetoid_translate t⁻¹ (Setoid.trans' _ (Setoid.symm' _ ht) h)
      rwa [translateRegion_inv_translateRegion, translateRegion_inv_translateRegion] at h'
    intro a _ up
    exact nodeColour_translate (N := N) (hκ := hκ) t hinv (hkeep t hwall) (flagColumn a.1) _

end LowDimensionalTopology.Tower.Carried
