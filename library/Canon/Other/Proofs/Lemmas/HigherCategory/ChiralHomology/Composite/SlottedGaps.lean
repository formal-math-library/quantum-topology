import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Gaps

/-!
# Gaps with slots

A system of gaps with a monotone map of its vertices to a simplex over the windows is the same as
the system with a slot for each point of the gaps, constant along each gap. A tag puts one small
interval in each inner window; it may be joined as a first gap, with the least slot possible, to
any system all of whose gaps lie further right in those windows.
-/

open Set

namespace Canon.Bordism

variable {k p : ℕ}

/-- A chain of vertices from `a` to `b` in steps of at most one. -/
structure SlotChain (k p : ℕ) (a b : Fin (k + 1)) where
  /-- The vertices. -/
  toOrderHom : Fin (p + 1) →o Fin (k + 1)
  map_zero : toOrderHom 0 = a
  map_last : toOrderHom (Fin.last p) = b
  step : ∀ e : Fin p, (toOrderHom e.succ : ℕ) ≤ (toOrderHom e.castSucc : ℕ) + 1

namespace SlotChain

variable {a b : Fin (k + 1)} (ψ : SlotChain k p a b)

theorem exists_eq {j : Fin (k + 1)} (ha : a ≤ j) (hb : j ≤ b) : ∃ v, ψ.toOrderHom v = j := by
  have hne : (Finset.univ.filter fun v ↦ ψ.toOrderHom v ≤ j).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ψ.map_zero.trans_le ha⟩⟩
  refine ⟨Finset.max' _ hne, le_antisymm (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2 ?_⟩
  rcases Fin.eq_castSucc_or_eq_last (Finset.max' _ hne) with ⟨e, he⟩ | he
  · rw [he]
    have hlt : j < ψ.toOrderHom e.succ := not_le.1 fun hle ↦ by
      have := Finset.le_max' (Finset.univ.filter fun v ↦ ψ.toOrderHom v ≤ j) e.succ
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩)
      rw [he] at this
      exact (not_le.2 (Fin.castSucc_lt_succ)) this
    exact Fin.le_def.2 (by
      have := Fin.lt_def.1 hlt
      have := ψ.step e
      omega)
  · rw [he, ψ.map_last]
    exact hb

open scoped Classical in
/-- The least slot over a vertex. -/
noncomputable def least (j : Fin (k + 1)) : Fin (p + 1) :=
  if h : (Finset.univ.filter fun v ↦ ψ.toOrderHom v = j).Nonempty then Finset.min' _ h else 0

theorem least_spec {j : Fin (k + 1)} (ha : a ≤ j) (hb : j ≤ b) :
    ψ.toOrderHom (ψ.least j) = j ∧ ∀ v, ψ.toOrderHom v = j → ψ.least j ≤ v := by
  classical
  obtain ⟨v₀, hv₀⟩ := ψ.exists_eq ha hb
  have h : (Finset.univ.filter fun v ↦ ψ.toOrderHom v = j).Nonempty :=
    ⟨v₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv₀⟩⟩
  rw [least, dif_pos h]
  exact ⟨(Finset.mem_filter.1 (Finset.min'_mem _ h)).2,
    fun v hv ↦ Finset.min'_le (Finset.univ.filter fun v ↦ ψ.toOrderHom v = j) v
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)⟩

theorem lt_of_lt {v v' : Fin (p + 1)} (h : ψ.toOrderHom v < ψ.toOrderHom v') : v < v' :=
  not_le.1 fun hle ↦ (not_le.2 h) (ψ.toOrderHom.monotone hle)

end SlotChain

variable {W : CutWindows k} {a b : Fin (k + 1)}

/-- A system of gaps with a slot at each of their points, constant along each gap. -/
structure SlottedGaps (W : CutWindows k) (ψ : SlotChain k p a b) where
  /-- The gaps. -/
  system : GapSystem W a b
  /-- The slots. -/
  slot : ℝ → Fin (p + 1)
  slot_label : ∀ x (hx : x ∈ system.gaps), ψ.toOrderHom (slot x) = system.label hx
  slot_mono : ∀ x ∈ system.gaps, ∀ y ∈ system.gaps, x ≤ y → slot x ≤ slot y
  slot_const : ∀ x y, x ≤ y → Icc x y ⊆ system.gaps → slot x = slot y
  slot_lo : slot (W.lo a) = 0
  slot_hi : slot (W.hi b) = Fin.last p

/-- A closed interval in each window strictly between the outer ones. -/
structure GapTag (W : CutWindows k) (a b : Fin (k + 1)) where
  /-- The left ends. -/
  lo : Fin (k + 1) → ℝ
  /-- The right ends. -/
  hi : Fin (k + 1) → ℝ
  lo_le_hi : ∀ j, a < j → j < b → lo j ≤ hi j
  lo_mem : ∀ j, a < j → j < b → lo j ∈ W.window a b j
  hi_mem : ∀ j, a < j → j < b → hi j ∈ W.window a b j

namespace GapTag

/-- Whether a point lies in one of the intervals. -/
def Mem (g : GapTag W a b) (x : ℝ) : Prop :=
  ∃ j, (a < j ∧ j < b) ∧ x ∈ Icc (g.lo j) (g.hi j)

theorem mem_window (g : GapTag W a b) {j : Fin (k + 1)} (hj : a < j ∧ j < b) {x : ℝ}
    (hx : x ∈ Icc (g.lo j) (g.hi j)) : x ∈ W.window a b j :=
  have hl := g.lo_mem j hj.1 hj.2
  have hh := g.hi_mem j hj.1 hj.2
  ⟨hl.1, hl.2.1, hl.2.2.1.trans hx.1, hx.2.trans hh.2.2.2.1,
    fun h ↦ (hl.2.2.2.2.1 h).trans_le hx.1, fun h ↦ hx.2.trans_lt (hh.2.2.2.2.2 h)⟩

instance : Preorder (GapTag W a b) where
  le g g' := ∀ j, a < j → j < b → g.lo j ≤ g'.lo j ∧ g'.hi j ≤ g.hi j
  le_refl _ _ _ _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' j ha hb :=
    ⟨(h j ha hb).1.trans (h' j ha hb).1, (h' j ha hb).2.trans (h j ha hb).2⟩

/-- The hulls of the intervals of two tags. -/
def hull (g g' : GapTag W a b) : GapTag W a b where
  lo j := min (g.lo j) (g'.lo j)
  hi j := max (g.hi j) (g'.hi j)
  lo_le_hi j ha hb := (min_le_left _ _).trans ((g.lo_le_hi j ha hb).trans (le_max_left _ _))
  lo_mem j ha hb := by
    rcases min_choice (g.lo j) (g'.lo j) with h | h <;> rw [h]
    exacts [g.lo_mem j ha hb, g'.lo_mem j ha hb]
  hi_mem j ha hb := by
    rcases max_choice (g.hi j) (g'.hi j) with h | h <;> rw [h]
    exacts [g.hi_mem j ha hb, g'.hi_mem j ha hb]

theorem hull_le_left (g g' : GapTag W a b) : g.hull g' ≤ g :=
  fun _ _ _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩

theorem hull_le_right (g g' : GapTag W a b) : g.hull g' ≤ g' :=
  fun _ _ _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩

theorem hull_mono {g g₁ : GapTag W a b} (h : g ≤ g₁) (g' : GapTag W a b) :
    g.hull g' ≤ g₁.hull g' :=
  fun j ha hb ↦ ⟨min_le_min_right _ (h j ha hb).1, max_le_max_right _ (h j ha hb).2⟩

/-- The middles of the windows. -/
noncomputable def middle (W : CutWindows k) (a b : Fin (k + 1)) : GapTag W a b where
  lo j := (W.lo j + W.hi j) / 2
  hi j := (W.lo j + W.hi j) / 2
  lo_le_hi _ _ _ := le_rfl
  lo_mem j ha hb := by
    have := W.lo_lt_hi j
    exact ⟨ha.le, hb.le, by linarith, by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  hi_mem j ha hb := by
    have := W.lo_lt_hi j
    exact ⟨ha.le, hb.le, by linarith, by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- The tag as a system of gaps with the two outer ends. -/
def system (g : GapTag W a b) (hab : a ≤ b) : GapSystem W a b where
  gaps := {W.lo a, W.hi b} ∪ {x | g.Mem x}
  exists_intervals := by
    classical
    refine ⟨{(W.lo a, W.lo a), (W.hi b, W.hi b)} ∪
      (Finset.univ.filter fun j ↦ a < j ∧ j < b).image fun j ↦ (g.lo j, g.hi j),
      Set.ext fun x ↦ ?_⟩
    simp only [Mem, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Finset.set_biUnion_union, Finset.set_biUnion_finset_image, mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ((rfl | rfl) | h) <;> simp_all
    · rintro (⟨q, hq, hx⟩ | h)
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · exact Or.inl (Or.inl (le_antisymm hx.2 hx.1))
        · obtain rfl := Finset.mem_singleton.1 hq
          exact Or.inl (Or.inr (le_antisymm hx.2 hx.1))
      · exact Or.inr h
  subset_windows x hx := by
    rcases hx with (rfl | rfl) | ⟨j, hj, hx⟩
    · exact ⟨a, le_rfl, hab, le_rfl, (W.lo_lt_hi a).le, fun h ↦ absurd h (lt_irrefl _),
        fun _ ↦ W.lo_lt_hi a⟩
    · exact ⟨b, hab, le_rfl, (W.lo_lt_hi b).le, le_rfl, fun _ ↦ W.lo_lt_hi b,
        fun h ↦ absurd h (lt_irrefl _)⟩
    · exact ⟨j, g.mem_window hj hx⟩
  lo_mem := Or.inl (Or.inl rfl)
  hi_mem := Or.inl (Or.inr rfl)
  meets j ha hb := by
    rcases ha.eq_or_lt with rfl | ha'
    · exact ⟨_, Or.inl (Or.inl rfl), le_rfl, hb, le_rfl, (W.lo_lt_hi a).le,
        fun h ↦ absurd h (lt_irrefl _), fun _ ↦ W.lo_lt_hi a⟩
    rcases hb.eq_or_lt with rfl | hb'
    · exact ⟨_, Or.inl (Or.inr rfl), ha, le_rfl, (W.lo_lt_hi _).le, le_rfl,
        fun _ ↦ W.lo_lt_hi _, fun h ↦ absurd h (lt_irrefl _)⟩
    exact ⟨g.lo j, Or.inr ⟨j, ⟨ha', hb'⟩, le_rfl, g.lo_le_hi j ha' hb'⟩, g.lo_mem j ha' hb'⟩

end GapTag

namespace SlottedGaps

variable {ψ : SlotChain k p a b} (X : SlottedGaps W ψ)

instance : Preorder (SlottedGaps W ψ) where
  le X Y := Y.system.gaps ⊆ X.system.gaps ∧ ∀ x ∈ Y.system.gaps, X.slot x = Y.slot x
  le_refl _ := ⟨Subset.rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ h h' :=
    ⟨h'.1.trans h.1, fun x hx ↦ (h.2 x (h'.1 hx)).trans (h'.2 x hx)⟩

theorem system_le {X Y : SlottedGaps W ψ} (h : X ≤ Y) : X.system ≤ Y.system := h.1

/-- A tag lies left of all the gaps in its windows. -/
def IsLeftOf (g : GapTag W a b) (X : SlottedGaps W ψ) : Prop :=
  ∀ j, a < j → j < b → ∀ x ∈ X.system.gaps, x ∈ W.window a b j → g.hi j < x

theorem exists_isLeftOf : ∃ g : GapTag W a b, IsLeftOf g X := by
  have key : ∀ j, a < j → j < b → ∃ c, c ∈ W.window a b j ∧
      ∀ x ∈ X.system.gaps, x ∈ W.window a b j → c < x := fun j ha hb ↦ by
    have hcl : IsClosed (X.system.gaps ∩ Icc (W.lo j) (W.hi j)) :=
      X.system.isClosed_gaps.inter isClosed_Icc
    obtain ⟨x, hx, hxj⟩ := X.system.meets j ha.le hb.le
    have hne : (X.system.gaps ∩ Icc (W.lo j) (W.hi j)).Nonempty :=
      ⟨x, hx, hxj.2.2.1, hxj.2.2.2.1⟩
    have hbdd : BddBelow (X.system.gaps ∩ Icc (W.lo j) (W.hi j)) :=
      ⟨W.lo j, fun _ h ↦ h.2.1⟩
    obtain ⟨hm, hml, hmh⟩ := hcl.csInf_mem hne hbdd
    have hlt : W.lo j < sInf (X.system.gaps ∩ Icc (W.lo j) (W.hi j)) := by
      refine lt_of_le_of_ne hml fun e ↦ ?_
      obtain ⟨j', hj'⟩ := X.system.subset_windows _ hm
      rcases lt_trichotomy j' j with h | rfl | h
      · linarith [W.separated _ _ h, hj'.2.2.2.1]
      · exact (hj'.2.2.2.2.1 ha).ne e
      · linarith [W.separated _ _ h, hj'.2.2.1, W.lo_lt_hi j]
    refine ⟨(W.lo j + sInf (X.system.gaps ∩ Icc (W.lo j) (W.hi j))) / 2, ⟨ha.le, hb.le,
      by linarith, by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩, fun y hy hyj ↦ ?_⟩
    have := csInf_le hbdd ⟨hy, hyj.2.2.1, hyj.2.2.2.1⟩
    linarith
  choose c hc hcx using key
  classical
  exact ⟨{ lo := fun j ↦ if h : a < j ∧ j < b then c j h.1 h.2 else 0
           hi := fun j ↦ if h : a < j ∧ j < b then c j h.1 h.2 else 0
           lo_le_hi := fun _ _ _ ↦ le_rfl
           lo_mem := fun j ha hb ↦ by rw [dif_pos ⟨ha, hb⟩]; exact hc j ha hb
           hi_mem := fun j ha hb ↦ by rw [dif_pos ⟨ha, hb⟩]; exact hc j ha hb },
    fun j ha hb x hx hxj ↦ by
      show (if h : a < j ∧ j < b then c j h.1 h.2 else 0) < x
      rw [dif_pos ⟨ha, hb⟩]
      exact hcx j ha hb x hx hxj⟩

variable {X} in
theorem IsLeftOf.of_le {Y : SlottedGaps W ψ} {g : GapTag W a b} (h : IsLeftOf g X) (hXY : X ≤ Y) :
    IsLeftOf g Y :=
  fun j ha hb x hx hxj ↦ h j ha hb x (hXY.1 hx) hxj

variable {X} in
theorem IsLeftOf.hull {g g' : GapTag W a b} (h : IsLeftOf g X) (h' : IsLeftOf g' X) :
    IsLeftOf (g.hull g') X :=
  fun j ha hb x hx hxj ↦ max_lt (h j ha hb x hx hxj) (h' j ha hb x hx hxj)

/-- The gaps of a system and of a tag. -/
def adjoinSystem (g : GapTag W a b) : GapSystem W a b :=
  X.system.union (g.system ((X.system.mem_window_label X.system.lo_mem).1.trans
    (X.system.mem_window_label X.system.lo_mem).2.1))

open scoped Classical in
/-- The slots of a system with a tag adjoined: the least ones on the tag. -/
noncomputable def adjoinSlot (g : GapTag W a b) (x : ℝ) : Fin (p + 1) :=
  if h : g.Mem x then ψ.least h.choose else X.slot x

section adjoin

variable {X} (g : GapTag W a b) (hg : IsLeftOf g X)

include hg

theorem not_mem_tag {x : ℝ} (hx : x ∈ X.system.gaps) : ¬ g.Mem x := fun ⟨j, hj, hxj⟩ ↦
  (not_lt.2 hxj.2) (hg j hj.1 hj.2 x hx (g.mem_window hj hxj))

omit hg in
theorem mem_adjoinSystem {x : ℝ} :
    x ∈ (X.adjoinSystem g).gaps ↔ x ∈ X.system.gaps ∨ g.Mem x := by
  refine ⟨?_, fun h ↦ h.imp_right Or.inr⟩
  rintro (h | (rfl | rfl) | h)
  exacts [Or.inl h, Or.inl X.system.lo_mem, Or.inl X.system.hi_mem, Or.inr h]

omit hg in
theorem adjoinSlot_of_mem {j : Fin (k + 1)} (hj : a < j ∧ j < b) {x : ℝ}
    (hx : x ∈ Icc (g.lo j) (g.hi j)) : X.adjoinSlot g x = ψ.least j := by
  classical
  have h : g.Mem x := ⟨j, hj, hx⟩
  rw [adjoinSlot, dif_pos h, CutWindows.eq_of_mem_window
    (g.mem_window h.choose_spec.1 h.choose_spec.2) (g.mem_window hj hx)]

theorem adjoinSlot_of_gaps {x : ℝ} (hx : x ∈ X.system.gaps) : X.adjoinSlot g x = X.slot x := by
  classical
  exact dif_neg (not_mem_tag g hg hx)

theorem toOrderHom_adjoinSlot {x : ℝ} (hx : x ∈ (X.adjoinSystem g).gaps) :
    ψ.toOrderHom (X.adjoinSlot g x) = (X.adjoinSystem g).label hx := by
  rcases (mem_adjoinSystem g).1 hx with h | ⟨j, hj, h⟩
  · rw [adjoinSlot_of_gaps g hg h, X.slot_label x h,
      GapSystem.label_eq _ hx (X.system.mem_window_label h)]
  · rw [adjoinSlot_of_mem g hj h, (ψ.least_spec hj.1.le hj.2.le).1,
      GapSystem.label_eq _ hx (g.mem_window hj h)]

/-- A system with a tag adjoined as its first gaps. -/
noncomputable def adjoin : SlottedGaps W ψ where
  system := X.adjoinSystem g
  slot := X.adjoinSlot g
  slot_label _ hx := toOrderHom_adjoinSlot g hg hx
  slot_mono x hx y hy hxy := by
    have hle := CutWindows.le_of_mem_window_of_le ((X.adjoinSystem g).mem_window_label hx)
      ((X.adjoinSystem g).mem_window_label hy) hxy
    rcases hle.eq_or_lt with he | hlt
    · rcases (mem_adjoinSystem g).1 hx with hx' | ⟨j, hj, hx'⟩
      · rcases (mem_adjoinSystem g).1 hy with hy' | ⟨j, hj, hy'⟩
        · rw [adjoinSlot_of_gaps g hg hx', adjoinSlot_of_gaps g hg hy']
          exact X.slot_mono x hx' y hy' hxy
        · have hw := (X.adjoinSystem g).mem_window_label hx
          rw [he, GapSystem.label_eq _ hy (g.mem_window hj hy')] at hw
          exact absurd (hg j hj.1 hj.2 x hx' hw) (not_lt.2 (hxy.trans hy'.2))
      · rw [adjoinSlot_of_mem g hj hx']
        refine (ψ.least_spec hj.1.le hj.2.le).2 _ ?_
        rw [toOrderHom_adjoinSlot g hg hy, ← he, GapSystem.label_eq _ hx (g.mem_window hj hx')]
    · exact (ψ.lt_of_lt (by
        rwa [toOrderHom_adjoinSlot g hg hx, toOrderHom_adjoinSlot g hg hy])).le
  slot_const x y hxy h := by
    have hx := h (left_mem_Icc.2 hxy)
    have hy := h (right_mem_Icc.2 hxy)
    have hl := (X.adjoinSystem g).label_eq_label hx hy hxy h
    rcases (mem_adjoinSystem g).1 hx with hx' | ⟨j, hj, hx'⟩
    · rcases (mem_adjoinSystem g).1 hy with hy' | ⟨j, hj, hy'⟩
      · rw [adjoinSlot_of_gaps g hg hx', adjoinSlot_of_gaps g hg hy']
        refine X.slot_const x y hxy fun z hz ↦ ?_
        rcases (mem_adjoinSystem g).1 (h hz) with hz' | ⟨j, hj, hz'⟩
        · exact hz'
        · have hw := (X.adjoinSystem g).mem_window_label hx
          rw [(X.adjoinSystem g).label_eq_label hx (h hz) hz.1
            ((Icc_subset_Icc le_rfl hz.2).trans h),
            GapSystem.label_eq _ (h hz) (g.mem_window hj hz')] at hw
          exact absurd (hg j hj.1 hj.2 x hx' hw) (not_lt.2 (hz.1.trans hz'.2))
      · have hw := (X.adjoinSystem g).mem_window_label hx
        rw [hl, GapSystem.label_eq _ hy (g.mem_window hj hy')] at hw
        exact absurd (hg j hj.1 hj.2 x hx' hw) (not_lt.2 (hxy.trans hy'.2))
    · have hlx := GapSystem.label_eq _ hx (g.mem_window hj hx')
      rcases (mem_adjoinSystem g).1 hy with hy' | ⟨j', hj', hy'⟩
      · exfalso
        have hyj := (X.adjoinSystem g).mem_window_label hy
        rw [← hl, hlx] at hyj
        have hu := hg j hj.1 hj.2 y hy' hyj
        have hne : (X.system.gaps ∩ Icc (g.hi j) y).Nonempty :=
          ⟨y, hy', hu.le, le_rfl⟩
        obtain ⟨hm, hm₁, hm₂⟩ := (X.system.isClosed_gaps.inter isClosed_Icc).csInf_mem hne
          ⟨g.hi j, fun _ h ↦ h.2.1⟩
        have hmj : sInf (X.system.gaps ∩ Icc (g.hi j) y) ∈ W.window a b j :=
          ⟨hyj.1, hyj.2.1, (g.hi_mem j hj.1 hj.2).2.2.1.trans hm₁, hm₂.trans hyj.2.2.2.1,
            fun h ↦ ((g.hi_mem j hj.1 hj.2).2.2.2.2.1 h).trans_le hm₁,
            fun h ↦ hm₂.trans_lt (hyj.2.2.2.2.2 h)⟩
        have hum := hg j hj.1 hj.2 _ hm hmj
        have hmid : (g.hi j + sInf (X.system.gaps ∩ Icc (g.hi j) y)) / 2 ∈ Icc x y :=
          ⟨by linarith [hx'.2], by linarith⟩
        rcases (mem_adjoinSystem g).1 (h hmid) with hz | ⟨j', hj', hz⟩
        · have := csInf_le (s := X.system.gaps ∩ Icc (g.hi j) y) ⟨g.hi j, fun _ h ↦ h.2.1⟩
            ⟨hz, by linarith, hmid.2⟩
          linarith
        · obtain rfl : j' = j := CutWindows.eq_of_mem_window (g.mem_window hj' hz)
            ⟨hyj.1, hyj.2.1, by linarith [(g.hi_mem j hj.1 hj.2).2.2.1],
              by linarith [hyj.2.2.2.1],
              fun h ↦ by linarith [(g.hi_mem j hj.1 hj.2).2.2.2.2.1 h],
              fun h ↦ by linarith [hyj.2.2.2.2.2 h]⟩
          linarith [hz.2]
      · rw [adjoinSlot_of_mem g hj hx', adjoinSlot_of_mem g hj' hy',
          ← hlx, hl, GapSystem.label_eq _ hy (g.mem_window hj' hy')]
  slot_lo := (adjoinSlot_of_gaps g hg X.system.lo_mem).trans X.slot_lo
  slot_hi := (adjoinSlot_of_gaps g hg X.system.hi_mem).trans X.slot_hi

theorem adjoin_le_self : adjoin g hg ≤ X :=
  ⟨fun _ hx ↦ (mem_adjoinSystem g).2 (Or.inl hx), fun _ hx ↦ adjoinSlot_of_gaps g hg hx⟩

theorem adjoin_mono {Y : SlottedGaps W ψ} {g' : GapTag W a b} (hg' : IsLeftOf g' Y) (hXY : X ≤ Y)
    (hgg' : g ≤ g') : adjoin g hg ≤ adjoin g' hg' := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases (mem_adjoinSystem g').1 hx with h | ⟨j, hj, h⟩
    · exact (mem_adjoinSystem g).2 (Or.inl (hXY.1 h))
    · exact (mem_adjoinSystem g).2 (Or.inr ⟨j, hj,
        Icc_subset_Icc (hgg' j hj.1 hj.2).1 (hgg' j hj.1 hj.2).2 h⟩)
  · show X.adjoinSlot g x = Y.adjoinSlot g' x
    rcases (mem_adjoinSystem g').1 hx with h | ⟨j, hj, h⟩
    · rw [adjoinSlot_of_gaps g hg (hXY.1 h), adjoinSlot_of_gaps g' hg' h, hXY.2 x h]
    · rw [adjoinSlot_of_mem g' hj h, adjoinSlot_of_mem g hj
        (Icc_subset_Icc (hgg' j hj.1 hj.2).1 (hgg' j hj.1 hj.2).2 h)]

end adjoin

section ofTag

variable (ψ) (hab : a ≤ b) (g : GapTag W a b)

open scoped Classical in
/-- The slots of a tag alone. -/
noncomputable def tagSlot (x : ℝ) : Fin (p + 1) :=
  if h : g.Mem x then ψ.least h.choose else if x = W.lo a then 0 else Fin.last p

theorem tagSlot_of_mem {j : Fin (k + 1)} (hj : a < j ∧ j < b) {x : ℝ}
    (hx : x ∈ Icc (g.lo j) (g.hi j)) : tagSlot ψ g x = ψ.least j := by
  classical
  have h : g.Mem x := ⟨j, hj, hx⟩
  rw [tagSlot, dif_pos h, CutWindows.eq_of_mem_window
    (g.mem_window h.choose_spec.1 h.choose_spec.2) (g.mem_window hj hx)]

include hab in
theorem tagSlot_lo : tagSlot ψ g (W.lo a) = 0 := by
  classical
  have h : ¬ g.Mem (W.lo a) := fun ⟨j, hj, hx⟩ ↦ hj.1.ne (CutWindows.eq_of_mem_window
    ⟨le_rfl, hab, le_rfl, (W.lo_lt_hi a).le, fun h ↦ absurd h (lt_irrefl _),
      fun _ ↦ W.lo_lt_hi a⟩ (g.mem_window hj hx))
  rw [tagSlot, dif_neg h, if_pos rfl]

include hab in
theorem lo_lt_hi_of_le : W.lo a < W.hi b := by
  rcases hab.eq_or_lt with rfl | h
  · exact W.lo_lt_hi _
  · linarith [W.separated _ _ h, W.lo_lt_hi a, W.lo_lt_hi b]

include hab in
theorem tagSlot_hi : tagSlot ψ g (W.hi b) = Fin.last p := by
  classical
  have h : ¬ g.Mem (W.hi b) := fun ⟨j, hj, hx⟩ ↦ hj.2.ne' (CutWindows.eq_of_mem_window
    ⟨hab, le_rfl, (W.lo_lt_hi b).le, le_rfl, fun _ ↦ W.lo_lt_hi b,
      fun h ↦ absurd h (lt_irrefl _)⟩ (g.mem_window hj hx))
  rw [tagSlot, dif_neg h, if_neg (lo_lt_hi_of_le hab).ne']

/-- A tag with the outer ends, slotted. -/
noncomputable def ofTag : SlottedGaps W ψ where
  system := g.system hab
  slot := tagSlot ψ g
  slot_label x hx := by
    refine ((g.system hab).label_eq hx (j := ψ.toOrderHom (tagSlot ψ g x)) ?_).symm
    rcases hx with (rfl | rfl) | ⟨j, hj, h⟩
    · rw [tagSlot_lo ψ hab g, ψ.map_zero]
      exact ⟨le_rfl, hab, le_rfl, (W.lo_lt_hi a).le, fun h ↦ absurd h (lt_irrefl _),
        fun _ ↦ W.lo_lt_hi a⟩
    · rw [tagSlot_hi ψ hab g, ψ.map_last]
      exact ⟨hab, le_rfl, (W.lo_lt_hi b).le, le_rfl, fun _ ↦ W.lo_lt_hi b,
        fun h ↦ absurd h (lt_irrefl _)⟩
    · rw [tagSlot_of_mem ψ g hj h, (ψ.least_spec hj.1.le hj.2.le).1]
      exact g.mem_window hj h
  slot_mono x hx y hy hxy := by
    rcases hx with (rfl | rfl) | ⟨j, hj, h⟩
    · rw [tagSlot_lo ψ hab g]
      exact Fin.zero_le _
    · rw [le_antisymm ((g.system hab).mem_Icc hy).2 hxy]
    · rcases hy with (rfl | rfl) | ⟨j', hj', h'⟩
      · exact absurd (CutWindows.lt_of_mem_window_of_lt ((g.system hab).mem_window_label
          (g.system hab).lo_mem) (g.mem_window hj h) (by
            rw [GapSystem.label_eq _ _ (show W.lo a ∈ W.window a b a from ⟨le_rfl, hab, le_rfl,
              (W.lo_lt_hi a).le, fun h ↦ absurd h (lt_irrefl _), fun _ ↦ W.lo_lt_hi a⟩)]
            exact hj.1)) (not_lt.2 hxy)
      · rw [tagSlot_hi ψ hab g]
        exact Fin.le_last _
      · rw [tagSlot_of_mem ψ g hj h, tagSlot_of_mem ψ g hj' h']
        rcases (CutWindows.le_of_mem_window_of_le (g.mem_window hj h) (g.mem_window hj' h')
          hxy).eq_or_lt with rfl | hlt
        · rfl
        · exact (ψ.lt_of_lt (by rwa [(ψ.least_spec hj.1.le hj.2.le).1,
            (ψ.least_spec hj'.1.le hj'.2.le).1])).le
  slot_const x y hxy h := by
    have hx := h (left_mem_Icc.2 hxy)
    have hy := h (right_mem_Icc.2 hxy)
    have hl := (g.system hab).label_eq_label hx hy hxy h
    have ha : W.lo a ∈ W.window a b a := ⟨le_rfl, hab, le_rfl, (W.lo_lt_hi a).le,
      fun h ↦ absurd h (lt_irrefl _), fun _ ↦ W.lo_lt_hi a⟩
    have hb : W.hi b ∈ W.window a b b := ⟨hab, le_rfl, (W.lo_lt_hi b).le, le_rfl,
      fun _ ↦ W.lo_lt_hi b, fun h ↦ absurd h (lt_irrefl _)⟩
    rcases hx with (rfl | rfl) | ⟨j, hj, h₁⟩
    · rcases hy with (rfl | rfl) | ⟨j', hj', h₂⟩
      · rfl
      · exfalso
        obtain ⟨z, hz, hz'⟩ := exists_between (lo_lt_hi_of_le (W := W) hab)
        rcases h ⟨hz.le, hz'.le⟩ with (e | e) | ⟨j, hj, hzj⟩
        · exact hz.ne' e
        · exact hz'.ne e
        · exact hj.1.ne (((g.system hab).label_eq (g.system hab).lo_mem ha).symm.trans
            (((g.system hab).label_eq_label _ (h ⟨hz.le, hz'.le⟩) hz.le
              ((Icc_subset_Icc le_rfl hz'.le).trans h)).trans
              ((g.system hab).label_eq _ (g.mem_window hj hzj))))
      · exact absurd (((g.system hab).label_eq _ ha).symm.trans (hl.trans
          ((g.system hab).label_eq _ (g.mem_window hj' h₂)))) hj'.1.ne
    · rw [le_antisymm ((g.system hab).mem_Icc hy).2 hxy]
    · have hlx := ((g.system hab).label_eq (h (left_mem_Icc.2 hxy))
        (g.mem_window hj h₁)).symm.trans hl
      rcases hy with (rfl | rfl) | ⟨j', hj', h₂⟩
      · exact absurd (hlx.trans ((g.system hab).label_eq _ ha)) hj.1.ne'
      · exact absurd (hlx.trans ((g.system hab).label_eq _ hb)) hj.2.ne
      · rw [tagSlot_of_mem ψ g hj h₁, tagSlot_of_mem ψ g hj' h₂,
          hlx.trans ((g.system hab).label_eq _ (g.mem_window hj' h₂))]
  slot_lo := tagSlot_lo ψ hab g
  slot_hi := tagSlot_hi ψ hab g

theorem ofTag_mono {g g' : GapTag W a b} (h : g ≤ g') : ofTag ψ hab g ≤ ofTag ψ hab g' := by
  refine ⟨fun x hx ↦ hx.imp_right fun ⟨j, hj, hm⟩ ↦
    ⟨j, hj, Icc_subset_Icc (h j hj.1 hj.2).1 (h j hj.1 hj.2).2 hm⟩, fun x hx ↦ ?_⟩
  show tagSlot ψ g x = tagSlot ψ g' x
  rcases hx with (rfl | rfl) | ⟨j, hj, hm⟩
  · rw [tagSlot_lo ψ hab, tagSlot_lo ψ hab]
  · rw [tagSlot_hi ψ hab, tagSlot_hi ψ hab]
  · rw [tagSlot_of_mem ψ g' hj hm,
      tagSlot_of_mem ψ g hj (Icc_subset_Icc (h j hj.1 hj.2).1 (h j hj.1 hj.2).2 hm)]

variable {ψ} in
theorem adjoin_le_ofTag {X : SlottedGaps W ψ} {g : GapTag W a b} (hg : IsLeftOf g X) :
    adjoin g hg ≤ ofTag ψ hab g := by
  refine ⟨fun x hx ↦ Or.inr hx, fun x hx ↦ ?_⟩
  show X.adjoinSlot g x = tagSlot ψ g x
  rcases hx with (rfl | rfl) | ⟨j, hj, hm⟩
  · rw [adjoinSlot_of_gaps g hg X.system.lo_mem, X.slot_lo, tagSlot_lo ψ hab]
  · rw [adjoinSlot_of_gaps g hg X.system.hi_mem, X.slot_hi, tagSlot_hi ψ hab]
  · rw [adjoinSlot_of_mem g hj hm, tagSlot_of_mem ψ g hj hm]

end ofTag

end SlottedGaps

end Canon.Bordism
