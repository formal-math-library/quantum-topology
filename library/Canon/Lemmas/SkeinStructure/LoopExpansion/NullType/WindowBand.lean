/-
A band of columns with one window each, at staggered heights.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.InsertMarks
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowWord
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.DepthChange
import Canon.Lemmas.Tangle.BandEvent
import Canon.Lemmas.Tangle.CuspBand

/-!
# The word of a band of windows

In a band of closed tangles with one shadow let disjoint columns read one window each, the
windows at heights one after the other, and let the other strands be regular.  The word of the
band is that of the windows one above the other, each between the strands at its sides; below a
window its strands are at the places after those on its left, and different windows use different
places.

## Main definitions

* `SkeinStructure.NullType.IsColumnBand`: columns at staggered heights in a band of a tangle.

## Main results

* `SkeinStructure.NullType.IsColumnBand.exists_windows`: the windows of the band.
-/

open Set Autonomous.WordCat TangleB

namespace SkeinStructure.NullType

variable {a c : ℕ} {T : TangleB a c} {x₀ x₁ z : ℝ}

/-- All points of a level with one crossing are regular for the height. -/
theorem snd_ne_zero_of_box {L R : List Bool} {g : Bool × Bool × Bool}
    (h : T.IsLayerAt x₀ x₁ z (⟨L, .box g, R⟩ : Slab RibbonCat.sig))
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (hjz : j.1.2.2 = z) (h0 : x₀ < j.1.1)
    (h1 : j.1.1 < x₁) : j.2.2.2 ≠ 0 := by
  obtain ⟨-, x, -, -, ⟨jA, hA, jB, hB, -, -, -, hall, hwA, hwB, -⟩, ⟨jsL, hL, -, hL', -⟩,
    ⟨jsR, hR, -, hR', -⟩⟩ := h
  rcases lt_trichotomy j.1.1 x with hlt | heq | hgt
  · exact hL' j ((hL j).2 ⟨hj, hjz, h0, hlt⟩)
  · rcases hall j hj (Prod.ext heq hjz) with e | e
    · rwa [T.jets_ext hj hA e]
    · rwa [T.jets_ext hj hB e]
  · exact hR' j ((hR j).2 ⟨hj, hjz, hgt, h1⟩)

/-- A window word lives between any two levels that enclose all levels that are not regular. -/
theorem isWordIn_restrict {a' b' lo hi : ℝ} {w : List (Slab RibbonCat.sig)}
    (h : T.IsWordIn x₀ x₁ a' b' [] w) (hlo : a' ≤ lo) (hhi : hi ≤ b')
    (hreg : ∀ u ∈ Icc a' b', u ∉ Ioo lo hi → ∃ l, T.IsLevelWord x₀ x₁ u l) :
    T.IsWordIn x₀ x₁ lo hi [] w := by
  obtain ⟨zs, ws, hs, hr, hf, rfl, ho⟩ := h
  refine ⟨zs, ws, hs, fun u hu => by_contra fun hn => ?_, hf, rfl,
    fun u hu hn => ho u ⟨hlo.trans hu.1, hu.2.trans hhi⟩ hn⟩
  obtain ⟨l, hl⟩ := hreg u ⟨(hr u hu).1.le, (hr u hu).2.le⟩ hn
  obtain ⟨wz, -, hitem⟩ := exists_of_forall₂_of_mem hf hu
  exact hl.not_isItemAt (fun m hm => absurd hm List.not_mem_nil) wz hitem

/-- The points of a regular level in a window are as many as the letters of its word. -/
theorem ncard_carrier_of_isStrandWord {l : List Bool} (h : T.IsStrandWord x₀ x₁ z l) :
    {q ∈ T.carrier | q.2.2 = z ∧ x₀ < q.1 ∧ q.1 < x₁}.ncard = l.length ∧
      {q ∈ T.carrier | q.2.2 = z ∧ x₀ < q.1 ∧ q.1 < x₁}.Finite := by
  classical
  obtain ⟨js, hm, hp, -, rfl⟩ := h
  have hset : {q ∈ T.carrier | q.2.2 = z ∧ x₀ < q.1 ∧ q.1 < x₁} =
      ↑(js.map Prod.fst).toFinset := by
    ext q
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map, carrier_eq_image_jets]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, hj, rfl⟩, hz, h0, h1⟩
      exact ⟨j, (hm j).2 ⟨hj, hz, h0, h1⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, ((hm j).1 hj).1, rfl⟩, ((hm j).1 hj).2⟩
  have hnd : (js.map Prod.fst).Nodup :=
    List.pairwise_map.2 (hp.imp fun {j j'} hlt (e : j.1 = j'.1) => hlt.ne (by rw [e]))
  rw [hset]
  refine ⟨?_, Finset.finite_toSet _⟩
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map, jetSigns,
    List.length_map]

open SkeinStructure.LoopExpansion

variable {k m : ℕ}

/-- In the band between `e₀` and `e₁` of the tangle `T` the columns at `X i` of half width `ρ` are
disjoint; the column `i` reads the word of `C` below `lo i`, the word at the top of `C` above
`hi i`, the intervals of heights following one another; the other points are regular for the
height, alone over their points of the plane and off the sides of the columns. -/
structure IsColumnBand (T : TangleB 0 k) (e₀ e₁ ρ : ℝ) (X lo hi : Fin m → ℝ) (C : Window) :
    Prop where
  /-- The columns have a width. -/
  width_pos : 0 < ρ
  /-- The band is in the box. -/
  band : 0 ≤ e₀ ∧ e₀ ≤ e₁ ∧ e₁ ≤ T.height
  /-- The columns are in the box. -/
  column_mem : ∀ i, 0 < X i - ρ ∧ X i + ρ < T.width
  /-- The columns are disjoint. -/
  disjoint : Pairwise fun i j => X i + ρ < X j - ρ ∨ X j + ρ < X i - ρ
  /-- The heights of a window are in the band. -/
  height_mem : ∀ i, e₀ < lo i ∧ lo i < hi i ∧ hi i < e₁
  /-- The windows follow one another upwards. -/
  stagger : ∀ i j, i < j → hi i < lo j
  /-- Off its heights a column is regular. -/
  column : ∀ i, ∀ z ∈ Icc e₀ e₁,
    (z ≤ lo i → T.IsLevelWord (X i - ρ) (X i + ρ) z C.bot) ∧
      (hi i ≤ z → T.IsLevelWord (X i - ρ) (X i + ρ) z C.top)
  /-- Off the columns the tangle is regular and has no double point. -/
  outside : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc e₀ e₁ → (∀ i, j.1.1 ∉ Ioo (X i - ρ) (X i + ρ)) →
    j.2.2.2 ≠ 0 ∧ (∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1) ∧
      ∀ i, j.1.1 ≠ X i - ρ ∧ j.1.1 ≠ X i + ρ

/-- The window with the strands `L` and `R` at the sides of the window `C`. -/
def Window.between (C : Window) (L R : List Bool) : Window :=
  { C with left := L, right := R }

/-- The slabs of a window without sides, with strands added at both sides, are those of the
window between these strands. -/
theorem Window.slabs_between {C : Window} (hl : C.left = []) (hr : C.right = []) (L R : List Bool)
    (s : Bool) :
    (C.slabs s).map (Slab.addLeft L ∘ Slab.addRight R) = (C.between L R).slabs s := by
  simp [Window.slabs, Window.between, Slab.addLeft, Slab.addRight, hl, hr]

namespace IsColumnBand

variable {T : TangleB 0 k} {e₀ e₁ ρ : ℝ} {X lo hi : Fin m → ℝ} {C : Window}

/-- Levels between the windows: the bottom of the band, the middles between consecutive windows,
and from then on the top of the band. -/
noncomputable def cut (_ : IsColumnBand T e₀ e₁ ρ X lo hi C) : ℕ → ℝ
  | 0 => e₀
  | n + 1 => if hn : n + 1 < m then (hi ⟨n, by omega⟩ + lo ⟨n + 1, hn⟩) / 2 else e₁

/-- The levels lie in the band, below their window and above the windows before it. -/
theorem cut_spec (h : IsColumnBand T e₀ e₁ ρ X lo hi C) (n : ℕ) :
    h.cut n ∈ Icc e₀ e₁ ∧ (∀ w : Fin m, n ≤ w → h.cut n < lo w) ∧
      ∀ w : Fin m, w.1 < n → hi w < h.cut n := by
  cases n with
  | zero =>
    exact ⟨⟨le_rfl, h.band.2.1⟩, fun w _ => (h.height_mem w).1, fun w hw => absurd hw (by simp)⟩
  | succ n =>
    rw [cut]
    split_ifs with hn
    · have hst := h.stagger ⟨n, by omega⟩ ⟨n + 1, hn⟩ (Fin.mk_lt_mk.2 n.lt_succ_self)
      obtain ⟨a₀, a₁, a₂⟩ := h.height_mem ⟨n, by omega⟩
      obtain ⟨b₀, b₁, b₂⟩ := h.height_mem ⟨n + 1, hn⟩
      refine ⟨⟨by linarith, by linarith⟩, fun w hw => ?_, fun w hw => ?_⟩
      · rcases eq_or_lt_of_le hw with e | e
        · obtain rfl : (⟨n + 1, hn⟩ : Fin m) = w := Fin.ext e
          linarith
        · have := h.stagger ⟨n + 1, hn⟩ w (Fin.lt_def.2 e)
          linarith
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hw) with e | e
        · rw [show w = (⟨n, by omega⟩ : Fin m) from Fin.ext e]
          linarith
        · have := h.stagger w ⟨n, by omega⟩ (Fin.lt_def.2 e)
          linarith
    · exact ⟨⟨h.band.2.1, le_rfl⟩, fun w hw => absurd (hw.trans_lt w.2) hn,
        fun w _ => (h.height_mem w).2.2⟩

/-- The levels round a window follow one another upwards. -/
theorem cut_le_cut_succ (h : IsColumnBand T e₀ e₁ ρ X lo hi C) (w : Fin m) :
    h.cut w ≤ h.cut (w + 1) :=
  ((h.cut_spec w).2.1 w le_rfl).le.trans
    ((h.height_mem w).2.1.le.trans ((h.cut_spec (w + 1)).2.2 w (Nat.lt_succ_self w)).le)

/-- Between the levels round a window the other windows are not met. -/
theorem notMem_heights (h : IsColumnBand T e₀ e₁ ρ X lo hi C) {w i : Fin m} (hne : i ≠ w) {z : ℝ}
    (hz : z ∈ Icc (h.cut w) (h.cut (w + 1))) : z ∉ Ioo (lo i) (hi i) := fun hi' => by
  rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e) : (i : ℕ) ≠ w) with e | e
  · linarith [(h.cut_spec w).2.2 i e, hz.1, hi'.2]
  · linarith [(h.cut_spec (w + 1)).2.1 i e, hz.2, hi'.1]

/-- No point of the band is over a side of a column. -/
theorem clear (h : IsColumnBand T e₀ e₁ ρ X lo hi C) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) (hz : j.1.2.2 ∈ Icc e₀ e₁) (i : Fin m) :
    j.1.1 ≠ X i - ρ ∧ j.1.1 ≠ X i + ρ := by
  by_cases hcol : ∃ i', j.1.1 ∈ Ioo (X i' - ρ) (X i' + ρ)
  · obtain ⟨i', h0, h1⟩ := hcol
    have := h.width_pos
    rcases eq_or_ne i i' with rfl | hne
    · exact ⟨h0.ne', h1.ne⟩
    · rcases h.disjoint hne with hd | hd <;> constructor <;> intro e <;> linarith
  · push Not at hcol
    exact (h.outside j hj hz hcol).2.2 i

/-- An end of a strip: a side of the box or of a column. -/
def IsEnd (_ : IsColumnBand T e₀ e₁ ρ X lo hi C) (u : ℝ) : Prop :=
  u = 0 ∨ u = T.width ∨ ∃ i, u = X i - ρ ∨ u = X i + ρ

/-- A level of a strip is regular when the columns in the strip are off their heights, in a band
whose points are regular for the height. -/
theorem exists_strip (h : IsColumnBand T e₀ e₁ ρ X lo hi C)
    (hnd : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc e₀ e₁ → j.2.2.2 ≠ 0) {z u v : ℝ} (hz : z ∈ Icc e₀ e₁)
    (hu : h.IsEnd u) (hv : h.IsEnd v)
    (hoff : ∀ i, u < X i + ρ → X i - ρ < v → z ∉ Ioo (lo i) (hi i)) :
    ∃ l, T.IsLevelWord u v z l := by
  have hfin : {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite :=
    T.finite_jets_height_eq_of_nondegenerate fun κ t ht hzt h0 =>
      absurd h0 (hnd _ (T.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩) (show _ ∈ Icc e₀ e₁ from hzt ▸ hz))
  have hend : ∀ {e : ℝ}, h.IsEnd e → ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ e := by
    rintro e (rfl | rfl | ⟨i, rfl | rfl⟩) j hj hjz
    · exact (T.fst_mem_Ioo_of_mem_jets hj).1.ne'
    · exact (T.fst_mem_Ioo_of_mem_jets hj).2.ne
    · exact (h.clear hj (hjz ▸ hz) i).1
    · exact (h.clear hj (hjz ▸ hz) i).2
  obtain ⟨l, hl⟩ := T.exists_isStrandWord_of_alone (x₀ := u) (x₁ := v) hfin fun j hj => by
    obtain ⟨hj, hjz, hju, hjv⟩ := hj
    refine ⟨hnd j hj (hjz ▸ hz), fun j' hj' hp => ?_⟩
    by_cases hcol : ∃ i, j.1.1 ∈ Ioo (X i - ρ) (X i + ρ)
    · obtain ⟨i, h0, h1⟩ := hcol
      have hzi := hoff i (hju.trans h1) (h0.trans hjv)
      obtain ⟨l, hl⟩ : ∃ l, T.IsLevelWord (X i - ρ) (X i + ρ) z l := by
        rcases le_or_gt z (lo i) with hle | hlt
        · exact ⟨_, (h.column i z hz).1 hle⟩
        · exact ⟨_, (h.column i z hz).2 (not_lt.1 fun hlt' => hzi ⟨hlt, hlt'⟩)⟩
      exact (hl.2.eq_of_proj_eq hj hj' hp.symm ⟨h0, h1⟩ hjz).symm
    · push Not at hcol
      exact (h.outside j hj (hjz ▸ hz) hcol).2.1 j' hj' hp
  exact ⟨l, fun j hj hjz => ⟨hend hu j hj hjz, hend hv j hj hjz⟩, hl⟩

/-- A strip whose columns are off their heights over an interval keeps one word there. -/
theorem exists_strip_word (h : IsColumnBand T e₀ e₁ ρ X lo hi C)
    (hnd : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc e₀ e₁ → j.2.2.2 ≠ 0) {z₀ z₁ u v : ℝ} (h01 : z₀ ≤ z₁)
    (hz₀ : e₀ ≤ z₀) (hz₁ : z₁ ≤ e₁) (hu : h.IsEnd u) (hv : h.IsEnd v)
    (hoff : ∀ i, u < X i + ρ → X i - ρ < v → ∀ z ∈ Icc z₀ z₁, z ∉ Ioo (lo i) (hi i)) :
    ∃ l, ∀ z ∈ Icc z₀ z₁, T.IsLevelWord u v z l :=
  IsWordIn.exists_levelWord h01 (h.band.1.trans hz₀) (hz₁.trans h.band.2.2)
    ⟨[], [], List.Pairwise.nil, fun _ hz => absurd hz List.not_mem_nil, List.Forall₂.nil, rfl,
      fun z hz _ => ⟨h.exists_strip hnd ⟨hz₀.trans hz.1, hz.2.trans hz₁⟩ hu hv
        fun i h0 h1 => hoff i h0 h1 z hz, fun _ hm => absurd hm List.not_mem_nil⟩⟩

/-- All points of the band are regular for the height when the columns read windows. -/
theorem snd_ne_zero (h : IsColumnBand T e₀ e₁ ρ X lo hi C) {s : Fin m → Bool}
    (hword : ∀ i, T.IsWordIn (X i - ρ) (X i + ρ) e₀ e₁ [] (C.slabs (s i))) :
    ∀ j ∈ T.jets, j.1.2.2 ∈ Icc e₀ e₁ → j.2.2.2 ≠ 0 := fun j hj hz => by
  by_cases hcol : ∃ i, j.1.1 ∈ Ioo (X i - ρ) (X i + ρ)
  · obtain ⟨i, h0, h1⟩ := hcol
    rcases (hword i).isLevelWord_or_isLayerAt hz with ⟨l, -, js, hm, -, hne, -⟩ | ⟨s', hs', -, hl⟩
    · exact hne j ((hm j).2 ⟨hj, rfl, h0, h1⟩)
    · simp only [Window.slabs, List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl <;> exact snd_ne_zero_of_box hl hj rfl h0 h1
  · push Not at hcol
    exact (h.outside j hj hz hcol).1

/-- The strands left of the column `i` are equally many at the levels round a window. -/
theorem length_left_step (h : IsColumnBand T e₀ e₁ ρ X lo hi C)
    (hnd : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc e₀ e₁ → j.2.2.2 ≠ 0) (w i : Fin m) {l l' : List Bool}
    (hl : T.IsLevelWord 0 (X i - ρ) (h.cut w) l)
    (hl' : T.IsLevelWord 0 (X i - ρ) (h.cut (w + 1)) l') : l.length = l'.length := by
  have hle := h.cut_le_cut_succ w
  have hρ := h.width_pos
  obtain ⟨hc, hlo, -⟩ := h.cut_spec w
  obtain ⟨hc', -, hhi⟩ := h.cut_spec (w + 1)
  have base : ∀ {u v : ℝ}, h.IsEnd u → h.IsEnd v → (u < X w + ρ → X w - ρ < v → False) →
      ∃ l, ∀ z ∈ Icc (h.cut w) (h.cut (w + 1)), T.IsLevelWord u v z l := fun hu hv hn =>
    h.exists_strip_word hnd hle hc.1 hc'.2 hu hv fun i' h0 h1 z hz =>
      h.notMem_heights (by rintro rfl; exact hn h0 h1) hz
  by_cases hsplit : X w + ρ < X i - ρ
  · obtain ⟨A, hA⟩ := base (v := X w - ρ) (Or.inl rfl) (Or.inr (Or.inr ⟨w, Or.inl rfl⟩))
      fun _ h1 => lt_irrefl _ h1
    obtain ⟨B, hB⟩ := base (u := X w + ρ) (v := X i - ρ) (Or.inr (Or.inr ⟨w, Or.inr rfl⟩))
      (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)) fun h0 _ => lt_irrefl _ h0
    have hw0 : X w - ρ < X w + ρ := by linarith
    have e : ∀ {z l C'}, T.IsLevelWord 0 (X i - ρ) z l →
        z ∈ Icc (h.cut w) (h.cut (w + 1)) → T.IsLevelWord (X w - ρ) (X w + ρ) z C' →
        l = A ++ C' ++ B := fun {z l C'} hl hz hC =>
      hl.unique (((hA z hz).append hC (h.column_mem w).1 hw0).append (hB z hz)
        ((h.column_mem w).1.trans hw0) hsplit)
    rw [e hl ⟨le_rfl, hle⟩ ((h.column w _ hc).1 (hlo w le_rfl).le),
      e hl' ⟨hle, le_rfl⟩ ((h.column w _ hc').2 (hhi w (Nat.lt_succ_self w)).le)]
    simp [Window.bot, Window.top]
  · obtain ⟨A, hA⟩ := base (v := X i - ρ) (Or.inl rfl) (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
      fun _ h1 => by
        rcases eq_or_ne w i with rfl | hne
        · exact lt_irrefl _ h1
        · rcases h.disjoint hne with hd | hd
          · exact hsplit hd
          · linarith
    rw [hl.unique (hA _ ⟨le_rfl, hle⟩), hl'.unique (hA _ ⟨hle, le_rfl⟩)]

/-- The strands left of a column are equally many at all levels between windows. -/
theorem length_left_eq (h : IsColumnBand T e₀ e₁ ρ X lo hi C)
    (hnd : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc e₀ e₁ → j.2.2.2 ≠ 0) (i : Fin m) {n n' : ℕ} (hn : n ≤ m)
    (hn' : n' ≤ m) {l l' : List Bool} (hl : T.IsLevelWord 0 (X i - ρ) (h.cut n) l)
    (hl' : T.IsLevelWord 0 (X i - ρ) (h.cut n') l') : l.length = l'.length := by
  suffices key : ∀ n, n ≤ m → ∀ l₀ l₁, T.IsLevelWord 0 (X i - ρ) (h.cut 0) l₀ →
      T.IsLevelWord 0 (X i - ρ) (h.cut n) l₁ → l₀.length = l₁.length by
    obtain ⟨l₀, h₀⟩ := h.exists_strip hnd (h.cut_spec 0).1 (Or.inl rfl)
      (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)) fun i' _ _ hi' =>
        lt_irrefl _ (((h.cut_spec 0).2.1 i' (Nat.zero_le _)).trans hi'.1)
    rw [← key n hn l₀ l h₀ hl, ← key n' hn' l₀ l' h₀ hl']
  intro n
  induction n with
  | zero => exact fun _ l₀ l₁ h₀ h₁ => by rw [h₀.unique h₁]
  | succ n ih =>
    intro hn l₀ l₁ h₀ h₁
    obtain ⟨l₂, h₂⟩ := h.exists_strip hnd (h.cut_spec n).1 (Or.inl rfl)
      (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)) fun i' _ _ hi' => by
        rcases Nat.lt_or_ge i'.1 n with e | e
        · exact lt_asymm ((h.cut_spec n).2.2 i' e) hi'.2
        · exact lt_asymm ((h.cut_spec n).2.1 i' e) hi'.1
    exact (ih (n.le_succ.trans hn) l₀ l₂ h₀ h₂).trans (h.length_left_step hnd ⟨n, hn⟩ i h₂ h₁)

/-- **The place of a strand below a window.** -/
theorem isPointAt (h : IsColumnBand T e₀ e₁ ρ X lo hi C) (hl : C.left = []) (hr : C.right = [])
    {i : Fin m} {z : ℝ} (hz : z ∈ Icc e₀ e₁) (hzlo : z ≤ lo i) {L : List Bool}
    (hL : T.IsLevelWord 0 (X i - ρ) z L) {core : Fin 3 → Fin k}
    {p : Fin 3 → ℝ × ℝ × ℝ} (hmono : StrictMono fun j => (p j).1)
    (hp : ∀ j, p j ∈ range (T.circle (core j)) ∧ (p j).2.2 = z ∧
      (p j).1 ∈ Ioo (X i - ρ) (X i + ρ)) (j : Fin 3) :
    Kontsevich.Plat.IsPointAt T z (core j) (L.length + j) := by
  classical
  refine ⟨p j, (hp j).1, (hp j).2.1, ?_⟩
  have hcar : ∀ j, p j ∈ T.carrier := fun j => by
    obtain ⟨t, ht⟩ := (hp j).1
    exact Or.inr (mem_iUnion.2 ⟨core j, t, ht⟩)
  have hcol := (h.column i z hz).1 hzlo
  have h3 : C.bot.length = 3 := by simp [Window.bot, hl, hr]
  obtain ⟨hn, hfin⟩ := ncard_carrier_of_isStrandWord hcol.2
  set K := {q ∈ T.carrier | q.2.2 = z ∧ X i - ρ < q.1 ∧ q.1 < X i + ρ}
  have hinj : Function.Injective p := fun a b e => hmono.injective (congrArg Prod.fst e)
  have hK : range p = K := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ hfin
    · rintro _ ⟨j, rfl⟩
      exact ⟨hcar j, (hp j).2.1, (hp j).2.2⟩
    · rw [hn, h3, Set.ncard_range_of_injective hinj, Nat.card_fin]
  obtain ⟨hnL, hfinL⟩ := ncard_carrier_of_isStrandWord hL.2
  have hset : {q ∈ T.carrier | q.2.2 = z ∧ q.1 < (p j).1} =
      {q ∈ T.carrier | q.2.2 = z ∧ 0 < q.1 ∧ q.1 < X i - ρ} ∪ p '' Iio j := by
    ext q
    constructor
    · rintro ⟨hq, hqz, hqx⟩
      rcases lt_trichotomy q.1 (X i - ρ) with hlt | heq | hgt
      · refine Or.inl ⟨hq, hqz, ?_, hlt⟩
        rw [carrier_eq_image_jets] at hq
        obtain ⟨jq, hjq, rfl⟩ := hq
        exact (T.fst_mem_Ioo_of_mem_jets hjq).1
      · rw [carrier_eq_image_jets] at hq
        obtain ⟨jq, hjq, rfl⟩ := hq
        exact absurd heq (h.clear hjq (hqz ▸ hz) i).1
      · obtain ⟨j', rfl⟩ : q ∈ range p := hK ▸ ⟨hq, hqz, hgt, hqx.trans (hp j).2.2.2⟩
        exact Or.inr ⟨j', hmono.lt_iff_lt.1 hqx, rfl⟩
    · rintro (⟨hq, hqz, -, hqx⟩ | ⟨j', hj', rfl⟩)
      · exact ⟨hq, hqz, hqx.trans (hp j).2.2.1⟩
      · exact ⟨hcar j', (hp j').2.1, hmono hj'⟩
  have hdis : Disjoint {q ∈ T.carrier | q.2.2 = z ∧ 0 < q.1 ∧ q.1 < X i - ρ} (p '' Iio j) := by
    refine Set.disjoint_left.2 ?_
    rintro _ hq ⟨j', -, rfl⟩
    exact lt_asymm hq.2.2.2 (hp j').2.2.1
  rw [hset, Set.ncard_union_eq hdis hfinL (Set.toFinite _), hnL,
    Set.ncard_image_of_injective _ hinj, ← Finset.coe_Iio, Set.ncard_coe_finset, Fin.card_Iio]

variable {β : Type*} {T : β → TangleB 0 k} {b₀ : β}

/-- **The word of a band of windows.**  Tangles with the shadow of `T b₀`, whose columns read the
window `C` in the states `s b`, read in the band the windows one above the other, each with the
strands at its sides.  Below each window is a level of `T b₀` with its word, cut off with the
windows before it, at which the strands of the window are at the places after those on its left;
different windows use different places. -/
theorem exists_windows (h : IsColumnBand (T b₀) e₀ e₁ ρ X lo hi C) (hl : C.left = [])
    (hr : C.right = []) (hwidth : ∀ b, (T b).width = (T b₀).width)
    (hheight : ∀ b, (T b).height = (T b₀).height)
    (hproj : ∀ b c t, proj ((T b).circle c t) = proj ((T b₀).circle c t))
    (s : β → Fin m → Bool)
    (hword : ∀ b i, (T b).IsWordIn (X i - ρ) (X i + ρ) e₀ e₁ [] (C.slabs (s b i)))
    (core : Fin m → Fin 3 → Fin k)
    (hpts : ∀ i, ∀ z ∈ Icc e₀ (lo i), ∃ p : Fin 3 → ℝ × ℝ × ℝ, StrictMono (fun j => (p j).1) ∧
      ∀ j, p j ∈ range ((T b₀).circle (core i j)) ∧ (p j).2.2 = z ∧
        (p j).1 ∈ Ioo (X i - ρ) (X i + ρ)) :
    ∃ W : Fin m → Window,
      (∀ i, (W i).inner = C.inner ∧ (W i).first = C.first ∧ (W i).second = C.second ∧
        (W i).third = C.third) ∧
      (Pairwise fun i j => (W i).left.length + 3 ≤ (W j).left.length ∨
        (W j).left.length + 3 ≤ (W i).left.length) ∧
      (∀ b, (T b).IsWordIn 0 (T b₀).width e₀ e₁ []
        (List.ofFn fun i => (W i).slabs (s b i)).flatten) ∧
      ∀ i, ∃ ζ ∈ Icc e₀ e₁, (T b₀).IsLevelWord 0 (T b₀).width ζ (W i).bot ∧
        (T b₀).IsWordIn 0 (T b₀).width e₀ ζ []
          ((List.ofFn fun j => (W j).slabs (s b₀ j)).take i).flatten ∧
        ∀ j : Fin 3, Kontsevich.Plat.IsPointAt (T b₀) ζ (core i j) ((W i).left.length + j) := by
  have hnd := h.snd_ne_zero (hword b₀)
  have hρ := h.width_pos
  have hEnd : ∀ i, h.IsEnd (X i - ρ) ∧ h.IsEnd (X i + ρ) := fun i =>
    ⟨Or.inr (Or.inr ⟨i, Or.inl rfl⟩), Or.inr (Or.inr ⟨i, Or.inr rfl⟩)⟩
  have hIn : ∀ w : Fin m, Icc (h.cut w) (h.cut (w + 1)) ⊆ Icc e₀ e₁ := fun w z hz =>
    ⟨(h.cut_spec w).1.1.trans hz.1, hz.2.trans (h.cut_spec (w + 1)).1.2⟩
  -- the strands at the sides of a window
  have hL : ∀ w : Fin m, ∃ l, ∀ z ∈ Icc (h.cut w) (h.cut (w + 1)),
      (T b₀).IsLevelWord 0 (X w - ρ) z l := fun w =>
    h.exists_strip_word hnd (h.cut_le_cut_succ w) (h.cut_spec w).1.1 (h.cut_spec (w + 1)).1.2
      (Or.inl rfl) (hEnd w).1 fun i _ h1 z hz =>
        h.notMem_heights (fun e => lt_irrefl _ (by rwa [e] at h1)) hz
  have hR : ∀ w : Fin m, ∃ l, ∀ z ∈ Icc (h.cut w) (h.cut (w + 1)),
      (T b₀).IsLevelWord (X w + ρ) (T b₀).width z l := fun w =>
    h.exists_strip_word hnd (h.cut_le_cut_succ w) (h.cut_spec w).1.1 (h.cut_spec (w + 1)).1.2
      (hEnd w).2 (Or.inr (Or.inl rfl)) fun i h0 _ z hz =>
        h.notMem_heights (fun e => lt_irrefl _ (by rwa [e] at h0)) hz
  choose L hL using hL
  choose R hR using hR
  let W : Fin m → Window := fun w => C.between (L w) (R w)
  -- one window
  have hstep : ∀ b (w : Fin m), (T b).IsWordIn 0 (T b₀).width (h.cut w) (h.cut (w + 1)) []
      ((W w).slabs (s b w)) := by
    intro b w
    obtain ⟨hc, hlo, -⟩ := h.cut_spec w
    obtain ⟨hc', -, hhi⟩ := h.cut_spec (w + 1)
    have hw : (T b).IsWordIn (X w - ρ) (X w + ρ) (h.cut w) (h.cut (w + 1)) []
        (C.slabs (s b w)) := by
      refine isWordIn_restrict (hword b w) hc.1 hc'.2 fun z hz hn => ?_
      rcases le_or_gt z (lo w) with hle | hlt
      · exact ⟨_, isLevelWord_of_proj_eq (hproj b) ((h.column w z hz).1 hle)⟩
      · refine ⟨_, isLevelWord_of_proj_eq (hproj b)
          ((h.column w z hz).2 (not_lt.1 fun hlt' => hn ⟨?_, ?_⟩))⟩
        · exact (hlo w le_rfl).trans hlt
        · exact hlt'.trans (hhi w (Nat.lt_succ_self w))
    have := hw.frame (L := L w) (R := R w) (M := []) (h.column_mem w).1 (by linarith)
      (by rw [hwidth b]; exact (h.column_mem w).2) (h.cut_le_cut_succ w)
      (h.band.1.trans hc.1) (by rw [hheight b]; exact hc'.2.trans h.band.2.2)
      (fun z hz => ⟨isLevelWord_of_proj_eq (hproj b) (hL w z hz), by
        rw [hwidth b]; exact isLevelWord_of_proj_eq (hproj b) (hR w z hz)⟩)
      fun m hm => absurd hm List.not_mem_nil
    rwa [hwidth b, Window.slabs_between hl hr] at this
  -- the windows before a level
  have hfull : ∀ b, ∀ lo' hi', e₀ ≤ lo' → hi' ≤ e₁ →
      (∀ z ∈ Icc lo' hi', ∀ i, z ∉ Ioo (lo i) (hi i)) →
      (T b).IsWordIn 0 (T b₀).width lo' hi' [] [] := by
    intro b lo' hi' hlo' hhi' hoff
    refine ⟨[], [], List.Pairwise.nil, fun _ hz => absurd hz List.not_mem_nil, List.Forall₂.nil,
      rfl, fun z hz _ => ⟨?_, fun _ hm => absurd hm List.not_mem_nil⟩⟩
    obtain ⟨l, hl'⟩ := h.exists_strip hnd (z := z) ⟨hlo'.trans hz.1, hz.2.trans hhi'⟩
      (Or.inl rfl) (Or.inr (Or.inl rfl)) fun i _ _ => hoff z hz i
    exact ⟨l, isLevelWord_of_proj_eq (hproj b) hl'⟩
  have hprefix : ∀ b (n : ℕ), n ≤ m → (T b).IsWordIn 0 (T b₀).width e₀ (h.cut n) []
      ((List.ofFn fun i => (W i).slabs (s b i)).take n).flatten := by
    intro b n
    induction n with
    | zero =>
      intro _
      exact hfull b e₀ e₀ le_rfl h.band.2.1 fun z hz i hi' =>
        (h.height_mem i).1.not_ge (hi'.1.le.trans hz.2)
    | succ n ih =>
      intro hn
      have := (ih (n.le_succ.trans hn)).append (h.cut_spec n).1.1
        (h.cut_le_cut_succ ⟨n, hn⟩) (hstep b ⟨n, hn⟩)
      rwa [List.take_succ_eq_append_getElem (by simpa using hn), List.getElem_ofFn,
        List.flatten_append, List.flatten_singleton]
  refine ⟨W, fun i => ⟨rfl, rfl, rfl, rfl⟩, fun i j hij => ?_, fun b => ?_, fun i => ?_⟩
  · -- different places
    have key : ∀ i j : Fin m, X i + ρ < X j - ρ → (L i).length + 3 ≤ (L j).length := by
      intro i j hlt
      have hz : h.cut i ∈ Icc (h.cut i) (h.cut (i + 1)) := ⟨le_rfl, h.cut_le_cut_succ i⟩
      have hoff : ∀ i' : Fin m, h.cut i ∉ Ioo (lo i') (hi i') := fun i' hi' => by
        rcases Nat.lt_or_ge i'.1 i with e | e
        · exact lt_asymm ((h.cut_spec i).2.2 i' e) hi'.2
        · exact lt_asymm ((h.cut_spec i).2.1 i' e) hi'.1
      obtain ⟨B, hB⟩ := h.exists_strip hnd (hIn i hz) (hEnd i).2 (hEnd j).1
        fun i' _ _ => hoff i'
      have h0 : X i - ρ < X i + ρ := by linarith
      have hAll := ((hL i _ hz).append ((h.column i _ (hIn i hz)).1
        ((h.cut_spec i).2.1 i le_rfl).le) (h.column_mem i).1 h0).append hB
        ((h.column_mem i).1.trans h0) hlt
      have := h.length_left_eq hnd j i.2.le j.2.le hAll
        (hL j _ ⟨le_rfl, h.cut_le_cut_succ j⟩)
      simp [Window.bot, hl, hr] at this
      omega
    rcases h.disjoint hij with hd | hd
    · exact Or.inl (key i j hd)
    · exact Or.inr (key j i hd)
  · have := (hprefix b m le_rfl).append (h.cut_spec m).1.1 (h.cut_spec m).1.2
      (hfull b (h.cut m) e₁ (h.cut_spec m).1.1 le_rfl fun z hz i hi' =>
        lt_irrefl _ (((h.cut_spec m).2.2 i i.2).trans_le (hz.1.trans hi'.2.le)))
    rwa [List.take_of_length_le (by simp), List.append_nil] at this
  · have hz : h.cut i ∈ Icc (h.cut i) (h.cut (i + 1)) := ⟨le_rfl, h.cut_le_cut_succ i⟩
    have hlt := (h.cut_spec i).2.1 i le_rfl
    refine ⟨h.cut i, hIn i hz, ?_, hprefix b₀ i i.2.le, fun j => ?_⟩
    · have h0 : X i - ρ < X i + ρ := by linarith
      have := ((hL i _ hz).append ((h.column i _ (hIn i hz)).1 hlt.le) (h.column_mem i).1
        h0).append (hR i _ hz) ((h.column_mem i).1.trans h0) (h.column_mem i).2
      simpa [W, Window.between, Window.bot, hl, hr] using this
    · obtain ⟨p, hmono, hp⟩ := hpts i _ ⟨(hIn i hz).1, hlt.le⟩
      exact h.isPointAt hl hr (hIn i hz) hlt.le (hL i _ hz) hmono hp j

end IsColumnBand

end SkeinStructure.NullType
