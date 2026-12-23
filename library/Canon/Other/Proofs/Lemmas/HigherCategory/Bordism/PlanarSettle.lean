import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarCut

/-!
# Settling the directions of planar grids

The intervals of a planar grid outside the planar pair are moved linearly to fixed ones: those of
a banded direction into their band, by the quarter of standard intervals, and all others to
standard intervals. Where the planar pair carries a profile it is kept, and it can then be
replaced by any other cut.

## Main definitions

* `Canon.Bordism.IntervalFamily.bandTarget`: the fixed intervals in the bands of a family.
* `Canon.Bordism.PlanarGrid.settle`: the stages of the settling.
* `Canon.Bordism.PlanarGrid.withCut`: a planar grid with its planar pair replaced.
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {k l : ℕ} {c d : SimplexCategory}

namespace IntervalFamily

variable (I : IntervalFamily k l)

open Classical in
/-- Where the band of an interval begins: `0` for the lower band, `3 / 4` for the upper one. -/
noncomputable def bandOffset (p : Fin (k + 1)) : ℝ :=
  if ∀ s, I.hi p s ≤ 1 / 4 then 0 else 3 / 4

theorem monotone_bandOffset : Monotone I.bandOffset := fun p p' h ↦ by
  unfold bandOffset
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · norm_num
  · exact absurd (fun s ↦ (I.monotone_hi s h).trans (h₂ s)) h₁
  · exact le_rfl

/-- The quarter of a standard interval in the band of each interval. -/
noncomputable def bandTarget : IntervalFamily k l where
  lo p s := I.bandOffset p + (standard k l).lo p s / 4
  hi p s := I.bandOffset p + (standard k l).hi p s / 4
  continuous_lo p := continuous_const.add (((standard k l).continuous_lo p).div_const 4)
  continuous_hi p := continuous_const.add (((standard k l).continuous_hi p).div_const 4)
  lo_lt_hi p s := by linarith [(standard k l).lo_lt_hi p s]
  monotone_lo s p p' h := add_le_add (I.monotone_bandOffset h)
    (div_le_div_of_nonneg_right ((standard k l).monotone_lo s h) (by norm_num))
  monotone_hi s p p' h := add_le_add (I.monotone_bandOffset h)
    (div_le_div_of_nonneg_right ((standard k l).monotone_hi s h) (by norm_num))

theorem standard_mem_unitInterval (k l : ℕ) (p : Fin (k + 1)) (s : TopologicalSimplex l) :
    0 ≤ (standard k l).lo p s ∧ (standard k l).hi p s ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), (div_le_one (by positivity)).2 ?_⟩
  exact_mod_cast (by omega : 2 * (p : ℕ) + 1 ≤ 2 * k + 1)

variable {I}

/-- Moving a banded family towards its fixed intervals keeps each in its band. -/
theorem combine_bandTarget (hb : ∀ p s, I.hi p s ≤ 1 / 4 ∨ 3 / 4 ≤ I.lo p s)
    (hq : ∀ p s s', I.hi p s ≤ 1 / 4 → I.hi p s' ≤ 1 / 4)
    (u : C(TopologicalSimplex l, unitInterval)) (p : Fin (k + 1)) (s : TopologicalSimplex l) :
    ((I.combine I.bandTarget u).hi p s ≤ 1 / 4 ↔ I.hi p s ≤ 1 / 4) ∧
      (3 / 4 ≤ (I.combine I.bandTarget u).lo p s ↔ 3 / 4 ≤ I.lo p s) := by
  obtain ⟨h₀, h₁⟩ := standard_mem_unitInterval k l p s
  obtain ⟨u₀, u₁⟩ := (u s).2
  have hlt := I.lo_lt_hi p s
  have hlt' := (I.combine I.bandTarget u).lo_lt_hi p s
  rcases hb p s with h | h
  · have ho : I.bandOffset p = 0 := if_pos fun s' ↦ hq p s s' h
    have hn : (I.combine I.bandTarget u).hi p s ≤ 1 / 4 := by
      simp only [combine, bandTarget, ho]
      nlinarith
    exact ⟨iff_of_true hn h, iff_of_false (by linarith) (by linarith)⟩
  · have ho : I.bandOffset p = 3 / 4 := if_neg fun h' ↦ by linarith [h' s]
    have hn : 3 / 4 ≤ (I.combine I.bandTarget u).lo p s := by
      simp only [combine, bandTarget, ho]
      nlinarith
    exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true hn h⟩

end IntervalFamily

variable {j r : ℕ} {k : Fin (r + 2 + j) → ℕ}

theorem meetsBands_succ_iff {m : ℕ} (hm : m < r + 2 + j) {I : IntervalGrid k l} :
    MeetsBands (m + 1) I ↔ MeetsBands m I ∧ ∀ s,
      (I ⟨m, hm⟩).hi 0 s ≤ 1 / 4 ∧ 3 / 4 ≤ (I ⟨m, hm⟩).lo (Fin.last _) s := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ h i (hi.trans m.lt_succ_self), h ⟨m, hm⟩ m.lt_succ_self⟩,
    fun h i hi ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
  · exact h.1 i hlt
  · obtain rfl : i = ⟨m, hm⟩ := Fin.ext heq
    exact h.2

/-- Restricting the parameter does not change which directions meet both bands. -/
theorem meetsBands_reindex_iff {I : IntervalGrid k d.len} (hI : IsBanded I) {m : ℕ} (hm : m ≤ j)
    (f : c ⟶ d) : MeetsBands m (I.reindex (fun _ ↦ OrderHom.id) f) ↔ MeetsBands m I :=
  ⟨MeetsBands.of_reindex hI hm, fun h i hi _ ↦ h i hi _⟩

namespace IntervalGrid

open Classical in
/-- The fixed intervals to which a grid is settled. -/
noncomputable def settleTarget (I : IntervalGrid k l) : IntervalGrid k l :=
  fun i ↦ if (i : ℕ) < j ∧ MeetsBands i I then (I i).bandTarget
    else IntervalFamily.standard (k i) l

open Classical in
/-- A grid at the stage `u` of settling it, with a planar pair that carries a profile kept. -/
noncomputable def settle (I : IntervalGrid k l) (u : C(TopologicalSimplex l, unitInterval)) :
    IntervalGrid k l :=
  fun i ↦ if MeetsBothBands I ∧ (i = planarFst j r ∨ i = planarSnd j r) then I i
    else (I i).combine (I.settleTarget i) u

variable {I : IntervalGrid k l} (u : C(TopologicalSimplex l, unitInterval))

theorem settle_of_lt {i : Fin (r + 2 + j)} (hi : (i : ℕ) < j) (hm : MeetsBands i I) :
    I.settle u i = (I i).combine (I i).bandTarget u := by
  rw [settle, if_neg, settleTarget, if_pos ⟨hi, hm⟩]
  rintro ⟨-, rfl | rfl⟩ <;> simp [planarFst, planarSnd] at hi

theorem settle_planar (h : MeetsBothBands I) :
    I.settle u (planarFst j r) = I (planarFst j r) ∧
      I.settle u (planarSnd j r) = I (planarSnd j r) :=
  ⟨if_pos ⟨h, .inl rfl⟩, if_pos ⟨h, .inr rfl⟩⟩

theorem meetsBands_settle (hI : IsBanded I) :
    ∀ {m : ℕ}, m ≤ j → (MeetsBands m (I.settle u) ↔ MeetsBands m I)
  | 0, _ => iff_of_true (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | m + 1, hm => by
    have hlt : m < r + 2 + j := by omega
    rw [meetsBands_succ_iff hlt, meetsBands_succ_iff hlt,
      meetsBands_settle hI (Nat.le_of_succ_le hm)]
    refine and_congr_right fun h ↦ forall_congr' fun s ↦ ?_
    have hi : ((⟨m, hlt⟩ : Fin (r + 2 + j)) : ℕ) < j := hm
    have hb := hI ⟨m, hlt⟩ hi h
    rw [settle_of_lt u hi h]
    exact and_congr (IntervalFamily.combine_bandTarget hb
        (fun p s s' h' ↦ hI.le_quarter hi h p h' s') u 0 s).1
      (IntervalFamily.combine_bandTarget hb
        (fun p s s' h' ↦ hI.le_quarter hi h p h' s') u (Fin.last _) s).2

theorem isBanded_settle (hI : IsBanded I) : IsBanded (I.settle u) := fun i hi hm p s ↦ by
  have h := (meetsBands_settle u hI hi.le).1 hm
  rw [settle_of_lt u hi h]
  have := IntervalFamily.combine_bandTarget (hI i hi h)
    (fun p _ s' h' ↦ hI.le_quarter hi h p h' s') u p s
  exact (hI i hi h p s).imp this.1.2 this.2.2

theorem settle_of_eq_zero (h : ∀ s, u s = 0) : I.settle u = I := by
  funext i
  unfold settle
  split_ifs
  · rfl
  · ext p s <;> simp [IntervalFamily.combine, h s]

theorem settleTarget_reindex {I : IntervalGrid k d.len} (hI : IsBanded I) (f : c ⟶ d)
    (i : Fin (r + 2 + j)) :
    (I.settleTarget i).reindex OrderHom.id f =
      (I.reindex (fun _ ↦ OrderHom.id) f).settleTarget i := by
  unfold settleTarget
  by_cases hi : (i : ℕ) < j ∧ MeetsBands i I
  · rw [if_pos hi, if_pos ⟨hi.1, (meetsBands_reindex_iff hI hi.1.le f).2 hi.2⟩]
    have e : ∀ p, ((I.reindex (fun _ ↦ OrderHom.id) f) i).bandOffset p = (I i).bandOffset p :=
      fun p ↦ by
      by_cases hp : ∀ s, (I i).hi p s ≤ 1 / 4
      · exact (if_pos fun s ↦ hp (TopologicalSimplex.map f s)).trans (if_pos hp).symm
      · refine (if_neg fun h ↦ hp fun s ↦ ?_).trans (if_neg hp).symm
        exact hI.le_quarter hi.1 hi.2 p (h (Classical.arbitrary _)) s
    ext p s <;>
      simp only [IntervalFamily.bandTarget, e] <;> rfl
  · rw [if_neg hi, if_neg fun h ↦ hi ⟨h.1, (meetsBands_reindex_iff hI h.1.le f).1 h.2⟩]
    rfl

theorem settle_reindex {I : IntervalGrid k d.len} (hI : IsBanded I)
    (u : C(TopologicalSimplex d.len, unitInterval)) (f : c ⟶ d) :
    (I.settle u).reindex (fun _ ↦ OrderHom.id) f =
      (I.reindex (fun _ ↦ OrderHom.id) f).settle (u.comp (TopologicalSimplex.map f)) := by
  funext i
  show (I.settle u i).reindex _ f = _
  unfold settle
  by_cases h : MeetsBothBands I ∧ (i = planarFst j r ∨ i = planarSnd j r)
  · rw [if_pos h, if_pos ⟨(meetsBands_reindex_iff hI le_rfl f).2 h.1, h.2⟩]
    rfl
  · rw [if_neg h, if_neg fun h' ↦ h ⟨(meetsBands_reindex_iff hI le_rfl f).1 h'.1, h'.2⟩,
      ← settleTarget_reindex hI f i]
    rfl

/-- A settled grid is constant in the parameter outside a kept planar pair. -/
theorem settle_one_reindex {I : IntervalGrid k d.len} (f : d ⟶ d) {i : Fin (r + 2 + j)}
    (hi : ¬ (MeetsBothBands I ∧ (i = planarFst j r ∨ i = planarSnd j r))) :
    (I.settle (.const _ 1) i).reindex OrderHom.id f = I.settle (.const _ 1) i := by
  have e : I.settle (.const _ 1) i = I.settleTarget i := by
    rw [settle, if_neg hi]
    ext p s <;> simp [IntervalFamily.combine]
  rw [e]
  unfold settleTarget
  split_ifs <;> rfl

open Classical in
/-- A grid with the planar pair replaced where it carries a profile. -/
noncomputable def cutGrid (I : IntervalGrid k l)
    (F : MeetsBothBands I → PlanarCut (k (planarFst j r)) (k (planarSnd j r)) l) :
    IntervalGrid k l :=
  fun i ↦ if h : MeetsBothBands I then
    Function.update (Function.update I (planarFst j r) (F h).fst) (planarSnd j r) (F h).snd i
    else I i

variable (F : MeetsBothBands I → PlanarCut (k (planarFst j r)) (k (planarSnd j r)) l)

theorem cutGrid_of_ne {i : Fin (r + 2 + j)}
    (hi : ¬ (MeetsBothBands I ∧ (i = planarFst j r ∨ i = planarSnd j r))) :
    I.cutGrid F i = I i := by
  unfold cutGrid
  split_ifs with h
  · rw [Function.update_of_ne fun e ↦ hi ⟨h, .inr e⟩, Function.update_of_ne fun e ↦ hi ⟨h, .inl e⟩]
  · rfl

theorem cutGrid_of_lt {i : Fin (r + 2 + j)} (hi : (i : ℕ) < j) : I.cutGrid F i = I i :=
  cutGrid_of_ne F fun h ↦ by
    rcases h.2 with rfl | rfl <;> simp [planarFst, planarSnd] at hi

theorem cutGrid_fst (h : MeetsBothBands I) : I.cutGrid F (planarFst j r) = (F h).fst := by
  rw [cutGrid, dif_pos h, Function.update_of_ne (by simp [planarFst, planarSnd]),
      Function.update_self]

theorem cutGrid_snd (h : MeetsBothBands I) : I.cutGrid F (planarSnd j r) = (F h).snd := by
  rw [cutGrid, dif_pos h, Function.update_self]

theorem meetsBands_cutGrid {m : ℕ} (hm : m ≤ j) :
    MeetsBands m (I.cutGrid F) ↔ MeetsBands m I :=
  forall_congr' fun i ↦ imp_congr_right fun hi ↦ by rw [cutGrid_of_lt F (hi.trans_le hm)]

end IntervalGrid

namespace PlanarGrid

variable (P : PlanarGrid j r k l)

/-- A planar grid at the stage `u` of settling it. -/
noncomputable def settle (u : C(TopologicalSimplex l, unitInterval)) : PlanarGrid j r k l where
  grid := P.grid.settle u
  banded := IntervalGrid.isBanded_settle u P.banded
  profile h := (P.profile ((IntervalGrid.meetsBands_settle u P.banded le_rfl).1 h)).copy
    (IntervalGrid.settle_planar u ((IntervalGrid.meetsBands_settle u P.banded le_rfl).1 h)).1
    (IntervalGrid.settle_planar u ((IntervalGrid.meetsBands_settle u P.banded le_rfl).1 h)).2

theorem settle_of_eq_zero (u : C(TopologicalSimplex l, unitInterval)) (h : ∀ s, u s = 0) :
    P.settle u = P :=
  PlanarGrid.ext (IntervalGrid.settle_of_eq_zero u h) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

theorem settle_reindex (P : PlanarGrid j r k d.len)
    (u : C(TopologicalSimplex d.len, unitInterval)) (f : c ⟶ d) :
    (P.settle u).reindex (fun _ ↦ OrderHom.id) f =
      (P.reindex (fun _ ↦ OrderHom.id) f).settle (u.comp (TopologicalSimplex.map f)) :=
  PlanarGrid.ext (IntervalGrid.settle_reindex P.banded u f) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- The planar pair with its profile, where there is one. -/
noncomputable def cut (h : MeetsBothBands P.grid) :
    PlanarCut (k (planarFst j r)) (k (planarSnd j r)) l :=
  ⟨P.grid _, P.grid _, P.profile h⟩

/-- A planar grid with the planar pair replaced where it carries a profile. -/
noncomputable def withCut
    (F : MeetsBothBands P.grid → PlanarCut (k (planarFst j r)) (k (planarSnd j r)) l) :
    PlanarGrid j r k l where
  grid := P.grid.cutGrid F
  banded i hi hm p s := by
    rw [IntervalGrid.cutGrid_of_lt F hi]
    exact P.banded i hi ((IntervalGrid.meetsBands_cutGrid F hi.le).1 hm) p s
  profile h := (F ((IntervalGrid.meetsBands_cutGrid F le_rfl).1 h)).profile.copy
    (IntervalGrid.cutGrid_fst F _) (IntervalGrid.cutGrid_snd F _)

theorem withCut_cut : P.withCut P.cut = P := by
  refine PlanarGrid.ext (funext fun i ↦ ?_) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  by_cases hi : MeetsBothBands P.grid ∧ (i = planarFst j r ∨ i = planarSnd j r)
  · rcases hi.2 with rfl | rfl
    exacts [IntervalGrid.cutGrid_fst _ hi.1, IntervalGrid.cutGrid_snd _ hi.1]
  · exact IntervalGrid.cutGrid_of_ne _ hi

theorem withCut_reindex (P : PlanarGrid j r k d.len)
    {F : MeetsBothBands P.grid → PlanarCut (k (planarFst j r)) (k (planarSnd j r)) d.len}
    (f : c ⟶ d)
    {G : MeetsBothBands (P.reindex (fun _ ↦ OrderHom.id) f).grid →
      PlanarCut (k (planarFst j r)) (k (planarSnd j r)) c.len}
    (hG : ∀ h h', (F h).reindex f = G h') :
    (P.withCut F).reindex (fun _ ↦ OrderHom.id) f =
      (P.reindex (fun _ ↦ OrderHom.id) f).withCut G := by
  have hm := meetsBands_reindex_iff P.banded le_rfl f
  refine PlanarGrid.ext (funext fun i ↦ ?_) (fun _ _ ↦ ?_) fun _ _ ↦ ?_
  · show (P.grid.cutGrid F i).reindex OrderHom.id f =
      (P.reindex (fun _ ↦ OrderHom.id) f).grid.cutGrid G i
    by_cases hi : MeetsBothBands P.grid ∧ (i = planarFst j r ∨ i = planarSnd j r)
    · rcases hi.2 with rfl | rfl
      · rw [IntervalGrid.cutGrid_fst F hi.1, IntervalGrid.cutGrid_fst G (hm.2 hi.1),
          ← hG hi.1 (hm.2 hi.1)]
        rfl
      · rw [IntervalGrid.cutGrid_snd F hi.1, IntervalGrid.cutGrid_snd G (hm.2 hi.1),
          ← hG hi.1 (hm.2 hi.1)]
        rfl
    · rw [IntervalGrid.cutGrid_of_ne F hi,
        IntervalGrid.cutGrid_of_ne G fun h ↦ hi ⟨hm.1 h.1, h.2⟩]
      rfl
  · exact congrArg (fun C ↦ C.profile.width) (hG _ _)
  · exact congrArg (fun C ↦ C.profile.fn) (hG _ _)

end PlanarGrid

end Canon.Bordism
