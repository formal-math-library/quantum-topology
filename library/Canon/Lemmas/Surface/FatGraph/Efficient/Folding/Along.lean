/-
The contour of the long left sides of the rectangles of gluing data.
-/
import Canon.Lemmas.Surface.Bands.Contour
import Canon.Lemmas.Surface.FatGraph.Efficient.Data
import Canon.Lemmas.Surface.FatGraph.Gluing.Data

/-!
# The folding of the long sides

Along a boundary cycle the length `h c` on the one side of a cusp `c` is folded onto the same
length on its other side.  These pieces tile the cycle, so the height is a tent over every cusp,
zero at the ends of the pieces.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.GluingData.along`: the contour.
* `Surface.FatGraph.FatMap.GluingData.along_rel_pair`,
  `Surface.FatGraph.FatMap.GluingData.along_induction`: its identifications.
* `Surface.FatGraph.FatMap.GluingData.along_isPeak_iff`,
  `Surface.FatGraph.FatMap.GluingData.along_height_link`: the cusps and the links.
-/

noncomputable section

open Classical
open Surface.Contour (IsAt)

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- Steps along a boundary cycle. -/
theorem nextPerm_pow_apply (n : ℕ) (d : G.Dart) : (G.nextPerm ^ n) d = G.next^[n] d := by
  rw [Equiv.Perm.coe_pow]
  rfl

/-- The length of a piece of a boundary cycle. -/
theorem sum_boundarySegment (w : G.Dart → ℝ) (c : G.Dart) (n : ℕ) :
    ((G.boundarySegment c n).map w).sum = arcSum G.nextPerm w (G.next c) n := by
  induction n with
  | zero => simp [boundarySegment]
  | succ n ih =>
    rw [arcSum_succ, ← ih]
    simp [boundarySegment, List.range_succ, nextPerm_pow_apply, Function.iterate_succ_apply]

namespace FatMap.GluingData

variable {g : FatMap G G} (D : g.GluingData)

/-- The position of the corner of a cusp. -/
def cuspPos (c : G.Dart) : ℝ :=
  coord G.nextPerm D.w (G.next c)

variable {D} {b c c' d : G.Dart} {n : ℕ} {t v : ℝ}

/-- Cusps after one another are as far apart as their two folds. -/
theorem add_le_arcSum (hc : c ∈ D.cusps) (hn : 0 < n) (h : G.next^[n] c ∈ D.cusps) :
    D.h c + D.h (G.next^[n] c) ≤ arcSum G.nextPerm D.w (G.next c) n := by
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    obtain ⟨hm, hmc, hmin⟩ := D.segLen_spec c hc
    have hseg := D.h_segment c hc
    rw [sum_boundarySegment] at hseg
    rcases lt_trichotomy (D.segLen c) n with hlt | rfl | hlt
    · obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ D.segLen c + k = n :=
        ⟨n - D.segLen c, by omega, by omega⟩
      rw [Nat.add_comm, Function.iterate_add_apply] at h
      have := ih k (by omega) hmc hk h
      rw [arcSum_add, nextPerm_pow_apply, ← Function.iterate_succ_apply,
        Function.iterate_succ_apply', Nat.add_comm (D.segLen c), Function.iterate_add_apply]
      linarith [D.h_pos _ hmc]
    · exact hseg.ge
    · exact absurd h (hmin n hn hlt)

/-- Every dart is shortly after a cusp. -/
theorem exists_cusp_before (D : g.GluingData) (d : G.Dart) :
    ∃ c ∈ D.cusps, ∃ k, 0 < k ∧ k ≤ D.segLen c ∧ G.next^[k] c = d := by
  have hex : ∃ k, 0 < k ∧ ∃ c ∈ D.cusps, G.next^[k] c = d := by
    obtain ⟨i, hi⟩ := D.exists_cusp d
    have hp := minimalPeriod_pos (π := G.nextPerm) d
    refine ⟨(i + 2) * Function.minimalPeriod G.nextPerm d - (i + 1), ?_, _, hi, ?_⟩
    · have := Nat.le_mul_of_pos_right (i + 2) hp
      omega
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by
        have := Nat.le_mul_of_pos_right (i + 2) hp
        omega), ← nextPerm_pow_apply, Equiv.Perm.coe_pow]
      exact (Function.isPeriodicPt_minimalPeriod _ _).const_mul _
  obtain ⟨hk, c, hc, hcd⟩ := Nat.find_spec hex
  refine ⟨c, hc, Nat.find hex, hk, ?_, hcd⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hm, hmc, -⟩ := D.segLen_spec c hc
  refine Nat.find_min hex (show Nat.find hex - D.segLen c < Nat.find hex by omega)
    ⟨by omega, _, hmc, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hcd]

/-- Every cusp ends the segment of another one. -/
theorem exists_segment_before (hc : c ∈ D.cusps) :
    ∃ c' ∈ D.cusps, G.next^[D.segLen c'] c' = c := by
  obtain ⟨c', hc', k, hk, hk', he⟩ := D.exists_cusp_before c
  refine ⟨c', hc', ?_⟩
  rcases hk'.eq_or_lt with rfl | hlt
  · exact he
  · exact absurd (he ▸ hc) ((D.segLen_spec c' hc').2.2 k hk hlt)

variable (D) in
/-- The cusps on one boundary cycle. -/
abbrev CycleCusp (b : G.Dart) : Type :=
  {c : G.Dart // c ∈ D.cusps ∧ G.nextPerm.SameCycle b (G.next c)}

/-- The end of a fold: the one after the cusp, or the one before it. -/
def foldStart (D : g.GluingData) (c : G.Dart) (after : Bool) : ℝ :=
  if after then D.cuspPos c else D.cuspPos c - D.h c

/-- The pieces of two folds do not overlap. -/
theorem le_toIcoMod_foldStart (hL : 0 < cycleLength G.nextPerm D.w b) (c c' : D.CycleCusp b)
    (s s' : Bool) (hne : (c, s) ≠ (c', s')) :
    D.h c.1 ≤ toIcoMod hL 0 (D.foldStart c'.1 s' - D.foldStart c.1 s) := by
  obtain ⟨c, hc, hb⟩ := c
  obtain ⟨c', hc', hb'⟩ := c'
  have hcyc : cycleLength G.nextPerm D.w b =
      arcSum G.nextPerm D.w (G.next c) (Function.minimalPeriod G.nextPerm (G.next c)) :=
    cycleLength_eq hb
  obtain ⟨n, hn, hnc⟩ : ∃ n, n < Function.minimalPeriod G.nextPerm (G.next c) ∧
      (G.nextPerm ^ n) (G.next c) = G.next c' := by
    obtain ⟨k, hk⟩ := (hb.symm.trans hb').exists_nat_pow_eq
    refine ⟨_, Nat.mod_lt k (minimalPeriod_pos _), ?_⟩
    rw [← hk, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    exact Function.iterate_mod_minimalPeriod_eq
  obtain ⟨z, hz⟩ := exists_coord_pow (π := G.nextPerm) (ℓ := D.w) (G.next c) n
  rw [hnc, cycleLength_eq (sameCycle_cycleBase (G.next c)), ← cycleLength_eq hb] at hz
  have hc'e : G.next^[n] c = c' := by
    refine (G.nextPerm).injective ?_
    show G.next (G.next^[n] c) = G.next c'
    rw [← hnc, nextPerm_pow_apply, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply']
  have hper : G.next^[Function.minimalPeriod G.nextPerm (G.next c)] c = c := by
    refine (G.nextPerm).injective ?_
    show G.next (G.next^[_] c) = G.next c
    rw [← Function.iterate_succ_apply' G.next, Function.iterate_succ_apply, ← nextPerm_pow_apply,
      pow_minimalPeriod]
  have hall := add_le_arcSum hc (minimalPeriod_pos (π := G.nextPerm) (G.next c))
    (hper.symm ▸ hc)
  rw [hper, ← hcyc] at hall
  have hh := D.h_pos c hc
  have hh' := D.h_pos c' hc'
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · -- one cusp
    simp only [Function.iterate_zero, id] at hc'e
    subst hc'e
    cases s <;> cases s' <;> simp only [ne_eq, not_true_eq_false] at hne
    · rw [(toIcoMod_eq_iff (c := D.h c) _).2 ⟨⟨hh.le, by linarith⟩, 0, by simp [foldStart]⟩]
    · rw [(toIcoMod_eq_iff (c := cycleLength G.nextPerm D.w b - D.h c) _).2
        ⟨⟨by linarith, by linarith⟩, -1, by simp [foldStart]; ring⟩]
      simp only
      linarith
  · have hlow := add_le_arcSum hc hn0 (hc'e.symm ▸ hc')
    rw [hc'e] at hlow
    have hhigh := add_le_arcSum hc'
      (n := Function.minimalPeriod G.nextPerm (G.next c) - n) (by omega) (by
        rw [← hc'e, ← Function.iterate_add_apply, Nat.sub_add_cancel hn.le, hper]
        exact hc)
    rw [← hc'e, ← Function.iterate_add_apply, Nat.sub_add_cancel hn.le, hper, hc'e] at hhigh
    have hsum := arcSum_add (π := G.nextPerm) (ℓ := D.w) (d := G.next c) n
      (Function.minimalPeriod G.nextPerm (G.next c) - n)
    rw [Nat.add_sub_cancel' hn.le, hnc, ← hcyc] at hsum
    simp only
    cases s <;> cases s'
    · rw [(toIcoMod_eq_iff (c := arcSum G.nextPerm D.w (G.next c) n + D.h c - D.h c') _).2
        ⟨⟨by linarith, by linarith⟩, z, by simp [foldStart, cuspPos, hz]; ring⟩]
      linarith
    · rw [(toIcoMod_eq_iff (c := arcSum G.nextPerm D.w (G.next c) n + D.h c) _).2
        ⟨⟨by linarith, by linarith⟩, z, by simp [foldStart, cuspPos, hz]; ring⟩]
      linarith
    · rw [(toIcoMod_eq_iff (c := arcSum G.nextPerm D.w (G.next c) n - D.h c') _).2
        ⟨⟨by linarith, by linarith⟩, z, by simp [foldStart, cuspPos, hz]; ring⟩]
      linarith
    · rw [(toIcoMod_eq_iff (c := arcSum G.nextPerm D.w (G.next c) n) _).2
        ⟨⟨by linarith, by linarith⟩, z, by simp [foldStart, cuspPos, hz]; ring⟩]
      linarith

/-- Every point is in a piece of a fold. -/
theorem exists_foldStart_mem (hL : 0 < cycleLength G.nextPerm D.w b) (u : ℝ) :
    ∃ (c : D.CycleCusp b) (s : Bool), toIcoMod hL 0 (u - D.foldStart c.1 s) < D.h c.1 := by
  have hu := toIcoMod_mem_Ico' hL u
  have hd := toIcoMod_add_toIcoDiv_zsmul hL 0 u
  generalize toIcoMod hL 0 u = u₀ at hu hd
  generalize toIcoDiv hL 0 u = q at hd
  have hLb : cycleLength G.nextPerm D.w (cycleBase G.nextPerm b) =
      cycleLength G.nextPerm D.w b := cycleLength_eq (sameCycle_cycleBase b)
  obtain ⟨d, hdb, h₀, h₁⟩ := exists_arc D.isLength_w.1 (cycleBase_cycleBase b) hu.1
    (by rw [hLb]; simpa using hu.2)
  obtain ⟨c, hc, k, hk, hks, hkd⟩ := D.exists_cusp_before d
  obtain ⟨hm, hmc, -⟩ := D.segLen_spec c hc
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hjd : (G.nextPerm ^ j) (G.next c) = d := by
    rw [nextPerm_pow_apply, ← Function.iterate_succ_apply]
    exact hkd
  have hsc : G.nextPerm.SameCycle b (G.next c) := by
    have h := sameCycle_cycleBase (π := G.nextPerm) d
    rw [hdb] at h
    exact ((sameCycle_cycleBase (π := G.nextPerm) b).symm.trans h).trans
      (hjd ▸ Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  obtain ⟨z, hz⟩ := exists_coord_pow (π := G.nextPerm) (ℓ := D.w) (G.next c) j
  obtain ⟨z', hz'⟩ := exists_coord_pow (π := G.nextPerm) (ℓ := D.w) (G.next c) (D.segLen c)
  rw [hjd, cycleLength_eq (sameCycle_cycleBase (G.next c)), ← cycleLength_eq hsc] at hz
  rw [cycleLength_eq (sameCycle_cycleBase (G.next c)), ← cycleLength_eq hsc] at hz'
  have hseg := D.h_segment c hc
  rw [sum_boundarySegment] at hseg
  have hlast := arcSum_mono (π := G.nextPerm) (d := G.next c) D.isLength_w.1 hks
  rw [arcSum_succ, hjd] at hlast
  have hnext : (G.nextPerm ^ D.segLen c) (G.next c) = G.next (G.next^[D.segLen c] c) := by
    rw [nextPerm_pow_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hT := arcSum_nonneg (π := G.nextPerm) (d := G.next c) D.isLength_w.1 j
  have hsmall : D.h c ≤ cycleLength G.nextPerm D.w b ∧
      D.h (G.next^[D.segLen c] c) ≤ cycleLength G.nextPerm D.w b := by
    have key : ∀ e : D.CycleCusp b, D.h e.1 ≤ cycleLength G.nextPerm D.w b := fun e => by
      have h := le_toIcoMod_foldStart hL e e true false (fun h => by simp at h)
      linarith [(toIcoMod_mem_Ico' hL (D.foldStart e.1 false - D.foldStart e.1 true)).2]
    refine ⟨key ⟨c, hc, hsc⟩, key ⟨_, hmc, ?_⟩⟩
    rw [← hnext]
    exact Equiv.Perm.sameCycle_pow_right.2 hsc
  by_cases hlt : arcSum G.nextPerm D.w (G.next c) j + (u₀ - coord G.nextPerm D.w d) < D.h c
  · refine ⟨⟨c, hc, hsc⟩, true, lt_of_eq_of_lt ((toIcoMod_eq_iff _).2 ⟨⟨?_, ?_⟩, q + z, ?_⟩) hlt⟩
    · linarith
    · linarith [hsmall.1]
    · simp only [foldStart, cuspPos, if_true]
      rw [add_smul]
      linarith
  · rw [not_lt] at hlt
    have hsc' : G.nextPerm.SameCycle b (G.next (G.next^[D.segLen c] c)) := by
      rw [← hnext]
      exact Equiv.Perm.sameCycle_pow_right.2 hsc
    refine ⟨⟨_, hmc, hsc'⟩, false, lt_of_eq_of_lt (b := arcSum G.nextPerm D.w (G.next c) j +
      (u₀ - coord G.nextPerm D.w d) - D.h c) ((toIcoMod_eq_iff _).2
        ⟨⟨by linarith, by linarith [hsmall.2]⟩, q + z - z', ?_⟩) (by simp only; linarith)⟩
    simp only [foldStart, cuspPos, ← hnext]
    rw [hz', sub_smul, add_smul]
    simp only [Bool.false_eq_true, if_false]
    linarith

variable (D) in
/-- The folds of a boundary cycle as bands. -/
abbrev alongBands (b : G.Dart) : Bands (cycleLength G.nextPerm D.w b) where
  Index := D.CycleCusp b × Bool
  L_pos := cycleLength_pos D.isLength_w.1 b
  start i := D.foldStart i.1.1 i.2
  len i := D.h i.1.1
  mate i := (i.1, !i.2)
  len_pos i := D.h_pos _ i.1.2.1
  mate_mate i := by simp
  mate_ne i h := by simpa using congrArg Prod.snd h
  len_mate _ := rfl
  exists_mem u := by
    obtain ⟨c, s, h⟩ := exists_foldStart_mem (cycleLength_pos D.isLength_w.1 b) u
    exact ⟨(c, s), h⟩
  disjoint i j h := le_toIcoMod_foldStart _ i.1 j.1 i.2 j.2 h
  noncrossing i := by
    refine ⟨(i.1, false), ?_, fun j hj h => ?_⟩
    · rcases hi : i with ⟨c, s⟩
      cases s
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exfalso
      have hL := cycleLength_pos (π := G.nextPerm) D.isLength_w.1 b
      have h₁ := le_toIcoMod_foldStart hL i.1 j.1 false j.2 (Ne.symm hj)
      have h₂ : toIcoMod hL 0 (D.foldStart i.1.1 true - D.foldStart i.1.1 false) = D.h i.1.1 := by
        have := D.h_pos _ i.1.2.1
        have h' := le_toIcoMod_foldStart hL i.1 i.1 true false (fun h => by simp at h)
        have := (toIcoMod_mem_Ico' hL (D.foldStart i.1.1 false - D.foldStart i.1.1 true)).2
        refine (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩, 0, by simp [foldStart]⟩
      change toIcoMod hL 0 (D.foldStart j.1.1 j.2 - D.foldStart i.1.1 false) <
        toIcoMod hL 0 (D.foldStart i.1.1 true - D.foldStart i.1.1 false) at h
      linarith

/-- Every boundary cycle has a cusp, as an element. -/
theorem nonempty_cycleCusp (D : g.GluingData) (b : G.Dart) : Nonempty (D.CycleCusp b) := by
  obtain ⟨c, hc, k, hk, -, he⟩ := D.exists_cusp_before b
  refine ⟨⟨c, hc, ?_⟩⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply, ← nextPerm_pow_apply] at he
  rw [← he]
  exact Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _)

variable (D) in
/-- The root: the start of a fold. -/
def alongRoot (b : G.Dart) : (D.alongBands b).Index :=
  ((D.nonempty_cycleCusp b).some, false)

variable (D) in
/-- The folding of the long left sides. -/
def along : Contour G.nextPerm D.w :=
  Contour.ofBands D.alongBands D.alongRoot D.isLength_w.1

/-- The end after a cusp follows the one before it. -/
private theorem pos_after (c : D.CycleCusp b) :
    (D.alongBands b).pos (D.alongRoot b) (c, true) =
      (D.alongBands b).pos (D.alongRoot b) (c, false) + D.h c.1 := by
  have hp := Bands.pos_add_len_le (B := D.alongBands b) (D.alongRoot b) (c, false)
  change _ + D.h c.1 ≤ _ at hp
  rcases hp.eq_or_lt with e | e
  · exfalso
    obtain ⟨z₁, hz₁⟩ := Contour.exists_start_eq (root := D.alongRoot) b
      ((c, false) : (D.alongBands b).Index)
    obtain ⟨z₂, hz₂⟩ := Contour.exists_start_eq (root := D.alongRoot) b
      ((c, true) : (D.alongBands b).Index)
    change D.cuspPos c.1 - D.h c.1 = _ at hz₁
    change D.cuspPos c.1 = _ at hz₂
    have h : toIcoMod (D.alongBands b).L_pos 0
        ((D.alongBands b).pos (D.alongRoot b) (c, true)) = 0 :=
      (toIcoMod_eq_iff _).2 ⟨⟨le_rfl, by simpa using cycleLength_pos D.isLength_w.1 b⟩,
        z₁ - z₂ + 1, by rw [add_smul, sub_smul, one_smul]; linarith⟩
    rw [(toIcoMod_eq_self _).2 ⟨Bands.pos_nonneg, by simpa using Bands.pos_lt⟩] at h
    have := Bands.pos_injective (B := D.alongBands b) (D.alongRoot b)
      (show (D.alongBands b).pos (D.alongRoot b) (c, true) =
        (D.alongBands b).pos (D.alongRoot b) (D.alongRoot b) by rw [h, Bands.pos_self])
    exact Bool.noConfusion (congrArg Prod.snd this)
  · obtain ⟨z₁, hz₁⟩ := Contour.exists_start_eq (root := D.alongRoot) b
      ((c, false) : (D.alongBands b).Index)
    obtain ⟨z₂, hz₂⟩ := Contour.exists_start_eq (root := D.alongRoot) b
      ((c, true) : (D.alongBands b).Index)
    change D.cuspPos c.1 - D.h c.1 = _ at hz₁
    change D.cuspPos c.1 = _ at hz₂
    have := Bands.pos_nonneg (B := D.alongBands b) (root := D.alongRoot b) (i := (c, false))
    have h : toIcoMod (D.alongBands b).L_pos 0
        ((D.alongBands b).pos (D.alongRoot b) (c, true)) =
          (D.alongBands b).pos (D.alongRoot b) (c, false) + D.h c.1 :=
      (toIcoMod_eq_iff _).2 ⟨⟨by linarith [D.h_pos _ c.2.1], by linarith⟩, z₁ - z₂,
        by rw [sub_smul]; linarith⟩
    rwa [(toIcoMod_eq_self _).2 ⟨Bands.pos_nonneg, by simpa using Bands.pos_lt⟩] at h

/-- The first end of a fold is the one before the cusp. -/
private theorem isOpener_iff (i : (D.alongBands b).Index) :
    (D.alongBands b).IsOpener (D.alongRoot b) i ↔ i.2 = false := by
  obtain ⟨c, s⟩ := i
  show (D.alongBands b).pos _ (c, s) < (D.alongBands b).pos _ (c, !s) ↔ s = false
  have := D.h_pos _ c.2.1
  cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.true_eq_false, iff_true, iff_false,
    pos_after, not_lt] <;> linarith

/-- The height at the start of a fold is zero. -/
private theorem levelHeight_foldStart (c : D.CycleCusp b) :
    (D.alongBands b).levelHeight (D.alongRoot b)
      ((D.alongBands b).pos (D.alongRoot b) (c, false)) = 0 := by
  refine Bands.levelHeight_eq_zero fun ⟨c', s⟩ hi => ?_
  obtain rfl : s = false := (isOpener_iff _).1 hi
  show _ ∨ (D.alongBands b).pos _ (c', true) + D.h c'.1 ≤ _
  rcases le_or_gt ((D.alongBands b).pos (D.alongRoot b) (c, false))
    ((D.alongBands b).pos (D.alongRoot b) (c', false)) with h | h
  · exact Or.inl h
  · have h' := Bands.pos_add_len_le_of_lt h
    refine Or.inr ?_
    rcases lt_trichotomy ((D.alongBands b).pos (D.alongRoot b) (c', true))
      ((D.alongBands b).pos (D.alongRoot b) (c, false)) with h₂ | h₂ | h₂
    · exact Bands.pos_add_len_le_of_lt h₂
    · exact Bool.noConfusion (congrArg Prod.snd (Bands.pos_injective _ h₂))
    · rw [pos_after] at h₂
      change _ + D.h c'.1 ≤ _ at h'
      linarith

/-- The height in a piece of a fold. -/
private theorem bandHeight_foldStart (c : D.CycleCusp b) (s : Bool) (hv₀ : 0 ≤ v)
    (hv₁ : v ≤ D.h c.1) :
    Contour.bandHeight D.alongBands D.alongRoot b (D.foldStart c.1 s + v) =
      if s then D.h c.1 - v else v := by
  have hz := levelHeight_foldStart c
  rw [show D.foldStart c.1 s = (D.alongBands b).start (c, s) from rfl,
    Contour.bandHeight_start hv₀ hv₁]
  cases s
  · rw [Bands.levelHeight_of_isOpener ((isOpener_iff _).2 rfl) hv₀ hv₁, hz]
    simp
  · rw [Bands.levelHeight_of_not_isOpener (fun h => Bool.noConfusion ((isOpener_iff _).1 h))
      hv₀ hv₁, pos_after,
      Bands.levelHeight_of_isOpener ((isOpener_iff _).2 rfl) (D.h_pos _ c.2.1).le le_rfl, hz]
    simp

/-- The height on both sides of a cusp is a tent. -/
theorem along_height_of_isAt (hc : c ∈ D.cusps) (ht : |t| ≤ D.h c) {p : G.Dart × ℝ}
    (hp : IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c)) (D.cuspPos c + t) p) :
    D.along.height p.1 p.2 = D.h c - |t| := by
  set C : D.CycleCusp (cycleBase G.nextPerm (G.next c)) := ⟨c, hc, sameCycle_cycleBase _⟩
  rw [along, Contour.height_of_isAt hp]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    rw [show D.cuspPos c + t = D.foldStart C.1 true + t from rfl,
      bandHeight_foldStart C true h ht]
    rfl
  · rw [abs_of_nonpos h] at ht ⊢
    rw [show D.cuspPos c + t = D.foldStart C.1 false + (D.h c + t) by
      show _ = D.cuspPos c - D.h c + _
      ring, bandHeight_foldStart C false (by linarith) (show _ ≤ D.h c by linarith)]
    simp

/-- The two sides of a cusp are identified. -/
theorem along_rel_pair (hc : c ∈ D.cusps) (ht₀ : 0 ≤ t) (ht₁ : t ≤ D.h c) {p q : G.Dart × ℝ}
    (hp : IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c)) (D.cuspPos c - t) p)
    (hq : IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c)) (D.cuspPos c + t) q) :
    D.along.Rel p q := by
  set C : D.CycleCusp (cycleBase G.nextPerm (G.next c)) := ⟨c, hc, sameCycle_cycleBase _⟩
  refine Contour.rel_of_pair (i := (C, false)) (v := D.h c - t) (by linarith)
    (show _ ≤ D.h c by linarith) ?_ ?_
  · show IsAt _ _ _ (D.cuspPos c - D.h c + (D.h c - t)) p
    rwa [show D.cuspPos c - D.h c + (D.h c - t) = D.cuspPos c - t by ring]
  · show IsAt _ _ _ (D.cuspPos c + D.h c - (D.h c - t)) q
    rwa [show D.cuspPos c + D.h c - (D.h c - t) = D.cuspPos c + t by ring]

/-- A relation which holds at corners and on the two sides of every cusp holds between
identified points. -/
theorem along_induction {S : G.Dart × ℝ → G.Dart × ℝ → Prop}
    (hrefl : ∀ d t, t ∈ Set.Icc 0 (D.w d) → S (d, t) (d, t))
    (hsymm : ∀ p q, S p q → S q p)
    (htrans : ∀ p q r, q.2 ∈ Set.Icc 0 (D.w q.1) → S p q → S q r → S p r)
    (hcorner : ∀ d, S (d, D.w d) (G.next d, 0))
    (hpair : ∀ c t p q, c ∈ D.cusps → 0 ≤ t → t ≤ D.h c →
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c)) (D.cuspPos c - t) p →
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c)) (D.cuspPos c + t) q → S p q)
    {p q : G.Dart × ℝ} (hp : p.2 ∈ Set.Icc 0 (D.w p.1)) (hq : q.2 ∈ Set.Icc 0 (D.w q.1))
    (h : D.along.Rel p q) : S p q := by
  refine Contour.rel_ofBands_induction hrefl hsymm htrans hcorner
    (fun b hb i v p q hv₀ hv₁ hp hq => ?_) hp hq h
  obtain ⟨⟨c, hc, hbc⟩, s⟩ := i
  have hbase : cycleBase G.nextPerm (G.next c) = b := (cycleBase_eq hbc).symm.trans hb
  subst hbase
  change v < D.h c at hv₁
  cases s
  · change IsAt _ _ _ (D.cuspPos c - D.h c + v) p at hp
    change IsAt _ _ _ (D.cuspPos c + D.h c - v) q at hq
    refine hpair c (D.h c - v) p q hc (by linarith) (by linarith) ?_ ?_
    · rwa [show D.cuspPos c - (D.h c - v) = D.cuspPos c - D.h c + v by ring]
    · rwa [show D.cuspPos c + (D.h c - v) = D.cuspPos c + D.h c - v by ring]
  · change IsAt _ _ _ (D.cuspPos c + v) p at hp
    change IsAt _ _ _ (D.cuspPos c - D.h c + D.h c - v) q at hq
    rw [sub_add_cancel] at hq
    exact hsymm _ _ (hpair c v q p hc hv₀ hv₁.le hq hp)

/-- The zeros are the ends of the folds. -/
theorem exists_cusp_of_along_eq_zero (ht : t ∈ Set.Icc 0 (D.w d))
    (h : D.along.height d t = 0) :
    ∃ c ∈ D.cusps,
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c)) (D.cuspPos c + D.h c) (d, t) := by
  obtain ⟨b, hb⟩ : ∃ b, cycleBase G.nextPerm d = b := ⟨_, rfl⟩
  obtain ⟨⟨⟨c, hc, hbc⟩, s⟩, hmem⟩ := (D.alongBands b).exists_mem (coord G.nextPerm D.w d + t)
  have hbase : cycleBase G.nextPerm (G.next c) = b :=
    (cycleBase_eq hbc).symm.trans (hb ▸ cycleBase_cycleBase d)
  have hv₀ := (toIcoMod_mem_Ico' (D.alongBands b).L_pos
    (coord G.nextPerm D.w d + t - D.foldStart c s)).1
  have hz := toIcoMod_add_toIcoDiv_zsmul (D.alongBands b).L_pos 0
    (coord G.nextPerm D.w d + t - D.foldStart c s)
  change toIcoMod _ 0 (coord G.nextPerm D.w d + t - D.foldStart c s) < D.h c at hmem
  generalize toIcoMod (D.alongBands b).L_pos 0
    (coord G.nextPerm D.w d + t - D.foldStart c s) = v at hmem hv₀ hz
  generalize toIcoDiv (D.alongBands b).L_pos 0
    (coord G.nextPerm D.w d + t - D.foldStart c s) = z at hz
  rw [along, Contour.ofBands_height, hb,
    show coord G.nextPerm D.w d + t =
      D.foldStart c s + v + z • cycleLength G.nextPerm D.w b by linarith,
    Contour.bandHeight_add_zsmul,
    show D.foldStart c s = D.foldStart (⟨c, hc, hbc⟩ : D.CycleCusp b).1 s from rfl,
    bandHeight_foldStart _ _ hv₀ hmem.le] at h
  cases s
  · simp only [Bool.false_eq_true, if_false] at h
    subst h
    obtain ⟨c', hc', he⟩ := exists_segment_before hc
    obtain ⟨w, hw⟩ := exists_coord_pow (π := G.nextPerm) (ℓ := D.w) (G.next c') (D.segLen c')
    have hpow : (G.nextPerm ^ D.segLen c') (G.next c') = G.next c := by
      rw [nextPerm_pow_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply', he]
    have hseg := D.h_segment c' hc'
    rw [sum_boundarySegment, he] at hseg
    have hb' : cycleBase G.nextPerm (G.next c') = b := by
      rw [← hbase, ← hpow, cycleBase_pow]
    rw [hpow, hb', hseg] at hw
    refine ⟨c', hc', hb'.symm ▸ ⟨hb, ht, z + w, ?_⟩⟩
    change _ = coord G.nextPerm D.w d + t - (D.cuspPos c - D.h c) at hz
    rw [add_smul]
    simp only [cuspPos] at hz ⊢
    linarith
  · simp only [if_true] at h
    linarith

/-- A local maximum is at a cusp. -/
theorem exists_cusp_of_isLocalMax (ht : t ∈ Set.Icc 0 (D.w d))
    (h : IsLocalMax (D.along.height d) t) :
    ∃ c ∈ D.cusps,
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c)) (D.cuspPos c) (d, t) := by
  obtain ⟨⟨⟨c, hc, hbc⟩, s⟩, hop, -, z, hz⟩ := Contour.exists_adjacent_of_isLocalMax
    (B := D.alongBands) (root := D.alongRoot) h
  obtain rfl : s = false := (isOpener_iff _).1 hop
  have hbase : cycleBase G.nextPerm (G.next c) = cycleBase G.nextPerm d :=
    (cycleBase_eq hbc).symm.trans (cycleBase_cycleBase d)
  refine ⟨c, hc, hbase.symm ▸ ⟨rfl, ht, z, ?_⟩⟩
  exact hz

/-- Long sides are folded back only at corners. -/
theorem along_noPeak (ht : t ∈ Set.Ioo 0 (D.w d)) : ¬ IsLocalMax (D.along.height d) t := by
  intro h
  obtain ⟨c, hc, hat⟩ := exists_cusp_of_isLocalMax ⟨ht.1.le, ht.2.le⟩ h
  have h₀ := Contour.isAt_self (π := G.nextPerm) (ℓ := D.w) (G.next c)
    (show (0 : ℝ) ∈ Set.Icc 0 (D.w (G.next c)) from ⟨le_rfl, (D.isLength_w.1 _).le⟩)
  rw [add_zero] at h₀
  rcases Contour.eq_or_corner_of_isAt D.isLength_w.1 hat h₀ with e | ⟨-, e⟩ | ⟨e, -⟩
  · exact ht.1.ne' (congrArg Prod.snd e)
  · exact ht.2.ne e
  · exact ht.1.ne' (congrArg Prod.snd e)

/-- The folds are at the cusps. -/
theorem along_isPeak_iff : D.along.IsPeak d ↔ ∃ c ∈ D.cusps, G.next c = d := by
  constructor
  · intro h
    obtain ⟨c, hc, hat⟩ := exists_cusp_of_isLocalMax ⟨le_rfl, (D.isLength_w.1 d).le⟩ h
    have h₀ := Contour.isAt_self (π := G.nextPerm) (ℓ := D.w) (G.next c)
      (show (0 : ℝ) ∈ Set.Icc 0 (D.w (G.next c)) from ⟨le_rfl, (D.isLength_w.1 _).le⟩)
    rw [add_zero] at h₀
    refine ⟨c, hc, ?_⟩
    rcases Contour.eq_or_corner_of_isAt D.isLength_w.1 hat h₀ with e | ⟨-, e⟩ | ⟨-, e⟩
    · exact (congrArg Prod.fst e).symm
    · exact absurd e (D.isLength_w.1 _).ne
    · exact absurd e (D.isLength_w.1 _).ne
  · rintro ⟨c, hc, rfl⟩
    set C : D.CycleCusp (cycleBase G.nextPerm (G.next c)) := ⟨c, hc, sameCycle_cycleBase _⟩
    refine Contour.isLocalMax_of_adjacent (B := D.alongBands) (root := D.alongRoot)
      (i := (C, false)) (fun h => Bool.noConfusion (congrArg Prod.snd h)) ⟨0, ?_⟩ ⟨0, ?_⟩
    · show _ = D.cuspPos c - D.h c + D.h c + _
      simp [cuspPos]
    · show _ = D.cuspPos c + _
      simp [cuspPos]

/-- A corner which is no cusp and has a chord across it is at height zero. -/
theorem along_height_link (hc : c' ∉ D.cusps) (h : 2 ≤ (D.chain (G.τ c')).length) :
    D.along.height (G.next c') 0 = 0 := by
  obtain ⟨c, hcc, k, hk, hks, rfl⟩ := D.exists_cusp_before c'
  obtain ⟨-, hmc, -⟩ := D.segLen_spec c hcc
  have hlink := D.link c hcc k hk (lt_of_le_of_ne hks fun e => hc (e ▸ hmc)) h
  rw [sum_boundarySegment] at hlink
  obtain ⟨z, hz⟩ := exists_coord_pow (π := G.nextPerm) (ℓ := D.w) (G.next c) k
  have hpow : (G.nextPerm ^ k) (G.next c) = G.next (G.next^[k] c) := by
    rw [nextPerm_pow_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [hpow, hlink] at hz
  have hh := D.h_pos c hcc
  refine (along_height_of_isAt (p := (G.next (G.next^[k] c), 0)) hcc (t := D.h c)
    (abs_of_pos hh).le ⟨?_, ⟨le_rfl, (D.isLength_w.1 _).le⟩, z, ?_⟩).trans ?_
  · rw [← hpow, cycleBase_pow]
  · simp only [cuspPos]
    linarith
  · rw [abs_of_pos hh, sub_self]

end FatMap.GluingData

end FatGraph

end Surface

end
