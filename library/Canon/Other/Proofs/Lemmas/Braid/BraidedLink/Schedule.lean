import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Graphs
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Periodize

/-!
# Polar graphs given by a schedule of moves

Each strand has a radius and a height. A schedule changes them one strand at a time, each change
in its own interval of the turn, with the smooth transition. While a strand changes its radius it
keeps its height, which is above, or below, those of all strands that it passes. Such a schedule
gives braided graphs whose word is read off from the moves: a strand moving outwards passes
neighbour after neighbour at decreasing levels, positively exactly when it is above them.

## Main definitions

* `Canon.BraidSchedule.path`: the positions of the strands during a schedule;
* `Canon.BraidSchedule.levels`: the letters of a schedule;
* `Canon.BraidSchedule.graphs`: the braided graphs of a valid schedule that closes up.

## Main results

* `Canon.BraidSchedule.word_graphs`: their word is the list of letters of the schedule;
* `Canon.BraidSchedule.path_cases`: every position is a state or lies inside one move.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon

/-- A change of the radius and the height of one strand in an interval of time. -/
structure BraidMove (m : ℕ) where
  /-- The strand that moves. -/
  strand : Fin m
  /-- The beginning of the move. -/
  start : ℝ
  /-- The end of the move. -/
  stop : ℝ
  /-- The radius and the height after the move. -/
  target : ℝ × ℝ

namespace BraidSchedule

variable {m : ℕ} (x : Fin m → ℝ × ℝ) (mv : BraidMove m) (ms : List (BraidMove m))

/-- The state after a move. -/
def after : Fin m → ℝ × ℝ := Function.update x mv.strand mv.target

/-- The state after all moves. -/
def final : List (BraidMove m) → (Fin m → ℝ × ℝ) := fun ms => ms.foldl after x

/-- The weight of the target during a move. -/
def blend (mv : BraidMove m) (t : ℝ) : ℝ :=
  smoothTransition ((t - mv.start) / (mv.stop - mv.start))

/-- The positions during one move. -/
def during (t : ℝ) : Fin m → ℝ × ℝ :=
  Function.update x mv.strand (x mv.strand + blend mv t • (mv.target - x mv.strand))

/-- The positions during a schedule. -/
def path : (Fin m → ℝ × ℝ) → List (BraidMove m) → ℝ → Fin m → ℝ × ℝ
  | x, [], _ => x
  | x, mv :: ms, t => during x mv t + (path (after x mv) ms t - after x mv)

/-- The strands that the mover passes. -/
def passed : Finset (Fin m) := Finset.univ.filter fun j => j ≠ mv.strand ∧
  (((x mv.strand).1 < (x j).1 ∧ (x j).1 < mv.target.1) ∨
    (mv.target.1 < (x j).1 ∧ (x j).1 < (x mv.strand).1))

/-- The number of strands further out than the mover. -/
def outside : ℕ := (Finset.univ.filter fun j => (x mv.strand).1 < (x j).1).card

/-- The mover is above all the strands that it passes. -/
def IsOver : Prop := ∀ j ∈ passed x mv, (x j).2 < (x mv.strand).2

open Classical in
/-- The letters of one move. -/
def moveLevels : List (ℕ × Bool) :=
  if (x mv.strand).1 < mv.target.1 then
    (List.range (passed x mv).card).map fun i => (outside x mv - 1 - i, decide (IsOver x mv))
  else (List.range (passed x mv).card).map fun i => (outside x mv + i, !decide (IsOver x mv))

/-- The letters of a schedule. -/
def levels : (Fin m → ℝ × ℝ) → List (BraidMove m) → List (ℕ × Bool)
  | _, [] => []
  | x, mv :: ms => moveLevels x mv ++ levels (after x mv) ms

/-- Moves follow one another within the turn after the given time, keep the radii distinct and
positive, and a change of radius passes other strands all above or all below. -/
def Valid : ℝ → (Fin m → ℝ × ℝ) → List (BraidMove m) → Prop
  | lo, x, [] => lo < 1 ∧ (Function.Injective fun i => (x i).1) ∧ ∀ i, 0 < (x i).1
  | lo, x, mv :: ms => lo < mv.start ∧ mv.start < mv.stop ∧
      (Function.Injective fun i => (x i).1) ∧ (∀ i, 0 < (x i).1) ∧
      (mv.target.1 = (x mv.strand).1 ∨ mv.target.2 = (x mv.strand).2 ∧
        (IsOver x mv ∨ ∀ j ∈ passed x mv, (x mv.strand).2 < (x j).2)) ∧
      Valid mv.stop (after x mv) ms

variable {x mv ms}

lemma valid_lo_lt_one : ∀ {lo : ℝ} {x : Fin m → ℝ × ℝ} {ms}, Valid lo x ms → lo < 1
  | _, _, [], h => h.1
  | _, _, _ :: _, h => by
    obtain ⟨h1, h2, -, -, -, h3⟩ := h
    linarith [valid_lo_lt_one h3]

lemma valid_injective : ∀ {lo : ℝ} {x : Fin m → ℝ × ℝ} {ms}, Valid lo x ms →
    (Function.Injective fun i => (x i).1) ∧ ∀ i, 0 < (x i).1
  | _, _, [], h => ⟨h.2.1, h.2.2⟩
  | _, _, _ :: _, h => ⟨h.2.2.1, h.2.2.2.1⟩

lemma blend_eq_zero (h : mv.start < mv.stop) {t : ℝ} (ht : t ≤ mv.start) : blend mv t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma blend_eq_one (h : mv.start < mv.stop) {t : ℝ} (ht : mv.stop ≤ t) : blend mv t = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

lemma blend_mem (mv : BraidMove m) (t : ℝ) : blend mv t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma during_eq_after (h : mv.start < mv.stop) {t : ℝ} (ht : mv.stop ≤ t) :
    during x mv t = after x mv := by
  simp [during, after, blend_eq_one h ht]

lemma during_eq_self (h : mv.start < mv.stop) {t : ℝ} (ht : t ≤ mv.start) :
    during x mv t = x := by
  simp [during, blend_eq_zero h ht]

/-- Before the first move the strands are at the first state. -/
lemma path_of_le : ∀ {lo : ℝ} {x : Fin m → ℝ × ℝ} {ms}, Valid lo x ms → ∀ {t : ℝ}, t ≤ lo →
    path x ms t = x
  | _, _, [], _, _, _ => rfl
  | lo, x, mv :: ms, h, t, ht => by
    obtain ⟨h1, h2, -, -, -, h3⟩ := h
    rw [path, path_of_le h3 (by linarith), during_eq_self h2 (by linarith), sub_self, add_zero]

/-- Up to the end of the first move only that move is seen. -/
lemma path_cons_of_le {lo : ℝ} (h : Valid lo x (mv :: ms)) {t : ℝ} (ht : t ≤ mv.stop) :
    path x (mv :: ms) t = during x mv t := by
  obtain ⟨-, -, -, -, -, h3⟩ := h
  rw [path, path_of_le h3 ht, sub_self, add_zero]

/-- After the first move the others are seen. -/
lemma path_cons_of_ge {lo : ℝ} (h : Valid lo x (mv :: ms)) {t : ℝ} (ht : mv.stop ≤ t) :
    path x (mv :: ms) t = path (after x mv) ms t := by
  obtain ⟨-, h2, -⟩ := h
  rw [path, during_eq_after h2 ht, add_sub_cancel]

lemma final_cons : final x (mv :: ms) = final (after x mv) ms := rfl

/-- There is time to spare before the first move and after the last. -/
lemma exists_margins : ∀ {lo : ℝ} {x : Fin m → ℝ × ℝ} {ms}, Valid lo x ms →
    ∃ s e, lo < s ∧ e < 1 ∧ (∀ t ≤ s, path x ms t = x) ∧ ∀ t, e ≤ t → path x ms t = final x ms
  | lo, x, [], h => ⟨1, 0, h.1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩
  | lo, x, mv :: ms, h => by
    obtain ⟨s, e, -, he, -, hfin⟩ := exists_margins h.2.2.2.2.2
    refine ⟨mv.start, max e mv.stop, h.1, max_lt he (valid_lo_lt_one h.2.2.2.2.2),
      fun t ht => ?_, fun t ht => ?_⟩
    · rw [path_cons_of_le h (ht.trans h.2.1.le), during_eq_self h.2.1 ht]
    · rw [path_cons_of_ge h ((le_max_right _ _).trans ht), final_cons,
        hfin t ((le_max_left _ _).trans ht)]

lemma contDiff_blend (mv : BraidMove m) : ContDiff ℝ ∞ (blend mv) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The positions vary smoothly. -/
lemma contDiff_path : ∀ (x : Fin m → ℝ × ℝ) (ms) (i : Fin m),
    ContDiff ℝ ∞ fun t => path x ms t i
  | _, [], _ => contDiff_const
  | x, mv :: ms, i => by
    simp only [path, Pi.add_apply, Pi.sub_apply]
    refine ContDiff.add ?_ ((contDiff_path _ ms i).sub contDiff_const)
    by_cases hi : i = mv.strand
    · subst hi
      simp only [during, Function.update_self]
      exact contDiff_const.add ((contDiff_blend mv).smul contDiff_const)
    · simp only [during, Function.update_of_ne hi]
      exact contDiff_const

/-- What the crossings of a schedule satisfy. -/
structure IsCrossingList (r : Fin m → ℝ → ℝ) (z : Fin m → ℝ → ℝ) (lo : ℝ)
    (l : List (GraphCrossing m)) (w : List (ℕ × Bool)) : Prop where
  sorted : l.Pairwise fun g g' => g.time < g'.time
  time_mem : ∀ g ∈ l, g.time ∈ Ioo lo 1
  upper_ne_lower : ∀ g ∈ l, g.upper ≠ g.lower
  meet : ∀ g ∈ l, r g.upper g.time = r g.lower g.time
  height_lt : ∀ g ∈ l, z g.lower g.time < z g.upper g.time
  transverse : ∀ g ∈ l, deriv (r g.upper) g.time ≠ deriv (r g.lower) g.time
  complete : ∀ t, ∀ i j, i ≠ j → r i t = r j t →
    ∃ g ∈ l, g.time = t ∧ ((g.upper = i ∧ g.lower = j) ∨ (g.upper = j ∧ g.lower = i))
  word_eq : l.map (fun g => ((Finset.univ.filter fun i => r g.upper g.time < r i g.time).card,
    decide (deriv (r g.lower) g.time < deriv (r g.upper) g.time))) = w

/-- The time at which a move reaches a radius strictly between the old and the new one. -/
lemma exists_blend_eq (h : mv.start < mv.stop) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ t ∈ Ioo mv.start mv.stop, blend mv t = c := by
  have hcont : ContinuousOn (blend mv) (Icc mv.start mv.stop) :=
    (contDiff_blend mv).continuous.continuousOn
  refine intermediate_value_Ioo h.le hcont ?_
  rwa [blend_eq_zero h le_rfl, blend_eq_one h le_rfl]

/-- The weight increases strictly during a move. -/
lemma blend_strictMonoOn (h : mv.start < mv.stop) :
    StrictMonoOn (blend mv) (Icc mv.start mv.stop) := fun s hs t ht hst => by
  have hd : 0 < mv.stop - mv.start := sub_pos.2 h
  refine smoothTransition_strictMonoOn ?_ ?_ (by gcongr) <;>
    constructor <;> [rw [le_div_iff₀ hd]; rw [div_le_iff₀ hd]; rw [le_div_iff₀ hd];
      rw [div_le_iff₀ hd]] <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- The weight has positive slope during a move. -/
lemma exists_hasDerivAt_blend (h : mv.start < mv.stop) {t : ℝ} (ht : t ∈ Ioo mv.start mv.stop) :
    ∃ d > 0, HasDerivAt (blend mv) d t := by
  have hd : 0 < mv.stop - mv.start := sub_pos.2 h
  have hs : 0 < (t - mv.start) / (mv.stop - mv.start) := div_pos (by linarith [ht.1]) hd
  have hs' : (t - mv.start) / (mv.stop - mv.start) < 1 := by
    rw [div_lt_one hd]; linarith [ht.2]
  refine ⟨_, mul_pos (deriv_smoothTransition_pos hs hs') (div_pos one_pos hd), ?_⟩
  exact ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t
    (((hasDerivAt_id t).sub_const mv.start).div_const _)

/-- The crossings during the first move, in the order of time. -/
lemma exists_crossings_head {lo : ℝ} (h : Valid lo x (mv :: ms)) :
    ∃ l : List (GraphCrossing m),
      l.Pairwise (fun g g' => g.time < g'.time) ∧
      (∀ g ∈ l, g.time ∈ Ioo mv.start mv.stop ∧ g.upper ≠ g.lower ∧
        (during x mv g.time g.upper).1 = (during x mv g.time g.lower).1 ∧
        (during x mv g.time g.lower).2 < (during x mv g.time g.upper).2 ∧
        deriv (fun t => (during x mv t g.upper).1) g.time ≠
          deriv (fun t => (during x mv t g.lower).1) g.time) ∧
      (∀ t ∈ Icc mv.start mv.stop, ∀ i j, i ≠ j →
        (during x mv t i).1 = (during x mv t j).1 →
        ∃ g ∈ l, g.time = t ∧ ((g.upper = i ∧ g.lower = j) ∨ (g.upper = j ∧ g.lower = i))) ∧
      l.map (fun g => ((Finset.univ.filter fun i =>
          (during x mv g.time g.upper).1 < (during x mv g.time i).1).card,
        decide (deriv (fun t => (during x mv t g.lower).1) g.time <
          deriv (fun t => (during x mv t g.upper).1) g.time))) = moveLevels x mv := by
  classical
  obtain ⟨-, hab, hinj, -, hz, h3⟩ := h
  obtain ⟨hinj', -⟩ := valid_injective h3
  set a := (x mv.strand).1 with ha
  set b := mv.target.1 with hb
  have hself : ∀ t, during x mv t mv.strand =
      x mv.strand + blend mv t • (mv.target - x mv.strand) := fun t => by simp [during]
  have hne : ∀ t j, j ≠ mv.strand → during x mv t j = x j := fun t j hj => by simp [during, hj]
  have hmover : ∀ t, (during x mv t mv.strand).1 = a + blend mv t * (b - a) := fun t => by
    simp [hself, a, b]
  by_cases hab' : b = a
  · have hst : ∀ t i, (during x mv t i).1 = (x i).1 := fun t i => by
      by_cases hi : i = mv.strand
      · rw [hi, hmover, hab', sub_self, mul_zero, add_zero]
      · rw [hne t i hi]
    have hp : passed x mv = ∅ := Finset.filter_eq_empty_iff.2 fun j _ => by
      show ¬ (_ ∧ ((a < _ ∧ _ < b) ∨ (b < _ ∧ _ < a)))
      rw [hab']
      rintro ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> linarith
    refine ⟨[], List.Pairwise.nil, fun g hg => absurd hg List.not_mem_nil, fun t _ i j hij he =>
      absurd (hinj (show (x i).1 = (x j).1 by rwa [hst, hst] at he)) hij, ?_⟩
    simp [moveLevels, hp]
  obtain ⟨hz2, hside⟩ := hz.resolve_left hab'
  have hΔ : b - a ≠ 0 := sub_ne_zero.2 hab'
  have hmovz : ∀ t, (during x mv t mv.strand).2 = (x mv.strand).2 := fun t => by
    simp [hself, hz2]
  -- the passed strands by their progress
  let P := passed x mv
  let q : Fin m → ℝ := fun j => ((x j).1 - a) / (b - a)
  have hq : ∀ j ∈ P, q j ∈ Ioo (0 : ℝ) 1 := fun j hj => by
    obtain ⟨-, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := Finset.mem_filter.1 hj
    · have : 0 < b - a := by show 0 < mv.target.1 - a; linarith
      exact ⟨div_pos (sub_pos.2 h1) this, (div_lt_one this).2 (sub_lt_sub_right h2 _)⟩
    · have : b - a < 0 := by show mv.target.1 - a < 0; linarith
      exact ⟨div_pos_of_neg_of_neg (sub_neg.2 h2) this,
        (div_lt_one_of_neg this).2 (sub_lt_sub_right h1 _)⟩
  have hqinj : Set.InjOn q P := fun i _ j _ e => hinj (by
    have := congrArg (· * (b - a) + a) e
    simpa [q, div_mul_cancel₀ _ hΔ] using this)
  let e : Fin P.card ≃ P := P.equivFin.symm
  let σ := Tuple.sort (q ∘ Subtype.val ∘ e)
  let p : Fin P.card → Fin m := fun i => (e (σ i)).1
  have hpP : ∀ i, p i ∈ P := fun i => (e (σ i)).2
  have hpinj : Function.Injective p :=
    (Subtype.val_injective.comp e.injective).comp σ.injective
  have hpsurj : ∀ j ∈ P, ∃ i, p i = j := fun j hj => ⟨σ.symm (e.symm ⟨j, hj⟩), by simp [p]⟩
  have hpmono : StrictMono (q ∘ p) :=
    ((Tuple.monotone_sort (q ∘ Subtype.val ∘ e)).strictMono_of_injective fun i j h =>
      hpinj (hqinj (hpP i) (hpP j) h))
  choose τ hτI hτ using fun i => exists_blend_eq hab (hq _ (hpP i))
  have hτmono : StrictMono τ := fun i j hij => by
    refine ((blend_strictMonoOn hab).lt_iff_lt (Ioo_subset_Icc_self (hτI i))
      (Ioo_subset_Icc_self (hτI j))).1 ?_
    rw [hτ, hτ]
    exact hpmono hij
  have hval : ∀ i, (during x mv (τ i) mv.strand).1 = (x (p i)).1 := fun i => by
    rw [hmover, hτ, div_mul_cancel₀ _ hΔ, add_sub_cancel]
  have hpne : ∀ i, p i ≠ mv.strand := fun i => (Finset.mem_filter.1 (hpP i)).2.1
  let up : Fin P.card → Fin m := fun i => if IsOver x mv then mv.strand else p i
  let down : Fin P.card → Fin m := fun i => if IsOver x mv then p i else mv.strand
  have hder : ∀ i, ∃ d, d ≠ 0 ∧ (0 < d ↔ a < b) ∧
      deriv (fun t => (during x mv t mv.strand).1) (τ i) = d ∧
      deriv (fun t => (during x mv t (p i)).1) (τ i) = 0 := fun i => by
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_blend hab (hτI i)
    refine ⟨d * (b - a), mul_ne_zero hd.ne' hΔ, by rw [mul_pos_iff_of_pos_left hd, sub_pos], ?_, ?_⟩
    · rw [funext hmover]
      exact ((hd'.mul_const _).const_add a).deriv
    · simp only [hne _ _ (hpne i), deriv_const]
  refine ⟨List.ofFn fun i => ⟨τ i, up i, down i⟩, List.pairwise_ofFn.2 fun i j hij => hτmono hij,
    fun g hg => ?_, fun t ht i j hij he => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
    obtain ⟨d, hd0, -, hd1, hd2⟩ := hder i
    simp only [up, down]
    by_cases ho : IsOver x mv
    · simp only [if_pos ho]
      refine ⟨hτI i, (hpne i).symm, ?_, ?_, by rw [hd1, hd2]; exact hd0⟩
      · rw [hval, hne _ _ (hpne i)]
      · rw [hmovz, hne _ _ (hpne i)]; exact ho _ (hpP i)
    · simp only [if_neg ho]
      refine ⟨hτI i, hpne i, ?_, ?_, by rw [hd1, hd2]; exact hd0.symm⟩
      · rw [hval, hne _ _ (hpne i)]
      · rw [hmovz, hne _ _ (hpne i)]; exact hside.resolve_left ho _ (hpP i)
  · have hkey : ∀ j, j ≠ mv.strand → (during x mv t mv.strand).1 = (x j).1 →
        ∃ i, p i = j ∧ τ i = t := by
      intro j hj he
      rw [hmover] at he
      have hs : blend mv t = q j := by
        simp only [q, ← he, add_sub_cancel_left, mul_div_cancel_right₀ _ hΔ]
      have h0 : blend mv t ≠ 0 := fun h0 => hj (hinj (by simp [h0] at he; exact he.symm))
      have h1 : blend mv t ≠ 1 := fun h1 => hj (hinj' (by
        simp [after, Function.update_of_ne hj, ← he, h1, a, b]))
      have hm := blend_mem mv t
      have hjP : j ∈ P := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, ?_⟩
        have l0 := lt_of_le_of_ne hm.1 (Ne.symm h0)
        have l1 := lt_of_le_of_ne hm.2 h1
        rcases lt_or_gt_of_ne hab' with hlt | hgt
        · exact .inr ⟨by show b < _; rw [← he]; nlinarith, by show _ < a; rw [← he]; nlinarith⟩
        · exact .inl ⟨by show a < _; rw [← he]; nlinarith, by show _ < b; rw [← he]; nlinarith⟩
      obtain ⟨i, hi⟩ := hpsurj j hjP
      refine ⟨i, hi, (blend_strictMonoOn hab).injOn (Ioo_subset_Icc_self (hτI i)) ht ?_⟩
      rw [hτ, hs, hi]
    by_cases hi : i = mv.strand
    · subst hi
      rw [hne t j hij.symm] at he
      obtain ⟨l, hl, hlt⟩ := hkey j hij.symm he
      refine ⟨_, List.mem_ofFn.2 ⟨l, rfl⟩, hlt, ?_⟩
      simp only [up, down, hl]
      split_ifs <;> simp
    · by_cases hj : j = mv.strand
      · subst hj
        rw [hne t i hi] at he
        obtain ⟨l, hl, hlt⟩ := hkey i hi he.symm
        refine ⟨_, List.mem_ofFn.2 ⟨l, rfl⟩, hlt, ?_⟩
        simp only [up, down, hl]
        split_ifs <;> simp
      · rw [hne t i hi, hne t j hj] at he
        exact absurd (hinj he) hij
  · have hlev : ∀ i, (Finset.univ.filter fun l =>
        (x (p i)).1 < (during x mv (τ i) l).1).card =
        if a < b then outside x mv - 1 - i else outside x mv + i := by
      intro i
      set S := Finset.univ.filter fun l => (x (p i)).1 < (during x mv (τ i) l).1
      have hS : ∀ l, l ∈ S ↔ l ≠ mv.strand ∧ (x (p i)).1 < (x l).1 := fun l => by
        by_cases hl : l = mv.strand
        · simp [S, hl, hval]
        · simp [S, hl, hne _ _ hl]
      have hcmp : ∀ j, q (p i) < q (p j) ↔ i < j := fun j => hpmono.lt_iff_lt
      let O := Finset.univ.filter fun l => a < (x l).1
      rcases lt_or_gt_of_ne hab' with hlt | hgt
      · rw [if_neg (by linarith)]
        let T := (Finset.univ.filter fun j => j < i).image p
        have hT : S = O ∪ T := Finset.ext fun l => by
          rw [hS, Finset.mem_union]
          refine ⟨fun ⟨hl, hlo⟩ => ?_, ?_⟩
          · by_cases hla : a < (x l).1
            · exact .inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hla⟩)
            · have hla' : (x l).1 < a := lt_of_le_of_ne (not_lt.1 hla) fun e => hl (hinj e)
              have hp := (Finset.mem_filter.1 (hpP i)).2.2
              obtain ⟨j, rfl⟩ := hpsurj l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, .inr
                ⟨by rcases hp with hp | hp <;> linarith [hp.1, hp.2], hla'⟩⟩)
              refine .inr (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
              refine hpmono.lt_iff_lt.1 ((div_lt_div_right_of_neg (by linarith)).2 ?_)
              linarith
          · rintro (hl | hl)
            · have hla := (Finset.mem_filter.1 hl).2
              have hp := (Finset.mem_filter.1 (hpP i)).2.2
              exact ⟨fun e => lt_irrefl a (by rwa [e] at hla), by
                rcases hp with hp | hp <;> linarith [hp.1, hp.2]⟩
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
              refine ⟨hpne j, ?_⟩
              have := hpmono (Finset.mem_filter.1 hj).2
              simp only [Function.comp, q] at this
              rw [div_lt_div_right_of_neg (by linarith)] at this
              linarith
        rw [hT, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hpinj,
          Finset.filter_gt_eq_Iio, Fin.card_Iio]
        · rfl
        · exact Finset.disjoint_left.2 fun l hl hl' => by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl'
            have h1 := (Finset.mem_filter.1 hl).2
            have hp := (Finset.mem_filter.1 (hpP j)).2.2
            rcases hp with hp | hp <;> linarith [hp.1, hp.2]
      · rw [if_pos (by linarith)]
        let T := (Finset.univ.filter fun j => j ≤ i).image p
        have hT : S = O \ T := Finset.ext fun l => by
          rw [hS, Finset.mem_sdiff, Finset.mem_filter]
          refine ⟨fun ⟨hl, hlo⟩ => ⟨⟨Finset.mem_univ _, ?_⟩, fun hlT => ?_⟩,
            fun ⟨⟨_, hla⟩, hlT⟩ => ⟨fun e => lt_irrefl a (by rwa [e] at hla), ?_⟩⟩
          · have hp := (Finset.mem_filter.1 (hpP i)).2.2
            rcases hp with hp | hp <;> linarith [hp.1, hp.2]
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hlT
            have := (hcmp j).not.2 (not_lt.2 (Finset.mem_filter.1 hj).2)
            simp only [q] at this
            rw [div_lt_div_iff_of_pos_right (by linarith)] at this
            linarith
          · by_contra hle
            rw [not_lt] at hle
            have hp := (Finset.mem_filter.1 (hpP i)).2.2
            obtain ⟨j, rfl⟩ := hpsurj l (Finset.mem_filter.2 ⟨Finset.mem_univ _,
              fun e => lt_irrefl a (by rwa [e] at hla), .inl
              ⟨hla, by rcases hp with hp | hp <;> linarith [hp.1, hp.2]⟩⟩)
            refine hlT (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
            refine hpmono.le_iff_le.1 ?_
            simp only [Function.comp, q]
            rw [div_le_div_iff_of_pos_right (by linarith)]
            linarith
        rw [hT, Finset.card_sdiff_of_subset, Finset.card_image_of_injective _ hpinj,
          Finset.filter_ge_eq_Iic, Fin.card_Iic]
        · simp only [outside, O, a]; omega
        · intro l hl
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
          have hp := (Finset.mem_filter.1 (hpP j)).2.2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            rcases hp with hp | hp <;> linarith [hp.1, hp.2]⟩
    rw [moveLevels, List.map_ofFn]
    apply List.ext_getElem
    · split <;> simp [P]
    intro i h1 h2
    have hi : i < P.card := by simpa using h1
    obtain ⟨d, hd0, hdiff, hd1, hd2⟩ := hder ⟨i, hi⟩
    have hr : (during x mv (τ ⟨i, hi⟩) (up ⟨i, hi⟩)).1 = (x (p ⟨i, hi⟩)).1 := by
      simp only [up]; split_ifs
      · exact hval _
      · rw [hne _ _ (hpne _)]
    simp only [List.getElem_ofFn, Function.comp, hr, hlev, ← ha, ← hb]
    by_cases hlt : a < b
    · have hd : 0 < d := hdiff.2 hlt
      simp only [if_pos hlt, List.getElem_map, List.getElem_range]
      by_cases ho : IsOver x mv <;> simp [up, down, ho, hd1, hd2, hd, hd.le]
    · have hd : d < 0 := lt_of_le_of_ne (not_lt.1 (mt hdiff.1 hlt)) hd0
      simp only [if_neg hlt, List.getElem_map, List.getElem_range]
      by_cases ho : IsOver x mv <;> simp [up, down, ho, hd1, hd2, hd, hd.le]

/-- A valid schedule has a list of its crossings, with the letters of the schedule. -/
lemma exists_isCrossingList : ∀ {lo : ℝ} {x : Fin m → ℝ × ℝ} {ms}, Valid lo x ms →
    ∃ l, IsCrossingList (fun i t => (path x ms t i).1) (fun i t => (path x ms t i).2) lo l
      (levels x ms)
  | _, _, [], h => ⟨[], List.Pairwise.nil, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ hij he => absurd (h.2.1 he) hij, rfl⟩
  | lo, x, mv :: ms, h => by
    classical
    obtain ⟨l₂, H⟩ := exists_isCrossingList h.2.2.2.2.2
    obtain ⟨l₁, hs, hp, hc, hw⟩ := exists_crossings_head h
    have hlt1 := valid_lo_lt_one h.2.2.2.2.2
    have hge : ∀ g ∈ l₂, (∀ i, path x (mv :: ms) g.time i = path (after x mv) ms g.time i) ∧
        ∀ i, deriv (fun t => (path x (mv :: ms) t i).1) g.time =
          deriv (fun t => (path (after x mv) ms t i).1) g.time := fun g hg => by
      have ht := (H.time_mem g hg).1
      refine ⟨fun i => by rw [path_cons_of_ge h ht.le], fun i => Filter.EventuallyEq.deriv_eq ?_⟩
      filter_upwards [eventually_gt_nhds ht] with t ht'
      rw [path_cons_of_ge h ht'.le]
    have hle : ∀ g ∈ l₁, (∀ i, path x (mv :: ms) g.time i = during x mv g.time i) ∧
        ∀ i, deriv (fun t => (path x (mv :: ms) t i).1) g.time =
          deriv (fun t => (during x mv t i).1) g.time := fun g hg => by
      have ht := (hp g hg).1.2
      refine ⟨fun i => by rw [path_cons_of_le h ht.le], fun i => Filter.EventuallyEq.deriv_eq ?_⟩
      filter_upwards [eventually_lt_nhds ht] with t ht'
      rw [path_cons_of_le h ht'.le]
    refine ⟨l₁ ++ l₂, ?_, ?_, ?_, ?_, ?_, ?_, fun t i j hij he => ?_, ?_⟩
    · exact List.pairwise_append.2 ⟨hs, H.sorted, fun g hg g' hg' =>
        (hp g hg).1.2.trans (H.time_mem g' hg').1⟩
    all_goals try (intro g hg; rcases List.mem_append.1 hg with hg | hg)
    · exact ⟨h.1.trans (hp g hg).1.1, (hp g hg).1.2.trans hlt1⟩
    · exact ⟨(h.1.trans h.2.1).trans (H.time_mem g hg).1, (H.time_mem g hg).2⟩
    · exact (hp g hg).2.1
    · exact H.upper_ne_lower g hg
    · simp only [(hle g hg).1]; exact (hp g hg).2.2.1
    · simp only [(hge g hg).1]; exact H.meet g hg
    · simp only [(hle g hg).1]; exact (hp g hg).2.2.2.1
    · simp only [(hge g hg).1]; exact H.height_lt g hg
    · simp only [(hle g hg).2]; exact (hp g hg).2.2.2.2
    · simp only [(hge g hg).2]; exact H.transverse g hg
    · rcases le_or_gt t mv.stop with ht | ht
      · rcases le_or_gt t mv.start with ht' | ht'
        · simp only [path_cons_of_le h ht, during_eq_self h.2.1 ht'] at he
          exact absurd (h.2.2.1 he) hij
        · simp only [path_cons_of_le h ht] at he
          obtain ⟨g, hg, hg'⟩ := hc t ⟨ht'.le, ht⟩ i j hij he
          exact ⟨g, List.mem_append_left _ hg, hg'⟩
      · simp only [path_cons_of_ge h ht.le] at he
        obtain ⟨g, hg, hg'⟩ := H.complete t i j hij he
        exact ⟨g, List.mem_append_right _ hg, hg'⟩
    · rw [List.map_append, levels, ← hw, ← H.word_eq]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun g hg => ?_)
        (List.map_congr_left fun g hg => ?_)
      · simp only [(hle g hg).1, (hle g hg).2]
      · simp only [(hge g hg).1, (hge g hg).2]

/-- At every time the strands are at a state or inside one move. -/
lemma path_cases : ∀ {lo : ℝ} {x : Fin m → ℝ × ℝ} {ms}, Valid lo x ms → ∀ t,
    (∃ pre suf, ms = pre ++ suf ∧ path x ms t = final x pre) ∨
      ∃ pre mv suf, ms = pre ++ mv :: suf ∧ t ∈ Ioo mv.start mv.stop ∧
        path x ms t = during (final x pre) mv t
  | _, x, [], _, _ => .inl ⟨[], [], rfl, rfl⟩
  | lo, x, mv :: ms, h, t => by
    rcases le_or_gt t mv.start with ht | ht
    · exact .inl ⟨[], _, rfl, by
        rw [path_cons_of_le h (ht.trans h.2.1.le), during_eq_self h.2.1 ht]; rfl⟩
    rcases lt_or_ge t mv.stop with ht' | ht'
    · exact .inr ⟨[], mv, ms, rfl, ⟨ht, ht'⟩, path_cons_of_le h ht'.le⟩
    rw [path_cons_of_ge h ht']
    rcases path_cases h.2.2.2.2.2 t with ⟨p, s, e, e'⟩ | ⟨p, mv', s, e, e', e''⟩
    · exact .inl ⟨mv :: p, s, by rw [e]; rfl, e'⟩
    · exact .inr ⟨mv :: p, mv', s, by rw [e]; rfl, e', e''⟩

/-- A change of the height alone, or of the radius alone, keeps a position between two ends. -/
lemma during_apply (t : ℝ) (i : Fin m) : during x mv t i =
    (x i + (if i = mv.strand then blend mv t else 0) • (mv.target - x i)) := by
  by_cases hi : i = mv.strand
  · subst hi; simp [during]
  · simp [during, hi]

variable (x ms) in
/-- One coordinate of the positions, repeated in every turn. -/
def periodicPart (f : ℝ × ℝ → ℝ) (i : Fin m) (t : ℝ) : ℝ := f (path x ms (Int.fract t) i)

lemma periodic_periodicPart (f : ℝ × ℝ → ℝ) (i : Fin m) :
    Function.Periodic (periodicPart x ms f i) 1 := fun t => by simp [periodicPart]

lemma periodicPart_eq (f : ℝ × ℝ → ℝ) (i : Fin m) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    periodicPart x ms f i t = f (path x ms t i) := by
  rw [periodicPart, Int.fract_eq_self.2 ht]

lemma contDiff_periodicPart (h : Valid 0 x ms) (hc : final x ms = x) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin m) : ContDiff ℝ ∞ (periodicPart x ms f i) := by
  obtain ⟨s, e, hs, he, hps, hpe⟩ := exists_margins h
  have hd : 0 < min s (1 - e) := lt_min hs (by linarith)
  have : periodicPart x ms f i = fun t =>
      Braiding.periodize 0 (fun u => f (path x ms u i) - f (x i)) t + f (x i) := by
    funext t; simp [periodicPart, Braiding.periodize]
  rw [this]
  refine (Braiding.contDiff_periodize hd (fun u hu => ?_) (fun u hu => ?_)
    ((hf.comp (contDiff_path x ms i)).sub contDiff_const)).add contDiff_const
  · show f (path x ms u i) - f (x i) = 0
    rw [hps u (by linarith [min_le_left s (1 - e)]), sub_self]
  · show f (path x ms u i) - f (x i) = 0
    rw [hpe u (by linarith [min_le_right s (1 - e)]), hc, sub_self]

lemma deriv_periodicPart (f : ℝ × ℝ → ℝ) (i : Fin m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (periodicPart x ms f i) t = deriv (fun u => f (path x ms u i)) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact periodicPart_eq f i (Ioo_subset_Ico_self hu)

lemma path_radius_pos (h : Valid 0 x ms) (t : ℝ) (i : Fin m) : 0 < (path x ms t i).1 := by
  have key : ∀ {lo : ℝ} {x : Fin m → ℝ × ℝ} {ms}, Valid lo x ms → ∀ pre suf, ms = pre ++ suf →
      ∀ i, 0 < (final x pre i).1 := by
    intro lo x ms h pre
    induction pre generalizing lo x ms with
    | nil => exact fun _ _ => (valid_injective h).2
    | cons a pre ih =>
      intro suf e
      subst e
      exact ih h.2.2.2.2.2 suf rfl
  rcases path_cases h t with ⟨p, s, e, e'⟩ | ⟨p, mv, s, e, -, e'⟩
  · rw [e']; exact key h p s e i
  · have h0 := key h p _ e i
    have h1 := key h (p ++ [mv]) s (by simp [e]) i
    rw [e', during_apply]
    have e1 : final x (p ++ [mv]) i = if i = mv.strand then mv.target else final x p i := by
      simp [final, List.foldl_append, after, Function.update_apply]
    rw [e1] at h1
    split_ifs with hi
    · rw [if_pos hi] at h1
      have hb := blend_mem mv t
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      rcases hb.1.eq_or_lt with e2 | e2
      · rw [← e2]; linarith
      · nlinarith [hb.2]
    · simpa using h0

/-- The braided graphs of a valid schedule that closes up. -/
def graphs (h : Valid 0 x ms) (hc : final x ms = x) : BraidedGraphs m :=
  have H := (exists_isCrossingList h).choose_spec
  have hI : ∀ g ∈ (exists_isCrossingList h).choose, g.time ∈ Ico (0 : ℝ) 1 := fun g hg =>
    Ioo_subset_Ico_self (H.time_mem g hg)
  { radius := periodicPart x ms Prod.fst
    height := periodicPart x ms Prod.snd
    crossings := (exists_isCrossingList h).choose
    contDiff_radius := contDiff_periodicPart h hc contDiff_fst
    contDiff_height := contDiff_periodicPart h hc contDiff_snd
    periodic_radius := periodic_periodicPart _
    periodic_height := periodic_periodicPart _
    radius_pos := fun i t => path_radius_pos h _ i
    time_mem := hI
    sorted := H.sorted
    upper_ne_lower := H.upper_ne_lower
    meet := fun g hg => by simp only [periodicPart_eq _ _ (hI g hg)]; exact H.meet g hg
    height_lt := fun g hg => by simp only [periodicPart_eq _ _ (hI g hg)]; exact H.height_lt g hg
    transverse := fun g hg => by
      simp only [deriv_periodicPart _ _ (H.time_mem g hg)]; exact H.transverse g hg
    complete := fun t ht i j hij he => by
      simp only [periodicPart_eq _ _ ht] at he
      exact H.complete t i j hij he }

/-- The word of the graphs of a schedule consists of the letters of the schedule. -/
theorem word_graphs (h : Valid 0 x ms) (hc : final x ms = x) :
    (graphs h hc).word = levels x ms := by
  have H := (exists_isCrossingList h).choose_spec
  rw [← H.word_eq]
  refine List.map_congr_left fun g hg => Prod.ext ?_ ?_
  · simp only [BraidedGraphs.letter, graphs,
      periodicPart_eq _ _ (Ioo_subset_Ico_self (H.time_mem g hg))]
  · simp only [BraidedGraphs.letter, graphs, deriv_periodicPart _ _ (H.time_mem g hg)]

/-- The strands of the graphs are those of the path, turn after turn. -/
lemma graphs_position (h : Valid 0 x ms) (hc : final x ms = x) (i : Fin m) (t : ℝ) :
    ((graphs h hc).radius i t, (graphs h hc).height i t) = path x ms (Int.fract t) i :=
  rfl

end BraidSchedule

end Canon
