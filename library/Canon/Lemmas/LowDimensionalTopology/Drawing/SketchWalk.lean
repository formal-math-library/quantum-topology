/-
The closed walk through the paths of a sketch along a strand.
-/
import Canon.Lemmas.LowDimensionalTopology.Drawing.Sketch
import Canon.Lemmas.LowDimensionalTopology.Drawing.Walk
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Prod

/-!
# The walk of a sketch

If one closed strand passes all darts, the paths of a sketch of the whole code, set one after the
other, form a closed rectilinear walk.  It turns exactly at the corners of the sketch and runs
straight through the crossings.

## Main results

* `LowDimensionalTopology.Sketch.IsValid.exists_walk`: the walk.
-/

open Multiset Diagram.Realization

noncomputable section

namespace LowDimensionalTopology.Sketch

variable {c m : ℕ} [NeZero m] {edge : Fin c × ZMod 4 → Fin c × ZMod 4} {over : Fin c → Bool}
  {s : Sketch c}

/-- Neighbours of a run. -/
private theorem isRun_getElem : ∀ {l : List (ℝ × ℝ)}, IsRun l → ∀ i (h : i + 1 < l.length),
    Axis l[i] l[i + 1] ∧ ∀ h2 : i + 2 < l.length,
      (l[i].1 = l[i + 1].1 ↔ l[i + 1].1 ≠ (l[i + 2]'h2).1)
  | [], h, _, _ => h.elim
  | [_], h, _, _ => h.elim
  | [_, _], h, 0, _ => ⟨h, fun h2 => absurd h2 (lt_irrefl 2)⟩
  | [_, _], _, i + 1, hi => absurd hi (by simp)
  | _ :: _ :: _ :: _, h, 0, _ => ⟨h.1, fun _ => h.2.1⟩
  | _ :: Q :: R :: l, h, i + 1, hi => by
    have := isRun_getElem (l := Q :: R :: l) h.2.2 i (Nat.lt_of_succ_lt_succ hi)
    simpa [Nat.add_right_comm i 1 2] using this

/-- The first step of a run that leaves in a direction. -/
private theorem towards_first {l : List (ℝ × ℝ)} {r : ZMod 4} (h : Leaves (dirVec r) l) :
    ∃ h0 : 1 < l.length, Towards r l[0] l[1] := by
  obtain ⟨-, P, Q, rest, rfl, ht⟩ := h
  exact ⟨by simp, ht⟩

/-- The last step of a run that, read backwards, leaves against a direction. -/
private theorem towards_last {l : List (ℝ × ℝ)} {r : ZMod 4}
    (h : Leaves (dirVec (r + 2)) l.reverse) {i : ℕ} (hi : i + 2 = l.length) :
    Towards r l[i] l[i + 1] := by
  obtain ⟨_, ht⟩ := towards_first h
  simp only [List.getElem_reverse] at ht
  simp only [show l.length - 1 - 0 = i + 1 by omega, show l.length - 1 - 1 = i by omega] at ht
  obtain ⟨t, ht0, e⟩ := ht
  refine ⟨t, ht0, ?_⟩
  have hneg : ∀ r : ZMod 4, dirVec (r + 2) = -dirVec r := fun r => by
    have hr : ∀ r : ZMod 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
    rcases hr r with rfl | rfl | rfl | rfl <;> simp +decide [dirVec]
  rw [e, hneg, smul_neg, neg_add_cancel_right]

/-- **The walk of a sketch.**  For darts `d` in the order of a strand through all darts, a walk
passes the crossing of `d t` at `off t`, leaving it in the direction of the dart, has the corners of
the sketch in between, and shows neighbours on a path as neighbouring corners. -/
theorem IsValid.exists_walk (h : s.IsValid edge over Finset.univ []) {d : Fin m → Fin c × ZMod 4}
    (hee : ∀ x, edge (edge x) = x) (hd : ∀ t, edge (d t) = ((d (t + 1)).1, (d (t + 1)).2 + 2))
    (hbij : Function.Bijective fun x : Fin m × Bool => if x.2 then d x.1 else edge (d x.1)) :
    ∃ (N : ℕ) (Z : ℤ → ℝ × ℝ) (C : ℤ → Prop) (_ : DecidablePred C) (off : Fin m → ℤ),
      IsWalk N Z C ∧
      ((Finset.range N).filter fun k : ℕ => C (k : ℤ)).val.map (fun k : ℕ => Z (k : ℤ)) = s.pts ∧
      StrictMono off ∧ (∀ t, 0 ≤ off t ∧ off t < N) ∧
      (∀ k : ℤ, 0 ≤ k → k < N → (C k ↔ ∀ t, off t ≠ k)) ∧
      (∀ t, Z (off t) = s.pos (d t).1 ∧
        Towards ((d t).2 - s.top (d t).1) (Z (off t)) (Z (off t + 1))) ∧
      ∀ t P Q, [P, Q] <:+: s.path (d t) → ∃ k, off t < k ∧ k + 1 < N ∧ Z k = P ∧ Z (k + 1) = Q ∧
        ∀ l, off t < l → l ≤ k + 1 → C l := by
  classical
  let f : ℕ → Fin c × ZMod 4 := fun t => d (Fin.ofNat m t)
  have hf : ∀ t, edge (f t) = ((f (t + 1)).1, (f (t + 1)).2 + 2) := fun t => by
    show edge (d (Fin.ofNat m t)) = _
    rw [hd]
    have e : Fin.ofNat m t + 1 = Fin.ofNat m (t + 1) := by
      apply Fin.ext
      simp [Fin.val_add]
    rw [e]
  have hfm : ∀ t, f (t + m) = f t := fun t => congrArg d (Fin.ext (by simp))
  let len : ℕ → ℕ := fun t => (s.path (f t)).length + 1
  let off : ℕ → ℕ := fun t => ∑ l ∈ Finset.range t, len l
  let R : ℕ → List (ℝ × ℝ) := fun t =>
    s.pos (f t).1 :: (s.path (f t) ++ [s.pos (f (t + 1)).1])
  have hsucc : ∀ t, off (t + 1) = off t + len t := fun t => Finset.sum_range_succ _ _
  have hmono : StrictMono off := strictMono_nat_of_lt_succ fun t => by
    rw [hsucc]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  set N := off m
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) (hmono (Nat.pos_of_ne_zero (NeZero.ne m)))
  have hoffm : ∀ t, off (t + m) = off t + N := by
    intro t
    induction t with
    | zero => simp only [zero_add]; exact (Nat.zero_add _).symm.trans (by simp [off, N])
    | succ t ih =>
      rw [Nat.add_right_comm, hsucc, hsucc, ih]
      simp only [len, hfm]
      omega
  -- the path along a dart leaves and arrives in the directions of the darts
  have hleaves : ∀ t, Leaves (dirVec ((f t).2 - s.top (f t).1)) (R t) ∧
      Leaves (dirVec ((f (t + 1)).2 - s.top (f (t + 1)).1 + 2)) (R t).reverse := by
    intro t
    have hact : ∀ x, Active (Finset.univ : Finset (Fin c)) [] x :=
      fun x => Or.inl (Finset.mem_univ _)
    have h1 := h.leaves (f t) (hact _) (s.height + 1) (s.height + 1) (by linarith) (by linarith)
    simp only [dir, start, Finset.mem_univ, if_true] at h1
    rw [show (edge (f t)).1 = (f (t + 1)).1 by rw [hf]] at h1
    refine ⟨h1, ?_⟩
    have h2 := h.leaves (edge (f t)) (hact _) (s.height + 1) (s.height + 1) (by linarith)
      (by linarith)
    simp only [dir, start, Finset.mem_univ, if_true] at h2
    rw [hee, h.path_edge, hf] at h2
    simpa [R, add_sub_right_comm] using h2
  have hlen : ∀ t, (R t).length = len t + 1 := fun t => by simp [R, len]
  -- the points
  let idx : ℕ → ℕ := fun k => Nat.findGreatest (fun t => off t ≤ k) k
  have hidx : ∀ t i, i < len t → idx (off t + i) = t := by
    intro t i hi
    refine (Nat.findGreatest_eq_iff).2
      ⟨(hmono.id_le t).trans (Nat.le_add_right _ _), fun _ => Nat.le_add_right _ _,
        fun u hu _ hle => ?_⟩
    have := hmono.monotone (show t + 1 ≤ u from hu)
    rw [hsucc] at this
    omega
  have hdec : ∀ k, ∃ t i, i < len t ∧ off t + i = k := by
    intro k
    have h0 : off (idx k) ≤ k :=
      Nat.findGreatest_spec (P := fun t => off t ≤ k) (Nat.zero_le k) (by simp [off])
    refine ⟨idx k, k - off (idx k), ?_, by omega⟩
    by_contra! hlt
    have hle : off (idx k + 1) ≤ k := by rw [hsucc]; omega
    exact absurd (Nat.le_findGreatest (P := fun t => off t ≤ k)
      ((hmono.id_le _).trans hle) hle) (Nat.not_succ_le_self _)
  let Zn : ℕ → ℝ × ℝ := fun k => (R (idx k)).getD (k - off (idx k)) 0
  have hZn : ∀ t i (hi : i ≤ len t), Zn (off t + i) = (R t)[i]'(by rw [hlen]; omega) := by
    intro t i hi
    rcases hi.lt_or_eq with g | rfl
    · simp only [Zn, hidx t i g, Nat.add_sub_cancel_left]
      exact List.getD_eq_getElem _ _ _
    · have h0 := hidx (t + 1) 0 (Nat.succ_pos _)
      rw [Nat.add_zero] at h0
      rw [← hsucc]
      simp only [Zn, h0, Nat.sub_self]
      simp [R, len, List.getElem_append_right]
  have hperiod : ∀ k, Zn (k + N) = Zn k := by
    intro k
    obtain ⟨t, i, hi, rfl⟩ := hdec k
    rw [Nat.add_right_comm, ← hoffm, hZn _ _ (by simpa [len, hfm] using hi.le), hZn _ _ hi.le]
    simp [R, hfm, Nat.add_right_comm t m 1]
  let Cn : ℕ → Prop := fun k => ∀ t, off t ≠ k
  have hCn : ∀ t i, i < len t → (Cn (off t + i) ↔ i ≠ 0) := by
    intro t i hi
    refine ⟨fun g e => g t (by omega), fun g u e => ?_⟩
    rcases le_or_gt u t with hu | hu
    · have := hmono.monotone hu; omega
    · have := hmono.monotone (show t + 1 ≤ u from hu)
      rw [hsucc] at this
      omega
  have hCper : ∀ k, Cn (k + N) ↔ Cn k := by
    intro k
    obtain ⟨t, i, hi, rfl⟩ := hdec k
    rw [Nat.add_right_comm, ← hoffm, hCn _ _ hi, hCn _ _ (by simpa [len, hfm] using hi)]
  have hNz : (0 : ℤ) < N := Int.natCast_pos.2 hN
  let red : ℤ → ℕ := fun k => (k % N).toNat
  have hred : ∀ k (i : ℕ),
      (Zn (red (k + i)) = Zn (red k + i)) ∧ (Cn (red (k + i)) ↔ Cn (red k + i)) := by
    have hmod : ∀ K, Zn (K % N) = Zn K ∧ (Cn (K % N) ↔ Cn K) := by
      intro K
      conv => congr <;> (rhs; rw [← Nat.mod_add_div K N])
      induction K / N with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hperiod, hCper]; exact ih
    intro k i
    have e : red (k + i) = (red k + i) % N := by
      apply Int.natCast_inj.1
      simp only [red]
      push_cast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hNz.ne'),
        Int.toNat_of_nonneg (Int.emod_nonneg _ hNz.ne'), Int.emod_add_emod]
    rw [e]
    exact hmod _
  have hredk : ∀ K : ℕ, K < N → red K = K := fun K hK => by
    simp [red, Int.emod_eq_of_lt (Int.natCast_nonneg K) (Int.ofNat_lt.2 hK)]
  have haxis : ∀ K, Axis (Zn K) (Zn (K + 1)) ∧
      (Cn (K + 1) → ((Zn K).1 = (Zn (K + 1)).1 ↔ (Zn (K + 1)).1 ≠ (Zn (K + 2)).1)) ∧
      (¬ Cn (K + 1) →
        ∃ r, Towards r (Zn K) (Zn (K + 1)) ∧ Towards r (Zn (K + 1)) (Zn (K + 2))) := by
    intro K
    obtain ⟨t, i, hi, rfl⟩ := hdec K
    have hr := isRun_getElem (hleaves t).1.1
    have hi1 : i + 1 < (R t).length := by rw [hlen]; omega
    obtain ⟨ha, hturn⟩ := hr i hi1
    rw [Nat.add_assoc, Nat.add_assoc, hZn t i hi.le, hZn t (i + 1) hi]
    refine ⟨ha, fun hC => ?_, fun hC => ?_⟩
    · rcases (show i + 1 ≤ len t from hi).lt_or_eq with g | g
      · rw [hZn t (i + 2) g]
        exact hturn _
      · exact absurd hC (fun hC => hC (t + 1) (by rw [hsucc]; omega))
    · have g : i + 1 = len t := by
        by_contra g
        exact hC ((hCn t (i + 1) (by omega)).2 (Nat.succ_ne_zero _))
      refine ⟨(f (t + 1)).2 - s.top (f (t + 1)).1, ?_, ?_⟩
      · exact towards_last (hleaves t).2 (by rw [hlen]; omega)
      · rw [show off t + (i + 2) = off (t + 1) + 1 by rw [hsucc]; omega,
          hZn (t + 1) 1 (Nat.succ_pos _)]
        obtain ⟨_, this⟩ := towards_first (hleaves (t + 1)).1
        simpa [R, g, len, List.getElem_append_right] using this
  let Z : ℤ → ℝ × ℝ := fun k => Zn (red k)
  let C : ℤ → Prop := fun k => Cn (red k)
  refine ⟨N, Z, C, Classical.decPred _, fun t => (off t.val : ℤ), ⟨hN, fun k => ?_, fun k => ?_,
      fun k => ?_, fun k => ?_, fun k => ?_⟩, ?_, ?_, fun t => ?_, fun k h0 h1 => ?_, fun t => ?_,
    ?_⟩
  · exact congrArg Zn (by simp [red])
  · simp [C, red]
  · rw [show Z (k + 1) = Zn (red k + 1) from (hred k 1).1]
    exact (haxis _).1
  · rw [show Z (k + 1) = Zn (red k + 1) from (hred k 1).1,
      show Z (k + 2) = Zn (red k + 2) from (hred k 2).1]
    exact fun hC => (haxis _).2.1 ((hred k 1).2.1 hC)
  · rw [show Z (k + 1) = Zn (red k + 1) from (hred k 1).1,
      show Z (k + 2) = Zn (red k + 2) from (hred k 2).1]
    exact fun hC => (haxis _).2.2 fun g => hC ((hred k 1).2.2 g)
  · have hsum : ∀ t, ((Multiset.range (off t)).filter fun k => Cn k).map Zn =
        ∑ l ∈ Finset.range t, (↑(s.path (f l)) : Multiset (ℝ × ℝ)) := by
      intro t
      induction t with
      | zero => simp [off]
      | succ t ih =>
        rw [hsucc, Multiset.range_add, Multiset.filter_add, Multiset.map_add, ih,
          Finset.sum_range_succ]
        congr 1
        rw [Multiset.filter_map, Multiset.map_map, Multiset.range, Multiset.filter_coe,
          Multiset.map_coe]
        refine congrArg _ ?_
        simp only [len, List.range_succ_eq_map]
        rw [List.filter_cons_of_neg (by simp [Cn]),
          List.filter_eq_self.2 fun i hi => ?_, List.map_map]
        · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
          rw [hZn t (i + 1) (by simp [len]; omega)]
          simp [R, List.getElem_append_left, h2]
        · simp only [List.mem_map, List.mem_range] at hi
          obtain ⟨i, hi, rfl⟩ := hi
          simpa using (hCn t (i + 1) (Nat.succ_lt_succ hi)).2 (Nat.succ_ne_zero i)
    have hpts : s.pts = ∑ t : Fin m, (↑(s.path (d t)) : Multiset (ℝ × ℝ)) := by
      have e := h.sum_path
      rw [← hbij.sum_comp (g := fun x => (↑(s.path x) : Multiset (ℝ × ℝ))),
        Fintype.sum_prod_type] at e
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, h.path_edge,
        Multiset.coe_reverse, Finset.sum_add_distrib] at e
      refine Multiset.ext.2 fun a => ?_
      have := congrArg (Multiset.count a) e
      rw [two_nsmul, Multiset.count_add, Multiset.count_add] at this
      omega
    have e := hsum m
    rw [← Fin.sum_univ_eq_sum_range fun t => (↑(s.path (f t)) : Multiset (ℝ × ℝ))] at e
    simp only [f, Fin.ofNat_eq_cast, Fin.cast_val_eq_self] at e
    rw [hpts, ← e, Finset.filter_val, Finset.range_val]
    have hK : ∀ K ∈ Multiset.range N, C (K : ℤ) ↔ Cn K := fun K hK => by
      show Cn (red K) ↔ _
      rw [hredk K (Multiset.mem_range.1 hK)]
    rw [Multiset.filter_congr hK]
    exact Multiset.map_congr rfl fun K hK' => congrArg Zn
      (hredk K (Multiset.mem_range.1 (Multiset.mem_filter.1 hK').1))
  · exact fun a b hab => Int.ofNat_lt.2 (hmono hab)
  · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (hmono t.isLt)⟩
  · lift k to ℕ using h0
    show Cn (red k) ↔ _
    rw [hredk k (by omega)]
    refine ⟨fun g t e => g t.val (by dsimp only at e; omega), fun g u e => ?_⟩
    rcases lt_or_ge u m with hu | hu
    · exact g ⟨u, hu⟩ (by simp [e])
    · have := hmono.monotone hu; omega
  · have e : f t.val = d t := congrArg d (by simp)
    have h1 : Z (off t.val) = s.pos (d t).1 := by
      show Zn (red (off t.val : ℤ)) = _
      rw [hredk _ (hmono t.isLt), ← Nat.add_zero (off t.val), hZn _ 0 (Nat.zero_le _)]
      simp [R, e]
    refine ⟨h1, ?_⟩
    obtain ⟨_, this⟩ := towards_first (hleaves t.val).1
    rw [show Z ((off t.val : ℤ) + 1) = Zn (red (off t.val : ℤ) + 1) from (hred _ 1).1,
      hredk _ (hmono t.isLt), hZn _ 1 (Nat.succ_pos _), h1, ← e]
    simpa [R] using this
  · rintro t P Q ⟨u, v, huv⟩
    have e : f t.val = d t := congrArg d (by simp)
    have hl : u.length + 2 ≤ (s.path (d t)).length := by simp [← huv]
    have hlen' : len t.val = (s.path (d t)).length + 1 := by simp [len, e]
    have hN' : off t.val + len t.val ≤ N := by
      rw [← hsucc]; exact hmono.monotone t.isLt
    have key : ∀ i (hi : i < (s.path (d t)).length),
        Z ((off t.val + (i + 1) : ℕ) : ℤ) = (s.path (d t))[i] ∧
          C ((off t.val + (i + 1) : ℕ) : ℤ) := by
      intro i hi
      show Zn (red _) = _ ∧ Cn (red _)
      rw [hredk _ (by omega), hZn _ (i + 1) (by omega)]
      exact ⟨by simp [R, e, List.getElem_append_left, hi],
        (hCn _ _ (by omega)).2 (Nat.succ_ne_zero _)⟩
    obtain ⟨k1, k2⟩ := key u.length (by omega)
    obtain ⟨k3, k4⟩ := key (u.length + 1) (by omega)
    refine ⟨((off t.val + (u.length + 1) : ℕ) : ℤ), by dsimp only; omega, by omega, ?_, ?_,
      fun l h1 h2 => ?_⟩
    · rw [k1]
      simp [← huv]
    · rw [show ((off t.val + (u.length + 1) : ℕ) : ℤ) + 1 =
        ((off t.val + (u.length + 1 + 1) : ℕ) : ℤ) by push_cast; ring, k3]
      simp [← huv]
    · dsimp only at h1
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, l = ((off t.val + (i + 1) : ℕ) : ℤ) :=
        ⟨(l - off t.val - 1).toNat, by omega⟩
      exact (key i (by omega)).2

end LowDimensionalTopology.Sketch
