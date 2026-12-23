/-
Normalisation of surfaces in a complex of cells, tracked by the surface at the start.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.NormalComplexity
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitGraph
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeOnce

/-!
# Tracked normalisation

A band between two neighbours on one curve and the deletion of a settled pair both leave a
surface that the old one tracks within a bound read off its number of points. So a surface of
which some curve crosses an edge twice is taken, by boundedly many of them, to one whose curves
cross every edge once, with no more points, no larger defect of the double, no larger complexity
and tracked within an explicit bound.

## Main results

* `PatternedComplex.Pattern.isTrackedWithin_band`: bands are tracked.
* `PatternedComplex.Pattern.isTrackedWithin_part`: so is deleting a settled pair.
* `PatternedComplex.Pattern.exists_tracked_edgeOnce`: the normalisation.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv LowDimensionalTopology.Tower StateCircles FlagMove

variable {C : PatternedComplex}

namespace Pattern

variable {P Q S : C.Pattern}

/-- Trackings within powers of a base compose within a power. -/
theorem IsTrackedWithin.trans_pow {a m n : ℕ} (ha : 64 ≤ a) {s : Point P.count → Bool}
    {t : Point Q.count → Bool} {u : Point S.count → Bool}
    (h : IsTrackedWithin Q (a ^ m) s t) (h' : IsTrackedWithin S (a ^ n) t u) :
    IsTrackedWithin S (a ^ (m + n + 1)) s u := by
  refine (h.trans h').mono ?_
  rw [pow_succ, pow_add]
  have hm := Nat.one_le_pow m a (by omega)
  have hn := Nat.one_le_pow n a (by omega)
  nlinarith [Nat.mul_le_mul hm hn, Nat.mul_le_mul_left (a ^ m * a ^ n) ha]

variable {p q : Point P.count}

/-- A changed arc of a band ends at the exchanged points, seen from either region. -/
theorem exists_mem_of_band_ne (h : P.IsBandable p q) {x : Point P.count}
    (hx : (band h).arc x ≠ P.arc x) :
    ∃ x', (x' = p ∨ x' = P.arc p ∨ x' = q ∨ x' = P.arc q) ∧ (x = x' ∨ x = P.gluePoint x') := by
  by_contra hno
  simp only [not_exists, not_and, not_or] at hno
  have hp := hno p (.inl rfl)
  have hp' := hno _ (.inr (.inl rfl))
  have hq := hno q (.inr (.inr (.inl rfl)))
  have hq' := hno _ (.inr (.inr (.inr rfl)))
  have hτ : repair P.arc p q x = P.arc x :=
    repair_of_ne P.arc_arc hp.1 hp'.1 hq.1 hq'.1
  have hback : ∀ z, x ≠ P.gluePoint (P.arc z) →
      x ≠ repair P.arc p q (P.gluePoint z) := fun z hz e => hz (by
    have e' : repair P.arc p q x = P.gluePoint z := by rw [e, repair_repair P.arc_arc]
    rw [hτ] at e'
    rw [← P.arc_gluePoint, ← e', P.arc_arc])
  refine hx ?_
  show FlagMove.band P.arc P.gluePoint p q x = P.arc x
  rw [FlagMove.band, repair_of_ne (repair_repair P.arc_arc) hp.2 (hback p hp'.2) hq.2
    (hback q hq'.2), hτ]

/-- **A band along a curve is tracked.** -/
theorem isTrackedWithin_band (h : P.IsBandable p q) (hsame : P.SameCurve p q)
    (s : Point P.count → Bool) :
    IsTrackedWithin (band h) (Fintype.card (Point P.count) + 4) s s := by
  refine ⟨id, fun x => [pointVertex x], fun x => (IsTrack.refl _).mono (by omega),
    fun x y e => ?_, fun x => ?_⟩
  · show IsShortcut _ P.SurfaceStep _ _ [pointVertex x, pointVertex y] x y
    by_cases hstep : P.SurfaceStep x y
    · exact ⟨[x, y], rfl, rfl, List.isChain_pair.2 hstep, show 2 ≤ _ by omega, .refl _ _⟩
    rcases e with e | e | e
    · have hne : (band h).arc x ≠ P.arc x := fun e' => hstep (Or.inl (e.trans e'))
      have hne' : (band h).arc y ≠ P.arc y := fun e' => hstep (SurfaceStep.symm (Or.inl (by
        rw [← e', e, (band h).arc_arc])))
      obtain ⟨x', hx', hxx⟩ := exists_mem_of_band_ne h hne
      obtain ⟨y', hy', hyy⟩ := exists_mem_of_band_ne h hne'
      have key : ∀ z, z = p ∨ z = P.arc p ∨ z = q ∨ z = P.arc q → P.SameCurve p z := by
        rintro z (rfl | rfl | rfl | rfl)
        exacts [SameCurve.refl _, P.sameCurve_arc p, hsame, hsame.trans (P.sameCurve_arc q)]
      exact (isShortcut_of_sameCurve ((key x' hx').symm.trans (key y' hy')) hxx hyy).mono
        (by omega)
    · exact absurd (Or.inr (Or.inl e)) hstep
    · exact absurd (Or.inr (Or.inr e)) hstep
  · have hnode : ∀ u : P.SplitNode, mapNode (P := P) (Q := P) id u = u ∧
        nodeTrack (Q := P) (fun z => [pointVertex z]) u = [P.nodeVertex u] := by
      rintro (⟨z, b⟩ | v) <;> exact ⟨rfl, rfl⟩
    show IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex _
      (nodeTrack (Q := P) (fun z => [pointVertex z]) (segTail (P := P) s x) ++
        (nodeTrack (Q := P) (fun z => [pointVertex z]) (segHead (P := P) s x)).reverse)
      (mapNode (P := P) (Q := P) id (segTail (P := P) s x))
      (mapNode (P := P) (Q := P) id (segHead (P := P) s x))
    rw [(hnode _).1, (hnode _).1, (hnode _).2, (hnode _).2]
    exact ⟨[segTail (P := P) s x, segHead (P := P) s x], rfl, rfl,
      List.isChain_pair.2 (Or.inr ⟨x, Or.inl ⟨rfl, rfl⟩⟩),
      show 2 ≤ _ by omega, .refl _ _⟩

open Classical in
/-- **The pair is settled everywhere by bands**, tracked by the surface at the start. -/
theorem exists_tracked_settled {d : Fin C.size} {j : Fin C.size → ℕ} {a : ℕ} (ha : 64 ≤ a)
    (n : ℕ) (P : C.Pattern) (hPa : Fintype.card (Point P.count) + 4 ≤ a)
    (s : Point P.count → Bool) (hs : P.IsCoorientation s) (hj : IsPairFamily P.count d j)
    (hd : s (pairLow hj (Setoid.refl' _ d)) ≠ s (pairHigh hj (Setoid.refl' _ d)))
    (hsame : ∃ (f : Fin C.size) (hf : circleSetoid C.flip C.glue d f),
      P.SameCurve (pairLow hj hf) (pairHigh hj hf))
    (hn : (Finset.univ.filter fun e =>
      circleSetoid C.flip C.glue d e ∧ ¬ IsSettled P d j e).card ≤ n) :
    ∃ (R : C.Pattern) (t : Point R.count → Bool), R.IsCoorientation t ∧ R.count = P.count ∧
      R.doubleDefect ≤ P.doubleDefect ∧ R.complexity ≤ P.complexity ∧
      IsTrackedWithin R (a ^ (2 * n + 1)) s t ∧ IsPairFamily R.count d j ∧
      ∀ e, circleSetoid C.flip C.glue d e → IsSettled R d j e := by
  induction n generalizing P with
  | zero =>
    refine ⟨P, s, hs, rfl, le_rfl, le_rfl, (IsTrackedWithin.refl s).mono (by rw [pow_one]; omega),
      hj, fun e he => ?_⟩
    by_contra h
    exact (Finset.card_pos.2 ⟨e, by simp [he, h]⟩).ne' (Nat.le_zero.1 hn)
  | succ n ih =>
    by_cases hall : ∀ e, circleSetoid C.flip C.glue d e → IsSettled P d j e
    · exact ⟨P, s, hs, rfl, le_rfl, le_rfl, (IsTrackedWithin.refl s).mono
        (le_trans (by omega) (Nat.le_self_pow (by omega) a)), hj, hall⟩
    obtain ⟨f, hf, hsf, hns⟩ : ∃ (f : Fin C.size) (hf : circleSetoid C.flip C.glue d f),
        P.SameCurve (pairLow hj hf) (pairHigh hj hf) ∧ ¬ IsSettled P d j f := by
      obtain ⟨f, hf, hsf⟩ := hsame
      by_contra hno
      simp only [not_exists, not_and, not_not] at hno
      refine hall fun e he => ?_
      let K : Fin C.size → Prop := fun x => IsSettled P d j x
      have hK : ∀ x, K x → K (C.flip x) := fun x ⟨_, hx, hse⟩ => by
        refine hno (C.flip x) (edge_flip hx) ?_
        rw [← (flipPoint_pair hj hx).1, ← (flipPoint_pair hj hx).2]
        refine (P.sameCurve_flipPoint _).symm.trans (SameCurve.trans ?_ (P.sameCurve_flipPoint _))
        have := P.sameCurve_arc (pairLow hj hx)
        rw [hse] at this
        exact this.symm
      have hle : circleSetoid C.flip C.glue ≤ Setoid.ker K :=
        circleSetoid_le (fun x => propext ⟨hK x, fun h => C.flip_flip x ▸ hK _ h⟩)
          fun x => propext ⟨isSettled_glue hj, fun h => C.glue_glue x ▸ isSettled_glue hj h⟩
      exact cast (hle (Setoid.trans' _ (Setoid.symm' _ hf) he)) (hno f hf hsf)
    have hb := P.isBandable_of_succ (p := pairLow hj hf) (q := pairHigh hj hf) rfl rfl
      fun e => hns ⟨hj, hf, e⟩
    have hsf' := sign_pair_ne hj hs hd hf
    obtain ⟨h₁, h₂⟩ := isSettled_band hj hf hb
    have hle : (band hb).doubleDefect ≤ P.doubleDefect := by
      have := cost_band_le_of_sameCurve hs hb hsf hsf'
      have hc : (band hb).crossings = P.crossings := rfl
      unfold cost at this
      omega
    have hsame' : (band hb).SameCurve (pairLow hj hf) (pairHigh hj hf) := by
      obtain ⟨_, _, e⟩ := h₁
      have := (band hb).sameCurve_arc (pairLow hj hf)
      rwa [e] at this
    have hless : (Finset.univ.filter fun e =>
        circleSetoid C.flip C.glue d e ∧ ¬ IsSettled (band hb) d j e).card ≤ n := by
      refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hn)
      refine (Finset.ssubset_iff_of_subset fun e he => ?_).2
        ⟨f, by simp [hf, hns], by simp [hf, h₁]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨he.1, fun h => he.2 (h₂ e h)⟩
    obtain ⟨R, t, ht, hc, hdef, hcx, htr, hjR, hset⟩ := ih (band hb) hPa s
      (isCoorientation_band hs hb hsf') hj hd ⟨f, hf, hsame'⟩ hless
    refine ⟨R, t, ht, hc, hdef.trans hle, hcx.trans (complexity_band_le hb hsf hle), ?_,
      hjR, hset⟩
    have h₀ : IsTrackedWithin (band hb) (a ^ 1) s s :=
      (isTrackedWithin_band hb hsf s).mono (by rw [pow_one]; exact hPa)
    exact (h₀.trans_pow ha htr).mono (Nat.pow_le_pow_right (by omega) (by omega))

section Part

variable {keep : Point P.count → Prop}

/-- The segment after a place of a part runs between two places with only dropped points
between. -/
theorem exists_gap_part {s : Point P.count → Bool} (hk : P.IsPartition keep)
    (x : Place (part hk).count) :
    ∃ a b : ℕ, a ≤ b ∧ ∃ (ha : a < P.count x.1 + 1) (hb : b < P.count x.1 + 1),
      mapNode (oldPoint keep) (segTail (P := part hk) (s ∘ oldPoint keep) x) =
          segTail s ⟨x.1, ⟨a, ha⟩⟩ ∧
      mapNode (oldPoint keep) (segHead (P := part hk) (s ∘ oldPoint keep) x) =
          segHead s ⟨x.1, ⟨b, hb⟩⟩ ∧
      (∀ i : Fin (P.count x.1), a ≤ i.1 → i.1 < b → ¬ keep ⟨x.1, i⟩) ∧
      (∀ i : Fin (P.count x.1), i.1 + 1 = a ∨ i.1 = b → keep ⟨x.1, i⟩) := by
  obtain ⟨e, ⟨k, hk'⟩⟩ := x
  have hk'' : k ≤ partCount keep e := Nat.le_of_lt_succ hk'
  let old : ∀ m, m < partCount keep e → Point P.count := fun m hm => oldPoint keep ⟨e, ⟨m, hm⟩⟩
  let a : ℕ := if h : k = 0 then 0 else (old (k - 1) (by omega)).2.1 + 1
  let b : ℕ := if h : k < partCount keep e then (old k h).2.1 else P.count e
  have hlt : ∀ m hm, (old m hm).2.1 < P.count e := fun m hm => (old m hm).2.2
  have ha : a < P.count e + 1 := by
    simp only [a]
    split_ifs with h
    · omega
    · have := hlt (k - 1) (by omega); omega
  have hb : b < P.count e + 1 := by
    simp only [b]
    split_ifs with h
    · have := hlt k h; omega
    · omega
  have hab : a ≤ b := by
    simp only [a, b]
    split_ifs with h h' h'
    · omega
    · omega
    · exact Nat.succ_le_of_lt (((keptNumbers keep e).orderEmbOfFin rfl).strictMono
        (show (⟨k - 1, by omega⟩ : Fin (partCount keep e)) < ⟨k, h'⟩ from
          Fin.mk_lt_mk.2 (by omega)) : _)
    · have := hlt (k - 1) (by omega); omega
  refine ⟨a, b, hab, ha, hb, ?_, ?_, fun i hai hib hi => ?_, fun i hi => ?_⟩
  · by_cases h : k = 0
    · rw [segTail, dif_pos (by exact h), segTail, dif_pos (by simp [a, h])]
      rfl
    · rw [segTail, dif_neg (by exact h), segTail, dif_neg (by simp [a, h])]
      have ha' : a - 1 < P.count e := by
        have := hlt (k - 1) (by omega)
        simp only [a, dif_neg h]
        omega
      have e₁ : oldPoint keep ⟨e, ⟨k - 1, by omega⟩⟩ = (⟨e, ⟨a - 1, ha'⟩⟩ : Point P.count) :=
        Point.ext_val rfl (by simp [a, h, old])
      simp only [mapNode, Sum.map_inl]
      exact congrArg (fun z => Sum.inl (z, s z)) e₁
  · by_cases h : k < partCount keep e
    · have hbe : b < P.count e := by simp only [b, dif_pos h]; exact hlt k h
      rw [segHead, dif_pos (by exact h), segHead, dif_pos (by exact hbe)]
      have e₁ : oldPoint keep ⟨e, ⟨k, h⟩⟩ = (⟨e, ⟨b, hbe⟩⟩ : Point P.count) :=
        Point.ext_val rfl (by simp [b, h, old])
      simp only [mapNode, Sum.map_inl]
      exact congrArg (fun z => Sum.inl (z, !s z)) e₁
    · rw [segHead, dif_neg (by exact h), segHead, dif_neg (by simp [b, h])]
      rfl
  · obtain ⟨⟨e', l⟩, hl⟩ := exists_oldPoint keep hi
    obtain rfl : e' = e := congrArg Sigma.fst hl
    have hl' : (keptNumbers keep e').orderEmbOfFin rfl l = i := eq_of_heq (Sigma.mk.inj hl).2
    rcases lt_or_ge l.1 k with h | h
    · have hk0 : k ≠ 0 := by omega
      have : i.1 ≤ (old (k - 1) (by omega)).2.1 := by
        rw [← hl']
        exact ((keptNumbers keep e').orderEmbOfFin rfl).monotone
          (show l ≤ ⟨k - 1, by omega⟩ from Fin.mk_le_mk.2 (by omega) : _)
      simp only [a, dif_neg hk0] at hai
      omega
    · have hkl : k < partCount keep e' := by have := l.2; omega
      have : (old k hkl).2.1 ≤ i.1 := by
        rw [← hl']
        exact ((keptNumbers keep e').orderEmbOfFin rfl).monotone
          (show (⟨k, hkl⟩ : Fin _) ≤ l from Fin.mk_le_mk.2 h : _)
      simp only [b, dif_pos hkl] at hib
      omega
  · rcases hi with hi | hi
    · by_cases h : k = 0
      · simp [a, h] at hi
      · convert keep_oldPoint keep ⟨e, ⟨k - 1, by omega⟩⟩ using 1
        exact Point.ext_val rfl (by simp [a, h, old] at hi; omega)
    · by_cases h : k < partCount keep e
      · convert keep_oldPoint keep ⟨e, ⟨k, h⟩⟩ using 1
        exact Point.ext_val rfl (by simp [b, h, old] at hi; omega)
      · have := i.2
        rw [show b = P.count e from dif_neg h] at hi
        dsimp only at *
        omega

/-- **Deleting a settled pair is tracked**: the merged segment goes along the arc of the pair. -/
theorem isTrackedWithin_part (hk : P.IsPartition keep) {s : Point P.count → Bool}
    (hs : P.IsCoorientation s) {d : Fin C.size} {j : Fin C.size → ℕ}
    (hj : IsPairFamily P.count d j)
    (hdrop : ∀ z, ¬ keep z ↔
      circleSetoid C.flip C.glue d z.1 ∧ (z.2.1 = j z.1 ∨ z.2.1 = j z.1 + 1))
    (hset : ∀ e, circleSetoid C.flip C.glue d e → IsSettled P d j e) :
    IsTrackedWithin (part hk) 4 s (s ∘ oldPoint keep) := by
  refine ⟨oldPoint keep, fun z => [pointVertex z], fun z => (IsTrack.refl _).mono (by omega),
    fun y z e => ?_, fun x => ?_⟩
  · refine ⟨[oldPoint keep y, oldPoint keep z], rfl, rfl, List.isChain_pair.2 ?_, by simp,
      .refl _ _⟩
    rcases e with rfl | rfl | rfl
    · exact Or.inl (oldPoint_partArc hk y)
    · exact Or.inr (Or.inl (oldPoint_flipPoint hk y))
    · exact Or.inr (Or.inr (oldPoint_gluePoint hk y))
  · have hnode : ∀ u : (part hk).SplitNode,
        nodeTrack (fun z => [pointVertex z]) u = [P.nodeVertex (mapNode (oldPoint keep) u)] := by
      rintro (⟨z, b⟩ | v) <;> rfl
    rw [hnode, hnode]
    obtain ⟨a, b, hab, ha, hb, htail, hhead, hmid, hend⟩ := exists_gap_part (s := s) hk x
    rw [htail, hhead]
    have hT := nodeVertex_seg_mem (P := P) s
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨[segTail s ⟨x.1, ⟨a, ha⟩⟩, segHead s ⟨x.1, ⟨a, ha⟩⟩], rfl, rfl,
        List.isChain_pair.2 (Or.inr ⟨_, Or.inl ⟨rfl, rfl⟩⟩), by simp, .refl _ _⟩
    obtain ⟨he, hpos⟩ := (hdrop ⟨x.1, ⟨a, by omega⟩⟩).1 (hmid _ le_rfl hlt)
    change circleSetoid C.flip C.glue d x.1 at he
    change a = j x.1 ∨ a = j x.1 + 1 at hpos
    have hlast := ((hdrop ⟨x.1, ⟨b - 1, by omega⟩⟩).1 (hmid _ (show a ≤ b - 1 by omega)
      (show b - 1 < b by omega))).2
    change b - 1 = j x.1 ∨ b - 1 = j x.1 + 1 at hlast
    have hjlt := hj.lt x.1 he
    have hkd : ∀ m, (hm : m < P.count x.1) → m = j x.1 ∨ m = j x.1 + 1 →
        ¬ keep ⟨x.1, ⟨m, hm⟩⟩ := fun m hm h => (hdrop _).2 ⟨he, h⟩
    have haj : a = j x.1 := by
      rcases hpos with h | h
      · exact h
      · exact absurd (hend ⟨j x.1, by omega⟩ (Or.inl h.symm)) (hkd _ _ (Or.inl rfl))
    have hbj : b = j x.1 + 2 := by
      rcases hlast with h | h
      · exact absurd (hend ⟨j x.1 + 1, hjlt⟩ (Or.inr (show j x.1 + 1 = b by omega)))
          (hkd _ _ (Or.inr rfl))
      · omega
    obtain ⟨_, _, harc⟩ := hset x.1 he
    subst haj hbj
    set low := pairLow hj he
    set high := pairHigh hj he
    have hsign : s high = !s low := by rw [← hs.arc low, harc]
    have e₁ : segHead s (⟨x.1, ⟨j x.1, ha⟩⟩ : Place P.count) = .inl (low, !s low) := by
      rw [segHead, dif_pos (show j x.1 < P.count x.1 by omega)]
      rfl
    have e₂ : segTail s (⟨x.1, ⟨j x.1 + 2, hb⟩⟩ : Place P.count) = .inl (high, s high) := by
      rw [segTail, dif_neg (show j x.1 + 2 ≠ 0 by omega)]
      rfl
    refine IsShortcut.of_filled (cellFill_of_mem x.1)
      (l := [segTail s ⟨x.1, ⟨j x.1, ha⟩⟩, segHead s ⟨x.1, ⟨j x.1, ha⟩⟩,
        segTail s ⟨x.1, ⟨j x.1 + 2, hb⟩⟩, segHead s ⟨x.1, ⟨j x.1 + 2, hb⟩⟩])
      rfl rfl (List.isChain_cons_cons.2 ⟨Or.inr ⟨_, Or.inl ⟨rfl, rfl⟩⟩,
        List.isChain_cons_cons.2 ⟨Or.inl ⟨low, high, !s low, Or.inl harc.symm, e₁, ?_⟩,
          List.isChain_pair.2 (Or.inr ⟨_, Or.inl ⟨rfl, rfl⟩⟩)⟩⟩) (by simp) fun u hu => ?_
    · rw [e₂, hsign]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      exacts [(hT ⟨x.1, ⟨j x.1, ha⟩⟩).1, (hT ⟨x.1, ⟨j x.1, ha⟩⟩).2,
        (hT ⟨x.1, ⟨j x.1 + 2, hb⟩⟩).1, (hT ⟨x.1, ⟨j x.1 + 2, hb⟩⟩).2]

end Part

/-- **Deleting a pair of neighbours of one curve, tracked.** -/
theorem exists_tracked_deletePair {a : ℕ} (ha : 64 ≤ a) (hPa : Fintype.card (Point P.count) + 4 ≤ a)
    (hC : C.IsSpherical) {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (h : p.1 = q.1) (h' : q.2.1 = p.2.1 + 1) (hsame : P.SameCurve p q) :
    ∃ (Q : C.Pattern) (t : Point Q.count → Bool), Q.IsCoorientation t ∧
      Q.doubleDefect ≤ P.doubleDefect ∧ Q.complexity ≤ P.complexity ∧
      (∀ e, Q.count e ≤ P.count e) ∧
      Q.count p.1 < P.count p.1 ∧ IsTrackedWithin Q (a ^ (2 * C.size + 3)) s t := by
  classical
  obtain ⟨d, i⟩ := p
  obtain ⟨d', i'⟩ := q
  obtain rfl : d = d' := h
  have hi : i'.1 = i.1 + 1 := h'
  obtain ⟨j, hj, hjd⟩ := P.exists_isPairFamily (d := d) (i := i.1) (by have := i'.2; omega)
  have elow : pairLow hj (Setoid.refl' _ d) = ⟨d, i⟩ := Point.ext_val rfl hjd
  have ehigh : pairHigh hj (Setoid.refl' _ d) = ⟨d, i'⟩ :=
    Point.ext_val rfl (show j d + 1 = i'.1 by omega)
  obtain ⟨R, t, ht, hc, hdef, hcx, htr, hjR, hset⟩ := exists_tracked_settled ha C.size P hPa s hs hj
    (by rw [elow, ehigh]; exact sign_ne_of_sameCurve hC hs rfl h' hsame)
    ⟨d, Setoid.refl' _ d, by rw [elow, ehigh]; exact hsame⟩
    ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)
  let keep : Point R.count → Prop := fun x =>
    ¬ (circleSetoid C.flip C.glue d x.1 ∧ (x.2.1 = j x.1 ∨ x.2.1 = j x.1 + 1))
  let M : Point R.count → Prop := fun x => ¬ keep x
  have hMf : ∀ x, M x → M (R.flipPoint x) := fun x hx => by
    obtain ⟨he, hor⟩ := not_not.1 hx
    have := hjR.flip x.1 he
    refine not_not.2 ⟨by rw [fst_flipPoint]; exact edge_flip he, ?_⟩
    rw [val_flipPoint, fst_flipPoint]
    omega
  have hMg : ∀ x, M x → M (R.gluePoint x) := fun x hx => by
    by_cases hk : C.kind x.1 = .glued
    · obtain ⟨he, hor⟩ := not_not.1 hx
      have := hjR.glue x.1 he hk
      refine not_not.2 ⟨by rw [fst_gluePoint]; exact edge_glue he, ?_⟩
      rw [R.val_gluePoint hk, fst_gluePoint]
      omega
    · rwa [R.gluePoint_eq_self hk]
  have hMa : ∀ x, M x → M (R.arc x) := fun x hx => by
    obtain ⟨he, hor⟩ := not_not.1 hx
    obtain ⟨_, he', e⟩ := hset x.1 he
    rcases hor with hx' | hx'
    · rw [show x = pairLow hjR he' from Point.ext_val rfl hx', e]
      exact not_not.2 ⟨he', Or.inr rfl⟩
    · rw [show x = pairHigh hjR he' from Point.ext_val rfl hx', ← e, R.arc_arc]
      exact not_not.2 ⟨he', Or.inl rfl⟩
  have hiff : ∀ (g : Perm (Point R.count)), (∀ x, g (g x) = x) → (∀ x, M x → M (g x)) →
      ∀ x, keep (g x) ↔ keep x := fun g hg hM x =>
    not_iff_not.1 ⟨fun h => hg x ▸ hM _ h, hM x⟩
  have hk : R.IsPartition keep := ⟨hiff _ R.arc_arc hMa, hiff _ R.flipPoint_flipPoint hMf,
    hiff _ R.gluePoint_gluePoint hMg⟩
  refine ⟨part hk, t ∘ oldPoint keep, ht.part hk, ?_, ?_, fun e => ?_, ?_, ?_⟩
  · have := doubleDefect_eq_add hk
    have := (part hk.compl).doubleDefect_nonneg
    omega
  · have := complexity_eq_add hk
    omega
  · rw [← congrFun hc e]
    show partCount keep e ≤ R.count e
    exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  · show partCount keep d < P.count d
    rw [← congrFun hc d]
    refine lt_of_lt_of_le (Finset.card_lt_univ_of_notMem
      (x := ⟨j d, Nat.lt_of_succ_lt (hjR.lt d (Setoid.refl' _ d))⟩) fun hmem => ?_)
      (Fintype.card_fin _).le
    simp only [keptNumbers, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem ⟨Setoid.refl' _ d, Or.inl rfl⟩
  · have h₄ : IsTrackedWithin (part hk) (a ^ 1) t (t ∘ oldPoint keep) :=
      (isTrackedWithin_part hk ht hjR (fun z => not_not) hset).mono (by rw [pow_one]; omega)
    exact (htr.trans_pow ha h₄).mono (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Tracked normalisation**: a two-sided surface becomes one whose curves cross every edge once
at most, with no more points and no larger defect of the double, tracked within an explicit
bound. -/
theorem exists_tracked_edgeOnce (hC : C.IsSpherical) (P : C.Pattern) {s : Point P.count → Bool}
    (hs : P.IsCoorientation s) :
    ∃ (Q : C.Pattern) (t : Point Q.count → Bool), Q.IsCoorientation t ∧
      Q.doubleDefect ≤ P.doubleDefect ∧ Q.complexity ≤ P.complexity ∧
      (∀ e, Q.count e ≤ P.count e) ∧
      (∀ d (i j : Fin (Q.count d)), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) ∧
      IsTrackedWithin Q ((Fintype.card (Point P.count) + 64) ^
        ((2 * C.size + 4) * (Fintype.card (Point P.count) + 1))) s t := by
  set a := Fintype.card (Point P.count) + 64 with ha
  suffices ∀ n (R : C.Pattern) (u : Point R.count → Bool), R.IsCoorientation u →
      Fintype.card (Point R.count) ≤ n → Fintype.card (Point R.count) + 4 ≤ a →
      ∃ (Q : C.Pattern) (t : Point Q.count → Bool), Q.IsCoorientation t ∧
        Q.doubleDefect ≤ R.doubleDefect ∧ Q.complexity ≤ R.complexity ∧
        (∀ e, Q.count e ≤ R.count e) ∧
        (∀ d (i j : Fin (Q.count d)), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) ∧
        IsTrackedWithin Q (a ^ ((2 * C.size + 4) * (n + 1))) u t from
    this _ P s hs le_rfl (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R u hu hn hRa
    by_cases hnorm : ∀ d (i j : Fin (R.count d)), R.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j
    · exact ⟨R, u, hu, le_rfl, le_rfl, fun _ => le_rfl, hnorm, (IsTrackedWithin.refl u).mono
        ((show 2 ≤ a by omega).trans (Nat.le_self_pow (by positivity) a))⟩
    simp only [not_forall] at hnorm
    obtain ⟨d, i, j, hsame, hne⟩ := hnorm
    obtain ⟨k, l, hkl, hs'⟩ : ∃ k l : Fin (R.count d),
        l.1 = k.1 + 1 ∧ R.SameCurve ⟨d, k⟩ ⟨d, l⟩ := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact exists_neighbours_sameCurve hC hlt hsame
      · exact exists_neighbours_sameCurve hC hlt hsame.symm
    obtain ⟨S, v, hv, hdef, hcx, hcount, hless, htr⟩ := exists_tracked_deletePair (a := a)
      (by omega) hRa hC hu (p := ⟨d, k⟩) (q := ⟨d, l⟩) rfl hkl hs'
    have hcard : Fintype.card (Point S.count) < Fintype.card (Point R.count) := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      exact Finset.sum_lt_sum (fun e _ => hcount e) ⟨d, Finset.mem_univ _, hless⟩
    obtain ⟨Q, t, ht, hdef', hcx', hcount', hnorm', htr'⟩ :=
      ih (n - 1) (by omega) S v hv (by omega) (by omega)
    refine ⟨Q, t, ht, hdef'.trans hdef, hcx'.trans hcx, fun e => (hcount' e).trans (hcount e),
      hnorm', (htr.trans_pow (by omega) htr').mono (Nat.pow_le_pow_right (by omega) ?_)⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.mul_succ]
    ring_nf
    omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
