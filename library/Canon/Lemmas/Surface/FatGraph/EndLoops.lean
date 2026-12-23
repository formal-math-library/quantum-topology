/-
Loops which can be pushed off the graph into the ends.
-/
import Canon.Lemmas.Surface.FatGraph.BesideLoop
import Canon.Lemmas.Surface.FatGraph.BoundaryImage

/-!
# Loops in the ends

* `Surface.FatGraph.eq_rotate_of_loopHomotopic`: cyclically reduced closed paths with freely
  homotopic loops differ by a rotation.
* `Surface.FatGraph.not_loopHomotopic_const`: the loop of such a path is not null-homotopic.
* `Surface.FatGraph.exists_eq_rotate_of_height_ne_zero`: if it is freely homotopic to a loop off
  the graph it runs some times around a boundary cycle, in one of the two directions.
-/

noncomputable section

open unitInterval Set Function
open scoped NNReal

namespace Surface

namespace FatGraph

variable {G : FatGraph} {u v d : G.Dart} {c m : List G.Dart}

/-- Cyclically reduced closed paths with freely homotopic loops differ by a rotation. -/
theorem eq_rotate_of_loopHomotopic (hc : G.IsWalk u c u) (hm : G.IsWalk v m v)
    (hrc : G.IsReduced (c ++ c)) (hrm : G.IsReduced (m ++ m))
    (h : LoopHomotopic (G.walkLoop v m) (G.walkLoop u c)) : ∃ k, c = m.rotate k := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  obtain ⟨r, hr, -⟩ := G.exists_retraction
  have hval : ∀ {u : G.Dart} {c : List G.Dart} (hc : G.IsWalk u c u) (t : I),
      r (G.walkLoop u c t) = hc.toMap t := fun {u c} hc t => by
    rw [walkLoop, hc.toMap_apply]
    refine (DFunLike.congr_fun hr _).trans ?_
    rcases t.2.2.lt_or_eq with h | h
    · rw [Int.fract_eq_self.2 ⟨t.2.1, h⟩]
      rfl
    · rw [h, Int.fract_one, mul_zero, mul_one, hc.pathPoint_of_ge le_rfl]
      exact hc.pathPoint_of_le le_rfl
  obtain ⟨w, -, hw⟩ := exists_conj_of_freeHomotopy hm hc
    (r.comp ⟨fun p : I × I => H (p.1, p.2), hH.comp (by fun_prop)⟩)
    (fun t => by simp [h0, hval hm t]) (fun t => by simp [h1, hval hc t])
    fun s => by
      have := hp s 0
      rw [zero_add] at this
      simp [this]
  exact eq_rotate_of_conj hrc hrm hw

/-- A constant loop is freely homotopic to the loop of an empty path. -/
theorem exists_loopHomotopic_walkLoop_nil (z : G.Thickening) :
    ∃ d, LoopHomotopic (fun _ : ℝ => z) (G.walkLoop d []) := by
  induction z using Quot.ind with
  | mk p => ?_
  refine ⟨p.1, fun q => Thickening.mk p.1
    (projIcc 0 1 zero_le_one ((1 - q.1) * (p.2.1 : ℝ))) (Real.toNNReal (1 - q.1) * p.2.2),
    ?_, fun t => ?_, fun t => ?_, fun _ _ => rfl⟩
  · exact continuous_quot_mk.comp (continuous_const.prodMk
      ((continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop)))
  · simp [Thickening.mk]
    rfl
  · simp [walkLoop, pathPoint_nil]
    rfl

/-- The loop of a cyclically reduced closed path is not null-homotopic. -/
theorem not_loopHomotopic_const (hc : G.IsWalk u c u) (hrc : G.IsReduced (c ++ c)) (hne : c ≠ [])
    (z : G.Thickening) : ¬ LoopHomotopic (G.walkLoop u c) fun _ => z := fun h => by
  obtain ⟨d, hd⟩ := exists_loopHomotopic_walkLoop_nil z
  obtain ⟨k, hk⟩ := eq_rotate_of_loopHomotopic hc (isWalk_refl d) hrc List.IsChain.nil
    (h.trans hd).symm
  exact hne (by simpa using hk)

/-- Over a stretch of a boundary cycle the line of strips has that path at the bottom. -/
theorem stripPoint_zero_eq_pathPoint (d : G.Dart) (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ n) :
    G.stripPoint d x 0 =
      G.toThickening (G.pathPoint d ((List.range n).map (G.next^[·] d)) x) := by
  induction n with
  | zero =>
    obtain rfl : x = 0 := le_antisymm (by simpa using h1) h0
    have := stripPoint_int_add d 0 0 0
    simp only [Int.cast_zero, Set.Icc.coe_zero, add_zero, cycleDart_zero] at this
    rw [this, List.range_zero, List.map_nil, pathPoint_nil]
    rfl
  | succ n ih =>
    have hw := isWalk_iterate_next d n
    rw [List.range_succ, List.map_append, List.map_singleton]
    rcases le_total x n with hxn | hxn
    · rw [hw.pathPoint_append_of_le (isWalk_singleton _) (by simpa using hxn)]
      exact ih hxn
    · rw [hw.pathPoint_append_of_ge (isWalk_singleton _) (by simpa using hxn),
        (isWalk_singleton _).pathPoint_cons_of_le
          (by simp only [List.length_map, List.length_range]; push_cast at h1; linarith)]
      push_cast at h1
      have ht : x - n ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have := stripPoint_int_add d n ⟨x - n, ht⟩ 0
      simp only [Int.cast_natCast, add_sub_cancel, cycleDart_natCast] at this
      rw [this, List.length_map, List.length_range, projIcc_of_mem zero_le_one ht]
      rfl

/-- A loop off the graph is freely homotopic to a multiple of a boundary cycle. -/
theorem exists_loopHomotopic_stripPoint {δ : ℝ → G.Thickening} (hδ : Continuous δ)
    (hp : Periodic δ 1) (hpos : ∀ t, G.height (δ t) ≠ 0) :
    ∃ (d : G.Dart) (k : ℤ),
      LoopHomotopic δ fun t => G.stripPoint d (k * G.cyclePeriod d * t) 0 := by
  obtain ⟨d, hd⟩ := exists_mem_endSet (hpos 0)
  have hmem : ∀ t, δ t ∈ G.endSet d := fun t => by
    have huniv : δ ⁻¹' G.endSet d = univ := by
      refine IsClopen.eq_univ ⟨?_, (isOpen_endSet d).preimage hδ⟩ ⟨0, hd⟩
      rw [← isOpen_compl_iff]
      have : (δ ⁻¹' G.endSet d)ᶜ = ⋃ e ∈ {e | ¬ G.OnCycle d e}, δ ⁻¹' G.endSet e := by
        ext q
        obtain ⟨e, he⟩ := exists_mem_endSet (hpos q)
        simp only [mem_compl_iff, mem_preimage, mem_iUnion, exists_prop]
        exact ⟨fun h => ⟨e, fun h' => h (mem_endSet_of_onCycle h' he), he⟩,
          fun ⟨e', h₁, h₂⟩ h => h₁ (onCycle_of_mem_endSet h h₂)⟩
      rw [this]
      exact isOpen_biUnion fun e _ => (isOpen_endSet e).preimage hδ
    exact huniv.symm.subset (mem_univ t)
  set p : ℝ := (G.cyclePeriod d : ℝ) with hpd
  let φ : C(ℝ, AddCircle p) :=
    ⟨fun t => G.endCoord d (δ t), (continuousOn_endCoord d).comp_continuous hδ hmem⟩
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (φ 0)
  have cov := AddCircle.isCoveringMap_coe p
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts φ 0 x₀ hx₀
  have hF' : ∀ t, (F t : AddCircle p) = φ t := congrFun hF
  have hφ : ∀ t, φ (t + 1) = φ t := fun t => congrArg (G.endCoord d) (hp t)
  obtain ⟨k, hk⟩ := coe_eq_coe_iff_exists.1
    (show (F 0 : AddCircle p) = F (0 + 1) by rw [hF', hF', hφ])
  have hper : ∀ t, F (t + 1) = F t + k * p := congrFun <|
    cov.eq_of_comp_eq (F.continuous.comp (by fun_prop)) (F.continuous.add continuous_const)
      (funext fun t => ((hF' _).trans ((hφ t).trans (hF' t).symm)).trans
        (coe_eq_coe_iff_exists.2 ⟨k, rfl⟩)) 0 (by simpa using hk.symm)
  refine ⟨d, k, fun q => G.stripPoint d ((1 - q.1) * F q.2 + q.1 * (k * p * q.2))
    (Real.toNNReal (1 - q.1) * G.height (δ q.2)), ?_, fun t => ?_, fun t => ?_, fun s t => ?_⟩
  · exact (continuous_stripPoint d).comp (f := fun q : ℝ × ℝ =>
      ((1 - q.1) * F q.2 + q.1 * (k * p * q.2), Real.toNNReal (1 - q.1) * G.height (δ q.2)))
      ((by fun_prop : Continuous fun q : ℝ × ℝ => (1 - q.1) * F q.2 + q.1 * (k * p * q.2)).prodMk
        ((continuous_real_toNNReal.comp (by fun_prop)).mul
          (G.height.continuous.comp (hδ.comp continuous_snd))))
  · simp only [sub_zero, one_mul, zero_mul, add_zero, Real.toNNReal_one]
    exact (eq_stripPoint (hmem t) (hF' t)).symm
  · simp [hpd]
  · dsimp only
    rw [hp t, hper t, show (1 - s) * (F t + k * p) + s * (k * p * (t + 1)) =
      (1 - s) * F t + s * (k * p * t) + k * p by ring, hpd, stripPoint_add_period]

/-- **Paths pushed into the ends.**  A cyclically reduced closed path with a loop freely homotopic
to a loop off the graph runs some times around a boundary cycle, in one of the two directions. -/
theorem exists_eq_rotate_of_height_ne_zero (hleaf : ∀ d, G.σ d ≠ d) (hc : G.IsWalk u c u)
    (hrc : G.IsReduced (c ++ c)) (hne : c ≠ []) {δ : ℝ → G.Thickening} (hδ : Continuous δ)
    (hp : Periodic δ 1) (hpos : ∀ t, G.height (δ t) ≠ 0)
    (h : LoopHomotopic (G.walkLoop u c) δ) :
    ∃ (d : G.Dart) (n r : ℕ), 0 < n ∧ G.next^[n] d = d ∧
      (c = ((List.range n).map (G.next^[·] d)).rotate r ∨
        c = (G.revWalk ((List.range n).map (G.next^[·] d))).rotate r) := by
  obtain ⟨d, k, hk⟩ := exists_loopHomotopic_stripPoint hδ hp hpos
  set n := k.natAbs * G.cyclePeriod d with hn
  set P := (List.range n).map (G.next^[·] d) with hP
  have hlen : (P.length : ℝ) = (k.natAbs : ℝ) * G.cyclePeriod d := by simp [hP, hn]
  have hnd : G.next^[n] d = d :=
    (isPeriodicPt_minimalPeriod G.next d).const_mul k.natAbs
  have hw : G.IsWalk d P d := by
    have := isWalk_iterate_next d n
    rwa [hnd] at this
  have hrP : G.IsReduced (P ++ P) := by
    have e : P ++ P = (List.range (n + n)).map (G.next^[·] d) := by
      rw [hP, List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      show _ = G.next^[n + i] _
      rw [add_comm n i, iterate_add_apply, hnd]
    rw [e, IsReduced, List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_map, List.getElem_range, iterate_succ_apply']
    exact hleaf _
  have hfr : ∀ t : ℝ, (P.length : ℝ) * Int.fract t ∈ Icc (0 : ℝ) P.length := fun t =>
    ⟨mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg t),
      mul_le_of_le_one_right (Nat.cast_nonneg _) (Int.fract_lt_one t).le⟩
  have key : ∀ x ∈ Icc (0 : ℝ) P.length, G.stripPoint d x 0 = G.toThickening (G.pathPoint d P x) :=
    fun x hx => stripPoint_zero_eq_pathPoint d n hx.1 (by simpa [hP] using hx.2)
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · -- the other direction
    have e : (fun t => G.stripPoint d (k * G.cyclePeriod d * t) 0) =
        G.walkLoop d (G.revWalk P) := funext fun t => by
      have hk' : (k : ℝ) = -(k.natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hk0.le]
        push_cast
        ring
      rw [walkLoop, length_revWalk]
      have hx : (P.length : ℝ) - P.length * Int.fract t ∈ Icc (0 : ℝ) P.length :=
        ⟨sub_nonneg.2 (hfr t).2, sub_le_self _ (hfr t).1⟩
      rw [show G.pathPoint d (G.revWalk P) (P.length * Int.fract t) =
          G.pathPoint d P (P.length - P.length * Int.fract t) by
        rw [← hw.pathPoint_revWalk]
        congr 1
        ring, ← key _ hx, ← stripPoint_add_period d _ (((1 : ℤ) + ⌊t⌋) * k.natAbs)]
      congr 1
      rw [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast, hlen, hk', Int.fract]
      ring
    obtain ⟨r, hr⟩ := eq_rotate_of_loopHomotopic hc hw.revWalk hrc
      (by rw [← revWalk_append]; exact hrP.revWalk) (e ▸ (h.trans hk).symm)
    exact ⟨d, n, r, Nat.mul_pos (Int.natAbs_pos.2 hk0.ne) (cyclePeriod_pos d), hnd, Or.inr hr⟩
  · refine absurd (h.trans (γ'' := fun _ => G.stripPoint d 0 0) ?_)
      (not_loopHomotopic_const hc hrc hne _)
    simpa using hk
  · have e : (fun t => G.stripPoint d (k * G.cyclePeriod d * t) 0) = G.walkLoop d P :=
      funext fun t => by
        have hk' : (k : ℝ) = (k.natAbs : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk0.le]
        rw [walkLoop, ← key _ (hfr t),
          ← stripPoint_add_period d ((P.length : ℝ) * Int.fract t) (k * ⌊t⌋)]
        congr 1
        rw [Int.cast_mul, hlen, hk', Int.fract]
        ring
    obtain ⟨r, hr⟩ := eq_rotate_of_loopHomotopic hc hw hrc hrP (e ▸ (h.trans hk).symm)
    exact ⟨d, n, r, Nat.mul_pos (Int.natAbs_pos.2 hk0.ne') (cyclePeriod_pos d), hnd, Or.inl hr⟩

end FatGraph

end Surface

end
