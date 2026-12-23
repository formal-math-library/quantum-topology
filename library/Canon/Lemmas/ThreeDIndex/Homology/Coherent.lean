/-
Tight cycles and their coherent systems of curves.
-/
import Canon.Lemmas.ThreeDIndex.EssentialRep
import Canon.Lemmas.ThreeDIndex.Homology.LevelStrip
import Canon.Lemmas.ThreeDIndex.Homology.Pairing

/-!
# Coherent curves of tight cycles

A cycle is carried by curves that cross every side in one direction.  The cycle is tight when no
boundary runs along it in its direction; every class has a tight cycle, and its curves are
essential.  Turnings modulo balanced weights then depend only on the class.
-/

noncomputable section

open Finset

namespace TuraevViro.DartSurface

open LevelSelect GluedTetrahedra

variable {D Δ V : Type*} {K : DartSurface D Δ V}

/-- The signed numbers of arcs at the corners of coherent curves with flux `F`. -/
def coherent (K : DartSurface D Δ V) (F : D → ℤ) (s : D) : ℤ :=
  cornerFlow (F (K.next (K.next s))) (F (K.next s))

/-- Coherent corner numbers have the flux and no cancellation at a side. -/
theorem IsCycle.coherent_side {F : D → ℤ} (hF : K.IsCycle F) (s : D) :
    K.flux (K.coherent F) s = F s ∧
      (0 ≤ F s → 0 ≤ K.coherent F (K.next s) ∧ K.coherent F (K.next (K.next s)) ≤ 0) ∧
      (F s ≤ 0 → K.coherent F (K.next s) ≤ 0 ∧ 0 ≤ K.coherent F (K.next (K.next s))) := by
  have := hF.tri s
  simp only [flux, coherent, cornerFlow, K.next_three]
  omega

/-- Coherent corner numbers have the flux. -/
theorem IsCycle.flux_coherent {F : D → ℤ} (hF : K.IsCycle F) : K.flux (K.coherent F) = F :=
  funext fun s => (hF.coherent_side s).1

/-- Coherent corner numbers add when the cycles have the same directions. -/
theorem coherent_add {F G : D → ℤ} (hF : K.IsCycle F) (hG : K.IsCycle G)
    (h : ∀ s, 0 ≤ F s * G s) : K.coherent (F + G) = K.coherent F + K.coherent G := by
  funext s
  have key : ∀ s, (0 ≤ F s ∧ 0 ≤ G s) ∨ (F s ≤ 0 ∧ G s ≤ 0) := fun s => by
    rcases mul_nonneg_iff.1 (h s) with h' | h' <;> tauto
  have := hF.tri s
  have := hG.tri s
  simp only [coherent, cornerFlow, Pi.add_apply]
  rcases key s with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases key (K.next s) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rcases key (K.next (K.next s)) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
        simp [h2, h2', h3, h3', add_nonneg, Left.add_nonpos] <;> omega

/-- Coherent corner numbers of a multiple. -/
theorem coherent_smul (F : D → ℤ) (k : ℤ) : K.coherent (k • F) = k • K.coherent F := by
  funext s
  simp only [coherent, cornerFlow, Pi.smul_apply, smul_eq_mul]
  rcases le_total 0 k with hk | hk
  · rw [mul_sub, mul_min_of_nonneg _ _ hk, mul_min_of_nonneg _ _ hk, mul_max_of_nonneg _ _ hk,
      mul_max_of_nonneg _ _ hk, mul_max_of_nonneg _ _ hk, mul_max_of_nonneg _ _ hk]
    simp
  · obtain ⟨n, rfl⟩ : ∃ n, k = -n := ⟨-k, by ring⟩
    have hn : 0 ≤ n := by omega
    simp only [neg_mul, neg_neg]
    rw [mul_sub, mul_min_of_nonneg _ _ hn, mul_min_of_nonneg _ _ hn, mul_max_of_nonneg _ _ hn,
      mul_max_of_nonneg _ _ hn, mul_max_of_nonneg _ _ hn, mul_max_of_nonneg _ _ hn]
    simp only [mul_zero, mul_neg]
    omega

theorem IsCycle.zero : K.IsCycle 0 :=
  ⟨fun _ => by simp, fun _ => by simp⟩

theorem IsCycle.add {F G : D → ℤ} (hF : K.IsCycle F) (hG : K.IsCycle G) : K.IsCycle (F + G) :=
  ⟨fun s => by simp only [Pi.add_apply, hF.glue, hG.glue]; ring,
    fun s => by simp only [Pi.add_apply]; linear_combination hF.tri s + hG.tri s⟩

theorem IsCycle.smul {F : D → ℤ} (hF : K.IsCycle F) (k : ℤ) : K.IsCycle (k • F) :=
  ⟨fun s => by simp only [Pi.smul_apply, smul_eq_mul, hF.glue]; ring,
    fun s => by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination k * hF.tri s⟩

theorem IsCycle.sub {F G : D → ℤ} (hF : K.IsCycle F) (hG : K.IsCycle G) : K.IsCycle (F - G) := by
  simpa [sub_eq_add_neg] using hF.add (hG.smul (-1))

/-- The curves with coherent crossings and flux `F`. -/
def coherentCurves {F : D → ℤ} (hF : K.IsCycle F) : K.Curves where
  arcs s := List.replicate (K.coherent F s).natAbs (decide (0 < K.coherent F s))
  arcs_glue s := by
    have key : ∀ s, K.sideList not
        (fun r => List.replicate (K.coherent F r).natAbs (decide (0 < K.coherent F r))) s =
          List.replicate (F s).natAbs (decide (0 < F s)) := fun s => by
      obtain ⟨h1, h2, h3⟩ := hF.coherent_side s
      simp only [flux] at h1
      rw [List.eq_replicate_iff]
      simp only [sideList, List.reverse_replicate, List.map_replicate, List.length_append,
        List.length_replicate, List.mem_append, List.mem_replicate]
      refine ⟨by omega, ?_⟩
      rintro b (⟨hne, rfl⟩ | ⟨hne, rfl⟩)
      · refine decide_eq_decide.2 ?_
        omega
      · rw [← decide_not, decide_eq_decide]
        omega
    rw [key, key, hF.glue, List.reverse_replicate, List.map_replicate, Int.natAbs_neg]
    by_cases hz : F s = 0
    · simp [hz]
    · congr 1
      rw [← decide_not, decide_eq_decide]
      omega

/-- The turning of coherent curves. -/
theorem turn_coherentCurves {F : D → ℤ} (hF : K.IsCycle F) :
    (coherentCurves hF).turn = K.coherent F := by
  funext s
  simp only [Curves.turn, coherentCurves, descent, List.map_replicate, List.sum_replicate, id_eq,
    stepValue, decide_eq_true_eq]
  split_ifs with h
  · simp [abs_of_pos h]
  · simp [abs_of_nonpos (not_lt.1 h)]

/-- The arcs at a corner of coherent curves. -/
theorem getD_coherentCurves {F : D → ℤ} (hF : K.IsCycle F) {c : D} {i : ℕ}
    (hi : i < ((coherentCurves hF).arcs c).length) :
    i < (K.coherent F c).natAbs ∧
      ((coherentCurves hF).arcs c).getD i true = decide (0 < K.coherent F c) := by
  simp only [coherentCurves, List.length_replicate] at hi ⊢
  exact ⟨hi, List.getD_replicate _ hi⟩

/-- Coherent curves cross a side in one direction, as often as the flux. -/
theorem crossingDir_coherentCurves {F : D → ℤ} (hF : K.IsCycle F) {s : D} {j : ℕ}
    (hj : j < (coherentCurves hF).counts.sideLen s) :
    crossingDir (coherentCurves hF) s j = decide (0 < F s) := by
  obtain ⟨h1, h2, h3⟩ := hF.coherent_side s
  simp only [flux] at h1
  have hlen : ∀ r, ((coherentCurves hF).arcs r).length = (K.coherent F r).natAbs := fun r =>
    List.length_replicate
  have hn : (coherentCurves hF).counts.sideLen s = ((coherentCurves hF).arcs (K.next s)).length +
      ((coherentCurves hF).arcs (K.next (K.next s))).length := rfl
  by_cases h : j < ((coherentCurves hF).arcs (K.next s)).length
  · have hc := (crossing_first (coherentCurves hF) (K.next s) h).2.2
    rw [K.next_three, (getD_coherentCurves hF h).2] at hc
    rw [hc, decide_eq_decide]
    rw [hlen] at h
    omega
  · have hi : (coherentCurves hF).counts.sideLen s - 1 - j <
        ((coherentCurves hF).arcs (K.next (K.next s))).length := by omega
    have hc := (crossing_second (coherentCurves hF) (K.next (K.next s)) hi).2.2
    rw [K.next_three, (getD_coherentCurves hF hi).2,
      show (coherentCurves hF).counts.sideLen s - 1 -
        ((coherentCurves hF).counts.sideLen s - 1 - j) = j by omega] at hc
    rw [hc, ← decide_not, decide_eq_decide]
    rw [hlen] at hi
    omega

/-- Coherent curves cross a side as often as the flux. -/
theorem sideLen_coherentCurves {F : D → ℤ} (hF : K.IsCycle F) (s : D) :
    (coherentCurves hF).counts.sideLen s = (F s).natAbs := by
  obtain ⟨h1, h2, h3⟩ := hF.coherent_side s
  simp only [flux] at h1
  simp only [ArcCounts.sideLen, Curves.counts, coherentCurves, List.length_replicate]
  omega

/-- Values `0` and `1` at the arcs of coherent curves give a flux along theirs. -/
theorem crossingFlux_mem {F : D → ℤ} (hF : K.IsCycle F) {nin nout : D × ℕ → ℤ}
    (h0 : ∀ a, 0 ≤ nin a ∧ nin a ≤ 1) (h1 : ∀ a, 0 ≤ nout a ∧ nout a ≤ 1) (s : D) :
    (0 ≤ F s → 0 ≤ crossingFlux (coherentCurves hF) nin nout s ∧
        crossingFlux (coherentCurves hF) nin nout s ≤ F s) ∧
      (F s ≤ 0 → F s ≤ crossingFlux (coherentCurves hF) nin nout s ∧
        crossingFlux (coherentCurves hF) nin nout s ≤ 0) := by
  have hl := sideLen_coherentCurves hF s
  by_cases hpos : 0 < F s
  · have hv : ∀ j ∈ range ((coherentCurves hF).counts.sideLen s),
        0 ≤ crossingValue (coherentCurves hF) nin nout s j ∧
          crossingValue (coherentCurves hF) nin nout s j ≤ 1 := fun j hj => by
      rw [crossingValue, crossingDir_coherentCurves hF (mem_range.1 hj), if_pos (by simpa)]
      exact h1 _
    have a := sum_nonneg fun j hj => (hv j hj).1
    have b := sum_le_card_nsmul _ _ 1 fun j hj => (hv j hj).2
    simp only [card_range, nsmul_eq_mul, mul_one] at b
    change _ ≤ crossingFlux _ _ _ _ at a
    change crossingFlux _ _ _ _ ≤ _ at b
    omega
  · have hv : ∀ j ∈ range ((coherentCurves hF).counts.sideLen s),
        -1 ≤ crossingValue (coherentCurves hF) nin nout s j ∧
          crossingValue (coherentCurves hF) nin nout s j ≤ 0 := fun j hj => by
      rw [crossingValue, crossingDir_coherentCurves hF (mem_range.1 hj),
          if_neg (by simpa using hpos)]
      have := h0 (crossingArc (coherentCurves hF) s j)
      omega
    have a := sum_nonpos fun j hj => (hv j hj).2
    have b := card_nsmul_le_sum _ _ (-1) fun j hj => (hv j hj).1
    simp only [card_range, nsmul_eq_mul] at b
    change crossingFlux _ _ _ _ ≤ _ at a
    change _ ≤ crossingFlux _ _ _ _ at b
    omega

/-- Fitting values at the arcs of curves with no gain give a cycle. -/
theorem isCycle_crossingFlux [Fintype D] (A : K.Curves) {nin nout : D × ℕ → ℤ}
    (hfit : ∀ s j, j < A.counts.sideLen s →
      crossingValue A nin nout (K.glue s) (A.counts.sideLen s - 1 - j) =
        -crossingValue A nin nout s j)
    (hgain : ∀ c i, i < (A.arcs c).length → nout (c, i) = nin (c, i)) :
    K.IsCycle (crossingFlux A nin nout) :=
  ⟨crossingFlux_glue A nin nout hfit, fun s => by
    have h0 : ∀ c, cornerGain A nin nout c = 0 := fun c =>
      sum_eq_zero fun i hi => sub_eq_zero.2 (hgain c i (mem_range.1 hi))
    simp [crossingFlux_tri, h0]⟩

open Classical in
/-- One for the arcs of the component of `a`, zero for the others. -/
def componentValue (A : K.Curves) (a x : D × ℕ) : ℤ :=
  if Relation.EqvGen (ArcStep A) a x then 1 else 0

/-- The values of a component fit. -/
theorem componentValue_fit (A : K.Curves) (a : D × ℕ) (s : D) (j : ℕ)
    (hj : j < A.counts.sideLen s) :
    crossingValue A (componentValue A a) (componentValue A a) (K.glue s)
        (A.counts.sideLen s - 1 - j) =
      -crossingValue A (componentValue A a) (componentValue A a) s j := by
  classical
  have hs : ArcStep A (crossingArc A s j)
      (crossingArc A (K.glue s) (A.counts.sideLen s - 1 - j)) := ⟨s, j, hj, rfl, rfl⟩
  have hiff : Relation.EqvGen (ArcStep A) a (crossingArc A (K.glue s)
        (A.counts.sideLen s - 1 - j)) ↔ Relation.EqvGen (ArcStep A) a (crossingArc A s j) :=
    ⟨fun h => h.trans _ _ _ (.symm _ _ (.rel _ _ hs)), fun h => h.trans _ _ _ (.rel _ _ hs)⟩
  simp only [crossingValue, crossingDir_glue A hj, componentValue, hiff]
  cases crossingDir A s j <;> simp

/-- The flux of a component, in both notations. -/
theorem componentFlux_eq_crossingFlux (A : K.Curves) (a : D × ℕ) (ε : Bool) (s : D) :
    componentFlux A a ε s =
      (if ε then 1 else -1) * crossingFlux A (componentValue A a) (componentValue A a) s := by
  have hl : (K.sideList negItem (weightedArcs A a ε) s).length = A.counts.sideLen s := by
    simp [sideList, weightedArcs, ArcCounts.sideLen, Curves.counts]
  rw [componentFlux, crossingFlux, mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun j => (if ε then 1 else -1) *
      crossingValue A (componentValue A a) (componentValue A a) s j), ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_)
  simp only [List.length_map, hl] at h1
  rw [List.getElem_map, getElem_sideList_weightedArcs, List.getElem_ofFn]
  simp only [componentWeight, crossingValue, crossingDir, componentValue, Prod.mk.eta,
    List.getD_eq_getElem _ _ (by rw [A.length_sideList]; exact h1 :
      j < (K.sideList not A.arcs s).length)]
  cases (K.sideList not A.arcs s)[j]'(by rw [A.length_sideList]; exact h1) <;> cases ε <;>
    split_ifs <;> simp_all

/-- Integers that are the flux of vertex weights. -/
def IsBoundary (K : DartSurface D Δ V) (F : D → ℤ) : Prop :=
  ∃ u : V → ℤ, ∀ s, F s = K.flux (fun c => u (K.vert c)) s

theorem IsBoundary.add {F G : D → ℤ} (hF : K.IsBoundary F) (hG : K.IsBoundary G) :
    K.IsBoundary (F + G) := by
  obtain ⟨u, hu⟩ := hF
  obtain ⟨v, hv⟩ := hG
  exact ⟨u + v, fun s => by simp only [Pi.add_apply, hu, hv, flux]; ring⟩

theorem IsBoundary.smul {F : D → ℤ} (hF : K.IsBoundary F) (k : ℤ) : K.IsBoundary (k • F) := by
  obtain ⟨u, hu⟩ := hF
  exact ⟨k • u, fun s => by simp only [Pi.smul_apply, smul_eq_mul, hu, flux]; ring⟩

theorem IsBoundary.sub {F G : D → ℤ} (hF : K.IsBoundary F) (hG : K.IsBoundary G) :
    K.IsBoundary (F - G) := by
  simpa [sub_eq_add_neg] using hF.add (hG.smul (-1))

theorem IsBoundary.zero : K.IsBoundary 0 :=
  ⟨0, fun _ => by simp [flux]⟩

/-- A boundary is a cycle. -/
theorem IsBoundary.isCycle {F : D → ℤ} (hF : K.IsBoundary F) : K.IsCycle F := by
  obtain ⟨u, hu⟩ := hF
  refine ⟨fun s => ?_, fun s => by simp only [hu, flux, K.next_three]; ring⟩
  have e := K.vert_glue (K.glue s)
  rw [K.glue_glue] at e
  simp only [hu, flux, K.vert_glue, ← e]
  ring

/-- No boundary runs along the cycle in its direction. -/
def IsTight (K : DartSurface D Δ V) (F : D → ℤ) : Prop :=
  ∀ b, K.IsBoundary b → (∀ s, F s = 0 → b s = 0) → (∀ s, 0 ≤ F s * b s) → b = 0

variable [Fintype D]

/-- Every class has a tight cycle. -/
theorem exists_tight {F : D → ℤ} (hF : K.IsCycle F) :
    ∃ G, K.IsCycle G ∧ K.IsBoundary (G - F) ∧ K.IsTight G := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ G, K.IsCycle G ∧ K.IsBoundary (G - F) ∧ ∑ s, (G s).natAbs = n
  have hP : ∃ n, P n := ⟨_, F, hF, by simpa using IsBoundary.zero, rfl⟩
  obtain ⟨G, hG, hGF, hsize⟩ := Nat.find_spec hP
  refine ⟨G, hG, hGF, fun b hb hsupp hconf => ?_⟩
  by_contra hne
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 hne
  obtain ⟨u, hu⟩ := hb
  set i := max (u (K.vert (K.next s₀))) (u (K.vert (K.next (K.next s₀))))
  set b' : D → ℤ := K.flux fun c => if i ≤ u (K.vert c) then 1 else 0 with hb'
  have hb'B : K.IsBoundary b' := ⟨fun v => if i ≤ u v then 1 else 0, fun s => rfl⟩
  have hle : ∀ s, (G s - b' s).natAbs ≤ (G s).natAbs := fun s => by
    have h1 := hu s
    have h2 := hsupp s
    have h3 : (0 ≤ G s ∧ 0 ≤ b s) ∨ (G s ≤ 0 ∧ b s ≤ 0) := by
      rcases mul_nonneg_iff.1 (hconf s) with h | h <;> tauto
    simp only [hb', flux] at h1 ⊢
    split_ifs <;> omega
  have hlt : (G s₀ - b' s₀).natAbs < (G s₀).natAbs := by
    have h1 := hu s₀
    have h2 := hsupp s₀
    have h3 : (0 ≤ G s₀ ∧ 0 ≤ b s₀) ∨ (G s₀ ≤ 0 ∧ b s₀ ≤ 0) := by
      rcases mul_nonneg_iff.1 (hconf s₀) with h | h <;> tauto
    simp only [Pi.zero_apply] at hs₀
    simp only [hb', flux, i] at h1 ⊢
    split_ifs <;> omega
  refine Nat.find_min hP (m := ∑ s, (G s - b' s).natAbs) (hsize ▸ sum_lt_sum (fun s _ => hle s)
    ⟨s₀, mem_univ _, hlt⟩) ⟨G - b', hG.sub hb'B.isCycle, ?_, rfl⟩
  rw [sub_right_comm]
  exact hGF.sub hb'B

omit [Fintype D] in
/-- Integral combinations of vertex links over the rationals are boundaries. -/
theorem isBoundary_of_mem_span [Fintype V] [DecidableEq V] {F : D → ℤ}
    (h : (fun s => (F s : ℚ)) ∈ Submodule.span ℚ (Set.range K.linkFlux)) : K.IsBoundary F := by
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
  refine ⟨fun v => ⌊q v⌋, fun s => ?_⟩
  have := congrFun hq s
  simp only [Finset.sum_apply, Pi.smul_apply, linkFlux, smul_eq_mul, mul_sub, mul_ite, mul_one,
    mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, if_true] at this
  have e : q (K.vert (K.next s)) = q (K.vert (K.next (K.next s))) + (F s : ℤ) := by linarith
  simp only [flux, e, Int.floor_add_intCast]
  ring

omit [Fintype D] in
/-- Coherent curves are essential when no boundary lies between nothing and their flux. -/
theorem isEssential_coherentCurves [Fintype V] [DecidableEq V] {F : D → ℤ} (hF : K.IsCycle F)
    (h : ∀ b, K.IsBoundary b → (∀ s, (0 ≤ F s → 0 ≤ b s ∧ b s ≤ F s) ∧
      (F s ≤ 0 → F s ≤ b s ∧ b s ≤ 0)) → b = 0) : (coherentCurves hF).IsEssential := by
  classical
  intro c i hi ε hmem
  set A := coherentCurves hF
  set n := componentValue A (c, i) with hn
  set b := crossingFlux A n n with hb
  have hn01 : ∀ a, 0 ≤ n a ∧ n a ≤ 1 := fun a => by
    simp only [hn, componentValue]; split_ifs <;> omega
  have hbb : K.IsBoundary b := by
    have : K.IsBoundary ((if ε then (1 : ℤ) else -1) • b) := isBoundary_of_mem_span (by
      simpa [componentFlux_eq_crossingFlux] using hmem)
    have := this.smul (if ε then (1 : ℤ) else -1)
    cases ε <;> simpa using this
  have hzero := h b hbb fun s => crossingFlux_mem hF hn01 hn01 s
  obtain ⟨h1, h2, h3⟩ := arcEnd_spec A (a := (c, i)) hi true
  have hval : 0 < b (arcEnd A (c, i) true).1 := by
    refine sum_pos' (fun j hj => ?_) ⟨_, mem_range.2 h1, ?_⟩
    · have := crossingDir_coherentCurves hF h1
      rw [h3] at this
      rw [crossingValue, crossingDir_coherentCurves hF (mem_range.1 hj), ← this, if_pos rfl]
      exact (hn01 _).1
    · rw [crossingValue, h3, if_pos rfl, h2, hn, componentValue, if_pos (.refl _)]
      exact one_pos
  rw [hzero] at hval
  exact lt_irrefl _ hval

omit [Fintype D] in
/-- Coherent curves of tight cycles are essential. -/
theorem IsTight.isEssential [Fintype V] [DecidableEq V] {F : D → ℤ} (ht : K.IsTight F)
    (hF : K.IsCycle F) : (coherentCurves hF).IsEssential :=
  isEssential_coherentCurves hF fun b hb hbF => by
    refine ht b hb (fun s hs => ?_) fun s => ?_
    · have := hbF s; omega
    · rcases le_total 0 (F s) with h | h
      · exact mul_nonneg h ((hbF s).1 h).1
      · exact mul_nonneg_of_nonpos_of_nonpos h ((hbF s).2 h).2

variable [Fintype Δ] [Fintype V]

variable (K) in
/-- Vertex and triangle weights `u`, `κ` with `2 ∑ u + ∑ κ = 0`, read at the corners. -/
def balanced : AddSubgroup (D → ℤ) where
  carrier := {w | ∃ (u : V → ℤ) (κ : Δ → ℤ),
    (∀ s, w s = u (K.vert s) + κ (K.tri s)) ∧ 2 * ∑ v, u v + ∑ t, κ t = 0}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, κ, h, hb⟩ ⟨u', κ', h', hb'⟩
    refine ⟨u + u', κ + κ', fun s => ?_, ?_⟩
    · simp only [Pi.add_apply, h, h']; ring
    · simp only [Pi.add_apply, sum_add_distrib]; linear_combination hb + hb'
  neg_mem' := by
    rintro _ ⟨u, κ, h, hb⟩
    refine ⟨-u, -κ, fun s => ?_, ?_⟩
    · simp only [Pi.neg_apply, h]; ring
    · simp only [Pi.neg_apply, sum_neg_distrib]; linear_combination -hb

/-- Corner numbers without flux whose total vanishes are balanced. -/
theorem mem_balanced_of_flux_eq_zero {w : D → ℤ} (hw : ∀ s, K.flux w s = 0) (hsum : ∑ s, w s = 0) :
    w ∈ balanced K := by
  classical
  have hstep : ∀ s, w (K.next s) = w s := fun s => by
    have h1 := hw (K.next s)
    have h2 := hw s
    simp only [flux, K.next_three] at h1 h2
    omega
  refine ⟨0, fun t => w (Function.surjInv K.tri_surjective t), fun s => ?_, ?_⟩
  · have := Function.surjInv_eq K.tri_surjective (K.tri s)
    simp only [Pi.zero_apply, zero_add]
    rcases K.eq_of_tri_eq _ _ this.symm with e | e | e <;> rw [e] <;> simp [hstep]
  · rw [← sum_fiberwise univ K.tri] at hsum
    have e : ∀ t, ∑ s with K.tri s = t, w s = 3 * w (Function.surjInv K.tri_surjective t) :=
      fun t => by
        conv_lhs => rw [← Function.surjInv_eq K.tri_surjective t]
        refine (ArcCounts.sum_tri (K := K) w _).trans ?_
        simp only [hstep]
        ring
    simp only [e, ← mul_sum] at hsum
    simp only [Pi.zero_apply, sum_const_zero]
    omega

variable [DecidableEq D] [DecidableEq Δ] [DecidableEq V]

/-- Essential curves of one class have turnings that agree modulo balanced weights. -/
theorem turn_sub_mem_balanced (hflat : K.IsFlat) {A B : K.Curves} (hA : A.IsEssential)
    (hB : B.IsEssential) (h : K.IsBoundary (K.flux B.turn - K.flux A.turn)) :
    B.turn - A.turn ∈ balanced K := by
  obtain ⟨u, hu⟩ := h
  set z : D → ℤ := fun s => B.turn s - A.turn s - u (K.vert s)
  have hz : ∀ s, z (K.next s) = z (K.next (K.next s)) := fun s => by
    have := hu s
    simp only [z, flux, Pi.sub_apply] at this ⊢
    linarith
  have hzz : ∀ s, z (K.next s) = z s := fun s => by
    have := hz (K.next s)
    rw [K.next_three] at this
    exact (hz s).trans this
  have hκ : ∀ s, z (Function.surjInv K.tri_surjective (K.tri s)) = z s := fun s => by
    rcases K.eq_of_tri_eq _ _ (Function.surjInv_eq K.tri_surjective (K.tri s)).symm with e | e | e
        <;>
      rw [e] <;> simp [hzz]
  refine ⟨u, fun t => z (Function.surjInv K.tri_surjective t), fun s => ?_,
    two_mul_sum_add_sum_eq_zero hflat hA hB u _ fun s => ?_⟩
  · simp only [hκ, z, Pi.sub_apply]; ring
  · simp only [hκ, z]; ring

end TuraevViro.DartSurface

end
