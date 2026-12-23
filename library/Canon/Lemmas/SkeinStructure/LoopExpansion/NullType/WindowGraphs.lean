/-
The cores of a node in a window as graphs over the height.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowCrossings
import Canon.Lemmas.Tangle.CrossTurnWindow

/-!
# The cores in a window as graphs over the height

Each core passes a height of the window once, at a time that depends continuously on the height.
Two cores have the same abscissa at a height only at their crossings, so between the crossings
their order from left to right is that at an edge of the band.

## Main definitions

* `SkeinStructure.NullType.crossHeight`: the heights of the crossings.
* `SkeinStructure.NullType.IsCoreTime`: the times at which the cores pass the heights.

## Main results

* `SkeinStructure.NullType.exists_isCoreTime`: the times exist.
* `SkeinStructure.NullType.IsCoreTime.meet`: equal abscissas are those of crossings.
* `SkeinStructure.NullType.IsCoreTime.order_fst_third`,
  `SkeinStructure.NullType.IsCoreTime.order_snd_third`,
  `SkeinStructure.NullType.IsCoreTime.order_fst_snd`: the orders between the crossings.
-/

open Set Real Clasper

noncomputable section

namespace SkeinStructure.NullType

/-- The height of a crossing of the window. -/
def crossHeight (i : Fin 4) : ℝ := windowShear (crossPoint i)

/-- The crossings lie in the band, at increasing heights. -/
theorem crossHeight_mem (i : Fin 4) :
    crossHeight i ∈ Ioo (-(131 / 100) : ℝ) (231 / 100) ∧
      crossHeight i ∈ Icc (-(33 / 25) : ℝ) (58 / 25) := by
  have h := (windowShear_crossPoint i).1
  exact ⟨h, (by linarith [h.1] : (_ : ℝ) ≤ windowShear _),
    (by linarith [h.2] : windowShear _ ≤ (_ : ℝ))⟩

/-- A core has period a full turn. -/
theorem periodic_nodeCore (k : Fin 3) : Function.Periodic (nodeCore k) (2 * π) := fun t => by
  rw [nodeCore, nodeCore, stdTube_add_two_pi]

/-- The times `τ k h` at which the cores pass the heights `h` of the window. -/
structure IsCoreTime (τ : Fin 3 → ℝ → ℝ) : Prop where
  /-- The times are continuous in the height. -/
  continuous : ∀ k, Continuous (τ k)
  /-- At this time the core is in the window, at this height. -/
  spec : ∀ k, ∀ h ∈ Icc (-(33 / 25) : ℝ) (58 / 25),
    InWindow (nodeCore k (τ k h)).2 ∧ windowHeight (nodeCore k (τ k h)).2 = h
  /-- There is no other time in the window, up to full turns. -/
  eq : ∀ k t, InWindow (nodeCore k t).2 →
    ∃ n : ℤ, t = τ k (windowHeight (nodeCore k t).2) + n * (2 * π)

/-- **The cores pass each height of the window once.** -/
theorem exists_isCoreTime : ∃ τ, IsCoreTime τ := by
  suffices ∀ k : Fin 3, ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ h ∈ Icc (-(33 / 25) : ℝ) (58 / 25),
      InWindow (nodeCore k (τ h)).2 ∧ windowHeight (nodeCore k (τ h)).2 = h) ∧
      ∀ t, InWindow (nodeCore k t).2 →
        ∃ n : ℤ, t = τ (windowHeight (nodeCore k t).2) + n * (2 * π) by
    choose τ h1 h2 h3 using this
    exact ⟨τ, h1, h2, h3⟩
  intro k
  obtain ⟨p, q, hpq, hp, hq, hsub, hiff⟩ := exists_arcInterval k
  obtain ⟨hd0, hd1, hd2⟩ := discCos_lt_edgeCos k
  have hαβ : arccos (edgeCos k) < arccos (discCos k) :=
    strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by linarith, hd2.le⟩ hd1
  have hm : StrictMonoOn (arcHeight k) (Icc p q) := (strictMonoOn_arcHeight k).mono fun a ha =>
    ⟨by linarith [(hsub ha).1], by linarith [(hsub ha).2]⟩
  have hmaps : ∀ a ∈ Icc p q, arcHeight k a ∈ Icc (-(33 / 25) : ℝ) (58 / 25) := fun a ha =>
    ⟨hp ▸ hm.monotoneOn (left_mem_Icc.2 hpq.le) ha ha.1,
      hq ▸ hm.monotoneOn ha (right_mem_Icc.2 hpq.le) ha.2⟩
  let f : Icc p q → Icc (-(33 / 25) : ℝ) (58 / 25) := fun a => ⟨arcHeight k a, hmaps a a.2⟩
  have hf : StrictMono f := fun a b hab => hm a.2 b.2 hab
  have hfs : Function.Surjective f := fun h => by
    obtain ⟨a, ha, e⟩ := intermediate_value_Icc hpq.le
      (fun a _ => (hasDerivAt_arcHeight k a).continuousAt.continuousWithinAt)
      (show (h : ℝ) ∈ Icc (arcHeight k p) (arcHeight k q) by rw [hp, hq]; exact h.2)
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩
  let e := hf.orderIsoOfSurjective f hfs
  let α : ℝ → ℝ := fun h => e.symm (projIcc _ _ (by norm_num) h)
  have hα : Continuous α :=
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)
  have hαspec : ∀ h ∈ Icc (-(33 / 25) : ℝ) (58 / 25), α h ∈ Icc p q ∧ arcHeight k (α h) = h := by
    intro h hh
    refine ⟨(e.symm _).2, ?_⟩
    have := e.apply_symm_apply (projIcc _ _ (by norm_num) h)
    rw [projIcc_of_mem _ hh] at this
    simp only [α, projIcc_of_mem _ hh]
    exact congrArg Subtype.val this
  refine ⟨fun h => coreSign k * (α h - coreShift k),
    continuous_const.mul (hα.sub continuous_const), fun h hh => ?_, fun t ht => ?_⟩
  · obtain ⟨hm', hH⟩ := hαspec h hh
    have hang : coreAngle k (coreSign k * (α h - coreShift k)) = α h := by
      rw [coreAngle, ← mul_assoc, coreSign_mul_self, one_mul, sub_add_cancel]
    rw [inWindow_nodeCore_iff, windowHeight_nodeCore, hang]
    exact ⟨(hiff _).2 ⟨0, by simpa using hm'⟩, hH⟩
  · obtain ⟨n, hn⟩ := (hiff _).1 ((inWindow_nodeCore_iff k t).1 ht)
    have hH : windowHeight (nodeCore k t).2 ∈ Icc (-(33 / 25) : ℝ) (58 / 25) := ht.2
    obtain ⟨hm', e'⟩ := hαspec _ hH
    have hper : arcHeight k (coreAngle k t + n * (2 * π)) = arcHeight k (coreAngle k t) := by
      simp only [arcHeight, arcTurn, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
    have hang : α (windowHeight (nodeCore k t).2) = coreAngle k t + n * (2 * π) :=
      hm.injOn hm' hn (by rw [e', hper, windowHeight_nodeCore])
    obtain ⟨s, hs⟩ : ∃ s : ℤ, coreSign k = s := by
      fin_cases k
      · exact ⟨1, by simp [coreSign]⟩
      · exact ⟨1, by simp [coreSign]⟩
      · exact ⟨-1, by simp [coreSign]⟩
    refine ⟨-(s * n), ?_⟩
    dsimp only
    rw [hang, coreAngle, Int.cast_neg, Int.cast_mul, ← hs]
    linear_combination (-t) * coreSign_mul_self k

namespace IsCoreTime

variable {τ : Fin 3 → ℝ → ℝ} (hτ : IsCoreTime τ)
include hτ

/-- In the window the point of a core is that at the time of its height. -/
theorem nodeCore_eq {k : Fin 3} {t : ℝ} (ht : InWindow (nodeCore k t).2) :
    nodeCore k t = nodeCore k (τ k (windowHeight (nodeCore k t).2)) := by
  obtain ⟨n, hn⟩ := hτ.eq k t ht
  conv_lhs => rw [hn]
  exact (periodic_nodeCore k).int_mul n _

/-- The abscissa at a height is continuous. -/
theorem continuous_abscissa (k : Fin 3) :
    Continuous fun h => (windowCoord (nodeCore k (τ k h))).1 :=
  continuous_fst.comp (contDiff_windowCoord.continuous.comp
    ((contDiff_nodeCore k).continuous.comp (hτ.continuous k)))

/-- At the height of a crossing its two cores are at its point. -/
theorem windowTurn_crossHeight (i : Fin 4) :
    windowTurn (nodeCore (crossPair i).1 (τ (crossPair i).1 (crossHeight i))).2 = crossPoint i ∧
      windowTurn (nodeCore (crossPair i).2 (τ (crossPair i).2 (crossHeight i))).2 =
        crossPoint i := by
  have key : ∀ k, (∃ t, windowTurn (nodeCore k t).2 = crossPoint i) →
      windowTurn (nodeCore k (τ k (crossHeight i))).2 = crossPoint i := fun k hk => by
    obtain ⟨t, ht⟩ := hk
    have hH : windowHeight (nodeCore k t).2 = crossHeight i := congrArg windowShear ht
    rw [← hH, ← hτ.nodeCore_eq (windowLift_crossPoint ht 0).1, ht]
  exact ⟨key _ (exists_time_crossPoint i).1, key _ (exists_time_crossPoint i).2⟩

/-- At the height of a crossing its two cores have the same abscissa. -/
theorem fst_crossHeight {i : Fin 4} {j k : Fin 3} (hp : crossPair i = (j, k)) :
    (windowCoord (nodeCore j (τ j (crossHeight i)))).1 =
      (windowCoord (nodeCore k (τ k (crossHeight i)))).1 := by
  have h := hτ.windowTurn_crossHeight i
  rw [hp] at h
  simp only [windowCoord, h.1, h.2]

/-- **Equal abscissas are those of crossings.** -/
theorem meet {h : ℝ} (hh : h ∈ Icc (-(33 / 25) : ℝ) (58 / 25)) {j k : Fin 3}
    (e : (windowCoord (nodeCore j (τ j h))).1 = (windowCoord (nodeCore k (τ k h))).1) :
    j = k ∨ ∃ i, h = crossHeight i ∧ (crossPair i = (j, k) ∨ crossPair i = (k, j)) := by
  refine or_iff_not_imp_left.2 fun hjk => ?_
  obtain ⟨hw, hH⟩ := hτ.spec j h hh
  have e2 : (nodeCore j (τ j h)).2 = (nodeCore k (τ k h)).2 := (proj_windowCoord_eq_iff _ _).1
    (Prod.ext e (hH.trans (hτ.spec k h hh).2.symm))
  obtain ⟨i, hi, hp⟩ := exists_crossPoint hjk e2 hw
  exact ⟨i, by rw [← hH, windowHeight, hi, crossHeight], hp⟩

/-- Two cores keep their order over heights without a crossing of the two. -/
theorem lt_of_lt {j k : Fin 3} {a b s t : ℝ} (hab : Icc a b ⊆ Icc (-(33 / 25) : ℝ) (58 / 25))
    (hjk : j ≠ k)
    (hne : ∀ i, crossHeight i ∈ Icc a b → crossPair i ≠ (j, k) ∧ crossPair i ≠ (k, j))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (h : (windowCoord (nodeCore j (τ j s))).1 < (windowCoord (nodeCore k (τ k s))).1) :
    (windowCoord (nodeCore j (τ j t))).1 < (windowCoord (nodeCore k (τ k t))).1 := by
  refine sub_pos.1 (TangleB.pos_of_pos_of_forall_ne_zero
    (φ := fun r => (windowCoord (nodeCore k (τ k r))).1 - (windowCoord (nodeCore j (τ j r))).1)
    ((hτ.continuous_abscissa k).sub (hτ.continuous_abscissa j)).continuousOn (fun r hr e => ?_)
    hs ht
    (sub_pos.2 h))
  obtain hjk' | ⟨i, rfl, hp⟩ := hτ.meet (hab hr) (sub_eq_zero.1 e).symm
  · exact hjk hjk'
  · exact hp.elim (hne i hr).1 (hne i hr).2

/-- The order at the bottom of the band. -/
theorem fst_bottom :
    (windowCoord (nodeCore 0 (τ 0 (-(33 / 25))))).1 <
        (windowCoord (nodeCore 2 (τ 2 (-(33 / 25))))).1 ∧
      (windowCoord (nodeCore 2 (τ 2 (-(33 / 25))))).1 <
        (windowCoord (nodeCore 1 (τ 1 (-(33 / 25))))).1 :=
  bottom_order (t := fun k => τ k (-(33 / 25)))
    (fun k => (hτ.spec k _ ⟨le_rfl, by norm_num⟩).1) fun k => (hτ.spec k _ ⟨le_rfl, by norm_num⟩).2

/-- The order at the top of the band. -/
theorem fst_top :
    (windowCoord (nodeCore 1 (τ 1 (58 / 25)))).1 < (windowCoord (nodeCore 0 (τ 0 (58 / 25)))).1 ∧
      (windowCoord (nodeCore 0 (τ 0 (58 / 25)))).1 <
        (windowCoord (nodeCore 2 (τ 2 (58 / 25)))).1 :=
  top_order (t := fun k => τ k (58 / 25))
    (fun k => (hτ.spec k _ ⟨by norm_num, le_rfl⟩).1) fun k => (hτ.spec k _ ⟨by norm_num, le_rfl⟩).2

/-- The first and the third core change their order at the second crossing. -/
theorem order_fst_third {h : ℝ} (hh : h ∈ Icc (-(33 / 25) : ℝ) (58 / 25)) :
    (h < crossHeight 1 →
        (windowCoord (nodeCore 0 (τ 0 h))).1 < (windowCoord (nodeCore 1 (τ 1 h))).1) ∧
      (crossHeight 1 < h →
        (windowCoord (nodeCore 1 (τ 1 h))).1 < (windowCoord (nodeCore 0 (τ 0 h))).1) := by
  constructor <;> intro hlt
  · refine hτ.lt_of_lt (a := -(33 / 25)) (b := h) (Icc_subset_Icc_right hh.2) (by decide)
      (fun i hi => ?_) (left_mem_Icc.2 hh.1) (right_mem_Icc.2 hh.1)
      (hτ.fst_bottom.1.trans hτ.fst_bottom.2)
    have := hi.2
    fin_cases i <;> first | exact absurd this (not_le.2 hlt) | simp [crossPair]
  · refine hτ.lt_of_lt (a := h) (b := 58 / 25) (Icc_subset_Icc_left hh.1) (by decide)
      (fun i hi => ?_) (right_mem_Icc.2 hh.2) (left_mem_Icc.2 hh.2) hτ.fst_top.1
    have := hi.1
    fin_cases i <;> first | exact absurd this (not_le.2 hlt) | simp [crossPair]

/-- The second and the third core change their order at the third crossing. -/
theorem order_snd_third {h : ℝ} (hh : h ∈ Icc (-(33 / 25) : ℝ) (58 / 25)) :
    (h < crossHeight 2 →
        (windowCoord (nodeCore 2 (τ 2 h))).1 < (windowCoord (nodeCore 1 (τ 1 h))).1) ∧
      (crossHeight 2 < h →
        (windowCoord (nodeCore 1 (τ 1 h))).1 < (windowCoord (nodeCore 2 (τ 2 h))).1) := by
  constructor <;> intro hlt
  · refine hτ.lt_of_lt (a := -(33 / 25)) (b := h) (Icc_subset_Icc_right hh.2) (by decide)
      (fun i hi => ?_) (left_mem_Icc.2 hh.1) (right_mem_Icc.2 hh.1) hτ.fst_bottom.2
    have := hi.2
    fin_cases i <;> first | exact absurd this (not_le.2 hlt) | simp [crossPair]
  · refine hτ.lt_of_lt (a := h) (b := 58 / 25) (Icc_subset_Icc_left hh.1) (by decide)
      (fun i hi => ?_) (right_mem_Icc.2 hh.2) (left_mem_Icc.2 hh.2)
      (hτ.fst_top.1.trans hτ.fst_top.2)
    have := hi.1
    fin_cases i <;> first | exact absurd this (not_le.2 hlt) | simp [crossPair]

/-- The first and the second core change their order at the first and at the last crossing. -/
theorem order_fst_snd {h : ℝ} (hh : h ∈ Icc (-(33 / 25) : ℝ) (58 / 25)) :
    (h < crossHeight 0 →
        (windowCoord (nodeCore 0 (τ 0 h))).1 < (windowCoord (nodeCore 2 (τ 2 h))).1) ∧
      (crossHeight 0 < h → h < crossHeight 3 →
        (windowCoord (nodeCore 2 (τ 2 h))).1 < (windowCoord (nodeCore 0 (τ 0 h))).1) ∧
      (crossHeight 3 < h →
        (windowCoord (nodeCore 0 (τ 0 h))).1 < (windowCoord (nodeCore 2 (τ 2 h))).1) := by
  have hm : StrictMono crossHeight := strictMono_windowShear_crossPoint
  refine ⟨fun hlt => ?_, fun h0 h3 => ?_, fun hlt => ?_⟩
  · refine hτ.lt_of_lt (a := -(33 / 25)) (b := h) (Icc_subset_Icc_right hh.2) (by decide)
      (fun i hi => absurd (hi.2.trans_lt hlt) (not_lt.2 (hm.monotone (Fin.zero_le i))))
      (left_mem_Icc.2 hh.1) (right_mem_Icc.2 hh.1) hτ.fst_bottom.1
  · have h1 := hm (show (0 : Fin 4) < 1 by decide)
    have h13 := hm (show (1 : Fin 4) < 3 by decide)
    have e : (windowCoord (nodeCore 0 (τ 0 (crossHeight 1)))).1 =
        (windowCoord (nodeCore 1 (τ 1 (crossHeight 1)))).1 := hτ.fst_crossHeight rfl
    have hmid : (windowCoord (nodeCore 2 (τ 2 (crossHeight 1)))).1 <
        (windowCoord (nodeCore 0 (τ 0 (crossHeight 1)))).1 := by
      rw [e]
      exact (hτ.order_snd_third (crossHeight_mem 1).2).1 (hm (by decide))
    refine hτ.lt_of_lt (a := min h (crossHeight 1)) (b := max h (crossHeight 1))
      (fun r hr => ⟨(le_min hh.1 (crossHeight_mem 1).2.1).trans hr.1,
        hr.2.trans (max_le hh.2 (crossHeight_mem 1).2.2)⟩) (by decide) (fun i hi => ?_)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩ hmid
    have hi0 : crossHeight 0 < crossHeight i := (lt_min h0 h1).trans_le hi.1
    have hi3 : crossHeight i < crossHeight 3 := hi.2.trans_lt (max_lt h3 h13)
    fin_cases i <;>
      first
      | exact absurd hi0 (lt_irrefl _)
      | exact absurd hi3 (lt_irrefl _)
      | simp [crossPair]
  · refine hτ.lt_of_lt (a := h) (b := 58 / 25) (Icc_subset_Icc_left hh.1) (by decide)
      (fun i hi => absurd (hlt.trans_le hi.1) (not_lt.2 (hm.monotone (Fin.le_last i))))
      (right_mem_Icc.2 hh.2) (left_mem_Icc.2 hh.2) hτ.fst_top.2

end IsCoreTime

end SkeinStructure.NullType

end
