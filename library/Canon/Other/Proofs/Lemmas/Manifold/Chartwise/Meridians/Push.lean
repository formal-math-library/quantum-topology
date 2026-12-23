import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Shell

/-!
# Pushing a map off middle slices

Let a space map to the shell of a thickened graph, and for some edges let maps to the circle be
close to the crossings along it. Off the fibres of these maps over values near minus one the
crossings have small real lifts, and clamping them moves the map along the tubes into the shell
without the middle slices of those edges.

## Main definitions

* `Canon.GraphThickening.IsNearCrossing`: a map to the circle close to a crossing along a map;
* `Canon.GraphThickening.offFibres`: the points off the chosen fibres.

## Main results

* `Canon.GraphThickening.exists_push`
-/

noncomputable section

open Set Metric Topology
open scoped Real unitInterval

namespace Canon

namespace GraphThickening

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {T : GraphThickening X}

/-- A map to the circle is within a small angle of a crossing along a map to the shell. -/
def IsNearCrossing (p : C(S, T.shell)) (i : Fin T.edgeCount) (θ : C(S, Circle)) : Prop :=
  ∀ y, |Complex.arg (T.crossingFun i (p y) / θ y : Circle)| < π / 8

/-- The points at which no chosen map takes its chosen value. -/
def offFibres (E : Finset (Fin T.edgeCount)) (θ : Fin T.edgeCount → C(S, Circle))
    (β : Fin T.edgeCount → ℝ) : Set S :=
  {y | ∀ i ∈ E, θ i y ≠ Circle.exp (2 * π * β i)}

theorem continuous_crossingFun_comp (p : C(S, T.shell)) (i : Fin T.edgeCount) :
    Continuous fun y => T.crossingFun i (p y) :=
  (T.crossing i).continuous.comp
    ((continuous_subtype_val.comp p.continuous).subtype_mk fun y => (p y).2.2)

/-- Off a fibre the crossing has a lift that is close to the lift of the near map. -/
theorem exists_lift_off_fibre (p : C(S, T.shell)) {i : Fin T.edgeCount} {θ : C(S, Circle)}
    (hθ : IsNearCrossing p i θ) {β : ℝ} :
    ∃ Ψ : S → ℝ, ContinuousOn Ψ {y | θ y ≠ Circle.exp (2 * π * β)} ∧
      (∀ y, Circle.exp (2 * π * Ψ y) = T.crossingFun i (p y)) ∧
      (∀ y, Ψ y ∈ Ioo (β - 1 - 1 / 16) (β + 1 / 16)) ∧
      ∀ y s, s ∈ Ioo (β - 1) β → θ y = Circle.exp (2 * π * s) → |Ψ y - s| < 1 / 16 := by
  -- the angle of `θ`, cut at the fibre
  set w : S → Circle := fun y => θ y / Circle.exp (2 * π * (β - 1 / 2)) with hw
  set Φ : S → ℝ := fun y => β - 1 / 2 + Complex.arg (w y) / (2 * π) with hΦ
  set δ : S → ℝ := fun y => Complex.arg (T.crossingFun i (p y) / θ y : Circle) / (2 * π)
  have hπ := Real.two_pi_pos
  have hΦe : ∀ y, Circle.exp (2 * π * Φ y) = θ y := fun y => by
    rw [hΦ, mul_add, mul_div_cancel₀ _ hπ.ne', Circle.exp_add, Circle.exp_arg, hw,
      mul_div_cancel]
  have hδ : ∀ y, |δ y| < 1 / 16 := fun y => by
    rw [abs_div, abs_of_pos hπ, div_lt_iff₀ hπ]
    linarith [hθ y]
  have hΦI : ∀ y, Φ y ∈ Ioc (β - 1) β := fun y => by
    have h1 := Complex.neg_pi_lt_arg (w y : ℂ)
    have h2 := Complex.arg_le_pi (w y : ℂ)
    constructor
    · have : -(1 / 2) < Complex.arg (w y : ℂ) / (2 * π) := by
        rw [lt_div_iff₀ hπ]; linarith
      simp only [hΦ]; linarith
    · have : Complex.arg (w y : ℂ) / (2 * π) ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]; linarith
      simp only [hΦ]; linarith
  refine ⟨fun y => Φ y + δ y, fun y hy => ?_, fun y => ?_, fun y => ?_, fun y s hs he => ?_⟩
  · have hslit : (w y : ℂ) ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hy ?_, Circle.coe_ne_zero _⟩
      have hwy := (Circle.exp_arg (w y)).symm
      rw [h] at hwy
      have hd : θ y = w y * Circle.exp (2 * π * (β - 1 / 2)) := (div_mul_cancel _ _).symm
      rw [hd, hwy, ← Circle.exp_add]
      congr 1
      ring
    have hnear : ((T.crossingFun i (p y) / θ y : Circle) : ℂ) ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, Circle.coe_ne_zero _⟩
      have := hθ y
      rw [h, abs_of_pos Real.pi_pos] at this
      linarith [Real.pi_pos]
    refine ContinuousAt.continuousWithinAt ((continuousAt_const.add ?_).add ?_)
    · exact (ContinuousAt.comp (f := fun z => (w z : ℂ)) (Complex.continuousAt_arg hslit)
        (continuous_subtype_val.comp (θ.continuous.div' continuous_const)).continuousAt).div_const _
    · exact (ContinuousAt.comp (f := fun z => ((T.crossingFun i (p z) / θ z : Circle) : ℂ))
        (Complex.continuousAt_arg hnear) (continuous_subtype_val.comp
          ((continuous_crossingFun_comp p i).div' θ.continuous)).continuousAt).div_const _
  · rw [mul_add, Circle.exp_add, hΦe, mul_div_cancel₀ _ hπ.ne', Circle.exp_arg, mul_div_cancel]
  · have := abs_lt.1 (hδ y)
    have := hΦI y
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hΦe y).trans he)
    have hm' : Φ y = s + m := mul_left_cancel₀ hπ.ne' (by linarith)
    have h1 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 :=
      ⟨by linarith [hs.2, (hΦI y).1], by linarith [hs.1, (hΦI y).2]⟩
    obtain rfl : m = 0 := by
      have h2 : (-1 : ℤ) < m ∧ m < 1 := by exact_mod_cast h1
      omega
    rw [show Φ y + δ y - s = δ y by rw [hm', Int.cast_zero]; ring]
    exact hδ y

/-- The clamp of a lift to the eighth around zero. -/
def clampEighth (u : ℝ) : ℝ :=
  max (-(1 / 8)) (min (1 / 8) u)

theorem clampEighth_of_abs_le {u : ℝ} (h : |u| ≤ 1 / 8) : clampEighth u = u := by
  rw [clampEighth, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- The progress clamped by its lift lies in the interval and away from one half. -/
theorem clamp_progress {t ψ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : ψ = t ∨ ψ = t - 1) :
    t + (clampEighth ψ - ψ) ∈ Ioo (0 : ℝ) 1 \ {1 / 2} ∧
      (ψ = t → t + (clampEighth ψ - ψ) ∈ Ioc (0 : ℝ) (1 / 8)) ∧
      (ψ = t - 1 → t + (clampEighth ψ - ψ) ∈ Ico (7 / 8 : ℝ) 1) := by
  have h1 : ψ = t → t + (clampEighth ψ - ψ) ∈ Ioc (0 : ℝ) (1 / 8) := fun h => by
    rw [h, clampEighth, max_eq_right (le_min (by norm_num) (by linarith [ht.1]))]
    exact ⟨by linarith [lt_min (show (0 : ℝ) < 1 / 8 by norm_num) ht.1],
      by linarith [min_le_left (1 / 8) t]⟩
  have h2 : ψ = t - 1 → t + (clampEighth ψ - ψ) ∈ Ico (7 / 8 : ℝ) 1 := fun h => by
    rw [h, clampEighth, min_eq_right (by linarith [ht.2])]
    exact ⟨by linarith [le_max_left (-(1 / 8) : ℝ) (t - 1)],
      by linarith [max_lt (show (-(1 / 8) : ℝ) < 0 by norm_num)
          (show t - 1 < 0 by linarith [ht.2])]⟩
  refine ⟨?_, h1, h2⟩
  rcases h with h | h
  · have := h1 h
    exact ⟨⟨this.1, by linarith [this.2]⟩, fun he => by
      linarith [this.2, mem_singleton_iff.1 he]⟩
  · have := h2 h
    exact ⟨⟨by linarith [this.1], this.2⟩, fun he => by
      linarith [this.1, mem_singleton_iff.1 he]⟩

/-- A map to the shell is pushed off the middle slices of edges over the points off the fibres of
maps close to their crossings, along their tubes. A point in a tube goes before the middle slice
when the near map is just below the fibre there, and behind it when just above. -/
theorem exists_push (p : C(S, T.shell)) (E : Finset (Fin T.edgeCount))
    {θ : Fin T.edgeCount → C(S, Circle)} {β : Fin T.edgeCount → ℝ}
    (hθ : ∀ i ∈ E, IsNearCrossing p i (θ i)) (hβ : ∀ i ∈ E, |β i - 1 / 2| ≤ 1 / 16) :
    ∃ (q : C(offFibres E θ β, T.cutShell (E : Set (Fin T.edgeCount))))
      (H : C(I × offFibres E θ β, T.shell)),
      (∀ y, H (0, y) = p y) ∧ (∀ y, (H (1, y) : X) = q y) ∧
      (∀ i ∈ E, ∀ y : offFibres E θ β, (p y : X) ∈ (T.tube i).target →
        (∀ u, (H (u, y) : X) ∈ T.layer i (Ioo 0 1)) ∧
        ∀ s, θ i y = Circle.exp (2 * π * s) →
          (s ∈ Ioo (β i - 1 / 4) (β i) → (q y : X) ∈ T.layer i (Ioc 0 (1 / 8))) ∧
          (s ∈ Ioo (β i) (β i + 1 / 4) → (q y : X) ∈ T.layer i (Ico (7 / 8) 1))) ∧
      ∀ y : offFibres E θ β, (∀ i ∈ E, (p y : X) ∉ (T.tube i).target) → ∀ u, H (u, y) = p y := by
  classical
  choose Ψ hΨc hΨe hΨI hΨs using
    fun i : E => exists_lift_off_fibre (β := β i.1) p (hθ i.1 i.2)
  set O := offFibres E θ β
  have hcont : ∀ i : E, Continuous fun y : O => Ψ i y.1 := fun i =>
    (hΨc i).comp_continuous continuous_subtype_val fun y => y.2 i.1 i.2
  -- in a tube a lift is the progress or one less
  have hdich : ∀ (i : E) (y : O), (p y : X) ∈ (T.tube i.1).target →
      Ψ i y.1 = T.progress i.1 (p y) ∨ Ψ i y.1 = T.progress i.1 (p y) - 1 := by
    intro i y hy
    have he := hΨe i y.1
    rw [crossingFun, if_pos hy] at he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have hm' : Ψ i y.1 = T.progress i.1 (p y) + m := mul_left_cancel₀ Real.two_pi_pos.ne'
      (by linarith)
    have hI := hΨI i y.1
    have hb := abs_le.1 (hβ i.1 i.2)
    have ht := progress_mem_Ioo hy
    have h2 : (-2 : ℤ) < m ∧ m < 1 := by
      constructor
      · exact_mod_cast (show (-2 : ℝ) < m by linarith [hI.1, ht.2])
      · exact_mod_cast (show (m : ℝ) < 1 by linarith [hI.2, ht.1])
    rcases (show m = 0 ∨ m = -1 by omega) with rfl | rfl
    · exact .inl (by rw [hm', Int.cast_zero, add_zero])
    · exact .inr (by rw [hm', Int.cast_neg, Int.cast_one, sub_eq_add_neg])
  have hzero : ∀ (i : E) (y : O), (p y : X) ∉ (T.tube i.1).target → Ψ i y.1 = 0 := by
    intro i y hy
    have he := hΨe i y.1
    rw [crossingFun, if_neg hy, ← Circle.exp_zero] at he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have hm' : Ψ i y.1 = m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have hI := hΨI i y.1
    have hb := abs_le.1 (hβ i.1 i.2)
    have h2 : (-1 : ℤ) < m ∧ m < 1 := by
      constructor
      · exact_mod_cast (show (-1 : ℝ) < m by linarith [hI.1])
      · exact_mod_cast (show (m : ℝ) < 1 by linarith [hI.2])
    rw [hm', show m = 0 by omega, Int.cast_zero]
  -- the moved point of a point in a tube
  let pt : E → I × O → EuclideanSpace ℝ (Fin 2) × ℝ := fun i a =>
    (((T.tube i.1).symm (p a.2)).1,
      ((T.tube i.1).symm (p a.2)).2 + (a.1 : ℝ) * (clampEighth (Ψ i a.2.1) - Ψ i a.2.1))
  have hptI : ∀ (i : E) (a : I × O), (p a.2 : X) ∈ (T.tube i.1).target →
      pt i a ∈ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) ×ˢ Ioo (0 : ℝ) 1 := by
    intro i a ha
    have hn := height_eq_norm ha
    have hsh := (p a.2).2
    have hc := (clamp_progress (progress_mem_Ioo ha) (hdich i a.2 ha)).1.1
    rw [progress_eq_snd ha] at hc
    have ht := (mem_tube_source_iff.1 ((T.tube i.1).map_target ha)).2
    refine ⟨⟨mem_ball_zero_iff.2 (hn ▸ hsh.2), fun h => ?_⟩, ?_⟩
    · have h0 := hsh.1
      rw [hn, mem_singleton_iff.1 h, norm_zero] at h0
      exact h0.false
    · obtain ⟨h0, h1⟩ := hc
      obtain ⟨ht0, ht1⟩ := ht
      obtain ⟨ha0, ha1⟩ := a.1.2
      rcases eq_or_lt_of_le ha0 with ha | ha
      · simp only [pt, ← ha, zero_mul, add_zero]
        exact ⟨ht0, ht1⟩
      · have k0 := mul_pos ha h0
        have k1 := mul_lt_mul_of_pos_left h1 ha
        simp only [pt, mem_Ioo]
        exact ⟨by nlinarith, by nlinarith⟩
  let G : I × O → X := fun a => if h : ∃ i : E, (p a.2 : X) ∈ (T.tube i.1).target
    then T.tube h.choose.1 (pt h.choose a) else (p a.2 : X)
  have huniq : ∀ (i : E) (a : I × O), (p a.2 : X) ∈ (T.tube i.1).target →
      G a = T.tube i.1 (pt i a) := by
    intro i a ha
    have h : ∃ i : E, (p a.2 : X) ∈ (T.tube i.1).target := ⟨i, ha⟩
    obtain rfl : h.choose = i := Subtype.ext <| by
      by_contra hne
      exact (T.disjoint_tube hne).notMem_of_mem_left h.choose_spec ha
    exact dif_pos h
  have hG : ∀ a, G a ∈ T.shell := by
    intro a
    by_cases h : ∃ i : E, (p a.2 : X) ∈ (T.tube i.1).target
    · obtain ⟨i, hi⟩ := h
      rw [huniq i a hi]
      exact layer_subset_shell Subset.rfl (mem_image_of_mem _ (hptI i a hi))
    · simp only [G, dif_neg h]
      exact (p a.2).2
  -- where all lifts are small nothing moves
  have hsmall : ∀ a : I × O, (∀ i : E, |Ψ i a.2.1| < 1 / 8) → G a = p a.2 := by
    intro a ha
    by_cases h : ∃ i : E, (p a.2 : X) ∈ (T.tube i.1).target
    · obtain ⟨i, hi⟩ := h
      rw [huniq i a hi]
      simp only [pt, clampEighth_of_abs_le (ha i).le, sub_self, mul_zero, add_zero]
      exact (T.tube i.1).right_inv hi
    · exact dif_neg h
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    by_cases h : ∃ i : E, (p a.2 : X) ∈ (T.tube i.1).target
    · obtain ⟨i, hi⟩ := h
      have hpc : Continuous fun b : I × O => (p b.2 : X) := by fun_prop
      have hon : IsOpen {b : I × O | (p b.2 : X) ∈ (T.tube i.1).target} :=
        (T.tube i.1).open_target.preimage hpc
      refine (ContinuousOn.congr ?_ fun b hb => huniq i b hb).continuousAt (hon.mem_nhds hi)
      have hcl : Continuous clampEighth := by unfold clampEighth; fun_prop
      have hs : ContinuousOn (fun b : I × O => (T.tube i.1).symm (p b.2))
          {b | (p b.2 : X) ∈ (T.tube i.1).target} :=
        (T.tube i.1).continuousOn_symm.comp hpc.continuousOn fun b hb => hb
      refine (T.tube i.1).continuousOn.comp (hs.fst.prodMk (hs.snd.add ?_)) fun b hb =>
        mem_tube_source_iff.2 ⟨mem_ball_zero_iff.1 (hptI i b hb).1.1, (hptI i b hb).2⟩
      exact ((continuous_subtype_val.comp continuous_fst).mul
        ((hcl.comp ((hcont i).comp continuous_snd)).sub
          ((hcont i).comp continuous_snd))).continuousOn
    · have hon : IsOpen {b : I × O | ∀ i : E, |Ψ i b.2.1| < 1 / 8} := by
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt (((hcont i).comp continuous_snd).abs) continuous_const
      refine (ContinuousOn.congr (f := fun b : I × O => (p b.2 : X)) (by fun_prop)
        fun b hb => hsmall b hb).continuousAt (hon.mem_nhds fun i => ?_)
      rw [hzero i a.2 fun hi => h ⟨i, hi⟩]
      norm_num
  have hq : ∀ y : O, G (1, y) ∈ T.cutShell (E : Set (Fin T.edgeCount)) := by
    intro y
    refine ⟨hG _, fun hm => ?_⟩
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hm
    obtain ⟨hyt, hyh⟩ := mem_midSlice.1 hyj
    by_cases h : ∃ i : E, (p y : X) ∈ (T.tube i.1).target
    · obtain ⟨i, hi⟩ := h
      have hs : pt i (1, y) ∈ (T.tube i.1).source :=
        mem_tube_source_iff.2 ⟨mem_ball_zero_iff.1 (hptI i (1, y) hi).1.1, (hptI i (1, y) hi).2⟩
      rw [huniq i (1, y) hi] at hyt hyh
      obtain rfl : j = i.1 := by
        by_contra hne
        exact (T.disjoint_tube hne).notMem_of_mem_left hyt ((T.tube i.1).map_source hs)
      rw [T.progress_tube i.1 _ hs] at hyh
      have hc := (clamp_progress (progress_mem_Ioo hi) (hdich i y hi)).1.2
      rw [progress_eq_snd hi] at hc
      refine hc ?_
      simpa [pt] using hyh
    · simp only [G, dif_neg h] at hyt
      exact h ⟨⟨j, hj⟩, hyt⟩
  refine ⟨⟨fun y => ⟨G (1, y), hq y⟩, (hGc.comp (by fun_prop)).subtype_mk _⟩,
    ⟨fun a => ⟨G a, hG a⟩, hGc.subtype_mk _⟩, fun y => Subtype.ext ?_, fun y => rfl,
    fun i hi y hy => ⟨fun u => ?_, fun s hs => ?_⟩, fun y hy u => Subtype.ext ?_⟩
  · change G (0, y) = _
    by_cases h : ∃ i : E, (p y : X) ∈ (T.tube i.1).target
    · obtain ⟨i, hi⟩ := h
      rw [huniq i (0, y) hi]
      simp only [pt, Icc.coe_zero, zero_mul, add_zero]
      exact (T.tube i.1).right_inv hi
    · exact dif_neg h
  · change G (u, y) ∈ _
    rw [huniq ⟨i, hi⟩ (u, y) hy]
    exact mem_image_of_mem _ (hptI ⟨i, hi⟩ (u, y) hy)
  · have ht := progress_mem_Ioo hy
    obtain ⟨-, h1, h2⟩ := clamp_progress ht (hdich ⟨i, hi⟩ y hy)
    have hb := abs_le.1 (hβ i hi)
    have hmem : G (1, y) = T.tube i (((T.tube i).symm (p y)).1,
        T.progress i (p y) + (clampEighth (Ψ ⟨i, hi⟩ y.1) - Ψ ⟨i, hi⟩ y.1)) := by
      rw [huniq ⟨i, hi⟩ (1, y) hy, progress_eq_snd hy]
      simp [pt]
    have hball := (hptI ⟨i, hi⟩ (1, y) hy).1
    constructor <;> intro hs'
    · have hlt := hΨs ⟨i, hi⟩ y.1 s ⟨by linarith [hs'.1], hs'.2⟩ hs
      rw [abs_lt] at hlt
      change G (1, y) ∈ _
      rw [hmem]
      refine mem_image_of_mem _ ⟨hball, h1 ?_⟩
      rcases hdich ⟨i, hi⟩ y hy with h | h
      · exact h
      · exfalso; linarith [hs'.1, ht.2]
    · have hlt := hΨs ⟨i, hi⟩ y.1 (s - 1) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ (by
        rw [hs, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, div_one])
      rw [abs_lt] at hlt
      change G (1, y) ∈ _
      rw [hmem]
      refine mem_image_of_mem _ ⟨hball, h2 ?_⟩
      rcases hdich ⟨i, hi⟩ y hy with h | h
      · exfalso; linarith [hs'.2, ht.1]
      · exact h
  · change G (u, y) = _
    exact dif_neg fun ⟨i, hi⟩ => hy i.1 i.2 hi

end GraphThickening

end Canon
