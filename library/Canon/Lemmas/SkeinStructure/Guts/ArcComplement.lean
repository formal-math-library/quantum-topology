/-
What disjoint arcs leave of the circle.
-/
import Canon.Lemmas.SkeinStructure.Guts.DiscSlabs
import Canon.Lemmas.Topology.CircleLog

/-!
# The complement of disjoint arcs in the circle

Finitely many disjoint arcs of the unit circle lift to disjoint intervals within one turn from
the start of one of them.  Sorted there they cut out the intervals between them, so the circle
without the open arcs is a union of closed arcs between increasing ends.

## Main results

* `SkeinStructure.Guts.exists_arcsBetween_eq_diff`
-/

open Set Metric Real

noncomputable section

namespace SkeinStructure.Guts

/-- An interval without finitely many disjoint open intervals inside it is the union of the
intervals between increasing ends. -/
theorem exists_intervals_compl {ι : Type*} [DecidableEq ι] (s : Finset ι) (u v : ι → ℝ) (a : ℝ) :
    ∀ b, a < b → (∀ i ∈ s, a < u i ∧ u i < v i ∧ v i < b) →
      ((s : Set ι).PairwiseDisjoint fun i => Icc (u i) (v i)) →
      ∃ θ : ℕ → ℝ, θ 0 = a ∧ θ (2 * s.card + 1) = b ∧
        (∀ k < 2 * s.card + 1, θ k < θ (k + 1)) ∧
        ∀ w, (∃ j ≤ s.card, w ∈ Icc (θ (2 * j)) (θ (2 * j + 1))) ↔
          w ∈ Icc a b ∧ ∀ i ∈ s, w ∉ Ioo (u i) (v i) := by
  induction s using Finset.induction_on_max_value u with
  | empty =>
    refine fun b hab _ _ => ⟨fun k => if k = 0 then a else b, if_pos rfl,
      if_neg (by omega), fun k hk => ?_, fun w => ?_⟩
    · simp only [Finset.card_empty] at hk
      obtain rfl : k = 0 := by omega
      simpa using hab
    · simp
  | insert i s his hmax ih =>
    intro b hab hin hd
    obtain ⟨hiu, hiv, hib⟩ := hin i (Finset.mem_insert_self i s)
    have hlast : ∀ j ∈ s, v j < u i := fun j hj => by
      by_contra! h
      have hne : j ≠ i := fun e => his (e ▸ hj)
      exact disjoint_left.1 (hd (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) hne)
        (show u i ∈ Icc (u j) (v j) from ⟨hmax j hj, h⟩) (left_mem_Icc.2 hiv.le)
    obtain ⟨θ, h0, hend, hstep, hw⟩ := ih (u i) hiu
      (fun j hj => ⟨(hin j (Finset.mem_insert_of_mem hj)).1,
        (hin j (Finset.mem_insert_of_mem hj)).2.1, hlast j hj⟩)
      (hd.subset (by simp))
    set m := s.card
    refine ⟨fun k => if k ≤ 2 * m + 1 then θ k else if k = 2 * m + 2 then v i else b,
      by simpa using h0, ?_, fun k hk => ?_, fun w => ?_⟩
    · dsimp only
      rw [Finset.card_insert_of_notMem his, if_neg (by omega), if_neg (by omega)]
    · rw [Finset.card_insert_of_notMem his] at hk
      dsimp only
      rcases lt_trichotomy k (2 * m + 1) with hk' | rfl | hk'
      · rw [if_pos hk'.le, if_pos (by omega)]
        exact hstep k hk'
      · rw [if_pos le_rfl, if_neg (by omega), if_pos rfl, hend]
        exact hiv
      · obtain rfl : k = 2 * m + 2 := by omega
        rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
        exact hib
    · simp only [Finset.card_insert_of_notMem his, Finset.forall_mem_insert]
      constructor
      · rintro ⟨j, hj, hwj⟩
        rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
        · rw [if_pos (by omega), if_pos (by omega)] at hwj
          obtain ⟨h1, h2⟩ := (hw w).1 ⟨j, by omega, hwj⟩
          exact ⟨⟨h1.1, h1.2.trans (by linarith)⟩, fun h => h.1.not_ge h1.2, h2⟩
        · obtain rfl : j = m + 1 := by omega
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)] at hwj
          exact ⟨⟨by linarith [hwj.1], hwj.2⟩, fun h => h.2.not_ge hwj.1,
            fun j hj h => (hlast j hj).not_ge (by linarith [hwj.1, h.2])⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        rcases le_or_gt w (u i) with h | h
        · obtain ⟨j, hj, hwj⟩ := (hw w).2 ⟨⟨h1, h⟩, h4⟩
          exact ⟨j, by omega, by rwa [if_pos (by omega), if_pos (by omega)]⟩
        · refine ⟨m + 1, le_rfl, ?_⟩
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
          exact ⟨not_lt.1 fun h' => h3 ⟨h, h'⟩, h2⟩

/-- Angles within less than a turn are told by their points. -/
theorem circleExp_inj {a b : ℝ} (h : Circle.exp a = Circle.exp b) (hab : |a - b| < 2 * π) :
    a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  obtain ⟨h1, h2⟩ := abs_lt.1 hab
  have h3 : (m : ℝ) < 1 := by nlinarith [pi_pos]
  have h4 : (-1 : ℝ) < m := by nlinarith [pi_pos]
  norm_cast at h3 h4
  obtain rfl : m = 0 := by omega
  simpa using hm

/-- An arc of the circle is the image of an interval of angles shorter than a turn. -/
theorem exists_angle_interval {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b)) (hn : ∀ t ∈ Icc a b, ‖γ t‖ = 1) :
    ∃ u v, u < v ∧ v < u + 2 * π ∧
      γ '' Icc a b = (fun w : ℝ => (Circle.exp w : ℂ)) '' Icc u v ∧
      γ '' Ioo a b = (fun w : ℝ => (Circle.exp w : ℂ)) '' Ioo u v := by
  set g : ℝ → ℂ := IccExtend hab.le ((Icc a b).domRestrict γ)
  have hg : Continuous g := hc.domRestrict.Icc_extend'
  have hgn : ∀ t, ‖g t‖ = 1 := fun t => hn _ (projIcc a b hab.le t).2
  have hgeq : ∀ t ∈ Icc a b, g t = γ t := fun t ht => IccExtend_of_mem _ _ ht
  obtain ⟨l, hl, hexp⟩ := CircleLog.exists_continuous_log g hg fun t h0 => by
    simpa [h0] using hgn t
  set τ : ℝ → ℝ := fun t => (l t).im
  have hτ : Continuous τ := Complex.continuous_im.comp hl
  have hrep : ∀ t ∈ Icc a b, (Circle.exp (τ t) : ℂ) = γ t := fun t ht => by
    have hre : (l t).re = 0 := by
      have := congrArg norm (hexp t)
      rw [Complex.norm_exp, hgn t] at this
      exact exp_eq_one_iff _ |>.1 this
    rw [← hgeq t ht, ← hexp t, Circle.coe_exp]
    congr 1
    apply Complex.ext <;> simp [τ, hre]
  have hτi : InjOn τ (Icc a b) := fun t ht t' ht' e =>
    hinj ht ht' (by rw [← hrep t ht, e, hrep t' ht'])
  obtain ⟨u, v, huv, hI, hJ⟩ : ∃ u v, u < v ∧ τ '' Icc a b = Icc u v ∧
      τ '' Ioo a b = Ioo u v := by
    rcases hτ.continuousOn.strictMonoOn_of_injOn_Icc' hab.le hτi with hm | hm
    · refine ⟨τ a, τ b, hm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab, ?_, ?_⟩
      · exact Subset.antisymm (hm.monotoneOn.image_Icc_subset)
          (intermediate_value_Icc hab.le hτ.continuousOn)
      · exact Subset.antisymm (hm.image_Ioo_subset) (intermediate_value_Ioo hab.le hτ.continuousOn)
    · refine ⟨τ b, τ a, hm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab, ?_, ?_⟩
      · exact Subset.antisymm (hm.antitoneOn.image_Icc_subset)
          (intermediate_value_Icc' hab.le hτ.continuousOn)
      · exact Subset.antisymm (hm.image_Ioo_subset)
          (intermediate_value_Ioo' hab.le hτ.continuousOn)
  refine ⟨u, v, huv, not_le.1 fun h => ?_, ?_, ?_⟩
  · have h1 : u ∈ τ '' Icc a b := hI ▸ left_mem_Icc.2 huv.le
    have h2 : u + 2 * π ∈ τ '' Icc a b := hI ▸ (show u + 2 * π ∈ Icc u v from
      ⟨by linarith [pi_pos], h⟩)
    obtain ⟨t, ht, e⟩ := h1
    obtain ⟨t', ht', e'⟩ := h2
    have : t' = t := hinj ht' ht (by
      rw [← hrep t' ht', e', ← hrep t ht, e, Circle.exp_add_two_pi])
    rw [this, e] at e'
    linarith [pi_pos]
  · rw [← hI, image_image]
    exact image_congr fun t ht => (hrep t ht).symm
  · rw [← hJ, image_image]
    exact image_congr fun t ht => (hrep t (Ioo_subset_Icc_self ht)).symm

/-- **The circle without disjoint open arcs** is made of the closed arcs between increasing
ends, as many as the arcs. -/
theorem exists_arcsBetween_eq_diff {ι : Type*} [Fintype ι] [Nonempty ι] (γ : ι → ℝ → ℂ)
    {a b : ℝ} (hab : a < b) (hc : ∀ i, ContinuousOn (γ i) (Icc a b))
    (hinj : ∀ i, InjOn (γ i) (Icc a b)) (hn : ∀ i, ∀ t ∈ Icc a b, ‖γ i t‖ = 1)
    (hd : Pairwise fun i j => Disjoint (γ i '' Icc a b) (γ j '' Icc a b)) :
    ∃ θ : Fin (2 * Fintype.card ι + 1) → ℝ, StrictMono θ ∧ θ (Fin.last _) = θ 0 + 2 * π ∧
      arcsBetween θ = sphere (0 : ℂ) 1 \ ⋃ i, γ i '' Ioo a b := by
  classical
  choose u₁ v₁ huv hlen hI hJ using fun i => exists_angle_interval hab (hc i) (hinj i) (hn i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  -- the lifts from the start of one arc on
  set u₀ := u₁ i₀
  set u : ι → ℝ := fun i => toIcoMod two_pi_pos u₀ (u₁ i)
  set v : ι → ℝ := fun i => u i + (v₁ i - u₁ i)
  have hu : ∀ i, u i ∈ Ico u₀ (u₀ + 2 * π) := fun i => toIcoMod_mem_Ico two_pi_pos u₀ (u₁ i)
  have hexp : ∀ i, ∀ d, Circle.exp (u i + d) = Circle.exp (u₁ i + d) := fun i d => by
    refine Circle.exp_eq_exp.2 ⟨-toIcoDiv two_pi_pos u₀ (u₁ i), ?_⟩
    have := self_sub_toIcoDiv_zsmul two_pi_pos u₀ (u₁ i)
    rw [zsmul_eq_mul] at this
    simp only [u]
    push_cast
    linarith
  have himg : ∀ i, ∀ w, (w ∈ Icc (u i) (v i) → (Circle.exp w : ℂ) ∈ γ i '' Icc a b) ∧
      (w ∈ Ioo (u i) (v i) → (Circle.exp w : ℂ) ∈ γ i '' Ioo a b) := fun i w => by
    have e := hexp i (w - u i)
    rw [add_sub_cancel] at e
    constructor <;> intro hw <;> simp only [hI, hJ, e] <;>
      exact ⟨_, ⟨by simp only [v] at hw; linarith [hw.1], by simp only [v] at hw; linarith [hw.2]⟩,
        rfl⟩
  have huv' : ∀ i, u i < v i ∧ v i < u i + 2 * π := fun i =>
    ⟨by simp only [v]; linarith [huv i], by simp only [v]; linarith [hlen i]⟩
  have h00 : u i₀ = u₀ := by
    simp only [u]
    rw [toIcoMod_eq_self two_pi_pos]
    exact left_mem_Ico.2 (by linarith [pi_pos])
  set v₀ := v i₀
  have hinside : ∀ i ∈ Finset.univ.erase i₀, v₀ < u i ∧ u i < v i ∧ v i < u₀ + 2 * π := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
    refine ⟨not_le.1 fun h => ?_, (huv' i).1, not_le.1 fun h => ?_⟩
    · exact disjoint_left.1 (hd hne) ((himg i _).1 (left_mem_Icc.2 (huv' i).1.le))
        ((himg i₀ _).1 ⟨h00 ▸ (hu i).1, h⟩)
    · have := (himg i (u₀ + 2 * π)).1 ⟨(hu i).2.le, h⟩
      rw [Circle.exp_add_two_pi, ← h00] at this
      exact disjoint_left.1 (hd hne) this ((himg i₀ _).1 (left_mem_Icc.2 (huv' i₀).1.le))
  have hv₀ : v₀ < u₀ + 2 * π := h00 ▸ (huv' i₀).2
  obtain ⟨θ, h0, hend, hstep, hw⟩ := exists_intervals_compl (Finset.univ.erase i₀) u v v₀
    (u₀ + 2 * π) hv₀ hinside fun i _ j _ hij => disjoint_left.2 fun w hi hj =>
      disjoint_left.1 (hd hij) ((himg i w).1 hi) ((himg j w).1 hj)
  set m := (Finset.univ.erase i₀).card with hmdef
  have hcard : Fintype.card ι = m + 1 := by
    rw [hmdef, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    have : 0 < Fintype.card ι := Fintype.card_pos
    omega
  refine ⟨fun k => if (k : ℕ) ≤ 2 * m + 1 then θ k else v₀ + 2 * π, ?_, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun k => ?_
    simp only [Fin.val_castSucc, Fin.val_succ]
    rcases Nat.lt_or_ge (k : ℕ) (2 * m + 1) with hk | hk
    · rw [if_pos hk.le, if_pos (by omega)]
      exact hstep _ hk
    · have hk' : (k : ℕ) = 2 * m + 1 := by
        have := k.2
        omega
      rw [hk', if_pos le_rfl, if_neg (by omega), hend]
      linarith [h00 ▸ (huv' i₀).1]
  · simp [hcard, h0]
    omega
  · have harc : ∀ z, z ∈ arcsBetween (fun k : Fin (2 * Fintype.card ι + 1) =>
        if (k : ℕ) ≤ 2 * m + 1 then θ k else v₀ + 2 * π) ↔
        ∃ w, (Circle.exp w : ℂ) = z ∧ ∃ j ≤ m, w ∈ Icc (θ (2 * j)) (θ (2 * j + 1)) := by
      intro z
      simp only [arcsBetween, mem_iUnion, mem_image]
      constructor
      · rintro ⟨⟨j, hj⟩, w, hwj, rfl⟩
        rw [if_pos (by simp only; omega), if_pos (by simp only; omega)] at hwj
        exact ⟨w, rfl, j, by omega, hwj⟩
      · rintro ⟨w, rfl, j, hj, hwj⟩
        exact ⟨⟨j, by omega⟩, w, by rwa [if_pos (by simp only; omega),
          if_pos (by simp only; omega)], rfl⟩
    -- the open arcs over one turn
    have hopen : ∀ i, ∀ w ∈ Icc v₀ (u₀ + 2 * π),
        (Circle.exp w : ℂ) ∈ γ i '' Ioo a b ↔ i ≠ i₀ ∧ w ∈ Ioo (u i) (v i) := by
      intro i w hw'
      refine ⟨fun h => ?_, fun h => (himg i w).2 h.2⟩
      rw [hJ] at h
      obtain ⟨w₁, hw₁, e⟩ := h
      have e' : Circle.exp (u i + (w₁ - u₁ i)) = Circle.exp w := by
        rw [hexp, add_sub_cancel]; exact Circle.ext e
      have hd1 : u i < u i + (w₁ - u₁ i) ∧ u i + (w₁ - u₁ i) < v i :=
        ⟨by linarith [hw₁.1], by simp only [v]; linarith [hw₁.2]⟩
      by_cases hi : i = i₀
      · subst hi
        exfalso
        have := circleExp_inj e' (abs_lt.2 ⟨by linarith [hw'.2, h00, hd1.1],
          by linarith [hw'.1, hd1.2, pi_pos]⟩)
        linarith [hw'.1, hd1.2]
      · obtain ⟨i1, -, i3⟩ := hinside i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
        have := circleExp_inj e' (abs_lt.2 ⟨by linarith [hw'.2, h00, (huv' i₀).1, hd1.1],
          by linarith [hw'.1, hd1.2, h00, (huv' i₀).1]⟩)
        exact ⟨hi, this ▸ hd1⟩
    ext z
    rw [harc]
    constructor
    · rintro ⟨w, rfl, hwj⟩
      obtain ⟨h1, h2⟩ := (hw w).1 hwj
      refine ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), fun h => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨hne, hio⟩ := (hopen i w h1).1 hi
      exact h2 i (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩) hio
    · rintro ⟨hz, hno⟩
      obtain ⟨w₀, hw₀⟩ := Circle.exp_surjective ⟨z, hz⟩
      have hrep : ∀ k : ℤ, (Circle.exp (w₀ + k * (2 * π)) : ℂ) = z := fun k => by
        rw [show Circle.exp (w₀ + k * (2 * π)) = Circle.exp w₀ from
          Circle.exp_eq_exp.2 ⟨k, rfl⟩, hw₀]
      obtain ⟨w, hwz, hwI⟩ : ∃ w, (Circle.exp w : ℂ) = z ∧ w ∈ Ioc u₀ (u₀ + 2 * π) := by
        refine ⟨toIocMod two_pi_pos u₀ w₀, ?_, toIocMod_mem_Ioc two_pi_pos u₀ w₀⟩
        have := self_sub_toIocDiv_zsmul two_pi_pos u₀ w₀
        rw [← hrep (-toIocDiv two_pi_pos u₀ w₀), zsmul_eq_mul] at *
        congr 2
        push_cast
        linarith
      have hwv : v₀ ≤ w := not_lt.1 fun h => hno (mem_iUnion.2 ⟨i₀, hwz ▸
        (himg i₀ w).2 ⟨h00.symm ▸ hwI.1, h⟩⟩)
      refine ⟨w, hwz, (hw w).2 ⟨⟨hwv, hwI.2⟩, fun i hi h => hno (mem_iUnion.2 ⟨i, ?_⟩)⟩⟩
      exact hwz ▸ (himg i w).2 h

end SkeinStructure.Guts

end
