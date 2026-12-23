import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.MarkNodes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.ScheduleSides
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.TargetArms

/-!
# The windows of the special times of a schedule

A time of a schedule is read through a change of parameter `χ`; the special times are the level
times of the two strips and the visits of the other drawing. On a fine mesh each window of two
steps holds at most one of them, a special time is on the same side of another window as that
node, and the nodes of special times are in their order.

## Main definitions

* `Canon.Flyping.GermSchedule.IsSpecial`, `Canon.Flyping.nodeWindow`

## Main results

* `Canon.Flyping.GermSchedule.eventually_windows`
* `Canon.Flyping.exists_window`
-/

noncomputable section

open Set Real Filter Topology Function

namespace Canon.Flyping

/-- The times strictly inside the two steps at a node. -/
def nodeWindow (χ : ℝ → ℝ) (N : ℕ) (k : ℤ) : Set ℝ :=
  Ioo (χ (((k - 1 : ℤ) : ℝ) / N)) (χ (((k + 1 : ℤ) : ℝ) / N))

/-- A level time or a visit of the other drawing, or a whole shift of one. -/
def GermSchedule.IsSpecial (S : GermSchedule) (x : ℝ) : Prop :=
  (∃ c : Bool, sin ((bif c then S.carried else S.companion) x) = 0) ∨
    ∃ l ≤ S.lastVisit, ∃ m : ℤ, x = S.z l + m

/-- A set of period one with finitely many points in each interval has a least gap. -/
theorem exists_gap {U : Set ℝ} (hper : ∀ (x : ℝ) (m : ℤ), x ∈ U → x + m ∈ U)
    (hfin : (U ∩ Icc (-1) 2).Finite) : ∃ η > (0 : ℝ), ∀ x ∈ U, ∀ y ∈ U, x < y → η ≤ y - x := by
  classical
  obtain ⟨η, hη, hη1, hgap⟩ : ∃ η > (0 : ℝ), η ≤ 1 ∧
      ∀ x ∈ U ∩ Icc (-1) 2, ∀ y ∈ U ∩ Icc (-1) 2, x < y → η ≤ y - x := by
    have key : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ 1 ∧
        ∀ z ∈ (U ∩ Icc (-1) 2) ×ˢ (U ∩ Icc (-1) 2), z.1 < z.2 → η ≤ z.2 - z.1 := by
      refine ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)).and
        ((eventually_all_finite (hfin.prod hfin)).2 fun z _ => ?_))
      by_cases hz : z.1 < z.2
      · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (sub_pos.2 hz))).mono
          fun η h _ => h
      · exact .of_forall fun η h => absurd h hz
    obtain ⟨η, ⟨h1, h2⟩, h0⟩ := (key.and self_mem_nhdsWithin).exists
    exact ⟨η, h0, h1, fun x hx y hy => h2 (x, y) ⟨hx, hy⟩⟩
  refine ⟨η, hη, fun x hx y hy hxy => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have e : Int.fract x = x - ⌊x⌋ := rfl
  have := hgap (x + (-⌊x⌋ : ℤ)) ⟨hper _ _ hx, by push_cast; constructor <;> linarith⟩
    (y + (-⌊x⌋ : ℤ)) ⟨hper _ _ hy, by push_cast; constructor <;> linarith⟩
    (by linarith)
  linarith

variable {χ : ℝ → ℝ}

/-- Every time that is not at a rational time of the mesh is in the window of just one even
node. -/
theorem exists_window (hχ : Continuous χ) (hm : StrictMono χ) (hχ₁ : ∀ t, χ (t + 1) = χ t + 1)
    {N : ℕ} (hN : N ≠ 0) {x : ℝ} (hx : ∀ q : ℚ, χ q ≠ x) :
    ∃! k : ℤ, Even k ∧ x ∈ nodeWindow χ N k := by
  obtain ⟨u, rfl⟩ : x ∈ range χ := by
    have hint : ∀ (y : ℝ) (j : ℤ), χ (y + j) = χ y + j := fun y j => by
      rw [add_intCast_of_add_one hχ₁, mul_one]
    refine intermediate_value_univ _ _ hχ
      (show x ∈ Icc (χ (⌊x - χ 0⌋ : ℝ)) (χ ((⌊x - χ 0⌋ + 1 : ℤ) : ℝ)) from ⟨?_, ?_⟩)
    · rw [← zero_add (⌊x - χ 0⌋ : ℝ), hint]
      linarith [Int.floor_le (x - χ 0)]
    · rw [← zero_add (((⌊x - χ 0⌋ + 1 : ℤ)) : ℝ), hint]
      push_cast
      linarith [Int.lt_floor_add_one (x - χ 0)]
  simpa only [nodeWindow, mem_Ioo, hm.lt_iff_lt] using
    existsUnique_evenNode hN (x := u) fun q e => hx q (congrArg χ e)

/-- The level times are shifted by whole turns. -/
theorem GermSchedule.isSpecial_add_intCast (S : GermSchedule) {x : ℝ} (h : S.IsSpecial x) (m : ℤ) :
    S.IsSpecial (x + m) := by
  rcases h with ⟨c, h⟩ | ⟨l, hl, n, rfl⟩
  · exact .inl ⟨c, by rw [(S.sin_cos_add_intCast c x m).1, h]⟩
  · exact .inr ⟨l, hl, n + m, by push_cast; ring⟩

/-- **On a fine mesh** a window holds at most one special time, lies on one side of all others,
and the nodes are in the order of the times. -/
theorem GermSchedule.eventually_windows (S : GermSchedule) (hm : StrictMono χ)
    (hχ₁ : ∀ t, χ (t + 1) = χ t + 1) (hχ : Continuous χ) :
    ∀ᶠ N : ℕ in atTop, ∀ k k' : ℤ, ∀ x ∈ nodeWindow χ N k, S.IsSpecial x → ∀ y, S.IsSpecial y →
      (y ∈ nodeWindow χ N k → y = x) ∧
      (x < y → χ ((k : ℝ) / N) < y) ∧ (y < x → y < χ ((k : ℝ) / N)) ∧
      (x < y → y ∈ nodeWindow χ N k' → χ ((k : ℝ) / N) < χ ((k' : ℝ) / N)) := by
  have hint : ∀ (y : ℝ) (j : ℤ), χ (y + j) = χ y + j := fun y j => by
    rw [add_intCast_of_add_one hχ₁, mul_one]
  obtain ⟨η, hη, hgap⟩ := exists_gap (U := {u | S.IsSpecial (χ u)})
    (fun u m hu => by
      show S.IsSpecial (χ (u + m))
      rw [hint]
      exact S.isSpecial_add_intCast hu m) (by
      refine (Set.Finite.preimage hm.injective.injOn
        ((S.finite_levelTimes (χ (-1)) (χ 2)).union
          ((finite_Iic S.lastVisit).biUnion fun l _ =>
            (finite_Icc ⌊χ (-1) - S.z l⌋ ⌈χ 2 - S.z l⌉).image fun m : ℤ => S.z l + m))).subset ?_
      rintro u ⟨hu, hu1⟩
      have hmem : χ u ∈ Icc (χ (-1)) (χ 2) := ⟨hm.monotone hu1.1, hm.monotone hu1.2⟩
      rcases hu with hc | ⟨l, hl, m, e⟩
      · exact .inl ⟨hmem, hc⟩
      · refine .inr (mem_biUnion (mem_Iic.2 hl) ⟨m, ⟨?_, ?_⟩, e.symm⟩)
        · exact Int.cast_le.1 ((Int.floor_le _).trans (by linarith [hmem.1]))
        · exact Int.cast_le.1 (le_trans (by linarith [hmem.2]) (Int.le_ceil _)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (4 / η), eventually_gt_atTop 0]
    with N hN hN0 k k' x hxk hx y hy
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have h4 : 4 / (N : ℝ) < η := by rwa [div_lt_comm₀ hN' hη]
  obtain ⟨u, rfl⟩ : x ∈ range χ := by
    refine intermediate_value_univ _ _ hχ (show x ∈ Icc (χ (((k - 1 : ℤ) : ℝ) / N))
      (χ (((k + 1 : ℤ) : ℝ) / N)) from ⟨hxk.1.le, hxk.2.le⟩)
  obtain ⟨v, rfl⟩ : y ∈ range χ := by
    refine intermediate_value_univ _ _ hχ
      (show y ∈ Icc (χ (⌊y - χ 0⌋ : ℝ)) (χ ((⌊y - χ 0⌋ + 1 : ℤ) : ℝ)) from ⟨?_, ?_⟩)
    · rw [← zero_add (⌊y - χ 0⌋ : ℝ), hint]
      linarith [Int.floor_le (y - χ 0)]
    · rw [← zero_add (((⌊y - χ 0⌋ + 1 : ℤ)) : ℝ), hint]
      push_cast
      linarith [Int.lt_floor_add_one (y - χ 0)]
  simp only [nodeWindow, mem_Ioo, hm.lt_iff_lt, hm.injective.eq_iff] at hxk ⊢
  have e1 : (((k - 1 : ℤ) : ℝ)) / N = (k : ℝ) / N - 1 / N := by push_cast; ring
  have e2 : (((k + 1 : ℤ) : ℝ)) / N = (k : ℝ) / N + 1 / N := by push_cast; ring
  have h1 : 4 / (N : ℝ) = 4 * (1 / N) := by ring
  have h0 : 0 < 1 / (N : ℝ) := by positivity
  rw [e1, e2] at hxk ⊢
  refine ⟨fun hvk => ?_, fun huv => ?_, fun hvu => ?_, fun huv hvk' => ?_⟩
  · rcases lt_trichotomy v u with g | g | g
    · linarith [hgap v hy u hx g, hvk.1, hxk.2]
    · exact g
    · linarith [hgap u hx v hy g, hxk.1, hvk.2]
  · linarith [hgap u hx v hy huv, hxk.1]
  · linarith [hgap v hy u hx hvu, hxk.2]
  · have e3 : (((k' + 1 : ℤ) : ℝ)) / N = (k' : ℝ) / N + 1 / N := by push_cast; ring
    rw [e3] at hvk'
    linarith [hgap u hx v hy huv, hxk.1, hvk'.2]

end Canon.Flyping
