/-
Runs of neighbouring points with parallel chords on every level.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Stacks
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Euler

/-!
# Runs of twins

Two neighbours in a gap are twins when their chords lead to one site on every level.  If no chord
joins two points of one gap and no vertex is met twice on a level, all these chords lead to gaps,
and twins change their partners in the same slabs.  All but `8 n ^ 2` points have a twin after them,
so a set of points closed under twins has a run of twins that holds one of `8 n ^ 2` parts of it.
Where no window is good, the weight is thus bounded by the longest run of twins of low valence.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.IsTwin`: the twins.

## Main results

* `LowDimensionalTopology.Matching.exists_chain_of_leftUnique`: a long chain of a relation.
* `LowDimensionalTopology.Matching.Sheet.IsTwin.isBigon_iff`, `valence_eq`: twins change alike.
* `LowDimensionalTopology.Matching.Sheet.exists_run`: a long run of twins.
* `LowDimensionalTopology.Matching.Sheet.exists_run_of_forall_not_isWindow`: the weight and the runs.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness Finset

/-- **A long chain.**  If a relation climbs, has at most one element before each, and every element
of a finite set either has one after it there or is among given ends, then a chain holds one part
of the set in as many parts as there are ends. -/
theorem exists_chain_of_leftUnique {α : Type*} [Nonempty α] (T B : Finset α) (r : α → α → Prop)
    (f : α → ℤ)
    (hf : ∀ x y, r x y → f x < f y)
    (huniq : ∀ x ∈ T, ∀ y ∈ T, ∀ z, r x z → r y z → x = y)
    (hB : ∀ x ∈ T, (∃ y ∈ T, r x y) ∨ x ∈ B) :
    ∃ (m : ℕ) (a : ℕ → α), (∀ i < m, a i ∈ T) ∧ (∀ i, i + 1 < m → r (a i) (a (i + 1))) ∧
      T.card ≤ B.card * m := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ => Classical.arbitrary α, by simp, by simp, by simp⟩
  -- from every element a chain climbs to an end
  have hex : ∀ x ∈ T, ∃ (j : ℕ) (a : ℕ → α), a 0 = x ∧ (∀ i ≤ j, a i ∈ T) ∧
      (∀ i < j, r (a i) (a (i + 1))) ∧ a j ∈ B := by
    intro x hx
    induction hk : (T.filter fun y => f x < f y).card using Nat.strong_induction_on generalizing x
      with
    | _ k ih =>
      rcases hB x hx with ⟨y, hy, hxy⟩ | hxB
      · obtain ⟨j, a, h₀, hT, hr, hend⟩ := ih _ (hk ▸ card_lt_card ⟨fun z hz => mem_filter.2
          ⟨(mem_filter.1 hz).1, (hf x y hxy).trans (mem_filter.1 hz).2⟩,
          fun hsub => lt_irrefl (f y) (mem_filter.1 (hsub (mem_filter.2 ⟨hy, hf x y hxy⟩))).2⟩)
          y hy rfl
        refine ⟨j + 1, fun i => if i = 0 then x else a (i - 1), by simp, fun i hi => ?_,
          fun i hi => ?_, by simpa using hend⟩
        · rcases i with _ | i
          · simpa using hx
          · simpa using hT i (by omega)
        · rcases i with _ | i
          · simpa [h₀] using hxy
          · simpa using hr i (by omega)
      · exact ⟨0, fun _ => x, rfl, fun i _ => hx, fun i hi => absurd hi (by omega), hxB⟩
  choose! j a h₀ hT hr hend using hex
  obtain ⟨x₀, hx₀, hmax⟩ := T.exists_max_image j hne
  refine ⟨j x₀ + 1, a x₀, fun i hi => hT x₀ hx₀ i (by omega),
    fun i hi => hr x₀ hx₀ i (by omega), ?_⟩
  rw [← card_range (j x₀ + 1), ← card_product]
  refine card_le_card_of_injOn (fun x => (a x (j x), j x)) (fun x hx => ?_) fun x hx y hy e => ?_
  · rw [mem_coe] at hx
    simp only [mem_coe, mem_product, mem_range]
    exact ⟨hend x hx, Nat.lt_succ_of_le (hmax x hx)⟩
  · rw [mem_coe] at hx hy
    simp only [Prod.mk.injEq] at e
    have key : ∀ d ≤ j x, a x (j x - d) = a y (j x - d) := by
      intro d hd
      induction d with
      | zero => exact e.1.trans (by rw [Nat.sub_zero, e.2])
      | succ d ih =>
        have hsucc : j x - d = j x - (d + 1) + 1 := by omega
        have ha := hr x hx (j x - (d + 1)) (by omega)
        have hb := hr y hy (j x - (d + 1)) (by omega)
        rw [← hsucc] at ha hb
        rw [← ih (by omega)] at hb
        exact huniq _ (hT x hx _ (by omega)) _ (hT y hy _ (by omega)) _ ha hb
    have := key (j x) le_rfl
    rwa [Nat.sub_self, h₀ x hx, h₀ y hy] at this

namespace Sheet

variable {n : ℕ} {R : Rim n} (S : Sheet R)

/-- Neighbours in a gap whose chords lead to one site on every level. -/
def IsTwin (x y : Fin n × ℤ) : Prop :=
  S.IsSucc x y ∧ ∀ k, S.IsParallel k (.inl x) (.inl y)

variable {S}

/-- The point before another in its gap is unique. -/
theorem IsSucc.left_unique {x x' y : Fin n × ℤ} (h : S.IsSucc x y) (h' : S.IsSucc x' y)
    (hx : x ∈ S.pts) (hx' : x' ∈ S.pts) : x = x' := by
  have e : x'.1 = x.1 := h'.2.1.symm.trans h.2.1
  refine Prod.ext e.symm (le_antisymm ?_ ?_)
  · rcases h'.2.2.2 x hx e.symm with a | a
    · exact a
    · exact absurd a h.2.2.1.not_ge
  · rcases h.2.2.2 x' hx' e with a | a
    · exact a
    · exact absurd a h'.2.2.1.not_ge

/-- The chords at twins lead to gaps, and their far ends follow each other the other way. -/
theorem IsTwin.exists_mate (hS : S.NoGapChord) (hN : ∀ s, R.hi s < R.lo s + n) {x y : Fin n × ℤ}
    (h : S.IsTwin x y) (hx : x ∈ S.pts) (k : ZMod n) :
    ∃ x' y', S.mate k (.inl x) = .inl x' ∧ S.mate k (.inl y) = .inl y' ∧ y' ∈ S.pts ∧
      S.IsSucc y' x' := by
  obtain ⟨hsucc, hpar⟩ := h
  have hpx := (R.inl_mem_levelPts S.pts k).2 hx
  have hpy := (R.inl_mem_levelPts S.pts k).2 hsucc.1
  rcases hu : S.mate k (.inl x) with x' | ⟨s, l⟩
  · obtain ⟨y', hy', hmem, hsucc'⟩ := hsucc.exists_isSucc_mate hS hx (hpar k) hu
    exact ⟨x', y', rfl, hy', hmem, hsucc'⟩
  · exfalso
    rcases hv : S.mate k (.inl y) with y' | ⟨t, l'⟩ <;>
      have hsite := hpar k <;> simp only [IsParallel, hu, hv, site, Fin.mk.injEq] at hsite
    · omega
    · obtain rfl : t = s := Fin.ext (by omega)
      have h₁ := (R.inr_mem_levelPts S.pts k).1 (hu ▸ S.mate_mem k _ hpx)
      have h₂ := (R.inr_mem_levelPts S.pts k).1 (hv ▸ S.mate_mem k _ hpy)
      dsimp only at h₁ h₂
      obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub l l' n).1 (h₁.2.trans h₂.2.symm)
      have hl : l = l' := by
        rcases lt_trichotomy z 0 with hz0 | rfl | hz0
        · have : (n : ℤ) * z ≤ (n : ℤ) * -1 :=
            mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg n)
          have := hN t
          omega
        · omega
        · have : (n : ℤ) * 1 ≤ (n : ℤ) * z :=
            mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg n)
          have := hN t
          omega
      subst hl
      have := congrArg (S.mate k) (hu.trans hv.symm)
      rw [S.mate_mate k _ hpx, S.mate_mate k _ hpy] at this
      exact hsucc.2.2.1.ne (congrArg Prod.snd (Sum.inl_injective this))

/-- **Twins keep or change their partners together.** -/
theorem IsTwin.isBigon_iff (hS : S.NoGapChord) (hN : ∀ s, R.hi s < R.lo s + n) {x y : Fin n × ℤ}
    (h : S.IsTwin x y) (hx : x ∈ S.pts) (k : ZMod n) :
    S.IsBigon k (.inl x) ↔ S.IsBigon k (.inl y) := by
  obtain ⟨x₀, y₀, hx₀, hy₀, hy₀S, h₀⟩ := h.exists_mate hS hN hx k
  obtain ⟨x₁, y₁, hx₁, hy₁, hy₁S, h₁⟩ := h.exists_mate hS hN hx (k + 1)
  simp only [IsBigon, next_inl, hx₀, hy₀, hx₁, hy₁, Sum.inl.injEq]
  constructor
  · rintro rfl
    exact h₁.left_unique h₀ hy₁S hy₀S
  · rintro rfl
    obtain ⟨h₀S, e₀, f₀, g₀⟩ := h₀
    obtain ⟨h₁S, e₁, f₁, g₁⟩ := h₁
    refine Prod.ext (e₁.trans e₀.symm) (le_antisymm ?_ ?_)
    · rcases g₁ x₀ h₀S e₀ with a | a
      · omega
      · exact a
    · rcases g₀ x₁ h₁S e₁ with a | a
      · omega
      · exact a

/-- **Twins have one valence.** -/
theorem IsTwin.valence_eq [NeZero n] (hS : S.NoGapChord) (hN : ∀ s, R.hi s < R.lo s + n)
    {x y : Fin n × ℤ} (h : S.IsTwin x y) (hx : x ∈ S.pts) : S.valence x = S.valence y :=
  congrArg card (filter_congr fun k _ => not_congr (h.isBigon_iff hS hN hx k))

open Classical in
/-- All but `8 n ^ 2` points have a twin after them. -/
theorem card_no_twin_le [NeZero n] (hS : S.NoGapChord) :
    (S.pts.filter fun x => ¬ ∃ y, S.IsTwin x y).card ≤ 8 * n ^ 2 := by
  refine le_trans (card_le_card fun x hx => ?_) (card_no_parallel_succ_some_level_le hS)
  obtain ⟨hx, hno⟩ := mem_filter.1 hx
  refine mem_filter.2 ⟨hx, ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨y, hy, -⟩ := hall 0
  refine hno ⟨y, hy, fun k => ?_⟩
  obtain ⟨z, hz, hk⟩ := hall k
  obtain ⟨hyS, ey, fy, gy⟩ := hy
  obtain ⟨hzS, ez, fz, gz⟩ := hz
  obtain rfl : z = y := by
    refine Prod.ext (ez.trans ey.symm) (le_antisymm ?_ ?_)
    · rcases gz y hyS ey with a | a
      · omega
      · exact a
    · rcases gy z hzS ez with a | a
      · omega
      · exact a
  exact hk

/-- **A long run of twins** in a set of points closed under twins. -/
theorem exists_run [NeZero n] (hS : S.NoGapChord) {T : Finset (Fin n × ℤ)} (hT : T ⊆ S.pts)
    (hclosed : ∀ x ∈ T, ∀ y, S.IsTwin x y → y ∈ T) :
    ∃ (m : ℕ) (a : ℕ → Fin n × ℤ), (∀ i < m, a i ∈ T) ∧
      (∀ i, i + 1 < m → S.IsTwin (a i) (a (i + 1))) ∧ T.card ≤ 8 * n ^ 2 * m := by
  classical
  obtain ⟨m, a, ha, hr, hcard⟩ := exists_chain_of_leftUnique T
    (S.pts.filter fun x => ¬ ∃ y, S.IsTwin x y) S.IsTwin Prod.snd (fun x y h => h.1.2.2.1)
    (fun x hx y hy z h h' => h.1.left_unique h'.1 (hT hx) (hT hy))
    (fun x hx => (em (∃ y, S.IsTwin x y)).imp (fun ⟨y, h⟩ => ⟨y, hclosed x hx y h, h⟩)
      fun h => mem_filter.2 ⟨hT hx, h⟩)
  exact ⟨m, a, ha, hr, hcard.trans (Nat.mul_le_mul_right m (card_no_twin_le hS))⟩

/-- **Without a good window of radius `r` a run of twins of low valence bounds the weight.**  The
twins of the run change their partners in the same slabs. -/
theorem exists_run_of_forall_not_isWindow [NeZero n] (hS : S.NoGapChord)
    (hN : ∀ s, R.hi s < R.lo s + n)
    (hdisc : eulerChar S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) = 1) {r : ℕ}
    (h : ∀ x, ¬ IsWindow S.pointTurn S.polyTurn S.IsGood r x) :
    ∃ (m : ℕ) (a : ℕ → Fin n × ℤ),
      (∀ i < m, a i ∈ S.pts ∧ S.valence (a i) < 4 ∧
        ∀ k, S.IsBigon k (.inl (a i)) ↔ S.IsBigon k (.inl (a 0))) ∧
      (∀ i, i + 1 < m → S.IsTwin (a i) (a (i + 1))) ∧
      S.weight ≤ 31 * (2 * r + 1) ^ 2 * (8 * n ^ 2 * m + n) := by
  obtain ⟨m, a, ha, hr, hcard⟩ := exists_run hS (T := S.lowValence) (filter_subset _ _)
    fun x hx y hxy => by
      obtain ⟨hx, hv⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hxy.1.1, hxy.valence_eq hS hN hx ▸ hv⟩
  refine ⟨m, a, fun i hi => ?_, hr, (weight_le_of_forall_not_isWindow hdisc h).trans
    (Nat.mul_le_mul_left _ (by omega))⟩
  obtain ⟨hiS, hv⟩ := mem_filter.1 (ha i hi)
  refine ⟨hiS, hv, ?_⟩
  induction i with
  | zero => exact fun k => Iff.rfl
  | succ i ih =>
    have hi' := mem_filter.1 (ha i (by omega))
    exact fun k => ((hr i hi).isBigon_iff hS hN hi'.1 k).symm.trans
      (ih (by omega) hi'.1 hi'.2 k)

end Sheet

end LowDimensionalTopology.Matching
