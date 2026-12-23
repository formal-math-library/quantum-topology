import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.PinNormal
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.RunRemoval
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Walls

/-!
# Removing a return

A return of a curve with at most one pinned end is removed by an isotopy fixing the pinned
circles, with fewer crossings afterwards: a pinned end is first flipped off the pin at the cost
of one crossing, and a return between two crossings is a run, whose removal saves two.

## Main results

* `Canon.Necklace.exists_fewer_of_return`: a return with a free end lowers the crossing count.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {N : Necklace F n}

omit [T2Space F] in
/-- Three circles through one point are not all different. -/
theorem eq_of_mem_three {a b c : ZMod n} {x : F} (ha : x ∈ N.core a) (hb : x ∈ N.core b)
    (hc : x ∈ N.core c) (hab : b ≠ a) (hac : c ≠ a) : b = c := by
  rcases N.eq_or_adjacent ⟨x, ha, hb⟩ with h | rfl | rfl
  · exact absurd h hab
  · rcases N.eq_or_adjacent ⟨x, ha, hc⟩ with h | rfl | rfl
    · exact absurd h hac
    · rfl
    · exact absurd hb (disjoint_left.1 (N.disjoint_nbr (c + 1)) (by simpa using hc))
  · rcases N.eq_or_adjacent ⟨x, ha, hc⟩ with h | rfl | h
    · exact absurd h hac
    · exact absurd hc (disjoint_left.1 (N.disjoint_nbr (b + 1)) (by simpa using hb))
    · exact add_right_cancel h

omit [T2Space F] in
/-- Pins are vertices. -/
theorem HasPins.exists_vertex {J : Set (ZMod n)} {β : SimpleClosedCurve (𝓡 2) F}
    (hβ : N.HasPins J β) (τ : ℝ) (hτ : β τ ∈ N.cores J) : ∃ k, β τ = N.vertex k := by
  obtain ⟨i, -, e, ⟨ε, η, m, -, -, he⟩, c, -, hev, hc0, -⟩ := hβ τ hτ
  have hm : β τ = N.band i ((m : ℝ) / 2, 0) := by
    rw [hev.self_of_nhds, hc0, he]
    simp
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := m.even_or_odd
  · refine ⟨i - 1, hm.trans ?_⟩
    rw [show (((k + k : ℤ) : ℝ) / 2) = (0 : ℝ) + k by push_cast; ring,
      (N.isAnnularBand i).apply_add_int, N.band_zero]
  · refine ⟨i, hm.trans ?_⟩
    rw [show (((2 * k + 1 : ℤ) : ℝ) / 2) = (1 : ℝ) / 2 + k by push_cast; ring,
      (N.isAnnularBand i).apply_add_int]
    rfl

omit [T2Space F] in
/-- A curve reached from one with pins at vertices has them at vertices. -/
theorem Reaches.exists_vertex {J : Set (ZMod n)} {β γ : SimpleClosedCurve (𝓡 2) F}
    (h : Reaches (N.cores J) β γ) (hpins : N.HasPins J β) (τ : ℝ) (hτ : γ τ ∈ N.cores J) :
    ∃ k, γ τ = N.vertex k := by
  obtain ⟨g, ⟨H, G, -, -, hGH, -, hP, -, h1⟩, hg⟩ := h
  have hβτ : β τ = γ τ := by
    have h2 := hGH 1 (β τ)
    rw [h1, ← hg] at h2
    rw [← h2]
    conv_lhs => rw [← hP 1 _ hτ, hGH]
  exact hβτ ▸ hpins.exists_vertex τ (hβτ.symm ▸ hτ)

omit [T2Space F] in
/-- A crossing is a matter of the germ of the curve. -/
theorem IsCrossing.congr {u v : ℝ → F} {τ : ℝ} {j : ZMod n} (h : N.IsCrossing u τ j)
    (he : u =ᶠ[𝓝 τ] v) : N.IsCrossing v τ j :=
  let ⟨φ, h1, h2, h3⟩ := h
  ⟨φ, h1, he.symm.trans h2, h3⟩

/-- A pin on a circle that is not pinned is flipped off it on either side: one crossing of the
circle appears next to the pin. -/
theorem exists_flip_pin {J : Set (ZMod n)} {β : SimpleClosedCurve (𝓡 2) F}
    (hβ : N.IsPosition (N.cores J) β) (hpins : N.HasPins J β) {τ : ℝ} (hτ : β τ ∈ N.cores J)
    {i : ZMod n} (hi : β τ ∈ N.core i) (hiJ : i ∉ J) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {d : ℝ}
    (hd : 0 < d) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, ∃ δ, 0 < δ ∧ δ ≤ d ∧ Reaches (N.cores J) β γ ∧
      N.IsPosition (N.cores J) γ ∧ (∀ s ∈ Icc (τ + δ) (τ + 1 - δ), γ s = β s) ∧
      N.crossingCount (N.cores J) γ ≤ N.crossingCount (N.cores J) β + 1 ∧
      ∃ t', 0 < σ * (t' - τ) ∧ |t' - τ| < δ ∧ N.IsCrossing γ t' i ∧
        ∀ s, 0 < |s - τ| → |s - τ| < δ → γ s ∈ N.graph → s = t' := by
  obtain ⟨i', hi', e, he, c, hc, hev, hc0, hcd⟩ := hpins τ hτ
  obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 hτ
  obtain rfl : i = i' := by
    have hmem : β τ ∈ N.core i' := by
      rw [hev.self_of_nhds, hc0]
      exact he.apply_mem_core 0
    by_contra hne
    exact hiJ (eq_of_mem_three hmem hi hkm hne (fun h => hi' (h ▸ hk)) ▸ hk)
  have hPi : N.cores J ⊆ ⋃ j ∈ ({i}ᶜ : Set (ZMod n)), N.core j := iUnion₂_subset fun j hj =>
    subset_biUnion_of_mem (show j ∈ ({i}ᶜ : Set (ZMod n)) from fun h => hiJ (h ▸ hj))
  obtain ⟨d₀, hd₀, hflip⟩ := he.exists_flip hβ hPi hτ hc hev hc0 hcd hσ
  obtain ⟨γ, hγ, hpos, heq, t', ht'σ, ht'δ, hcr, hwin⟩ :=
    hflip (min (min d (1 / 2)) d₀) (lt_min (lt_min hd (by norm_num)) hd₀) (min_le_right _ _)
  refine ⟨γ, min (min d (1 / 2)) d₀, lt_min (lt_min hd (by norm_num)) hd₀,
    (min_le_left _ _).trans (min_le_left _ _), hγ, hpos, heq, ?_, t', ht'σ, ht'δ, hcr, hwin⟩
  have hper : ∀ (f : SimpleClosedCurve (𝓡 2) F) (x : ℝ) (m : ℤ), f (x + m) = f x :=
    fun f x m => by simpa using f.periodic.int_mul m x
  have hfix : γ τ ∈ N.cores J := by
    obtain ⟨h, ⟨H, -, -, -, -, -, hP, -, h1⟩, hh⟩ := hγ
    rwa [hh, ← h1, hP 1 _ hτ]
  refine le_trans (ncard_le_ncard (t := insert (Int.fract t') (N.crossings (N.cores J) β))
    (fun u hu => ?_) (hβ.finite_crossings.insert _)) (ncard_insert_le _ _)
  obtain ⟨hu01, hug, huP⟩ := hu
  set δ := min (min d (1 / 2)) d₀
  have hδh : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  set m : ℤ := ⌊u - (τ - δ)⌋
  have hv1 : τ - δ ≤ u - m := by linarith [Int.floor_le (u - (τ - δ))]
  have hv2 : u - m < τ + 1 - δ := by linarith [Int.lt_floor_add_one (u - (τ - δ))]
  have hum : u = u - m + m := (sub_add_cancel _ _).symm
  rw [hum, hper] at hug huP
  rcases lt_or_ge (u - m) (τ + δ) with h | h
  · have hne : u - m ≠ τ := fun h' => huP (h' ▸ hfix)
    rcases hv1.lt_or_eq with h' | h'
    · have hut : u - m = t' := hwin _ (abs_pos.2 (sub_ne_zero.2 hne))
        (abs_lt.2 ⟨by linarith, by linarith⟩) hug
      refine .inl ?_
      rw [← Int.fract_eq_self.2 ⟨hu01.1, hu01.2⟩, hum, Int.fract_add_intCast, hut]
    · -- the left end of the window is outside it
      have hw : γ (u - m) = β (u - m) := by
        rw [← h', ← hper γ _ 1, ← hper β _ 1]
        exact heq _ ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hw] at hug huP
      exact .inr ⟨hu01, by rwa [hum, hper], by rwa [hum, hper]⟩
  · rw [heq _ ⟨h, hv2.le⟩] at hug huP
    exact .inr ⟨hu01, by rwa [hum, hper], by rwa [hum, hper]⟩

/-- **A return with an end which is no pin is removed** by an isotopy fixing the pinned circles,
with fewer crossings. -/
theorem exists_fewer_of_return [IsManifold (𝓡 2) ∞ F] {J : Set (ZMod n)}
    {β : SimpleClosedCurve (𝓡 2) F}
    (hβ : N.IsPosition (N.cores J) β) (hpins : N.HasPins J β) {i : ZMod n} {m : ℕ} {t : ℕ → ℝ}
    (h : N.IsReturn β i m t) (hends : β (t 0) ∉ N.cores J ∨ β (t (m + 1)) ∉ N.cores J) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches (N.cores J) β γ ∧ N.IsPosition (N.cores J) γ ∧
      N.crossingCount (N.cores J) γ < N.crossingCount (N.cores J) β := by
  have hgr : ∀ {x : F} {j}, x ∈ N.core j → x ∈ N.graph := fun hx => mem_iUnion.2 ⟨_, hx⟩
  have hcr : ∀ τ, β τ ∉ N.cores J → β τ ∈ N.core i → N.IsCrossing β τ i := fun τ hτ hm => by
    obtain ⟨j, hj⟩ := hβ.crossing τ (hgr hm) hτ
    rwa [hj.mem_core_iff.1 hm]
  have hβc : Continuous β.toFun := β.contMDiff_toFun.continuous
  have hper1 : ∀ s : ℝ, β (s + 1) = β s := β.periodic
  have hinner : ∀ k, 1 ≤ k → k ≤ m → β (t k) ∉ N.cores J := fun k h1 h2 =>
    let ⟨_, _, hc⟩ := h.crossing k h1 h2
    hc.notMem_cores hpins.exists_vertex
  have hmono : ∀ k l, k ≤ l → l ≤ m + 1 → t k ≤ t l := fun k l hkl hl => by
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ l hkl ih => exact (ih (by omega)).trans (h.lt_succ l (by omega)).le
  by_cases hP0 : β (t 0) ∈ N.cores J
  · -- the first end is a pin
    have hP1 : β (t (m + 1)) ∉ N.cores J := hends.resolve_left (not_not.2 hP0)
    have hiJ : i ∉ J := fun hi => hP1 (mem_biUnion hi h.mem_last)
    have hlast : t (m + 1) < t 0 + 1 := by
      by_contra! hle
      have hg : β (t 0 + 1) ∈ N.cores J := by rwa [hper1]
      have key : ∀ k ≤ m + 1, t k ≤ t 0 + 1 → t k < t 0 + 1 → k ≤ m → t (k + 1) ≤ t 0 + 1 :=
        fun k _ _ hlt hk => not_lt.1 fun hgt => h.notMem k hk _ ⟨hlt, hgt⟩ (by
          rw [hper1]; exact hgr h.mem_first)
      have : ∀ k ≤ m + 1, t k < t 0 + 1 := fun k hk => by
        induction k with
        | zero => linarith
        | succ k ih =>
          refine (key k (by omega) (ih (by omega)).le (ih (by omega)) (by omega)).lt_of_ne
            fun e => ?_
          rcases hk.eq_or_lt with hk' | hk'
          · exact hP1 (hk' ▸ e ▸ hg)
          · exact hinner (k + 1) (by omega) (by omega) (e ▸ hg)
      exact (this (m + 1) le_rfl).not_ge hle
    obtain ⟨γ, δ, hδ, hδd, hγ, hpos, heq, hcount, t', ht'σ, ht'δ, hct', hwin⟩ :=
      exists_flip_pin hβ hpins hP0 h.mem_first hiJ (σ := 1) (.inl rfl)
        (d := min (t 1 - t 0) (t 0 + 1 - t (m + 1)) / 2) (by
          have := h.lt_succ 0 (Nat.zero_le m)
          have : (0 : ℝ) < min (t 1 - t 0) (t 0 + 1 - t (m + 1)) :=
            lt_min (by linarith) (by linarith)
          linarith)
    obtain ⟨hδ1, hδ2⟩ := le_min_iff.1 (show 2 * δ ≤ min (t 1 - t 0) (t 0 + 1 - t (m + 1)) by
      linarith)
    obtain ⟨ht'1, ht'2⟩ := abs_lt.1 ht'δ
    have ht't : t 0 < t' := by linarith
    have heqn : ∀ k, 1 ≤ k → k ≤ m + 1 → β.toFun =ᶠ[𝓝 (t k)] γ.toFun := fun k hk hk' =>
      Filter.eventually_of_mem (Icc_mem_nhds (a := t 0 + δ) (b := t 0 + 1 - δ)
        (by linarith [hmono 1 k hk hk']) (by linarith [hmono k (m + 1) hk' le_rfl]))
        fun s hs => (heq s hs).symm
    let t₁ : ℕ → ℝ := fun k => if k = 0 then t' else t k
    have ht₁ : ∀ k, k ≠ 0 → t₁ k = t k := fun k hk => if_neg hk
    have hret : N.IsReturn γ i m t₁ := by
      refine ⟨fun k hk => ?_, fun k hk s hs => ?_, ?_, ?_, fun k h1 hk => ?_,
        fun k h1 hk j hj => ?_⟩
      · rw [ht₁ (k + 1) k.succ_ne_zero]
        rcases eq_or_ne k 0 with rfl | hk0
        · show t' < t 1
          linarith
        · rw [ht₁ k hk0]; exact h.lt_succ k hk
      · rw [ht₁ (k + 1) k.succ_ne_zero] at hs
        rcases eq_or_ne k 0 with rfl | hk0
        · replace hs : s ∈ Ioo t' (t 1) := hs
          intro hg
          rcases lt_or_ge s (t 0 + δ) with hsd | hsd
          · exact hs.1.ne' (hwin s (abs_pos.2 (by linarith [hs.1]))
              (abs_lt.2 ⟨by linarith [hs.1], by linarith⟩) hg)
          · rw [heq s ⟨hsd, by linarith [hs.2, hmono 1 (m + 1) (by omega) le_rfl]⟩] at hg
            exact h.notMem 0 (Nat.zero_le m) s ⟨by linarith [hs.1], hs.2⟩ hg
        · rw [ht₁ k hk0] at hs
          rw [heq s ⟨by linarith [hs.1, hmono 1 k (by omega) (by omega)],
            by linarith [hs.2, hmono (k + 1) (m + 1) (by omega) le_rfl]⟩]
          exact h.notMem k hk s hs
      · exact hct'.mem_core_iff.2 rfl
      · rw [ht₁ _ m.succ_ne_zero, ← (heqn (m + 1) (by omega) le_rfl).self_of_nhds]
        exact h.mem_last
      · rw [ht₁ k (by omega)]
        obtain ⟨j, hj, hc⟩ := h.crossing k h1 hk
        exact ⟨j, hj, hc.congr (heqn k h1 (by omega))⟩
      · rw [ht₁ k (by omega), ← (heqn k h1 (by omega)).self_of_nhds] at hj
        rw [ht₁ _ k.succ_ne_zero, ← (heqn (k + 1) (by omega) (by omega)).self_of_nhds]
        exact h.alternate k h1 hk j hj
    obtain ⟨Φ, hΦ⟩ := hret.exists_isRun γ.contMDiff_toFun.continuous hct' (by
      rw [ht₁ _ m.succ_ne_zero]
      exact (hcr _ hP1 h.mem_last).congr (heqn (m + 1) (by omega) le_rfl))
    obtain ⟨γ', hγ', hpos', hcount'⟩ :=
      exists_fewer_of_isRun hpos (hγ.exists_vertex hpins) ⟨i, Φ, _, _, _, hΦ⟩
    exact ⟨γ', hγ.trans hγ', hpos', by omega⟩
  by_cases hP1 : β (t (m + 1)) ∈ N.cores J
  · -- the last end is a pin
    have hiJ : i ∉ J := fun hi => hP0 (mem_biUnion hi h.mem_first)
    have hfirst : t (m + 1) - 1 < t 0 := by
      by_contra! hle
      have hg : β (t (m + 1) - 1) ∈ N.cores J := by rwa [← hper1, sub_add_cancel]
      have : ∀ k ≤ m + 1, t k ≤ t (m + 1) - 1 → t k < t (m + 1) - 1 := fun k hk hle' => by
        refine hle'.lt_of_ne fun e => ?_
        rcases hk.eq_or_lt with hk' | hk'
        · subst hk'; linarith
        · rcases Nat.eq_zero_or_pos k with h0 | h0
          · exact hP0 (h0 ▸ e ▸ hg)
          · exact hinner k h0 (by omega) (e ▸ hg)
      have hall : ∀ k ≤ m + 1, t k < t (m + 1) - 1 := fun k hk => by
        induction k with
        | zero => exact this 0 hk hle
        | succ k ih =>
          refine this (k + 1) hk (not_lt.1 fun hgt => h.notMem k (by omega) _
            ⟨ih (by omega), hgt⟩ ?_)
          rw [← hper1, sub_add_cancel]
          exact hgr h.mem_last
      linarith [hall (m + 1) le_rfl]
    have hlt0 := h.lt_succ m le_rfl
    obtain ⟨γ, δ, hδ, hδd, hγ, hpos, heq, hcount, t', ht'σ, ht'δ, hct', hwin⟩ :=
      exists_flip_pin hβ hpins hP1 h.mem_last hiJ (σ := -1) (.inr rfl)
        (d := min (t (m + 1) - t m) (t 0 - (t (m + 1) - 1)) / 2) (by
          have : (0 : ℝ) < min (t (m + 1) - t m) (t 0 - (t (m + 1) - 1)) :=
            lt_min (by linarith) (by linarith)
          linarith)
    obtain ⟨hδ1, hδ2⟩ := le_min_iff.1
      (show 2 * δ ≤ min (t (m + 1) - t m) (t 0 - (t (m + 1) - 1)) by linarith)
    obtain ⟨ht'1, ht'2⟩ := abs_lt.1 ht'δ
    -- off the window in the period before the pin nothing is changed
    have heq' : ∀ s ∈ Icc (t (m + 1) - 1 + δ) (t (m + 1) - δ), γ s = β s := fun s hs => by
      rw [← γ.periodic s, ← β.periodic s]
      exact heq _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have heqn : ∀ k ≤ m, β.toFun =ᶠ[𝓝 (t k)] γ.toFun := fun k hk =>
      Filter.eventually_of_mem (Icc_mem_nhds (a := t (m + 1) - 1 + δ) (b := t (m + 1) - δ)
        (by linarith [hmono 0 k (Nat.zero_le k) (by omega)])
        (by linarith [hmono k m hk (by omega)])) fun s hs => (heq' s hs).symm
    let t₁ : ℕ → ℝ := fun k => if k = m + 1 then t' else t k
    have ht₁ : ∀ k ≤ m, t₁ k = t k := fun k hk => if_neg (by omega)
    have htl : t₁ (m + 1) = t' := if_pos rfl
    have hret : N.IsReturn γ i m t₁ := by
      refine ⟨fun k hk => ?_, fun k hk s hs => ?_, ?_, ?_, fun k h1 hk => ?_,
        fun k h1 hk j hj => ?_⟩
      · rw [ht₁ k hk]
        rcases hk.eq_or_lt with rfl | hk'
        · rw [htl]; linarith
        · rw [ht₁ (k + 1) hk']; exact h.lt_succ k hk
      · rw [ht₁ k hk] at hs
        rcases hk.eq_or_lt with rfl | hk'
        · rw [htl] at hs
          intro hg
          rcases lt_or_ge (t (k + 1) - δ) s with hsd | hsd
          · exact hs.2.ne (hwin s (abs_pos.2 (by linarith [hs.2]))
              (abs_lt.2 ⟨by linarith, by linarith [hs.2]⟩) hg)
          · rw [heq' s ⟨by linarith [hs.1, hmono 0 k (Nat.zero_le k) (by omega)], hsd⟩] at hg
            exact h.notMem k le_rfl s ⟨hs.1, by linarith [hs.2]⟩ hg
        · rw [ht₁ (k + 1) hk'] at hs
          rw [heq' s ⟨by linarith [hs.1, hmono 0 k (Nat.zero_le k) (by omega)],
            by linarith [hs.2, hmono (k + 1) m hk' (by omega)]⟩]
          exact h.notMem k hk s hs
      · rw [ht₁ 0 (Nat.zero_le m), ← (heqn 0 (Nat.zero_le m)).self_of_nhds]
        exact h.mem_first
      · rw [htl]
        exact hct'.mem_core_iff.2 rfl
      · rw [ht₁ k hk]
        obtain ⟨j, hj, hc⟩ := h.crossing k h1 hk
        exact ⟨j, hj, hc.congr (heqn k hk)⟩
      · rw [ht₁ k hk.le, ← (heqn k hk.le).self_of_nhds] at hj
        rw [ht₁ (k + 1) hk, ← (heqn (k + 1) hk).self_of_nhds]
        exact h.alternate k h1 hk j hj
    obtain ⟨Φ, hΦ⟩ := hret.exists_isRun γ.contMDiff_toFun.continuous (by
      rw [ht₁ 0 (Nat.zero_le m)]
      exact (hcr _ hP0 h.mem_first).congr (heqn 0 (Nat.zero_le m))) (by rwa [htl])
    obtain ⟨γ', hγ', hpos', hcount'⟩ :=
      exists_fewer_of_isRun hpos (hγ.exists_vertex hpins) ⟨i, Φ, _, _, _, hΦ⟩
    exact ⟨γ', hγ.trans hγ', hpos', by omega⟩
  obtain ⟨Φ, hΦ⟩ := h.exists_isRun hβc (hcr _ hP0 h.mem_first) (hcr _ hP1 h.mem_last)
  obtain ⟨γ, hγ, hpos, hcount⟩ := exists_fewer_of_isRun hβ hpins.exists_vertex ⟨i, Φ, _, _, _, hΦ⟩
  exact ⟨γ, hγ, hpos, by omega⟩

end Canon.Necklace

end
