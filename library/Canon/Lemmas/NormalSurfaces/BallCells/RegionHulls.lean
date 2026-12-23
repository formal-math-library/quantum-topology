/-
The regions of a chord system drawn as hulls in the disc.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.ChordHull
import Canon.Lemmas.NormalSurfaces.Pattern.Chords

/-!
# Regions as hulls

Places `0, …, M - 1` are set out round the circle by a periodic loop, and the cell of a place runs
half a step to either side of it.  The hulls of the cells of two regions of a chord system are
disjoint discs, and each meets the circle exactly in its cells.

* `NormalSurfaces.IsRimLoop`: a loop once round the circle in `M` steps.
* `NormalSurfaces.IsRimLoop.disjoint_hulls`: different regions have disjoint hulls.
* `NormalSurfaces.IsRimLoop.isBallPair_hull`: a hull is a disc.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric

namespace NormalSurfaces

/-- The loop `γ` runs once round the circle while the parameter grows by `M`. -/
structure IsRimLoop (γ : ℝ → E₂) (M : ℕ) : Prop where
  /-- The loop is continuous. -/
  continuous : Continuous γ
  /-- It closes after `M` steps. -/
  periodic : Function.Periodic γ (M : ℝ)
  /-- It does not meet itself before. -/
  injOn : InjOn γ (Ico 0 (M : ℝ))
  /-- It fills the circle. -/
  image_eq : γ '' Ico 0 (M : ℝ) = sphere 0 1

/-- The cell of the place `k`: half a step to either side. -/
def rimCell (γ : ℝ → E₂) (k : ℕ) : Set E₂ := γ '' Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)

/-- The cells of a set of places. -/
def rimSet (γ : ℝ → E₂) (S : Set ℕ) : Set E₂ := ⋃ k ∈ S, rimCell γ k

/-- More places have more cells. -/
theorem rimSet_mono {γ : ℝ → E₂} {S T : Set ℕ} (h : S ⊆ T) : rimSet γ S ⊆ rimSet γ T :=
  biUnion_subset_biUnion_left h

namespace IsRimLoop

variable {γ : ℝ → E₂} {M : ℕ} (hγ : IsRimLoop γ M)
include hγ

/-- The loop has at least one step. -/
theorem pos : (0 : ℝ) < M := by
  rcases Nat.eq_zero_or_pos M with rfl | h
  · have := hγ.image_eq
    simp only [Nat.cast_zero, Ico_self, image_empty] at this
    exact absurd this.symm (NormedSpace.sphere_nonempty.2 zero_le_one).ne_empty
  · exact_mod_cast h

/-- The loop lies on the circle. -/
theorem mem_sphere (t : ℝ) : γ t ∈ sphere (0 : E₂) 1 := by
  rw [← hγ.image_eq]
  obtain ⟨s, hs, e⟩ := hγ.periodic.exists_mem_Ico₀ hγ.pos t
  exact ⟨s, hs, e.symm⟩

/-- The loop has no double point in any period. -/
theorem injOn_Ico (c : ℝ) : InjOn γ (Ico c (c + M)) := by
  intro s hs t ht e
  have hm := hγ.pos
  have key : ∀ u, γ (toIcoMod hm 0 u) = γ u := fun u => by
    rw [toIcoMod]
    exact hγ.periodic.sub_zsmul_eq _
  have hmem : ∀ u, toIcoMod hm 0 u ∈ Ico 0 (M : ℝ) := fun u => by
    simpa using toIcoMod_mem_Ico hm 0 u
  have h := hγ.injOn (hmem s) (hmem t) ((key s).trans (e.trans (key t).symm))
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod hm).1 h
  rw [zsmul_eq_mul] at hn
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    nlinarith [hs.1, hs.2, ht.1, ht.2]
  · simp at hn
    linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith [hs.1, hs.2, ht.1, ht.2]

/-- Each period fills the circle. -/
theorem exists_mem_Ico (c : ℝ) {x : E₂} (hx : x ∈ sphere (0 : E₂) 1) :
    ∃ t ∈ Ico c (c + M), γ t = x := by
  rw [← hγ.image_eq] at hx
  obtain ⟨s, -, rfl⟩ := hx
  obtain ⟨t, ht, e⟩ := hγ.periodic.exists_mem_Ico hγ.pos s c
  exact ⟨t, ht, e.symm⟩

/-- Two open arcs make the circle without their ends. -/
theorem image_Ioo_union {a b : ℝ} (hab : a < b) (hb : b < a + M) :
    γ '' Ioo a b ∪ γ '' Ioo b (a + M) = sphere 0 1 \ {γ a, γ b} := by
  ext x
  simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_union]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;>
      refine ⟨hγ.mem_sphere t, fun h => ?_⟩ <;>
      rcases h with h | h <;>
      have := hγ.injOn_Ico a (x₁ := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith, by linarith⟩ h <;>
      linarith [ht.1, ht.2]
  · rintro ⟨hx, hne⟩
    obtain ⟨t, ht, rfl⟩ := hγ.exists_mem_Ico a hx
    push Not at hne
    rcases lt_trichotomy t b with h | h | h
    · exact .inl (mem_image_of_mem γ ⟨ht.1.lt_of_ne fun e => hne.1 (e ▸ rfl), h⟩)
    · exact absurd (h ▸ rfl) hne.2
    · exact .inr (mem_image_of_mem γ ⟨h, ht.2⟩)

/-- Cells lie on the circle. -/
theorem rimSet_subset (S : Set ℕ) : rimSet γ S ⊆ sphere 0 1 :=
  iUnion₂_subset fun _ _ => image_subset_iff.2 fun t _ => hγ.mem_sphere t

/-- Finitely many cells form a compact set. -/
theorem isCompact_rimSet {S : Set ℕ} (hS : S.Finite) : IsCompact (rimSet γ S) :=
  hS.isCompact_biUnion fun _ _ => isCompact_Icc.image hγ.continuous

/-- A hull of cells has an inside. -/
theorem interior_hull_nonempty (hM : 1 < M) {S : Set ℕ} (hS : S.Nonempty) :
    (interior (convexHull ℝ (rimSet γ S))).Nonempty := by
  obtain ⟨k, hk⟩ := hS
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hmem : ∀ t : ℝ, |t| ≤ 1 / 2 → γ (k + t) ∈ rimSet γ S := fun t ht =>
    mem_biUnion hk ⟨k + t, ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩, rfl⟩
  have hne : ∀ s t : ℝ, |s| ≤ 1 / 2 → |t| ≤ 1 / 2 → s ≠ t → γ (k + s) ≠ γ (k + t) := by
    intro s t hs ht hst e
    have := hγ.injOn_Ico ((k : ℝ) - 1 / 2)
      ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
      ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩ e
    exact hst (by linarith)
  exact ChordHull.interior_convexHull_nonempty (hγ.rimSet_subset S)
    (hmem (-1 / 2) (by norm_num)) (hmem 0 (by norm_num)) (hmem (1 / 2) (by norm_num))
    (hne _ _ (by norm_num) (by norm_num) (by norm_num))
    (hne _ _ (by norm_num) (by norm_num) (by norm_num))
    (hne _ _ (by norm_num) (by norm_num) (by norm_num))

/-- A hull of cells is a disc bounded by the cells and the chords across the gaps. -/
theorem isBallPair_hull (hM : 1 < M) {S : Set ℕ} (hS : S.Finite) (hne : S.Nonempty) :
    BallCut.IsBallPair E₂ (convexHull ℝ (rimSet γ S))
      (rimSet γ S ∪ ⋃ a ∈ rimSet γ S, ⋃ b ∈ rimSet γ S,
        ⋃ (_ : a ≠ b ∧ ∀ u ∈ rimSet γ S, 0 ≤ ChordHull.side a b u), segment ℝ a b) :=
  ChordHull.isBallPair_convexHull (hγ.rimSet_subset S) (hγ.isCompact_rimSet hS)
    (hγ.interior_hull_nonempty hM hne)

/-- A hull of cells meets the circle in the cells. -/
theorem hull_inter_sphere (S : Set ℕ) : convexHull ℝ (rimSet γ S) ∩ sphere 0 1 = rimSet γ S :=
  ChordHull.convexHull_inter_sphere (hγ.rimSet_subset S)

/-- Cells strictly inside an interval of places and cells outside it have disjoint hulls, when the
two places next to the interval are not among the latter. -/
theorem disjoint_hulls_of_outside {S T : Set ℕ} {lo hi : ℕ} (hlo : lo ≤ hi)
    (hT : ∀ k ∈ T, lo ≤ k ∧ k ≤ hi) (hS : ∀ k ∈ S, k < M ∧ (k + 1 < lo ∨ hi + 1 < k))
    (hlen : hi + 1 < M + lo) (hhiM : hi < M)
    (hS0 : lo = 0 → M - 1 ∉ S) (hSM : hi + 1 = M → 0 ∉ S) :
    Disjoint (convexHull ℝ (rimSet γ T)) (convexHull ℝ (rimSet γ S)) := by
  set a : ℝ := (lo : ℝ) - 1 / 2
  set b : ℝ := (hi : ℝ) + 1 / 2
  have hlo' : (lo : ℝ) ≤ hi := by exact_mod_cast hlo
  have hab : a < b := by
    simp only [a, b]; linarith
  have hb : b < a + M := by
    have : ((hi : ℝ) + 1) < M + lo := by exact_mod_cast hlen
    simp only [a, b]; linarith
  have hne : γ a ≠ γ b := fun e =>
    hab.ne (hγ.injOn_Ico a ⟨le_rfl, by linarith⟩ ⟨hab.le, hb⟩ e)
  refine ChordHull.disjoint_convexHull_of_separated
    (mem_sphere_zero_iff_norm.1 (hγ.mem_sphere a)) (mem_sphere_zero_iff_norm.1 (hγ.mem_sphere b))
    hne (isPreconnected_Ioo.image γ hγ.continuous.continuousOn)
    (isPreconnected_Ioo.image γ hγ.continuous.continuousOn)
    ((union_comm _ _).trans (hγ.image_Ioo_union hab hb)) ?_ ?_
  · refine iUnion₂_subset fun k hk => ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := hT k hk
    have h1' : (lo : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) ≤ hi := by exact_mod_cast h2
    rcases (show a ≤ t by simp only [a]; linarith [ht.1]).eq_or_lt with e | ha
    · exact .inr (.inl (e ▸ rfl))
    rcases (show t ≤ b by simp only [b]; linarith [ht.2]).eq_or_lt with e | hb'
    · exact .inr (.inr (e ▸ rfl))
    exact .inl ⟨t, ⟨ha, hb'⟩, rfl⟩
  · refine iUnion₂_subset fun k hk => ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hkM, h | h⟩ := hS k hk
    · have hk' : (k : ℝ) + 2 ≤ lo := by exact_mod_cast h
      refine ⟨t + M, ⟨?_, ?_⟩, hγ.periodic t⟩
      · by_cases hk0 : k = 0
        · have h1 : hi + 1 ≠ M := fun e => hSM e (hk0 ▸ hk)
          have h2 : hi + 2 ≤ M + k ∨ M + k < hi + 2 := le_or_gt _ _
          rcases h2 with h2 | h2
          · have : (hi : ℝ) + 2 ≤ M + k := by exact_mod_cast h2
            simp only [b]; linarith [ht.1]
          · exfalso; omega
        · by_contra hle
          push Not at hle
          have : (hi : ℝ) + 2 ≤ M + k ∨ M + k < hi + 2 := by
            exact_mod_cast le_or_gt (hi + 2) (M + k)
          rcases this with h2 | h2
          · simp only [b] at hle; linarith [ht.1]
          · have h3 : M + k < hi + 2 := by exact_mod_cast h2
            omega
      · simp only [a]; linarith [ht.2]
    · have hk' : (hi : ℝ) + 2 ≤ k := by exact_mod_cast h
      have hkM' : k + 2 ≤ M + lo := by
        rcases Nat.eq_zero_or_pos lo with h0 | h0
        · have : k ≠ M - 1 := fun e => hS0 h0 (e ▸ hk)
          omega
        · omega
      have : (k : ℝ) + 2 ≤ M + lo := by exact_mod_cast hkM'
      exact ⟨t, ⟨by simp only [b]; linarith [ht.1], by simp only [a]; linarith [ht.2]⟩, rfl⟩

/-- Different regions of a chord system have disjoint hulls. -/
theorem disjoint_hulls {Y : ℕ → Prop} {R : ℕ → ℕ → Prop} (h : IsChordSystem M Y R) {x y : ℕ}
    (hx : R x x) (hy : R y y) (hxy : ¬ R x y) :
    Disjoint (convexHull ℝ (rimSet γ {k | R x k})) (convexHull ℝ (rimSet γ {k | R y k})) := by
  classical
  have hlt : ∀ {p k}, R p k → k < M := fun {p k} hk => (h.mem (h.symm hk)).1
  have core : ∀ {x y}, R y y → ¬ R x y →
      (∀ k, R x k → ∀ l m, R y l → R y m → ¬ (l ≤ k ∧ k ≤ m)) →
      Disjoint (convexHull ℝ (rimSet γ {k | R y k})) (convexHull ℝ (rimSet γ {k | R x k})) := by
    intro x y hy hxy hout
    have hne : ∃ k, R y k := ⟨y, hy⟩
    obtain ⟨hi, hhi, hmax⟩ := ((Finset.range M).filter fun k => R y k).exists_max_image id
      ⟨y, Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt hy), hy⟩⟩
    simp only [Finset.mem_filter, Finset.mem_range, id] at hhi hmax
    set lo := Nat.find hne
    have hlo : R y lo := Nat.find_spec hne
    have hadj : ∀ k l, R x k → R y l → (k = l + 1 ∨ l = k + 1 ∨ (k = 0 ∧ l + 1 = M) ∨
        (l = 0 ∧ k + 1 = M)) → False := by
      intro k l hk hl hc
      refine hxy (h.trans hk (h.trans ?_ (h.symm hl)))
      have hk' := h.mem (h.symm hk)
      have hl' := h.mem (h.symm hl)
      rcases hc with rfl | rfl | ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact h.symm (h.succ hk'.1 hl'.2 hk'.2)
      · exact h.succ hl'.1 hk'.2 hl'.2
      · obtain rfl : l = M - 1 := by omega
        exact h.wrap (by omega) hk'.2 hl'.2
      · obtain rfl : k = M - 1 := by omega
        exact h.symm (h.wrap (by omega) hl'.2 hk'.2)
    by_cases hall : ∃ k, R x k
    · obtain ⟨k₀, hk₀⟩ := hall
      refine hγ.disjoint_hulls_of_outside (Nat.find_min' hne hhi.2)
        (fun k hk => ⟨Nat.find_min' hne hk, hmax k ⟨hlt hk, hk⟩⟩) (fun k hk => ⟨hlt hk, ?_⟩)
        ?_ hhi.1 ?_ ?_
      · have h1 : k < lo ∨ hi < k := by
          by_contra hc
          push Not at hc
          exact hout k hk lo hi hlo hhi.2 hc
        have h2 : k + 1 ≠ lo := fun e => hadj k lo hk hlo (.inr (.inl e.symm))
        have h3 : hi + 1 ≠ k := fun e => hadj k hi hk hhi.2 (.inl e.symm)
        omega
      · by_contra hc
        have := hlt hk₀
        exact hout k₀ hk₀ lo hi hlo hhi.2 ⟨by omega, by omega⟩
      · intro h0 hk
        exact hadj _ lo hk hlo (.inr (.inr (.inr ⟨h0, by have := hhi.1; omega⟩)))
      · intro h0 hk
        exact hadj 0 hi hk hhi.2 (.inr (.inr (.inl ⟨rfl, h0⟩)))
    · have : {k | R x k} = ∅ := eq_empty_iff_forall_notMem.2 fun k hk => hall ⟨k, hk⟩
      simp [this, rimSet]
  by_cases hc : ∀ k, R x k → ∀ l m, R y l → R y m → ¬ (l ≤ k ∧ k ≤ m)
  · exact (core hy hxy hc).symm
  push Not at hc
  obtain ⟨k, hk, l, m, hl, hm, hlk, hkm⟩ := hc
  refine core hx (fun e => hxy (h.symm e)) fun l' hl' p q hp hq ⟨hpl, hlq⟩ => ?_
  have hne : ∀ {u v}, R x u → R y v → u ≠ v := fun hu hv e => hxy (h.trans hu (e ▸ h.symm hv))
  have hin : ∀ u, R x u → l < u ∧ u < m := by
    intro u hu
    by_contra hcon
    refine hxy (h.trans (h.trans hk (h.symm ?_)) (h.symm hl))
    refine h.noncrossing (h.trans (h.symm hl) hm) (h.trans (h.symm hk) hu) ?_
    have := hne hk hl; have := hne hk hm; have := hne hu hl; have := hne hu hm
    unfold SameSide
    omega
  have hin' : ∀ v, R y v → p < v ∧ v < q := by
    intro v hv
    by_contra hcon
    refine hxy (h.trans hp (h.trans ?_ (h.symm hl')))
    refine h.noncrossing (h.trans (h.symm hp) hq) (h.trans (h.symm hl') hv) ?_
    have := hne hp hl'; have := hne hp hv; have := hne hq hl'; have := hne hq hv
    unfold SameSide
    omega
  have := (hin p hp).1
  have := (hin' l hl).1
  omega

end IsRimLoop

end NormalSurfaces
