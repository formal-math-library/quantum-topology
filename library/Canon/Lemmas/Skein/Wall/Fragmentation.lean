/-
Fragmentation of a smooth family of germs of tangles into families which move in one chart.
-/
import Canon.Lemmas.Skein.Wall.GermCover
import Canon.Lemmas.Skein.Wall.GermSlice
import Canon.Lemmas.Skein.Wall.IntervalPartition
import Canon.Lemmas.Order.FinitePositive

/-!
# Fragmentation of a family of germs of tangles

Let `(C u, A u)`, `u ∈ [0, 1]`, be a smooth family of germs of tangles in the thickened surface
`S × ℝ`, with closed components `C u i` and arcs `A u j`.  This file cuts the family into
finitely many families of germs of tangles, the end of each being the beginning of the next,
each of which moves only a short window of one core, over one set of a given kind: for a wall
curve `W` of `S`, over the region of a fibre chart off the wall, of a wall chart, or of a
half-chart at the boundary.

The intermediate germs are hybrids: the germ whose time depends on the parameter of the core
through the profile `j / J + (1 / J) * (ρ 0 + ⋯ + ρ (r - 1) + v * ρ r)`, where the `ρ r` are a
partition of unity of the parameters of the cores by functions supported in short windows, `j`
counts the steps of the time and `v ∈ [0, 1]` is the time of the hybrid family.

## Main definitions

* `Skein.KRel.hybridProfile`: the profile `ρ 0 + ⋯ + ρ (r - 1) + v * ρ r`.
* `Skein.KRel.hybrid`: the hybrid of a family at the step `j` and the window `r`.
* `Skein.KRel.hybridChain`: the hybrids in a row, the windows of one step after the other.

## Main results

* `Skein.KRel.exists_partition_window`: a partition of unity of the parameters of the closed
  cores and of the arcs by functions supported in windows of a given length.
* `Skein.KRel.IsTangleGermFamily.of_slice`: hybrids of a family of germs of tangles form a family
  of germs of tangles as soon as each of them is a germ of a tangle.
* `Skein.KRel.IsTangleGermFamily.exists_chain_isLocalTangleFamilyOn`: the fragmentation, each
  piece moving over a set with a given property `P`, when the core points at nearby times and
  parameters lie in one such set.
* `Skein.KRel.exists_chain_isLocalTangleFamily`: the fragmentation along fibre charts off a wall
  curve, wall charts and half-charts.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KRel

/-! ### The profiles of the hybrids -/

section Profile

variable {ι : Type*}

/-- The profile of the `r`-th hybrid at the time `v`: the sum of the first `r` functions of the
family `ρ` and `v` times the next one.  As `v` goes from `0` to `1` the profile goes from the
`r`-th partial sum to the next. -/
def hybridProfile (ρ : ℕ → ι → ℝ → ℝ) (r : ℕ) (v : ℝ) (i : ι) (s : ℝ) : ℝ :=
  ∑ r' ∈ Finset.range r, ρ r' i s + v * ρ r i s

/-- The profile of the first hybrid at the time `0` vanishes. -/
theorem hybridProfile_zero_zero (ρ : ℕ → ι → ℝ → ℝ) (i : ι) (s : ℝ) :
    hybridProfile ρ 0 0 i s = 0 := by
  simp [hybridProfile]

/-- The profile of a hybrid at the time `1` is the profile of the next hybrid at the time
`0`. -/
theorem hybridProfile_one (ρ : ℕ → ι → ℝ → ℝ) (r : ℕ) (i : ι) (s : ℝ) :
    hybridProfile ρ r 1 i s = hybridProfile ρ (r + 1) 0 i s := by
  simp [hybridProfile, Finset.sum_range_succ]

/-- If the first `R` functions add up to `1`, the profile of the `R`-th hybrid at the time `0`
is `1`. -/
theorem hybridProfile_eq_one {ρ : ℕ → ι → ℝ → ℝ} {R : ℕ} {i : ι} {s : ℝ}
    (hsum : ∑ r ∈ Finset.range R, ρ r i s = 1) : hybridProfile ρ R 0 i s = 1 := by
  simp [hybridProfile, hsum]

/-- Where the `r`-th function vanishes the profile of the `r`-th hybrid does not depend on the
time. -/
theorem hybridProfile_of_eq_zero {ρ : ℕ → ι → ℝ → ℝ} {r : ℕ} {i : ι} {s : ℝ}
    (h0 : ρ r i s = 0) (v : ℝ) : hybridProfile ρ r v i s = hybridProfile ρ r 0 i s := by
  simp [hybridProfile, h0]

/-- If the functions are nonnegative and the first `R` of them add up to `1`, the profiles of
the first `R` hybrids take their values in `[0, 1]`, at the times of `[0, 1]`. -/
theorem hybridProfile_mem_Icc {ρ : ℕ → ι → ℝ → ℝ} {R : ℕ} {i : ι} {s : ℝ}
    (hnn : ∀ r, 0 ≤ ρ r i s) (hsum : ∑ r ∈ Finset.range R, ρ r i s = 1) {r : ℕ} (hr : r < R)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : hybridProfile ρ r v i s ∈ Icc (0 : ℝ) 1 := by
  have hle : ∑ r' ∈ Finset.range (r + 1), ρ r' i s ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hr)
      fun r' _ _ => hnn r'
  rw [Finset.sum_range_succ] at hle
  have h1 : v * ρ r i s ≤ ρ r i s := mul_le_of_le_one_left (hnn r) hv.2
  refine ⟨add_nonneg (Finset.sum_nonneg fun r' _ => hnn r') (mul_nonneg hv.1 (hnn r)), ?_⟩
  unfold hybridProfile
  linarith

/-- The profile of a hybrid is smooth in the time and the parameter. -/
theorem contDiff_hybridProfile {ρ : ℕ → ι → ℝ → ℝ} {i : ι} (hρ : ∀ r, ContDiff ℝ ∞ (ρ r i))
    (r : ℕ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => hybridProfile ρ r q.1 i q.2 := by
  unfold hybridProfile
  exact (ContDiff.sum fun r' _ => (hρ r').comp contDiff_snd).add
    (contDiff_fst.mul ((hρ r).comp contDiff_snd))

/-- The profile of a hybrid at a fixed time is a smooth function of the parameter. -/
theorem contDiff_hybridProfile_right {ρ : ℕ → ι → ℝ → ℝ} {i : ι}
    (hρ : ∀ r, ContDiff ℝ ∞ (ρ r i)) (r : ℕ) (v : ℝ) : ContDiff ℝ ∞ (hybridProfile ρ r v i) :=
  (contDiff_hybridProfile hρ r).comp (contDiff_const.prodMk contDiff_id)

/-- The profiles of the hybrids of periodic functions are periodic. -/
theorem hybridProfile_add_one {ρ : ℕ → ι → ℝ → ℝ} {i : ι}
    (hper : ∀ r s, ρ r i (s + 1) = ρ r i s) (r : ℕ) (v s : ℝ) :
    hybridProfile ρ r v i (s + 1) = hybridProfile ρ r v i s := by
  simp [hybridProfile, hper]

end Profile

/-! ### Hybrids of a family -/

section Hybrid

variable {ι M : Type*}

/-- The hybrid of the family `G` at the step `j` of `J` and the window `r`, at the time `v`: the
component `i` at the parameter `q = (s, t)` is taken from the member of `G` at the time
`j / J + (1 / J) * hybridProfile ρ r v i s`. -/
def hybrid (G : ℝ → ι → ℝ × ℝ → M) (ρ : ℕ → ι → ℝ → ℝ) (J j r : ℕ) (v : ℝ) (i : ι)
    (q : ℝ × ℝ) : M :=
  G (j / J + 1 / J * hybridProfile ρ r v i q.1) i q

/-- The hybrid of a window at the time `1` is the hybrid of the next window at the time `0`. -/
theorem hybrid_one (G : ℝ → ι → ℝ × ℝ → M) (ρ : ℕ → ι → ℝ → ℝ) (J j r : ℕ) :
    hybrid G ρ J j r 1 = hybrid G ρ J j (r + 1) 0 := by
  funext i q
  simp only [hybrid, hybridProfile_one]

/-- If the first `R` functions add up to `1`, the hybrid of the `R`-th window of a step at the
time `0` is the hybrid of the first window of the next step at the time `0`. -/
theorem hybrid_last (G : ℝ → ι → ℝ × ℝ → M) {ρ : ℕ → ι → ℝ → ℝ} {R : ℕ}
    (hsum : ∀ i s, ∑ r ∈ Finset.range R, ρ r i s = 1) (J j : ℕ) :
    hybrid G ρ J j R 0 = hybrid G ρ J (j + 1) 0 0 := by
  funext i q
  simp only [hybrid, hybridProfile_eq_one (hsum i q.1), hybridProfile_zero_zero, mul_one,
    mul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_div]

/-- The hybrids in a row: the `k`-th family is the hybrid of the step `k / R` and the window
`k % R`. -/
def hybridChain (G : ℝ → ι → ℝ × ℝ → M) (ρ : ℕ → ι → ℝ → ℝ) (J R k : ℕ) :
    ℝ → ι → ℝ × ℝ → M :=
  hybrid G ρ J (k / R) (k % R)

/-- The row of hybrids begins at the beginning of the family. -/
theorem hybridChain_zero_zero (G : ℝ → ι → ℝ × ℝ → M) (ρ : ℕ → ι → ℝ → ℝ) (J R : ℕ) :
    hybridChain G ρ J R 0 0 = G 0 := by
  funext i q
  simp [hybridChain, hybrid, hybridProfile_zero_zero]

/-- The row of hybrids of `J` steps of `R` windows ends at the end of the family. -/
theorem hybridChain_mul_zero (G : ℝ → ι → ℝ × ℝ → M) (ρ : ℕ → ι → ℝ → ℝ) {J R : ℕ}
    (hJ : J ≠ 0) (hR : 0 < R) : hybridChain G ρ J R (J * R) 0 = G 1 := by
  funext i q
  have hJ' : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hJ
  simp [hybridChain, hybrid, Nat.mul_div_cancel J hR, hybridProfile_zero_zero, div_self hJ']

/-- In the row of hybrids the end of each family is the beginning of the next, if the first `R`
functions add up to `1`. -/
theorem hybridChain_one (G : ℝ → ι → ℝ × ℝ → M) {ρ : ℕ → ι → ℝ → ℝ} {R : ℕ} (hR : 0 < R)
    (hsum : ∀ i s, ∑ r ∈ Finset.range R, ρ r i s = 1) (J k : ℕ) :
    hybridChain G ρ J R k 1 = hybridChain G ρ J R (k + 1) 0 := by
  have hmod := Nat.mod_add_div k R
  have hlt := Nat.mod_lt k hR
  rcases Nat.lt_or_ge (k % R + 1) R with h | h
  · have h1 : (k + 1) / R = k / R ∧ (k + 1) % R = k % R + 1 :=
      (Nat.div_mod_unique hR).2 ⟨by omega, h⟩
    unfold hybridChain
    rw [h1.1, h1.2]
    exact hybrid_one G ρ J _ _
  · have h' : k % R + 1 = R := le_antisymm hlt h
    have h1 : (k + 1) / R = k / R + 1 ∧ (k + 1) % R = 0 := by
      refine (Nat.div_mod_unique hR).2 ⟨?_, hR⟩
      rw [Nat.mul_add, mul_one]
      omega
    unfold hybridChain
    rw [h1.1, h1.2, hybrid_one, h', hybrid_last G hsum]

end Hybrid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ}

/-! ### The windows of the parameters -/

/-- **The windows of the closed cores.**  For `n` closed cores and `δ > 0` there are finitely
many nonnegative smooth functions `ρ r i` of period `1` of the parameters of the cores, adding
up to `1`, each of which lives on one window: it vanishes off the parameters of one core at
distance less than `δ` from the integer translates of one parameter. -/
theorem exists_partition_closed (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (ρ : ℕ → Fin n → ℝ → ℝ),
      (∀ r i, ContDiff ℝ ∞ (ρ r i)) ∧ (∀ r i s, ρ r i (s + 1) = ρ r i s) ∧
      (∀ r i s, 0 ≤ ρ r i s) ∧
      (∀ r < R, ∃ (i₀ : Fin n) (s₀ : ℝ), ∀ i s, ρ r i s ≠ 0 →
        i = i₀ ∧ ∃ z : ℤ, |s - z - s₀| < δ) ∧
      ∀ i s, ∑ r ∈ Finset.range R, ρ r i s = 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨0, fun _ _ _ => 0, fun _ _ => contDiff_const, fun _ _ _ => rfl, fun _ _ _ => le_rfl,
      fun r hr => absurd hr (Nat.not_lt_zero r), fun i => i.elim0⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hGo : ∀ (_ : Fin n) (s₀ : ℝ), IsOpen {s : ℝ | ∃ z : ℤ, |s - z - s₀| < δ} := by
    intro _ s₀
    have h1 : {s : ℝ | ∃ z : ℤ, |s - z - s₀| < δ} = ⋃ z : ℤ, {s : ℝ | |s - z - s₀| < δ} := by
      ext s
      rw [mem_iUnion]
      rfl
    rw [h1]
    exact isOpen_iUnion fun z => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨R, w, ρ, hρ, hρper, hρnn, hρW, hsum⟩ :=
    Fibred.exists_periodic_partition_range (n := n)
      (fun _ s₀ => {s : ℝ | ∃ z : ℤ, |s - z - s₀| < δ}) hGo
      (fun _ s₀ => ⟨0, by simpa using hδ⟩) (fun _ s₀ s => by
        constructor
        · rintro ⟨z, hz⟩
          refine ⟨z - 1, ?_⟩
          have h1 : s - ((z - 1 : ℤ) : ℝ) - s₀ = s + 1 - z - s₀ := by
            push_cast
            ring
          rw [h1]
          exact hz
        · rintro ⟨z, hz⟩
          refine ⟨z + 1, ?_⟩
          have h1 : s + 1 - ((z + 1 : ℤ) : ℝ) - s₀ = s - z - s₀ := by
            push_cast
            ring
          rw [h1]
          exact hz)
  exact ⟨R, ρ, hρ, hρper, hρnn, fun r _ => ⟨(w r).1, (w r).2, hρW r⟩, hsum⟩

/-- **The windows of the arcs.**  For `m` arcs and `δ > 0` there are finitely many nonnegative
smooth functions `ρ r j` of the parameters of the arcs, adding up to `1`, each of which lives on
one window: it vanishes on the other arcs, and at the parameters of `[0, 1]` at distance at
least `δ` from one parameter of `[0, 1]`. -/
theorem exists_partition_arcs (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (ρ : ℕ → Fin m → ℝ → ℝ),
      (∀ r j, ContDiff ℝ ∞ (ρ r j)) ∧ (∀ r j s, 0 ≤ ρ r j s) ∧
      (∀ r < R, ∃ (j₀ : Fin m), ∃ s₀ ∈ Icc (0 : ℝ) 1, ∀ j, (∀ s, ρ r j s ≠ 0 → j = j₀) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ρ r j s ≠ 0 → |s - s₀| < δ) ∧
      ∀ j s, ∑ r ∈ Finset.range R, ρ r j s = 1 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨0, fun _ _ _ => 0, fun _ _ => contDiff_const, fun _ _ _ => le_rfl,
      fun r hr => absurd hr (Nat.not_lt_zero r), fun j => j.elim0⟩
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨R, w, ρ, hw, hρ, hρnn, hρj, hρG, hsum⟩ :=
    exists_partition_Icc_range (m := m) (fun _ s₀ => {s : ℝ | |s - s₀| < δ})
      (fun _ s₀ _ => isOpen_lt (by fun_prop) continuous_const)
      (fun _ s₀ _ => by simpa using hδ)
  exact ⟨R, ρ, hρ, hρnn, fun r _ => ⟨(w r).1, (w r).2, hw r, fun j => ⟨hρj r j, hρG r j⟩⟩, hsum⟩

/-- **The windows of the cores of a tangle.**  For `n` closed cores, `m` arcs and `δ > 0` there
are finitely many nonnegative smooth functions `ρ r k` of the parameters of the cores, of period
`1` on the closed cores, adding up to `1`, each of which lives on one window `(k₀, s₀)`: it
vanishes on the other components, and at the parameters of `k₀` (those of `[0, 1]` for an arc)
at distance at least `δ` from `s₀`, up to the period for a closed core. -/
theorem exists_partition_window (n m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (ρ : ℕ → Fin n ⊕ Fin m → ℝ → ℝ),
      (∀ r k, ContDiff ℝ ∞ (ρ r k)) ∧
      (∀ r (i : Fin n) s, ρ r (Sum.inl i) (s + 1) = ρ r (Sum.inl i) s) ∧
      (∀ r k s, 0 ≤ ρ r k s) ∧
      (∀ r < R, ∃ k₀, ∃ s₀ ∈ coreDom (n := n) (m := m) k₀, (∀ k s, ρ r k s ≠ 0 → k = k₀) ∧
        (∀ (i : Fin n) s, ρ r (Sum.inl i) s ≠ 0 → ∃ z : ℤ, |s - z - s₀| < δ) ∧
        ∀ (j : Fin m), ∀ s ∈ Icc (0 : ℝ) 1, ρ r (Sum.inr j) s ≠ 0 → |s - s₀| < δ) ∧
      ∀ k s, ∑ r ∈ Finset.range R, ρ r k s = 1 := by
  obtain ⟨Rc, ρc, hρc, hρcper, hρcnn, hwinc, hsumc⟩ := exists_partition_closed n hδ
  obtain ⟨Ra, ρa, hρa, hρann, hwina, hsuma⟩ := exists_partition_arcs m hδ
  refine ⟨Rc + Ra, fun r => Sum.elim (fun i s => if r < Rc then ρc r i s else 0)
    (fun j s => if r < Rc then 0 else ρa (r - Rc) j s), fun r k => ?_, fun r i s => ?_,
    fun r k s => ?_, fun r hr => ?_, fun k s => ?_⟩
  · rcases k with i | j <;> by_cases h : r < Rc
    · simp only [Sum.elim_inl, if_pos h]
      exact hρc r i
    · simp only [Sum.elim_inl, if_neg h]
      exact contDiff_const
    · simp only [Sum.elim_inr, if_pos h]
      exact contDiff_const
    · simp only [Sum.elim_inr, if_neg h]
      exact hρa _ j
  · by_cases h : r < Rc
    · simp only [Sum.elim_inl, if_pos h]
      exact hρcper r i s
    · simp only [Sum.elim_inl, if_neg h]
  · rcases k with i | j <;> by_cases h : r < Rc
    · simp only [Sum.elim_inl, if_pos h]
      exact hρcnn r i s
    · simp only [Sum.elim_inl, if_neg h, le_refl]
    · simp only [Sum.elim_inr, if_pos h, le_refl]
    · simp only [Sum.elim_inr, if_neg h]
      exact hρann _ j s
  · by_cases h : r < Rc
    · obtain ⟨i₀, s₀, hwin⟩ := hwinc r h
      refine ⟨Sum.inl i₀, s₀, mem_univ s₀, ?_, fun i s h0 => ?_, fun j s _ h0 => ?_⟩
      · rintro (i | j) s h0
        · simp only [Sum.elim_inl, if_pos h] at h0
          rw [(hwin i s h0).1]
        · simp only [Sum.elim_inr, if_pos h] at h0
          exact absurd rfl h0
      · simp only [Sum.elim_inl, if_pos h] at h0
        exact (hwin i s h0).2
      · simp only [Sum.elim_inr, if_pos h] at h0
        exact absurd rfl h0
    · obtain ⟨j₀, s₀, hs₀, hwin⟩ := hwina (r - Rc) (by omega)
      refine ⟨Sum.inr j₀, s₀, hs₀, ?_, fun i s h0 => ?_, fun j s hs h0 => ?_⟩
      · rintro (i | j) s h0
        · simp only [Sum.elim_inl, if_neg h] at h0
          exact absurd rfl h0
        · simp only [Sum.elim_inr, if_neg h] at h0
          rw [(hwin j).1 s h0]
      · simp only [Sum.elim_inl, if_neg h] at h0
        exact absurd rfl h0
      · simp only [Sum.elim_inr, if_neg h] at h0
        exact (hwin j).2 s hs h0
  · rw [Finset.sum_range_add]
    rcases k with i | j
    · have h1 : ∑ r ∈ Finset.range Rc, (if r < Rc then ρc r i s else 0) = 1 := by
        rw [← hsumc i s]
        exact Finset.sum_congr rfl fun r hr => if_pos (Finset.mem_range.1 hr)
      have h2 : ∑ x ∈ Finset.range Ra, (if Rc + x < Rc then ρc (Rc + x) i s else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => if_neg (by omega)
      simp only [Sum.elim_inl]
      rw [h1, h2, add_zero]
    · have h1 : ∑ r ∈ Finset.range Rc, (if r < Rc then 0 else ρa (r - Rc) j s) = 0 :=
        Finset.sum_eq_zero fun r hr => if_pos (Finset.mem_range.1 hr)
      have h2 : ∑ x ∈ Finset.range Ra, (if Rc + x < Rc then 0 else ρa (Rc + x - Rc) j s) = 1 := by
        rw [← hsuma j s]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [if_neg (by omega), Nat.add_sub_cancel_left]
      simp only [Sum.elim_inr]
      rw [h1, h2, zero_add]

/-! ### Hybrids of a family of germs of tangles -/

/-- **Hybrids form a family.**  Let `(C u, A u)` be a family of germs of tangles and let the
profiles `σc v i` and `σa v j` depend smoothly on the time `v` and the parameter.  If for every
`v` in `[0, 1]` the hybrid, in which the time of the family is `a + w * σc v i s` resp.
`a + w * σa v j s` at the parameter `s` of the core, is a germ of a tangle, then the hybrids
form a family of germs of tangles. -/
theorem IsTangleGermFamily.of_slice {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGermFamily I X C A)
    {σc : ℝ → Fin n → ℝ → ℝ} {σa : ℝ → Fin m → ℝ → ℝ}
    (hσc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => σc q.1 i q.2)
    (hσa : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => σa q.1 j q.2) (a w : ℝ)
    (hgerm : ∀ v ∈ Icc (0 : ℝ) 1, IsTangleGerm I X (fun i q => C (a + w * σc v i q.1) i q)
      (fun j q => A (a + w * σa v j q.1) j q)) :
    IsTangleGermFamily I X (fun v i q => C (a + w * σc v i q.1) i q)
      (fun v j q => A (a + w * σa v j q.1) j q) := by
  refine ⟨fun i => ?_, fun j => ?_, hgerm⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (a + w * σc q.1 i q.2.1, q.2) :=
      (contDiff_const.add (contDiff_const.mul ((hσc i).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))).prodMk contDiff_snd
    exact (h.1 i).comp h1.contMDiff
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (a + w * σa q.1 j q.2.1, q.2) :=
      (contDiff_const.add (contDiff_const.mul ((hσa j).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))).prodMk contDiff_snd
    exact (h.2.1 j).comp h1.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩

/-! ### The fragmentation -/

/-- **Fragmentation of a family of germs of tangles.**  Let `P` be a property of subsets of the
surface `S`, and let `(C u, A u)` be a family of germs of tangles in `S × ℝ` such that, for some
`δ > 0`, the shadows in `S` of the core points at the times and the parameters within `δ` of any
given time and parameter of a core lie in one set with the property `P`.  Then the family is cut
into finitely many families `(K k, L k)`, `k < N`, of germs of tangles, the end of each being
the beginning of the next, the first beginning at `(C 0, A 0)` and the last ending at
`(C 1, A 1) = (K N 0, L N 0)`, each of which moves only over a set `D` with the property `P`:
every parameter of a core has its transversal stationary in the family, or its core point stays
over `D`. -/
theorem IsTangleGermFamily.exists_chain_isLocalTangleFamilyOn [T2Space S] [IsManifold I ∞ S]
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) (P : Set S → Prop)
    (hP : ∃ δ : ℝ, 0 < δ ∧ ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ (k : Fin n ⊕ Fin m),
      ∀ s₀ ∈ coreDom (n := n) (m := m) k, ∃ D : Set S, P D ∧
        ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → ∀ s ∈ coreDom (n := n) (m := m) k, |s - s₀| ≤ δ →
          (core (C u) (A u) k s).1 ∈ D) :
    ∃ (N : ℕ) (K : ℕ → ℝ → Fin n → ℝ × ℝ → S × ℝ) (L : ℕ → ℝ → Fin m → ℝ × ℝ → S × ℝ),
      K 0 0 = C 0 ∧ L 0 0 = A 0 ∧ K N 0 = C 1 ∧ L N 0 = A 1 ∧
      ∀ k < N, K k 1 = K (k + 1) 0 ∧ L k 1 = L (k + 1) 0 ∧ IsTangleGermFamily I X (K k) (L k) ∧
        ∃ D : Set S, P D ∧ IsLocalTangleFamilyOn D (K k) (L k) := by
  classical
  -- without components there is nothing to move
  rcases isEmpty_or_nonempty (Fin n ⊕ Fin m) with hemp | ⟨⟨k₁⟩⟩
  · exact ⟨0, fun _ u => C u, fun _ u => A u, rfl, rfl,
      funext fun i => (hemp.false (Sum.inl i)).elim,
      funext fun j => (hemp.false (Sum.inr j)).elim, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  -- the windows and their partition of unity
  obtain ⟨δ, hδ, hchart⟩ := hP
  obtain ⟨R, ρ, hρ, hρper, hρnn, hwin, hsum⟩ := exists_partition_window n m hδ
  have hRpos : 0 < R := by
    by_contra hR
    have h1 := hsum k₁ 0
    rw [Nat.eq_zero_of_not_pos hR, Finset.sum_range_zero] at h1
    exact zero_ne_one h1
  have hσ01 : ∀ r, r < R → ∀ v ∈ Icc (0 : ℝ) 1, ∀ k s,
      hybridProfile ρ r v k s ∈ Icc (0 : ℝ) 1 := fun r hr v hv k s =>
    hybridProfile_mem_Icc (fun r' => hρnn r' k s) (hsum k s) hr hv
  -- the hybrids are germs of tangles when the step of the time is small
  have hslice : ∀ r : Fin R, ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ a w v : ℝ, 0 ≤ a → 0 ≤ w → w ≤ w₀ →
      a + w ≤ 1 → v ∈ Icc (0 : ℝ) 1 →
      IsTangleGerm I X (fun i q => C (a + w * hybridProfile ρ r v (Sum.inl i) q.1) i q)
        (fun j q => A (a + w * hybridProfile ρ r v (Sum.inr j) q.1) j q) := fun r =>
    h.exists_pos_forall_isTangleGerm_slice
      (σ := fun v i s => hybridProfile ρ r v (Sum.inl i) s)
      (ρ := fun v j s => hybridProfile ρ r v (Sum.inr j) s)
      (fun i => contDiff_hybridProfile (fun r' => hρ r' _) r)
      (fun v i s => hybridProfile_add_one (fun r' s' => hρper r' i s') r v s)
      (fun v hv i s => hσ01 r r.2 v hv _ s)
      (fun j => contDiff_hybridProfile (fun r' => hρ r' _) r)
      (fun v hv j s _ => hσ01 r r.2 v hv _ s)
  choose w₀ hw₀ hsl using hslice
  obtain ⟨w₁, hw₁, hw₁le⟩ := Finite.exists_pos_forall_le hw₀
  obtain ⟨J', hJ'⟩ := exists_nat_one_div_lt (lt_min hδ hw₁)
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = J' + 1 := ⟨_, rfl⟩
  have hJpos : (0 : ℝ) < J := by
    rw [hJ]
    positivity
  have hJlt : 1 / (J : ℝ) < min δ w₁ := by
    rw [hJ]
    push_cast
    exact hJ'
  have hJδ : 1 / (J : ℝ) ≤ δ := (hJlt.trans_le (min_le_left _ _)).le
  have hJw : 1 / (J : ℝ) ≤ w₁ := (hJlt.trans_le (min_le_right _ _)).le
  have hJ0 : (0 : ℝ) ≤ 1 / (J : ℝ) := (one_div_pos.2 hJpos).le
  refine ⟨J * R, hybridChain C (fun r i => ρ r (Sum.inl i)) J R,
    hybridChain A (fun r j => ρ r (Sum.inr j)) J R, hybridChain_zero_zero _ _ _ _,
    hybridChain_zero_zero _ _ _ _, hybridChain_mul_zero _ _ (by omega) hRpos,
    hybridChain_mul_zero _ _ (by omega) hRpos, fun k hk =>
      ⟨hybridChain_one _ hRpos (fun i s => hsum _ s) J k,
        hybridChain_one _ hRpos (fun j s => hsum _ s) J k, ?_, ?_⟩⟩
  · -- the hybrids of the step `k / R` and the window `k % R` form a family of germs
    have hj : k / R < J := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)
    have hr : k % R < R := Nat.mod_lt k hRpos
    have ha0 : (0 : ℝ) ≤ (k / R : ℕ) / J := div_nonneg (Nat.cast_nonneg _) hJpos.le
    have ha1 : ((k / R : ℕ) : ℝ) / J + 1 / J ≤ 1 := by
      rw [← add_div, div_le_one hJpos]
      exact_mod_cast hj
    exact h.of_slice (σc := fun v i s => hybridProfile ρ (k % R) v (Sum.inl i) s)
      (σa := fun v j s => hybridProfile ρ (k % R) v (Sum.inr j) s)
      (fun i => contDiff_hybridProfile (fun r' => hρ r' _) _)
      (fun j => contDiff_hybridProfile (fun r' => hρ r' _) _) _ _
      fun v hv => hsl ⟨k % R, hr⟩ _ _ v ha0 hJ0 (hJw.trans (hw₁le _)) ha1 hv
  · -- they move only over the set of the window
    have hj : k / R < J := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)
    have hr : k % R < R := Nat.mod_lt k hRpos
    have ha0 : (0 : ℝ) ≤ (k / R : ℕ) / J := div_nonneg (Nat.cast_nonneg _) hJpos.le
    have ha1 : ((k / R : ℕ) : ℝ) / J + 1 / J ≤ 1 := by
      rw [← add_div, div_le_one hJpos]
      exact_mod_cast hj
    have htime : ∀ x ∈ Icc (0 : ℝ) 1, ((k / R : ℕ) : ℝ) / J + 1 / J * x ∈ Icc (0 : ℝ) 1 ∧
        |((k / R : ℕ) : ℝ) / J + 1 / J * x - (k / R : ℕ) / J| ≤ δ := by
      intro x hx
      have h1 : 0 ≤ 1 / (J : ℝ) * x := mul_nonneg hJ0 hx.1
      have h2 : 1 / (J : ℝ) * x ≤ 1 / J := mul_le_of_le_one_right hJ0 hx.2
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨k₀, s₀, hs₀, hρk, hρc, hρa⟩ := hwin (k % R) hr
    obtain ⟨D, hD, hcore⟩ := hchart ((k / R : ℕ) / J)
      ⟨ha0, (le_add_of_nonneg_right hJ0).trans ha1⟩ k₀ s₀ hs₀
    have hloc : IsLocalTangleFamilyOn D (hybridChain C (fun r i => ρ r (Sum.inl i)) J R k)
        (hybridChain A (fun r j => ρ r (Sum.inr j)) J R k) := by
      intro k' s hs
      by_cases h0 : ρ (k % R) k' s = 0
      · left
        intro u hu t
        rcases k' with i | j
        · show C (_ + 1 / J * hybridProfile ρ (k % R) u (Sum.inl i) s) i (s, t) =
            C (_ + 1 / J * hybridProfile ρ (k % R) 0 (Sum.inl i) s) i (s, t)
          rw [hybridProfile_of_eq_zero h0 u]
        · show A (_ + 1 / J * hybridProfile ρ (k % R) u (Sum.inr j) s) j (s, t) =
            A (_ + 1 / J * hybridProfile ρ (k % R) 0 (Sum.inr j) s) j (s, t)
          rw [hybridProfile_of_eq_zero h0 u]
      · right
        intro u hu
        obtain rfl := hρk k' s h0
        obtain ⟨hτ01, hτδ⟩ := htime _ (hσ01 _ hr u hu k' s)
        rcases k' with i | j
        · obtain ⟨z, hz⟩ := hρc i s h0
          have hper := apply_add_int_of_periodic ((h.2.2 _ hτ01).closed.2.1 i) z (s - z) 0
          rw [sub_add_cancel] at hper
          have hmem := hcore _ hτ01 hτδ (s - z) (mem_univ _) hz.le
          rw [core_inl, ← hper] at hmem
          exact hmem
        · exact hcore _ hτ01 hτδ s hs (hρa j s hs h0).le
    exact ⟨D, hD, hloc⟩

/-- **Fragmentation of a family of germs of tangles along charts.**  Let `W` be a wall curve of
the oriented surface `S` and let every point of the end locus `X` have arbitrarily small
half-charts.  A family `(C u, A u)` of germs of tangles in `S × ℝ` is cut into finitely many
families `(K k, L k)`, `k < N`, of germs of tangles, the end of each being the beginning of the
next, the first beginning at `(C 0, A 0)` and the last ending at `(C 1, A 1) = (K N 0, L N 0)`,
each of which moves only in one chart: every parameter of a core has its transversal stationary
in the family, or its core point stays over the closed unit disc of a fibre chart off the wall,
or of a wall chart, or over the closed unit half-disc of a half-chart off the wall. -/
theorem exists_chain_isLocalTangleFamily [T2Space S] [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    (hXc : ∀ x ∈ X, ∀ U ∈ 𝓝 x, ∃ ε : ℝ × ℝ → S, IsHalfChart I ε ∧ ε (0, 0) = x ∧
      ε '' halfPlane ⊆ U)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) :
    ∃ (N : ℕ) (K : ℕ → ℝ → Fin n → ℝ × ℝ → S × ℝ) (L : ℕ → ℝ → Fin m → ℝ × ℝ → S × ℝ),
      K 0 0 = C 0 ∧ L 0 0 = A 0 ∧ K N 0 = C 1 ∧ L N 0 = A 1 ∧
      ∀ k < N, K k 1 = K (k + 1) 0 ∧ L k 1 = L (k + 1) 0 ∧ IsTangleGermFamily I X (K k) (L k) ∧
        ((∃ e ψ, Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ ∧
            (∀ q, (ψ q).2 = q 2) ∧ Disjoint e.source W ∧ IsLocalTangleFamily e (K k) (L k)) ∨
          (∃ e ψ, IsWallChart o W e ψ ∧ IsLocalTangleFamily e (K k) (L k)) ∨
          ∃ ε : ℝ × ℝ → S, IsHalfChart I ε ∧ Disjoint (ε '' halfPlane) W ∧
            IsLocalTangleFamilyOn (ε '' (halfPlane ∩ Metric.closedBall 0 1)) (K k) (L k)) := by
  obtain ⟨N, K, L, hK0, hL0, hKN, hLN, hstep⟩ := h.exists_chain_isLocalTangleFamilyOn _
    (h.exists_pos_forall_exists_chart hE o hW hXc)
  refine ⟨N, K, L, hK0, hL0, hKN, hLN, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3, D, hD, hloc⟩ := hstep k hk
  refine ⟨h1, h2, h3, ?_⟩
  rcases hD with ⟨e, ψ, he, hh, hdisj, rfl⟩ | ⟨e, ψ, he, rfl⟩ | ⟨ε, hε, hdisj, rfl⟩
  · exact Or.inl ⟨e, ψ, he, hh, hdisj, hloc⟩
  · exact Or.inr (Or.inl ⟨e, ψ, he, hloc⟩)
  · exact Or.inr (Or.inr ⟨ε, hε, hdisj, hloc⟩)

end Skein.KRel
