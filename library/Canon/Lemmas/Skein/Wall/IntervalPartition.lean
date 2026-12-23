/-
Partitions of unity on the parameters of arcs.
-/
import Canon.Lemmas.Skein.Fibred.PeriodicPartition

/-!
# Partitions of unity on the parameters of arcs

The parameters of a system of `m` arcs are the pairs `(j, s)` of an index `j : Fin m` and a real
number `s` in `[0, 1]`.  Given, around every parameter `(j, s₀)`, an open set of reals, this file
provides finitely many nonnegative smooth functions on the line, each of which lives on one arc
and, on `[0, 1]`, vanishes outside one of the given sets, and which add up to `1` at every real
number.  It is the counterpart for arcs of `Skein.Fibred.exists_periodic_partition_range`.

## Main results

* `Skein.KRel.exists_enum_finset`: a finite set written in a row.
* `Skein.KRel.exists_bump_of_isOpen`: a smooth bump around a point of an open set of reals.
* `Skein.KRel.exists_partition_Icc_range`: the partition of unity.
-/

open Set Topology
open scoped ContDiff

namespace Skein.KRel

/-- A finite set written in a row: a sequence whose first `R` terms run through the set, each
element once, so that sums over the set are sums over the first `R` terms; the other terms are
a given element. -/
theorem exists_enum_finset {κ : Type*} (K : Finset κ) (d : κ) :
    ∃ (R : ℕ) (en : ℕ → κ), (∀ r, en r ∈ K ∨ en r = d) ∧
      ∀ f : κ → ℝ, ∑ r ∈ Finset.range R, f (en r) = ∑ k ∈ K, f k := by
  classical
  refine ⟨K.card, fun r => if h : r < K.card then (K.equivFin.symm ⟨r, h⟩ : κ) else d,
    fun r => ?_, fun f => ?_⟩
  · by_cases h : r < K.card
    · left
      simp only [dif_pos h]
      exact (K.equivFin.symm ⟨r, h⟩).2
    · right
      simp only [dif_neg h]
  · rw [Finset.sum_range fun r => f (if h : r < K.card then (K.equivFin.symm ⟨r, h⟩ : κ) else d)]
    have h1 : ∀ r : Fin K.card,
        f (if h : (r : ℕ) < K.card then (K.equivFin.symm ⟨r, h⟩ : κ) else d) =
          f (K.equivFin.symm r) := fun r => by rw [dif_pos r.2]
    rw [Finset.sum_congr rfl fun r _ => h1 r, Equiv.sum_comp K.equivFin.symm fun k : K => f k,
      Finset.sum_coe_sort K f]

/-- **A bump on the line.**  Around a point `s₀` of an open set `G` of real numbers there is a
smooth function `μ ≥ 0` which is `1` near `s₀` and vanishes outside `G`. -/
theorem exists_bump_of_isOpen {G : Set ℝ} (hG : IsOpen G) {s₀ : ℝ} (hs₀ : s₀ ∈ G) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ s, 0 ≤ μ s) ∧ (∀ᶠ s in 𝓝 s₀, μ s = 1) ∧
      ∀ s, μ s ≠ 0 → s ∈ G := by
  obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hG s₀ hs₀
  let e : ℝ → ℝ := fun s => (s - s₀) ^ 2
  have he : ContDiff ℝ ∞ e := (contDiff_id.sub contDiff_const).pow 2
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (ε / 2) ^ 2 := ⟨_, rfl⟩
  have hbpos : 0 < b := by
    rw [hb]
    positivity
  refine ⟨fun s => Real.smoothTransition (2 * (b - e s) / b),
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.sub he)).div_const _),
    fun s => Real.smoothTransition.nonneg _, ?_, fun s hs => ?_⟩
  · have hopen : IsOpen {s | e s < b / 2} := isOpen_lt he.continuous continuous_const
    have hmem : e s₀ < b / 2 := by
      have h0 : e s₀ = 0 := by simp [e]
      rw [h0]
      linarith
    filter_upwards [hopen.mem_nhds hmem] with s hs
    have hs' : e s < b / 2 := hs
    exact Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hbpos]
      linarith)
  · by_contra hsG
    have h1 : ε ≤ |s - s₀| := by
      by_contra hlt
      exact hsG (hεG (by
        rw [Metric.mem_ball, Real.dist_eq]
        exact not_le.1 hlt))
    have h2 : b ≤ e s := by
      have h3 : (ε / 2) ^ 2 ≤ |s - s₀| ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [sq_abs] at h3
      rw [hb]
      exact h3
    exact hs (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hbpos.le))

/-- **A partition of unity on the parameters of arcs, in a row.**  For every index `j : Fin m`,
`m ≥ 1`, and every `s₀` in `[0, 1]` let `G j s₀` be an open set of reals which contains `s₀`.
Then there are a number `R`, pairs `w r = (j₀, s₀)` with `s₀` in `[0, 1]` and families `ρ r j` of
nonnegative smooth functions on the line, for `r = 0, 1, …`, such that `ρ r j` vanishes unless
`j = j₀`, on `[0, 1]` it vanishes outside `G j₀ s₀`, and the first `R` functions add up to `1` at
every real number. -/
theorem exists_partition_Icc_range {m : ℕ} [NeZero m] (G : Fin m → ℝ → Set ℝ)
    (hG : ∀ j, ∀ s₀ ∈ Icc (0 : ℝ) 1, IsOpen (G j s₀))
    (hmem : ∀ j, ∀ s₀ ∈ Icc (0 : ℝ) 1, s₀ ∈ G j s₀) :
    ∃ (R : ℕ) (w : ℕ → Fin m × ℝ) (ρ : ℕ → Fin m → ℝ → ℝ),
      (∀ r, (w r).2 ∈ Icc (0 : ℝ) 1) ∧ (∀ r j, ContDiff ℝ ∞ (ρ r j)) ∧ (∀ r j s, 0 ≤ ρ r j s) ∧
      (∀ r j s, ρ r j s ≠ 0 → j = (w r).1) ∧
      (∀ r j, ∀ s ∈ Icc (0 : ℝ) 1, ρ r j s ≠ 0 → s ∈ G (w r).1 (w r).2) ∧
      ∀ j s, ∑ r ∈ Finset.range R, ρ r j s = 1 := by
  classical
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- a bump around each parameter, inside the given set
  have hbump : ∀ (j : Fin m) (s₀ : ℝ), ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ s, 0 ≤ μ s) ∧
      (s₀ ∈ Icc (0 : ℝ) 1 → ∀ᶠ s in 𝓝 s₀, μ s = 1) ∧
      (s₀ ∈ Icc (0 : ℝ) 1 → ∀ s, μ s ≠ 0 → s ∈ G j s₀) := by
    intro j s₀
    by_cases h : s₀ ∈ Icc (0 : ℝ) 1
    · obtain ⟨μ, h1, h2, h3, h4⟩ := exists_bump_of_isOpen (hG j s₀ h) (hmem j s₀ h)
      exact ⟨μ, h1, h2, fun _ => h3, fun _ => h4⟩
    · exact ⟨fun _ => 0, contDiff_const, fun _ => le_rfl, fun h' => absurd h' h,
        fun h' => absurd h' h⟩
  choose μ hμ hμnn hμ1 hμG using hbump
  -- finitely many bumps cover each arc
  have hcov : ∀ j, ∃ T : Finset ℝ, (∀ s₀ ∈ T, s₀ ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ s₀ ∈ T, μ j s₀ s = 1 := by
    intro j
    obtain ⟨T, hT, hTc⟩ := isCompact_Icc.elim_nhds_subcover (s := Icc (0 : ℝ) 1)
      (fun s₀ => {s | μ j s₀ s = 1}) fun s₀ hs₀ => hμ1 j s₀ hs₀
    refine ⟨T, hT, fun s hs => ?_⟩
    obtain ⟨s₀, hs₀, hs'⟩ := mem_iUnion₂.mp (hTc hs)
    exact ⟨s₀, hs₀, hs'⟩
  choose T hTI hT using hcov
  let K : Finset (Fin m × ℝ) := Finset.univ.biUnion fun j => (T j).image fun s₀ => (j, s₀)
  have hK : ∀ k ∈ K, k.2 ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    obtain ⟨j, -, hk'⟩ := Finset.mem_biUnion.1 hk
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.1 hk'
    exact hTI j s₀ hs₀
  -- a function which is positive exactly off `[0, 1]`
  let outer : ℝ → ℝ := fun s => Real.smoothTransition (-s) + Real.smoothTransition (s - 1)
  have houter : ContDiff ℝ ∞ outer :=
    (Real.smoothTransition.contDiff.comp contDiff_neg).add
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have houternn : ∀ s, 0 ≤ outer s := fun s =>
    add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have houter0 : ∀ s ∈ Icc (0 : ℝ) 1, outer s = 0 := by
    intro s hs
    simp only [outer]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [hs.1]),
      Real.smoothTransition.zero_of_nonpos (by linarith [hs.2]), add_zero]
  have houterpos : ∀ s, s ∉ Icc (0 : ℝ) 1 → 0 < outer s := by
    intro s hs
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · exact add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (by linarith))
        (Real.smoothTransition.nonneg _)
    · exact add_pos_of_nonneg_of_pos (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.pos_of_pos (by linarith))
  let Lam : Fin m × ℝ → Fin m → ℝ → ℝ := fun k j s => if j = k.1 then μ k.1 k.2 s else 0
  let D : Fin m → ℝ → ℝ := fun j s => ∑ k ∈ K, Lam k j s + outer s
  have hLam : ∀ k j, ContDiff ℝ ∞ (Lam k j) := by
    intro k j
    by_cases h : j = k.1
    · have h1 : Lam k j = μ k.1 k.2 := funext fun s => if_pos h
      rw [h1]
      exact hμ k.1 k.2
    · have h1 : Lam k j = fun _ => 0 := funext fun s => if_neg h
      rw [h1]
      exact contDiff_const
  have hLamnn : ∀ k j s, 0 ≤ Lam k j s := by
    intro k j s
    simp only [Lam]
    split_ifs
    · exact hμnn k.1 k.2 s
    · exact le_rfl
  have hD : ∀ j, ContDiff ℝ ∞ (D j) := fun j =>
    (ContDiff.sum fun k _ => hLam k j).add houter
  have hDpos : ∀ j s, 0 < D j s := by
    intro j s
    have hnn : 0 ≤ ∑ k ∈ K, Lam k j s := Finset.sum_nonneg fun k _ => hLamnn k j s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨s₀, hs₀, hs1⟩ := hT j s hs
      have hk : (j, s₀) ∈ K :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hs₀⟩
      have h1 : Lam (j, s₀) j s = 1 := by
        simp only [Lam, if_true]
        exact hs1
      have h2 : Lam (j, s₀) j s ≤ ∑ k ∈ K, Lam k j s :=
        Finset.single_le_sum (f := fun k => Lam k j s) (fun k _ => hLamnn k j s) hk
      have h3 := houternn s
      simp only [D]
      linarith
    · have h3 := houterpos s hs
      simp only [D]
      linarith
  have hDne : ∀ j s, D j s ≠ 0 := fun j s => (hDpos j s).ne'
  -- the windows in a row: the bumps, then one window per arc for the part off `[0, 1]`
  obtain ⟨R₀, en, hen, hsum⟩ := exists_enum_finset K ((0 : Fin m), (0 : ℝ))
  have henI : ∀ r, (en r).2 ∈ Icc (0 : ℝ) 1 := by
    intro r
    rcases hen r with h | h
    · exact hK _ h
    · rw [h]
      exact h01
  refine ⟨R₀ + m, fun r => if r < R₀ then en r else (Fin.ofNat m (r - R₀), 0),
    fun r j s => if r < R₀ then Lam (en r) j s / D j s
      else if j = Fin.ofNat m (r - R₀) then outer s / D j s else 0,
    fun r => ?_, fun r j => ?_, fun r j s => ?_, fun r j s hne => ?_, fun r j s hs hne => ?_,
    fun j s => ?_⟩
  · by_cases h : r < R₀
    · simp only [if_pos h]
      exact henI r
    · simp only [if_neg h]
      exact h01
  · by_cases h : r < R₀
    · simp only [if_pos h]
      exact (hLam _ j).div (hD j) (hDne j)
    · simp only [if_neg h]
      by_cases hj : j = Fin.ofNat m (r - R₀)
      · simp only [if_pos hj]
        exact houter.div (hD j) (hDne j)
      · simp only [if_neg hj]
        exact contDiff_const
  · by_cases h : r < R₀
    · simp only [if_pos h]
      exact div_nonneg (hLamnn _ j s) (hDpos j s).le
    · simp only [if_neg h]
      split_ifs
      · exact div_nonneg (houternn s) (hDpos j s).le
      · exact le_rfl
  · by_cases h : r < R₀
    · simp only [if_pos h] at hne ⊢
      by_contra hj
      exact hne (by simp only [Lam, if_neg hj, zero_div])
    · simp only [if_neg h] at hne ⊢
      by_contra hj
      exact hne (by rw [if_neg hj])
  · by_cases h : r < R₀
    · simp only [if_pos h] at hne ⊢
      by_cases hj : j = (en r).1
      · refine hμG (en r).1 (en r).2 (henI r) s fun h0 => hne ?_
        simp only [Lam, if_pos hj, h0, zero_div]
      · exact absurd (by simp only [Lam, if_neg hj, zero_div]) hne
    · simp only [if_neg h] at hne
      refine absurd ?_ hne
      split_ifs
      · rw [houter0 s hs, zero_div]
      · rfl
  · rw [Finset.sum_range_add]
    have h1 : ∀ r ∈ Finset.range R₀,
        (if r < R₀ then Lam (en r) j s / D j s
          else if j = Fin.ofNat m (r - R₀) then outer s / D j s else 0) =
          Lam (en r) j s / D j s := fun r hr => if_pos (Finset.mem_range.1 hr)
    have h2 : ∀ x ∈ Finset.range m,
        (if R₀ + x < R₀ then Lam (en (R₀ + x)) j s / D j s
          else if j = Fin.ofNat m (R₀ + x - R₀) then outer s / D j s else 0) =
          if x = (j : ℕ) then outer s / D j s else 0 := by
      intro x hx
      have hxm : x < m := Finset.mem_range.1 hx
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
      have h3 : j = Fin.ofNat m x ↔ x = (j : ℕ) := by
        rw [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt hxm]
        exact eq_comm
      simp only [h3]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, hsum fun k => Lam k j s / D j s,
      Finset.sum_ite_eq' (Finset.range m) (j : ℕ) fun _ => outer s / D j s,
      if_pos (Finset.mem_range.2 j.2), ← Finset.sum_div, ← add_div]
    exact div_self (hDne j s)

end Skein.KRel
