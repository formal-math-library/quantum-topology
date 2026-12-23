/-
Continuous selections among affine functions as maxima of minima.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

/-!
# The lattice representation of piecewise-linear functions

A continuous function on a convex set that takes at every point the value of one of finitely many
affine functions is a maximum of minima of these functions.

## Main definitions

* `PiecewiseLinear.maxMin c v`: the greatest of the least entries of `v` over sets of indices; the
  numbers `c` choose these sets.

## Main results

* `PiecewiseLinear.exists_maxMin_eq`: the representation.
-/

open Set Filter Topology

namespace PiecewiseLinear

section Real

variable {ι : Type*} [Finite ι] {φ : ℝ → ℝ} {p q : ι → ℝ}

/-- Where a selection among affine functions leaves the value zero upwards, one of them ascends. -/
theorem exists_le_le_of_pos (hφ : ContinuousOn φ (Icc 0 1)) (h0 : φ 0 = 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, φ t = (1 - t) * p i + t * q i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hpos : 0 < φ t) : ∃ i, p i ≤ 0 ∧ 0 ≤ q i := by
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
  obtain ⟨s, ⟨hs, hs0⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    ((hφ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ))))
    inter_subset_left).exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, h0.le⟩
  have hst : s < t := hs.2.lt_of_ne (by rintro rfl; exact hpos.not_ge hs0)
  have hgt : ∀ᶠ u in 𝓝[>] s, u ∈ Ioc s t := Ioc_mem_nhdsGT hst
  have hgt' : ∀ᶠ u in 𝓝[>] s, 0 < φ u := hgt.mono fun u hu => not_le.1 fun h =>
    hu.1.not_ge (hmax ⟨⟨hs.1.trans hu.1.le, hu.2⟩, h⟩)
  have hc : Tendsto φ (𝓝[>] s) (𝓝 (φ s)) := (hφ s (hsub hs)).mono_left
    (nhdsWithin_le_iff.2 (hgt.mono fun u hu => hsub ⟨hs.1.trans hu.1.le, hu.2⟩))
  obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ u in 𝓝[>] s, φ u = (1 - u) * p i + u * q i := by
    by_contra! H
    obtain ⟨u, hu, hu'⟩ := ((eventually_all.2 H).and hgt).exists
    obtain ⟨i, hi⟩ := h u (hsub ⟨hs.1.trans hu'.1.le, hu'.2⟩)
    exact hu i hi
  have hsi : (1 - s) * p i + s * q i = φ s := by
    by_contra H
    have hd : Tendsto (fun u => (1 - u) * p i + u * q i) (𝓝[>] s) (𝓝 ((1 - s) * p i + s * q i)) :=
      (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
    exact hi (((hc.sub hd).eventually_ne (sub_ne_zero.2 (Ne.symm H))).mono fun _ => sub_ne_zero.1)
  obtain ⟨u, hu, hu', hu0⟩ := (hi.and_eventually (hgt.and hgt')).exists
  have hs0' : φ s = 0 := le_antisymm hs0 (ge_of_tendsto hc (hgt'.mono fun _ => le_of_lt))
  rw [hs0'] at hsi
  rw [hu] at hu0
  have hpq : p i < q i := by
    have : 0 < (u - s) * (q i - p i) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right this (sub_pos.2 hu'.1).le)
  have hs1 : s < 1 := hst.trans_le ht.2
  exact ⟨i, by nlinarith [hs.1], by nlinarith [hs.1]⟩

/-- One of the affine functions lies below the selection at the beginning and above it at the
end. -/
theorem exists_le_apply_zero (hφ : ContinuousOn φ (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, φ t = (1 - t) * p i + t * q i) :
    ∃ i, p i ≤ φ 0 ∧ φ 1 ≤ q i := by
  let ψ : ℝ → ℝ := fun t => φ t - ((1 - t) * φ 0 + t * φ 1)
  have hψ : ContinuousOn ψ (Icc 0 1) := hφ.sub (by fun_prop)
  have h' : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, ψ t = (1 - t) * (p i - φ 0) + t * (q i - φ 1) := fun t ht =>
    (h t ht).imp fun i hi => by simp only [ψ, hi]; ring
  by_cases hpos : ∃ t ∈ Icc (0 : ℝ) 1, 0 < ψ t
  · obtain ⟨t, ht, hpos⟩ := hpos
    obtain ⟨i, hi⟩ := exists_le_le_of_pos hψ (by simp [ψ]) h' ht hpos
    exact ⟨i, sub_nonpos.1 hi.1, sub_nonneg.1 hi.2⟩
  by_cases hneg : ∃ t ∈ Icc (0 : ℝ) 1, ψ t < 0
  · obtain ⟨t, ht, hneg⟩ := hneg
    have hr : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    obtain ⟨i, hi⟩ := exists_le_le_of_pos (φ := fun t => -ψ (1 - t)) (p := fun i => φ 1 - q i)
      (q := fun i => φ 0 - p i) (hψ.comp (by fun_prop) hr).neg (by simp [ψ])
      (fun t ht => (h' _ (hr ht)).imp fun i hi => by simp only [hi]; ring) (hr ht) (by simpa)
    exact ⟨i, sub_nonneg.1 hi.2, sub_nonpos.1 hi.1⟩
  · push Not at hpos hneg
    have : Infinite (Icc (0 : ℝ) 1) := (Icc_infinite zero_lt_one).to_subtype
    choose i hi using fun t : Icc (0 : ℝ) 1 => h' t t.2
    obtain ⟨s, t, hst, hit⟩ := Finite.exists_ne_map_eq_of_infinite i
    have hs := (hi s).symm.trans (le_antisymm (hpos s s.2) (hneg s s.2))
    have ht := (hi t).symm.trans (le_antisymm (hpos t t.2) (hneg t t.2))
    rw [← hit] at ht
    have hst' : (s : ℝ) - t ≠ 0 := sub_ne_zero.2 (Subtype.coe_injective.ne hst)
    have hpq : q (i s) - φ 1 = p (i s) - φ 0 := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hst')
      linear_combination hs - ht
    rw [hpq] at hs
    have h0 : p (i s) - φ 0 = 0 := by linear_combination hs
    exact ⟨i s, (sub_eq_zero.1 h0).le, (sub_eq_zero.1 (hpq.trans h0)).ge⟩

end Real

variable {ι : Type*} [Fintype ι] {c : Finset ι → ℝ} {v : ι → ℝ} {t : ℝ}

/-- The greatest of the values that belong to the sets `s` of indices: the least among `c s` and the
entries of `v` with index in `s`. -/
def maxMin (c : Finset ι → ℝ) (v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s : Finset ι => s.fold min (c s) v

theorem le_maxMin_iff : t ≤ maxMin c v ↔ ∃ s, t ≤ c s ∧ ∀ i ∈ s, t ≤ v i := by
  simp [maxMin, Finset.le_sup'_iff, Finset.le_fold_min]

theorem maxMin_le_iff : maxMin c v ≤ t ↔ ∀ s, c s ≤ t ∨ ∃ i ∈ s, v i ≤ t := by
  simp [maxMin, Finset.fold_min_le]

theorem continuous_maxMin : Continuous fun z : (Finset ι → ℝ) × (ι → ℝ) => maxMin z.1 z.2 := by
  classical
  have h (s : Finset ι) {b : (Finset ι → ℝ) × (ι → ℝ) → ℝ} (hb : Continuous b) :
      Continuous fun z => s.fold min (b z) z.2 := by
    induction s using Finset.induction_on with
    | empty => exact hb
    | insert i s hi ih =>
      simp only [Finset.fold_insert hi]
      exact (by fun_prop : Continuous fun z : (Finset ι → ℝ) × (ι → ℝ) => z.2 i).min ih
  exact .finset_sup'_apply _ fun s _ => h s (b := fun z => z.1 s) (by fun_prop)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- **The lattice representation.**  A continuous function on a convex set that takes at every point
the value of one of finitely many affine functions is a maximum of minima of these. -/
theorem exists_maxMin_eq {C : Set E} (hC : Convex ℝ C) {f : E → ℝ} (hf : ContinuousOn f C)
    (a : ι → E →ᵃ[ℝ] ℝ) (h : ∀ x ∈ C, ∃ i, f x = a i x) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ x ∈ C, ∀ i, |a i x| ≤ M) :
    ∃ c : Finset ι → ℝ, (∀ s, |c s| ≤ M) ∧ ∀ x ∈ C, f x = maxMin c fun i => a i x := by
  classical
  let S (y : E) : Finset ι := {i | f y ≤ a i y}
  refine ⟨fun s => if ∃ y ∈ C, s = S y then M else -M, fun s => ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs
    · exact (abs_of_nonneg hM).le
    · rw [abs_neg, abs_of_nonneg hM]
  obtain ⟨i, hi⟩ := h x hx
  have hfx := abs_le.1 (hi ▸ ha x hx i)
  refine le_antisymm (le_maxMin_iff.2 ⟨S x, ?_, fun i hi => by simpa [S] using hi⟩)
    (maxMin_le_iff.2 fun s => ?_)
  · rw [if_pos ⟨x, hx, rfl⟩]
    exact hfx.2
  split_ifs with hs
  · obtain ⟨y, hy, rfl⟩ := hs
    have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap x y t ∈ C :=
      hC.lineMap_mem hx hy ht
    obtain ⟨i, hi⟩ := exists_le_apply_zero (φ := fun t => f (AffineMap.lineMap x y t))
      (p := fun i => a i x) (q := fun i => a i y)
      (hf.comp AffineMap.lineMap_continuous.continuousOn hl) fun t ht =>
        (h _ (hl t ht)).imp fun i hi => by
          rw [hi, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
          rfl
    simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hi
    exact .inr ⟨i, by simpa [S] using hi.2, hi.1⟩
  · exact .inl hfx.1

end PiecewiseLinear
