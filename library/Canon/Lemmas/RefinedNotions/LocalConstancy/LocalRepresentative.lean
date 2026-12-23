/-
Products of translated observables on a section over an open set.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.Complete
import Canon.Lemmas.RefinedNotions.LocalConstancy.JetFamily
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Products of translated observables on a section

Near given translations the pairings of the products of translated observables with a section over
an open set are their values on one array, smooth on the whole space.

## Main definitions

* `BVTheory.truncateJet`: the coefficients up to a degree.

## Main results

* `BVTheory.jetProd_truncateJet`: products up to a degree.
* `BVTheory.exists_representative_jetProd`: the common array.
-/

open scoped Manifold ContDiff Topology Pointwise
open Set

noncomputable section

namespace BVTheory

variable {n k m : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- The coefficients of degree at most `m`. -/
def truncateJet (m : ℕ) (O : Jet E) : Jet E := fun l => if l ≤ m then O l else 0

/-- Below the degree of the cut nothing changes. -/
theorem truncateJet_of_le {l : ℕ} (h : l ≤ m) (O : Jet E) : truncateJet m O l = O l :=
  if_pos h

/-- Products up to a degree depend on the coefficients up to that degree. -/
theorem observableMul_congr {A A' B B' : Jet E} {l : ℕ} (hA : ∀ j ≤ l, A j = A' j)
    (hB : ∀ j ≤ l, B j = B' j) : observableMul A B l = observableMul A' B' l := by
  rw [observableMul_eq_sum, observableMul_eq_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := Finset.mem_antidiagonal.1 hq
  rw [hA _ (by omega), hB _ (by omega)]

/-- Products of several observables up to a degree. -/
theorem jetProd_truncateJet (O : Fin k → Jet E) {l : ℕ} (h : l ≤ m) :
    jetProd (fun j => truncateJet m (O j)) l = jetProd O l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [jetProd_succ, jetProd_succ]
    exact observableMul_congr (fun j hj => truncateJet_of_le (hj.trans h) _)
      fun j hj => ih _ (hj.trans h)

/-- Products of observables are observables. -/
theorem jetProd_mem {U : Set (EuclideanSpace ℝ (Fin n))} {O : Fin k → Jet E} {p : Fin k → ℤ}
    (hO : ∀ j, IsClassicalObservable U (p j) (O j)) :
    IsClassicalObservable U (∑ j, p j) (jetProd O) := by
  induction k with
  | zero => exact observableOne_mem U
  | succ k ih =>
    rw [jetProd_succ, Fin.sum_univ_succ]
    exact observableMul_mem (hO 0) (ih fun j => hO j.succ)

/-- An observable on `U` has its coefficients up to a degree supported in a compact subset. -/
theorem exists_compact_truncateJet {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet E}
    (hO : IsClassicalObservable U d O) (m : ℕ) :
    ∃ C ⊆ U, IsCompact C ∧ IsClassicalObservable C d (truncateJet m O) := by
  choose C hCU hC hs using hO.hasCompactSupportIn
  have hD : IsCompact (⋃ j ∈ Finset.range (m + 1), C j) :=
    Finset.isCompact_biUnion _ fun j _ => hC j
  refine ⟨_, iUnion₂_subset fun j _ => hCU j, hD, isClassicalObservable_of_coeff fun j => ?_⟩
  by_cases hj : j ≤ m
  · rw [truncateJet_of_le hj]
    exact hO.coeff_of_subset hD ((hs j).trans (pi_mono fun _ _ =>
      subset_biUnion_of_mem (u := C) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
  · rw [truncateJet, if_neg hj]
    exact zero_mem _

/-- The pairing with a section depends on one coefficient. -/
theorem observableValue_congr {U : Set (EuclideanSpace ℝ (Fin n))} {a : SectionOver E U}
    {O O' : Jet E} (h : O a.degree = O' a.degree) :
    observableValue U a O = observableValue U a O' := by
  classical
  simp only [observableValue, h]

/-- **One array for the products near given translations**: for observables with supports in compact
sets whose translates lie in an open `W`. -/
theorem exists_representative_jetProd (hE : ∀ x y, E.proj x = E.proj y)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (a : SectionOver E W)
    {C : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hC : ∀ j, IsCompact (C j))
    {x₀ : Fin k → EuclideanSpace ℝ (Fin n)} (h : ∀ j, ∀ y ∈ C j, y + x₀ j ∈ W) :
    ∃ t : Kernel E a.degree, IsSmoothKernel t ∧ ∀ᶠ x in 𝓝 x₀, ∀ (O : Fin k → Jet E) (p : Fin k → ℤ),
      (∀ j, IsClassicalObservable (C j) (p j) (O j)) →
        observableValue W a (jetProd fun j => translateJet (x j) (O j)) =
          jetProd (fun j => translateJet (x j) (O j)) a.degree t := by
  -- a compact subset of `W` that contains all translates of the supports
  have hK : ∃ ε > 0, ∃ K ⊆ W, IsCompact K ∧ ∀ j, ∀ y ∈ C j, ∀ z, ‖z - x₀ j‖ ≤ ε → y + z ∈ K := by
    have h1 : ∀ j, ∃ ε > 0, Metric.cthickening ε ((fun y => y + x₀ j) '' C j) ⊆ W := fun j =>
      ((hC j).image (continuous_id.add continuous_const)).exists_cthickening_subset_open hW
        (by rintro _ ⟨y, hy, rfl⟩; exact h j y hy)
    choose ε hε hεW using h1
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, ∀ j, δ ≤ ε j := by
      rcases isEmpty_or_nonempty (Fin k) with hk | hk
      · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
      · obtain ⟨i, hi⟩ := Finite.exists_min ε
        exact ⟨ε i, hε i, hi⟩
    refine ⟨δ, hδ, ⋃ j, Metric.cthickening (ε j) ((fun y => y + x₀ j) '' C j), iUnion_subset hεW,
      isCompact_iUnion fun j => ((hC j).image (continuous_id.add continuous_const)).cthickening,
      fun j y hy z hz => mem_iUnion.2 ⟨j, Metric.mem_cthickening_of_dist_le _ (y + x₀ j) _ _
        ⟨y, hy, rfl⟩ ?_⟩⟩
    rw [dist_eq_norm, add_sub_add_left_eq_sub]
    exact hz.trans (hδε j)
  obtain ⟨ε, hε, K, hKW, hKc, hmem⟩ := hK
  obtain ⟨t, ht, hrep⟩ := exists_representative hW a (K := univ.pi fun _ => K)
    (isCompact_univ_pi fun _ => hKc) (pi_mono fun _ _ => hKW)
  refine ⟨t, ht, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x₀ hε] with x hx O p hO
  have hP := jetProd_mem (U := K) (p := p) fun j =>
    (show IsClassicalObservable K (p j) (translateJet (x j) (O j)) from
      isClassicalObservable_of_coeff fun l => observableTerms_mono (fun y hy => by
        have hj : ‖x j - x₀ j‖ ≤ ε := by
          rw [← dist_eq_norm]
          exact (dist_le_pi_dist x x₀ j).trans hx
        simpa using hmem j (y - x j) hy (x j) hj) ((translateJet_mem hE (hO j)).coeff l))
  exact hrep _ (hP.isDistribution _) (hP.hasCompactSupportIn _).distSupport_subset

end BVTheory
