/-
Homeomorphisms with disjoint supports that move points less and less.
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Disjointly supported homeomorphisms moving points less and less

Homeomorphisms of a metric space with pairwise disjoint open supports, the `n`th moving no point
further than `ε n` with `ε` tending to zero, make up one homeomorphism.

## Main results

* `Topology.exists_homeomorph_of_null_supports`
-/

open Set Filter Metric
open scoped Topology

namespace Topology

variable {X : Type*} [MetricSpace X] {U : ℕ → Set X} {ε : ℕ → ℝ}

private theorem exists_continuous (T : ℕ → X ≃ₜ X) (hU : ∀ n, IsOpen (U n))
    (hdisj : Pairwise fun m n => Disjoint (U m) (U n)) (hT : ∀ n, ∀ x ∉ U n, T n x = x)
    (hε : Tendsto ε atTop (𝓝 0)) (hdist : ∀ n x, dist (T n x) x ≤ ε n) :
    ∃ S : X → X, Continuous S ∧ (∀ n, EqOn S (T n) (U n)) ∧ ∀ x, (∀ n, x ∉ U n) → S x = x := by
  classical
  let S : X → X := fun x => if h : ∃ n, x ∈ U n then T h.choose x else x
  have hSU : ∀ n, EqOn S (T n) (U n) := fun n x hx => by
    have h : ∃ m, x ∈ U m := ⟨n, hx⟩
    have he : h.choose = n := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) h.choose_spec hx
    simp only [S, dif_pos h, he]
  have hSid : ∀ x, (∀ n, x ∉ U n) → S x = x := fun x hx =>
    dif_neg fun ⟨n, hn⟩ => hx n hn
  refine ⟨S, continuous_iff_continuousAt.2 fun x => ?_, hSU, hSid⟩
  by_cases hx : ∃ n, x ∈ U n
  · obtain ⟨n, hn⟩ := hx
    exact (T n).continuous.continuousAt.congr
      (eventually_of_mem ((hU n).mem_nhds hn) fun y hy => (hSU n hy).symm)
  push Not at hx
  rw [ContinuousAt, hSid x hx, Metric.tendsto_nhds_nhds]
  intro e he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hε.eventually (eventually_lt_nhds (half_pos he)))
  have hfin : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range N, dist (T n y) x < e :=
    (Finset.range N).eventually_all.2 fun n _ => by
      have h := (T n).continuous.tendsto x
      rw [hT n x (hx n)] at h
      exact h.eventually (ball_mem_nhds x he)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hfin.and (ball_mem_nhds x (half_pos he)))
  refine ⟨δ, hδ, fun {y} hy => ?_⟩
  obtain ⟨hyN, hye⟩ := hball hy
  have hye' : dist y x < e / 2 := hye
  by_cases hyU : ∃ n, y ∈ U n
  · obtain ⟨n, hn⟩ := hyU
    rw [hSU n hn]
    by_cases hnN : n < N
    · exact hyN n (Finset.mem_range.2 hnN)
    · linarith [dist_triangle (T n y) y x, hdist n y, hN n (not_lt.1 hnN)]
  · rw [hSid y (not_exists.1 hyU)]
    linarith

/-- Homeomorphisms with disjoint open supports whose displacements tend to zero make up one
homeomorphism, which is each of them on its support and the identity elsewhere. -/
theorem exists_homeomorph_of_null_supports (T : ℕ → X ≃ₜ X) (hU : ∀ n, IsOpen (U n))
    (hdisj : Pairwise fun m n => Disjoint (U m) (U n)) (hT : ∀ n, ∀ x ∉ U n, T n x = x)
    (hε : Tendsto ε atTop (𝓝 0)) (hdist : ∀ n x, dist (T n x) x ≤ ε n) :
    ∃ S : X ≃ₜ X, (∀ n, EqOn S (T n) (U n)) ∧ ∀ x, (∀ n, x ∉ U n) → S x = x := by
  have hT' (n x) (hx : x ∉ U n) : (T n).symm x = x := by
    rw [Homeomorph.symm_apply_eq, hT n x hx]
  have hmem (n x) : T n x ∈ U n ↔ x ∈ U n := by
    constructor <;> intro h <;> by_contra h'
    · exact h' (hT n x h' ▸ h)
    · exact h' (by rwa [(T n).injective (hT n _ h')])
  obtain ⟨S, hS, hSU, hS0⟩ := exists_continuous T hU hdisj hT hε hdist
  obtain ⟨S', hS', hSU', hS0'⟩ := exists_continuous (fun n => (T n).symm) hU hdisj hT' hε
    fun n x => by simpa [dist_comm] using hdist n ((T n).symm x)
  refine ⟨⟨⟨S, S', fun x => ?_, fun x => ?_⟩, hS, hS'⟩, hSU, hS0⟩
  · by_cases hx : ∃ n, x ∈ U n
    · obtain ⟨n, hn⟩ := hx
      rw [hSU n hn, hSU' n ((hmem n x).2 hn), (T n).symm_apply_apply]
    · rw [hS0 x (not_exists.1 hx), hS0' x (not_exists.1 hx)]
  · by_cases hx : ∃ n, x ∈ U n
    · obtain ⟨n, hn⟩ := hx
      rw [hSU' n hn, hSU n ((hmem n _).1 (by rwa [(T n).apply_symm_apply])),
        (T n).apply_symm_apply]
    · rw [hS0' x (not_exists.1 hx), hS0 x (not_exists.1 hx)]

end Topology
