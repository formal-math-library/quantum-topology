/-
Clusters which are odd under horizontal reflections integrate to zero.
-/
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Clusters odd under reflections

A flat cluster on a curved seam depends on the curvature only through linear slots, one for each
direction along the seam, with values in a space split by the horizontal axes.  If reflecting an
axis changes the sign, and there are fewer slots than axes, then every term avoids some axis, so
the cluster integrates to zero.  For a loop on a seam of any dimension this replaces the Gaussian
computation.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.antisymmetrised`: the integrand made odd in every axis.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.integral_eq_zero_of_odd_reflections`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function Filter

namespace QuantisationTheory.BVBFV.ClusterLimit

section

variable {ι V Y : Type*} {e : ℕ} (R : ι → V → V)

/-- An integrand antisymmetrised over a list of axes. -/
def antisymmetrised (Φ : Y → (Fin e → V) → ℝ) : List ι → Y → (Fin e → V) → ℝ
  | [], y, c => Φ y c
  | a :: l, y, c => antisymmetrised Φ l y c - antisymmetrised Φ l y fun i => R a (c i)

/-- It vanishes on slots fixed by one of the reflections. -/
theorem antisymmetrised_eq_zero (hcomm : ∀ a b v, R a (R b v) = R b (R a v))
    (Φ : Y → (Fin e → V) → ℝ) {a : ι} {l : List ι} (ha : a ∈ l) (y : Y) {c : Fin e → V}
    (hc : ∀ i, R a (c i) = c i) : antisymmetrised R Φ l y c = 0 := by
  induction l generalizing c with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [antisymmetrised, hc]
    · rw [antisymmetrised, ih ha hc, ih ha fun i => by rw [hcomm, hc], sub_zero]

end

variable {ι V Y : Type*} {e : ℕ}

/-- For each axis the integral is doubled. -/
theorem integral_antisymmetrised [MeasurableSpace Y] {ν : Measure Y} (R : ι → V → V)
    (S : ι → Y ≃ᵐ Y) (hS : ∀ a, MeasurePreserving (S a) ν ν) (Φ : Y → (Fin e → V) → ℝ)
    (hodd : ∀ a y c, Φ (S a y) (fun i => R a (c i)) = -Φ y c) (l : List ι) (c : Fin e → V)
    (hc : Integrable (fun y => Φ y c) ν) :
    Integrable (fun y => antisymmetrised R Φ l y c) ν ∧
      ∫ y, antisymmetrised R Φ l y c ∂ν = 2 ^ l.length * ∫ y, Φ y c ∂ν := by
  induction l generalizing c with
  | nil => exact ⟨hc, by simp [antisymmetrised]⟩
  | cons a l ih =>
    have hflip : ∀ y, Φ (S a y) (fun i => R a (c i)) = -Φ y c := fun y => hodd a y c
    have hi : Integrable (fun y => Φ y fun i => R a (c i)) ν :=
      ((hS a).integrable_comp_emb (S a).measurableEmbedding).1
        ((hc.neg).congr (Eventually.of_forall fun y => (hflip y).symm))
    have hval : ∫ y, Φ y (fun i => R a (c i)) ∂ν = -∫ y, Φ y c ∂ν := by
      rw [← (hS a).integral_comp' (g := fun y => Φ y fun i => R a (c i)), ← integral_neg]
      exact integral_congr_ae (Eventually.of_forall hflip)
    obtain ⟨i1, e1⟩ := ih c hc
    obtain ⟨i2, e2⟩ := ih _ hi
    refine ⟨i1.sub i2, ?_⟩
    simp only [antisymmetrised]
    rw [integral_sub i1 i2, e1, e2, hval, List.length_cons, pow_succ]
    ring

/-- **Fewer slots than axes.**  If, for every axis `a`, the measure-preserving `S a` and the map
`R a`, which fixes the parts `π b` on the other axes, change the sign of a multilinear integrand,
the reflections commute and the parts add up to everything, then the integral vanishes. -/
theorem integral_eq_zero_of_odd_reflections [Fintype ι] [AddCommGroup V] [Module ℝ V]
    [MeasurableSpace Y] {ν : Measure Y}
    (he : e < Fintype.card ι) (π : ι → V →ₗ[ℝ] V) (hπ : ∀ c, ∑ b, π b c = c) (R : ι → V →ₗ[ℝ] V)
    (hR : ∀ a b, b ≠ a → ∀ c, R a (π b c) = π b c)
    (hcomm : ∀ a b c, R a (R b c) = R b (R a c)) (S : ι → Y ≃ᵐ Y)
    (hS : ∀ a, MeasurePreserving (S a) ν ν)
    (Φ : Y → MultilinearMap ℝ (fun _ : Fin e => V) ℝ)
    (hodd : ∀ a y c, Φ (S a y) (fun i => R a (c i)) = -Φ y c) (c : Fin e → V)
    (hint : Integrable (fun y => Φ y c) ν) :
    ∫ y, Φ y c ∂ν = 0 := by
  classical
  set l := (Finset.univ : Finset ι).toList
  set F := fun (y : Y) (x : Fin e → V) => Φ y x
  have hlin : ∀ y (l : List ι) (x : Fin e → V), antisymmetrised (fun a => R a) F l y x =
      ∑ f : Fin e → ι, antisymmetrised (fun a => R a) F l y fun i => π (f i) (x i) := fun y l => by
    suffices h : ∃ Ψ : MultilinearMap ℝ (fun _ : Fin e => V) ℝ,
        ∀ x, antisymmetrised (fun a => R a) F l y x = Ψ x by
      obtain ⟨Ψ, hΨ⟩ := h
      intro x
      simp only [hΨ]
      rw [← MultilinearMap.map_sum Ψ fun i b => π b (x i)]
      simp [hπ]
    induction l with
    | nil => exact ⟨Φ y, fun x => rfl⟩
    | cons a l ih =>
      obtain ⟨Ψ, hΨ⟩ := ih
      exact ⟨Ψ - Ψ.compLinearMap fun _ => R a, fun x => by simp [antisymmetrised, hΨ]⟩
  have hzero : ∀ y, antisymmetrised (fun a => R a) F l y c = 0 := fun y => by
    rw [hlin]
    refine Finset.sum_eq_zero fun f _ => ?_
    obtain ⟨a, ha⟩ : ∃ a, ∀ i, f i ≠ a := by
      by_contra! h
      exact not_le.2 he (by simpa using Fintype.card_le_of_surjective f h)
    exact antisymmetrised_eq_zero _ hcomm _ (Finset.mem_toList.2 (Finset.mem_univ a)) y
      fun i => hR a _ (ha i) _
  have h := (integral_antisymmetrised (fun a => R a) S hS F hodd l c hint).2
  simp only [hzero, integral_zero] at h
  rcases mul_eq_zero.1 h.symm with h | h
  · exact absurd h (pow_ne_zero _ two_ne_zero)
  · exact h

end QuantisationTheory.BVBFV.ClusterLimit
