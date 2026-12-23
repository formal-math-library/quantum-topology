/-
Weak density of a span of functions with Laurent series as values.
-/
import Canon.FieldTheoryResults.BVBFV.StateProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A dense span meets every element exactly on finitely many points

The coefficient of `ħ ^ 0` of a product is a nondegenerate pairing of Laurent series, and a linear
form on tuples of them is given by multipliers.  So a subspace of tuples is closed for weak
convergence, and a completed tensor product in the sense of
`FieldTheoryResults.BVBFV.IsDenseTensorProduct` has on finitely many points every element among the sums of
products.

## Main results

* `QuantisationTheory.BVBFV.WeakDensity.exists_eq_on`: a weak approximation becomes exact.
* `QuantisationTheory.BVBFV.WeakDensity.exists_eq_on_of_isDense`.

This file contains lemmas and auxiliary definitions only.
-/

open FieldTheoryResults.BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV.WeakDensity

variable {X : Type}

/-- A subspace weakly near an element on finitely many points meets it exactly there. -/
theorem exists_eq_on (W : Submodule (LaurentSeries ℂ) (X → LaurentSeries ℂ))
    (F : X → LaurentSeries ℂ) (T : Finset X)
    (h : ∀ (S : Finset (X × LaurentSeries ℂ)) (ε : ℝ), 0 < ε →
      ∃ w ∈ W, ∀ p ∈ S, ‖(p.2 * F p.1).coeff 0 - (p.2 * w p.1).coeff 0‖ < ε) :
    ∃ w ∈ W, ∀ x ∈ T, w x = F x := by
  classical
  let r : (X → LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] (T → LaurentSeries ℂ) :=
    LinearMap.funLeft (LaurentSeries ℂ) (LaurentSeries ℂ) Subtype.val
  by_cases hF : r F ∈ W.map r
  · obtain ⟨w, hw, he⟩ := hF
    exact ⟨w, hw, fun x hx => congrFun he ⟨x, hx⟩⟩
  exfalso
  obtain ⟨φ, hφF, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hF inferInstance
  let a : T → LaurentSeries ℂ := fun x =>
    (φ (r F))⁻¹ * φ fun y => if x = y then 1 else 0
  have hsum : ∀ v : X → LaurentSeries ℂ, ∑ x : T, a x * v x = (φ (r F))⁻¹ * φ (r v) := fun v => by
    rw [φ.pi_apply_eq_sum_univ (r v), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp [a, r, LinearMap.funLeft_apply]; ring
  obtain ⟨w, hw, hwF⟩ := h (Finset.univ.image fun x : T => (x.1, a x))
    (1 / ((Fintype.card T : ℝ) + 1)) (by positivity)
  have h0 : φ (r w) = 0 :=
    (Submodule.mem_bot _).1 (hφW ▸ Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hw))
  have h1 : ∑ x : T, ((a x * F x).coeff 0 - (a x * w x).coeff 0) = 1 := by
    rw [Finset.sum_sub_distrib, ← HahnSeries.coeff_sum, ← HahnSeries.coeff_sum, hsum, hsum, h0,
      mul_zero, inv_mul_cancel₀ hφF]
    simp
  have h2 := norm_sum_le (Finset.univ : Finset T) fun x => (a x * F x).coeff 0 - (a x * w x).coeff 0
  rw [h1, norm_one] at h2
  have h3 := h2.trans (Finset.sum_le_sum fun x _ =>
    (hwF (x.1, a x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))).le)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity)] at h3
  linarith

/-- On finitely many points a completed tensor product has every element among the sums. -/
theorem exists_eq_on_of_isDense {X₁ X₂ : Type}
    {H₁ : Submodule (LaurentSeries ℂ) (X₁ → LaurentSeries ℂ)}
    {H₂ : Submodule (LaurentSeries ℂ) (X₂ → LaurentSeries ℂ)}
    {H : Submodule (LaurentSeries ℂ) (X → LaurentSeries ℂ)}
    {μ : (X₁ → LaurentSeries ℂ) → (X₂ → LaurentSeries ℂ) → X → LaurentSeries ℂ}
    (h : IsDenseTensorProduct H₁ H₂ H μ) {F : X → LaurentSeries ℂ} (hF : F ∈ H) (T : Finset X) :
    ∃ (k : ℕ) (f : Fin k → X₁ → LaurentSeries ℂ) (g : Fin k → X₂ → LaurentSeries ℂ),
      (∀ i, f i ∈ H₁) ∧ (∀ i, g i ∈ H₂) ∧ ∀ x ∈ T, (∑ i, μ (f i) (g i)) x = F x := by
  let W := Submodule.span (LaurentSeries ℂ) {v | ∃ f ∈ H₁, ∃ g ∈ H₂, v = μ f g}
  obtain ⟨w, hw, hwF⟩ := exists_eq_on W F T fun S ε hε => by
    obtain ⟨k, f, g, hf, hg, hd⟩ := h.2.2 F hF S ε hε
    exact ⟨_, Submodule.sum_mem _ fun i _ => Submodule.subset_span
      ⟨f i, hf i, g i, hg i, rfl⟩, hd⟩
  obtain ⟨k, c, v, rfl⟩ := Submodule.mem_span_set'.1 hw
  choose f hf g hg hv using fun i => (v i).2
  refine ⟨k, fun i => c i • f i, g, fun i => H₁.smul_mem _ (hf i), hg,
    fun x hx => Eq.trans ?_ (hwF x hx)⟩
  refine congrFun (Finset.sum_congr rfl fun i _ => ?_) x
  have hlin := (h.1 (f i) (hf i) (g i) (hg i)).2.1
  have hz := hlin (f i) (hf i) (-1)
  have hz' := (h.1 0 H₁.zero_mem (g i) (hg i)).2.1 0 H₁.zero_mem 1
  rw [one_smul, add_zero, one_smul, left_eq_add] at hz'
  have hs := hlin 0 H₁.zero_mem (c i)
  rw [add_zero, hz', add_zero] at hs
  rw [hs, hv i]

end QuantisationTheory.BVBFV.WeakDensity

end
