/-
The band off a parked knot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ParkedKnot
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ReturnCurve

/-!
# The band and a parked knot

A knot parked in a sheet leaves an interval of itself free: a point of the band is off the parked
knot when it is away from the moved line and, if it is on an edge, is a point of the free interval.
Above the heights of the interval and of its moved copy the two knots have the same points.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isParking`
* `Manifold3.SeifertIsotopy.Thin.IsParking.band_notMem`
* `Manifold3.SeifertIsotopy.Thin.IsParking.mem_range_iff_above`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ} {χ : ℝ → ℝ} {ν u₀ p q s : ℝ}

/-- **A profile on the next sheet.** An interval can be parked on the left edge one turn on, by a
profile which is positive on a smaller one. -/
theorem exists_isParking (B : IsBandMap γ α a) {u₀ p p' q' q : ℝ} (h₁ : u₀ < p) (h₂ : p < p')
    (h₃ : p' < q') (h₄ : q' < q) (h₅ : q < u₀ + 1) :
    ∃ χ, IsParking γ α a χ (α : ℝ)⁻¹ u₀ p q ∧ ∀ u ∈ Icc p' q', χ u = 1 := by
  have he := fun u => edgeStep_mem p p' u
  have he' := fun u => edgeStep_mem q' q u
  refine ⟨fun u => (edgeStep p p' u + 1) / 2 * ((1 - edgeStep q' q u) / 2),
    ⟨(((contDiff_edgeStep _ _).add contDiff_const).div_const _).mul
      ((contDiff_const.sub (contDiff_edgeStep _ _)).div_const _), fun u => ⟨?_, ?_⟩, fun u hu => ?_,
      h₁, by linarith, h₅, fun u => ?_⟩, fun u hu => ?_⟩
  · exact mul_nonneg (by linarith [(he u).1]) (by linarith [(he' u).2])
  · exact mul_le_one₀ (by linarith [(he u).2]) (by linarith [(he' u).2]) (by linarith [(he' u).1])
  · refine ⟨not_le.1 fun hp => hu ?_, not_le.1 fun hq => hu ?_⟩
    · simp [edgeStep_of_le h₂ hp]
    · simp [edgeStep_of_ge h₄ hq]
  · have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
    rw [B.left_edge, mul_add, mul_inv_cancel₀ hα, ← mul_assoc, mul_inv_cancel₀ hα, one_mul,
      B.knot_period u]
  · simp [edgeStep_of_ge h₂ hu.1, edgeStep_of_le h₄ hu.2]

/-- **A point of the band off the parked knot.** -/
theorem IsParking.band_notMem (P : IsParking γ α a χ ν u₀ p q) (B : IsBandMap γ α a)
    (hs : s ∈ Ioc (0 : ℝ) 1) {z : ℝ × ℝ} (hz : |z.1| ≤ 1)
    (hedge : |z.1| = 1 → ∀ v, a z = γ v → χ (inWindow u₀ v) ≠ 0)
    (happ : |z.1| < 1 → ∀ u ∈ Icc p q, ∀ k : ℤ,
      parkedCurve χ (α : ℝ)⁻¹ ν s u + (0, (k : ℝ)) ≠ z) :
    a z ∉ range (parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s) := by
  rintro ⟨r, hr⟩
  set w := inWindow u₀ r
  have hmem : |z.1| = 1 → a z ∈ range γ := by
    obtain ⟨x, θ⟩ := z
    intro hx
    rcases (abs_eq zero_le_one).1 hx with rfl | rfl
    · obtain ⟨c', hc'⟩ := B.right_edge
      exact ⟨_, (hc' θ).symm⟩
    · exact ⟨_, (B.left_edge θ).symm⟩
  by_cases hw : χ w = 0
  · have he : a z = γ w := by
      rw [← hr, parkedKnot, parkedCurve, hw, mul_zero, add_zero, P.edge]
    rcases hz.lt_or_eq with h1 | h1
    · exact B.interior_off z h1 ⟨w, he.symm⟩
    · refine hedge h1 w he ?_
      rwa [show inWindow u₀ w = w from inWindow_of_mem (inWindow_mem u₀ r)]
  · have hpos : 0 < χ w := (P.mem w).1.lt_of_ne' hw
    have hin : |(parkedCurve χ (α : ℝ)⁻¹ ν s w).1| < 1 := by
      simp only [parkedCurve, abs_lt]
      constructor <;> nlinarith [hs.1, hs.2, (P.mem w).2]
    rcases hz.lt_or_eq with h1 | h1
    · obtain ⟨k, hk⟩ := B.interior_injective _ _ hin h1 (show a _ = a z from hr)
      exact happ h1 w (Ioo_subset_Icc_self (P.support w hw)) k hk.symm
    · obtain ⟨v, hv⟩ := hmem h1
      exact B.interior_off _ hin ⟨v, hv.trans hr.symm⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **Above the parked interval the knots have the same points.** -/
theorem IsParking.mem_range_iff_above (P : IsParking γ α a χ ν u₀ p q) (hper : Periodic γ 1) {t : ℝ}
    (hγ : ∀ u ∈ Icc p q, h (γ u) < t)
    (hpark : ∀ u ∈ Icc p q, h (parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s u) < t) {x : M} (hx : t ≤ h x) :
    x ∈ range (parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s) ↔ x ∈ range γ := by
  have hwin : ∀ r, inWindow u₀ r ∉ Ioo p q →
      parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s r = γ r := fun r hr => P.parkedKnot_eq hper (Or.inl hr)
  have hcongr : ∀ r, parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s r =
      parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s (inWindow u₀ r) := fun r => by
    rw [parkedKnot, parkedKnot, inWindow_of_mem (inWindow_mem u₀ r)]
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr : inWindow u₀ r ∈ Ioo p q
    · rw [hcongr r] at hx
      exact absurd hx (not_le.2 (hpark _ (Ioo_subset_Icc_self hr)))
    · exact ⟨r, (hwin r hr).symm⟩
  · rintro ⟨r, rfl⟩
    by_cases hr : inWindow u₀ r ∈ Ioo p q
    · rw [← apply_inWindow hper u₀ r] at hx
      exact absurd hx (not_le.2 (hγ _ (Ioo_subset_Icc_self hr)))
    · exact ⟨r, hwin r hr⟩

end Manifold3.SeifertIsotopy.Thin
