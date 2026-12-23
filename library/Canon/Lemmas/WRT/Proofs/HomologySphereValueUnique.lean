/-
The invariant of an integral homology sphere at a root of unity is one number.
-/
import Canon.Lemmas.WRT.HomologySphereValue
import Canon.WRT.Unified.Proofs.HabiroRing
import Canon.WRT.WRTFunction

/-!
# Existence and uniqueness of the invariant of an integral homology sphere

An integral homology sphere has exactly one value of `τ_ζ` at every root of unity `ζ`, hence exactly
one WRT function; the same number is given by every fourth root of `ζ` that is allowed.

## Main results

* `WRT.existsUnique_isHomologySphereValue`: one value at every root of unity.
* `WRT.isHomologySphereValue_iff_isValue`: every allowed fourth root of `ζ` gives this value.
* `WRT.existsUnique_isWRTFunction`: one WRT function.
-/

open scoped Manifold ContDiff

namespace WRT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)

include hM

/-- At a root of unity `ζ` of order `r ≥ 2` every fourth root of `ζ` that is a primitive `4r`-th
root of unity gives the same values of `τ_ζ(M)`, for an integral homology sphere `M`. -/
theorem isHomologySphereValue_iff_isValue {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (τ : ℂ) :
    IsHomologySphereValue ((A : ℂ) ^ 4) M o τ ↔ IsValue r A M o τ := by
  obtain ⟨J, hJ, -⟩ := exists_habiroRing_forall_isValue_iff_eq_eval_proved M o hM
  have h4 := isPrimitiveRoot_pow_four (by omega) hA
  have hf : IsOfFinOrder ((A : ℂ) ^ 4) := h4.isOfFinOrder (by omega)
  refine ⟨fun h => ?_, isHomologySphereValue_of_isValue hM hr hA⟩
  obtain ⟨-, B, hB, hBA, h⟩ := (isHomologySphereValue_iff_of_isPrimitiveRoot h4 hr).1 h
  have h1 := hJ _ hf A rfl (by rwa [← h4.eq_orderOf]) τ
  have h2 := hJ _ hf B hBA (by rwa [← h4.eq_orderOf]) τ
  rw [← h4.eq_orderOf] at h1 h2
  exact h1.2 (h2.1 h)

/-- An integral homology sphere has exactly one value of `τ_ζ` at every root of unity `ζ`. -/
theorem existsUnique_isHomologySphereValue {ζ : ℂ} (hζ : IsOfFinOrder ζ) :
    ∃! τ : ℂ, IsHomologySphereValue ζ M o τ := by
  obtain ⟨J, hJ, -⟩ := exists_habiroRing_forall_isValue_iff_eq_eval_proved M o hM
  obtain ⟨A, rfl, hA⟩ := exists_isPrimitiveRoot_pow_four_eq hζ
  rcases Nat.lt_or_ge (orderOf ((A : ℂ) ^ 4)) 2 with h | h
  · have h0 := orderOf_pos_iff.mpr hζ
    rw [orderOf_eq_one_iff.1 (show orderOf ((A : ℂ) ^ 4) = 1 by omega)]
    exact ⟨1, isHomologySphereValue_one_iff.2 ⟨hM, rfl⟩,
      fun t ht => (isHomologySphereValue_one_iff.1 ht).2⟩
  · refine ⟨HabiroRingB.eval _ hζ J, ?_, fun t ht => ?_⟩
    · exact (isHomologySphereValue_iff_isValue o hM h hA _).2 ((hJ _ hζ A rfl hA _).2 rfl)
    · exact (hJ _ hζ A rfl hA t).1 ((isHomologySphereValue_iff_isValue o hM h hA t).1 ht)

/-- An integral homology sphere has exactly one WRT function. -/
theorem existsUnique_isWRTFunction :
    ∃! τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ, IsWRTFunction M o τ := by
  choose τ h1 h2 using fun ζ : {ζ : ℂ // IsOfFinOrder ζ} =>
    existsUnique_isHomologySphereValue o hM ζ.2
  exact ⟨τ, h1, fun σ hσ => funext fun ζ => h2 ζ _ (hσ ζ)⟩

end WRT
