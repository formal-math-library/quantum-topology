/-
Generators of a prime ideal of a regular ring near its generic point.
-/
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Generators of a prime ideal of a regular ring

A prime ideal `q` of a regular ring is generated near its generic point by as many elements as its
height. So a derivation with values in a field over `q` kills `q` if it kills these elements, and a
space of classes of derivations loses at most the height of `q` in dimension when only those that
kill `q` are kept.

## Main results

* `IsRegularRing.exists_generators`
* `Submodule.finrank_quotient_le_of_prod`
-/

open IsLocalRing Module

/-- A prime ideal of a regular ring is generated near its generic point by as many elements as its
height. -/
theorem IsRegularRing.exists_generators {R : Type*} [CommRing R] [IsRegularRing R] (q : Ideal R)
    [q.IsPrime] : ∃ (n : ℕ) (z : Fin n → R), (n : ℕ∞) = q.height ∧ (∀ i, z i ∈ q) ∧
      ∀ y ∈ q, ∃ s ∉ q, s * y ∈ Ideal.span (Set.range z) := by
  let S := Localization.AtPrime q
  obtain ⟨t, ht, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal S).fg_of_isNoetherianRing
  choose r hr using fun w : S ↦ IsLocalization.surj q.primeCompl w
  let z (i : Fin t.card) : R := (r (t.equivFin.symm i)).1
  have hz (i) : algebraMap R S (z i) =
      t.equivFin.symm i * algebraMap R S (r (t.equivFin.symm i)).2 := (hr _).symm
  have hle : maximalIdeal S ≤ (Ideal.span (Set.range z)).map (algebraMap R S) := by
    rw [← hspan, Submodule.span_le]
    intro w hw
    have h := hz (t.equivFin ⟨w, hw⟩)
    rw [Equiv.symm_apply_apply] at h
    have hu : IsUnit (algebraMap R S (r w).2) := IsLocalization.map_units S (r w).2
    refine (Ideal.mul_unit_mem_iff_mem _ hu).1 (h ▸ Ideal.mem_map_of_mem _ ?_)
    exact Ideal.subset_span ⟨_, rfl⟩
  refine ⟨t.card, z, ?_, fun i ↦ ?_, fun y hy ↦ ?_⟩
  · have h := (IsRegularRing.isRegularLocalRing_localization q).spanFinrank_maximalIdeal
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q S, ← ht] at h
    exact_mod_cast h
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S q _).1 (hz i ▸ Ideal.mul_mem_right _ _
      (hspan ▸ Submodule.subset_span (t.equivFin.symm i).2))
  · obtain ⟨s, hs, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl S _ y).1
      (hle ((IsLocalization.AtPrime.to_map_mem_maximal_iff S q y).2 hy))
    exact ⟨s, hs, h⟩

/-- The first factor of a space of pairs, modulo the vectors paired with zero, is no larger than the
second factor. -/
theorem Submodule.finrank_quotient_le_of_prod {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] {W : Submodule K H} {n : ℕ} (G : Submodule K (H × (Fin n → K)))
    (h₁ : ∀ x, ∃ y, (x, y) ∈ G) (h₂ : ∀ x, (x, 0) ∈ G → x ∈ W) : finrank K (H ⧸ W) ≤ n := by
  let g : G →ₗ[K] H ⧸ W := W.mkQ ∘ₗ LinearMap.fst K H _ ∘ₗ G.subtype
  let s : G →ₗ[K] Fin n → K := LinearMap.snd K H _ ∘ₗ G.subtype
  have hg : Function.Surjective g := fun x ↦ by
    obtain ⟨x, rfl⟩ := W.mkQ_surjective x
    obtain ⟨y, hy⟩ := h₁ x
    exact ⟨⟨_, hy⟩, rfl⟩
  have hs : LinearMap.ker s ≤ LinearMap.ker g := fun ⟨⟨x, y⟩, hx⟩ hy ↦ by
    obtain rfl : y = 0 := hy
    exact (Submodule.Quotient.mk_eq_zero W).2 (h₂ x hx)
  have h₃ := LinearMap.finrank_range_add_finrank_ker g
  have h₄ := LinearMap.finrank_range_add_finrank_ker s
  rw [LinearMap.range_eq_top.2 hg, finrank_top] at h₃
  have h₅ := Submodule.finrank_mono hs
  have h₆ := (LinearMap.range s).finrank_le
  rw [finrank_fin_fun] at h₆
  omega
