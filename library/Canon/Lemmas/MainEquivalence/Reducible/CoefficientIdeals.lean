import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.RingTheory.Ideal.Maps

/-!
# The ideal of the coefficients of a section

Let a commutative ring act on an object `O` of a preadditive category. A section `κ : O ⟶ M` has
coefficients: the scalars `κ ≫ ρ` for the maps `ρ : M ⟶ O`. They form an ideal. It is the whole
ring exactly when `κ` splits. If all endomorphisms of `O` are scalars and `M` has a dual basis, so
that it is a direct summand of a finite sum of copies of `O`, then additive functors extend the
ideal, and it is zero only for `κ = 0`.

## Main definitions and results

* `MainEquivalence.coefficientIdeal`: the ideal.
* `MainEquivalence.coefficientIdeal_eq_top_iff`: sections that split.
* `MainEquivalence.eq_zero_of_coefficientIdeal_eq_bot`: sections without coefficients.
* `MainEquivalence.map_coefficientIdeal`: additive functors.
-/

open CategoryTheory Limits

namespace MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] {O M : C} {R : Type*} [CommRing R]

section Ideal

variable (a : R →+* End O) (κ : O ⟶ M)

/-- The ideal of the scalars `κ ≫ ρ`, for all maps `ρ : M ⟶ O`. -/
def coefficientIdeal : Ideal R where
  carrier := {c | ∃ ρ : M ⟶ O, κ ≫ ρ = a c}
  add_mem' := by
    rintro c d ⟨ρ, hρ⟩ ⟨σ, hσ⟩
    exact ⟨ρ + σ, by rw [Preadditive.comp_add, hρ, hσ, map_add]⟩
  zero_mem' := ⟨0, by rw [comp_zero, map_zero]⟩
  smul_mem' := by
    rintro c d ⟨ρ, hρ⟩
    exact ⟨ρ ≫ a c, by rw [← Category.assoc, hρ, smul_eq_mul, map_mul]; rfl⟩

variable {a κ}

/-- All scalars are coefficients if and only if the section splits. -/
theorem coefficientIdeal_eq_top_iff : coefficientIdeal a κ = ⊤ ↔ IsSplitMono κ := by
  rw [Ideal.eq_top_iff_one]
  refine ⟨fun ⟨ρ, hρ⟩ => ⟨⟨⟨ρ, hρ.trans (map_one a)⟩⟩⟩, fun h => ⟨retraction κ, ?_⟩⟩
  exact (IsSplitMono.id κ).trans (map_one a).symm

variable (ha : Function.Surjective a) {n : ℕ} {s : Fin n → (M ⟶ O)} {p : Fin n → (O ⟶ M)}
  (hM : ∑ i, s i ≫ p i = 𝟙 M)

include ha hM

/-- A section without coefficients is zero. -/
theorem eq_zero_of_coefficientIdeal_eq_bot (h : coefficientIdeal a κ = ⊥) : κ = 0 := by
  rw [← Category.comp_id κ, ← hM, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, hc⟩ := ha (κ ≫ s i)
  have h0 : c = 0 := (Submodule.eq_bot_iff _).1 h c ⟨s i, hc.symm⟩
  rw [← Category.assoc, ← hc, h0, map_zero]
  exact zero_comp

/-- **Base change.** An additive functor extends the ideal of the coefficients. -/
theorem map_coefficientIdeal {D : Type*} [Category* D] [Preadditive D] {T : C ⥤ D} [T.Additive]
    {R' : Type*} [CommRing R'] {b : R' →+* End (T.obj O)} (hb : Function.Bijective b) (φ : R →+* R')
    (hφ : ∀ c, T.map (a c) = b (φ c)) :
    (coefficientIdeal a κ).map φ = coefficientIdeal b (T.map κ) := by
  have hval (ρ : M ⟶ O) {c : R} (hc : κ ≫ ρ = a c) : T.map κ ≫ T.map ρ = b (φ c) := by
    rw [← T.map_comp, hc, hφ]
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun c ⟨ρ, hρ⟩ => ⟨_, hval ρ hρ⟩) ?_
  rintro c ⟨ρ, hρ⟩
  choose x hx using fun n => ha (κ ≫ s n)
  choose y hy using fun n => hb.2 (T.map (p n) ≫ ρ)
  have h₁ : ρ = ∑ n, T.map (s n) ≫ b (y n) := by
    have h₂ := congrArg (fun f => T.map f ≫ ρ) hM
    simp only [T.map_sum, T.map_id, Preadditive.sum_comp, Category.id_comp] at h₂
    exact h₂.symm.trans (Finset.sum_congr rfl fun n _ => by simp [hy])
  have hc : c = ∑ n, y n * φ (x n) := by
    refine hb.1 (hρ.symm.trans ?_)
    rw [map_sum, h₁, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Category.assoc, hval (s n) (hx n).symm, map_mul]
    rfl
  rw [hc]
  exact sum_mem fun n _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ ⟨s n, (hx n).symm⟩)

end Ideal

/-- A dual basis is read after a fully faithful additive functor. -/
theorem exists_dualBasis_of_map {D : Type*} [Category* D] [Preadditive D] {O' M' : D} {T : C ⥤ D}
    [T.Full] [T.Faithful] [T.Additive] (i : T.obj O ≅ O') (j : T.obj M ≅ M') {n : ℕ}
    {s : Fin n → (M' ⟶ O')} {p : Fin n → (O' ⟶ M')} (h : ∑ i, s i ≫ p i = 𝟙 M') :
    ∃ (s : Fin n → (M ⟶ O)) (p : Fin n → (O ⟶ M)), ∑ i, s i ≫ p i = 𝟙 M := by
  refine ⟨fun n => T.preimage (j.hom ≫ s n ≫ i.inv), fun n => T.preimage (i.hom ≫ p n ≫ j.inv),
    T.map_injective ?_⟩
  have h₁ := congrArg (fun f => j.hom ≫ f ≫ j.inv) h
  simpa [Preadditive.comp_sum, Preadditive.sum_comp] using h₁

end MainEquivalence
