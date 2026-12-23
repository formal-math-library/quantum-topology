/-
Differential modules with free homology.
-/
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

/-!
# Splitting of a differential module

Lemmas only: a projective module with a differential whose homology is free contracts to its
homology, if its boundaries have finite projective dimension.

## Main results

* `StatementNotions.GenusOne.projective_range_of_free_homology`: the boundaries are projective.
* `StatementNotions.GenusOne.exists_homotopy_of_free_homology`: **the contraction to the homology.**
-/

universe u v

open CategoryTheory LinearMap

namespace StatementNotions.GenusOne

variable {A : Type u} [Ring A] {E : Type v} [AddCommGroup E] [Module A E] {D : E →ₗ[A] E}
  {n : ℕ} {u : Fin n → E}

/-- The cycles are the sum of the boundaries and of the span of representatives of a basis of the
homology. -/
theorem exists_equiv_ker (hD : ∀ X, D (D X) = 0) (hu : ∀ j, D (u j) = 0)
    (hex : ∀ X, D X = 0 → ∃ (a : Fin n → A) (Y : E), X = ∑ j, a j • u j + D Y)
    (hun : ∀ (a : Fin n → A) (Y : E), ∑ j, a j • u j = D Y → a = 0) :
    ∃ e : ((Fin n → A) × range D) ≃ₗ[A] ker D, ∀ x, (e x : E) = ∑ j, x.1 j • u j + x.2 := by
  let f : ((Fin n → A) × range D) →ₗ[A] ker D :=
    ((Fintype.linearCombination A u).coprod (range D).subtype).codRestrict (ker D) fun x => by
      obtain ⟨Y, hY⟩ := x.2.2
      simp [Fintype.linearCombination_apply, hu, ← hY, hD]
  have hf : ∀ x, (f x : E) = ∑ j, x.1 j • u j + x.2 := fun x => by
    simp [f, Fintype.linearCombination_apply]
  refine ⟨.ofBijective f ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun X => ?_⟩, hf⟩
  · obtain ⟨Y, hY⟩ := x.2.2
    have h := hf x
    rw [hx, ZeroMemClass.coe_zero, ← hY] at h
    have h₁ : x.1 = 0 := hun x.1 (-Y) (by rw [map_neg, eq_neg_of_add_eq_zero_left h.symm])
    refine Prod.ext h₁ (Subtype.ext ?_)
    simpa [h₁, hY] using h.symm
  · obtain ⟨a, Y, h⟩ := hex X X.2
    exact ⟨(a, ⟨D Y, Y, rfl⟩), Subtype.ext ((hf _).trans h.symm)⟩

/-- The boundaries are projective. -/
theorem projective_range_of_free_homology [Small.{v} A] [Module.Projective A E]
    (e : ((Fin n → A) × range D) ≃ₗ[A] ker D) {k : ℕ}
    (hk : HasProjectiveDimensionLT (ModuleCat.of A (range D)) (k + 1)) :
    Module.Projective A (range D) := by
  induction k with
  | zero => exact (IsProjective.iff_projective _).mpr inferInstance
  | succ k ih =>
    refine ih ?_
    have h := ((shortExact_shortComplexKer
      D.surjective_rangeRestrict).hasProjectiveDimensionLT_X₃_iff k
        ((IsProjective.iff_projective E).mp inferInstance)).mp hk
    let e' := e.trans (LinearEquiv.ofEq _ _ D.ker_rangeRestrict.symm)
    exact Retract.hasProjectiveDimensionLT
      { i := ModuleCat.ofHom (e'.toLinearMap ∘ₗ LinearMap.inr A (Fin n → A) (range D))
        r := ModuleCat.ofHom (LinearMap.snd A (Fin n → A) (range D) ∘ₗ e'.symm.toLinearMap)
        retract := by ext; simp } (k + 1)

/-- A projective module with a differential whose homology is free contracts to its homology. -/
theorem exists_homotopy_of_free_homology [Small.{v} A] [Module.Projective A E]
    (hD : ∀ X, D (D X) = 0) (hu : ∀ j, D (u j) = 0)
    (hex : ∀ X, D X = 0 → ∃ (a : Fin n → A) (Y : E), X = ∑ j, a j • u j + D Y)
    (hun : ∀ (a : Fin n → A) (Y : E), ∑ j, a j • u j = D Y → a = 0) {k : ℕ}
    (hk : HasProjectiveDimensionLT (ModuleCat.of A (range D)) (k + 1)) :
    ∃ (r : E →ₗ[A] Fin n → A) (h : E →ₗ[A] E), (∀ X, X = ∑ j, r X j • u j + D (h X) + h (D X)) ∧
      (∀ X, r (D X) = 0) ∧ ∀ j, r (u j) = Pi.single j 1 := by
  obtain ⟨e, he⟩ := exists_equiv_ker hD hu hex hun
  have := projective_range_of_free_homology e hk
  obtain ⟨s, hs⟩ := Module.projective_lifting_property D.rangeRestrict .id
    D.surjective_rangeRestrict
  have hs' : ∀ y, D (s y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)
  let q : E →ₗ[A] ker D := (LinearMap.id - s ∘ₗ D.rangeRestrict).codRestrict (ker D) fun X => by
    simp [hs']
  have hq : ∀ X, D X = 0 → (q X : E) = X := fun X hX => by
    have : D.rangeRestrict X = 0 := Subtype.ext hX
    simp [q, this]
  have h₁ : ∀ X, e.symm (q (D X)) = (0, D.rangeRestrict X) := fun X => by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by simp [hq _ (hD X), he])
  have h₂ : ∀ j, e.symm (q (u j)) = (Pi.single j 1, 0) := fun j => by
    rw [LinearEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hq _ (hu j), he, ← Fintype.linearCombination_apply, Fintype.linearCombination_apply_single]
    simp
  refine ⟨fst A _ _ ∘ₗ e.symm.toLinearMap ∘ₗ q, s ∘ₗ snd A _ _ ∘ₗ e.symm.toLinearMap ∘ₗ q,
    fun X => ?_, fun X => congrArg Prod.fst (h₁ X), fun j => congrArg Prod.fst (h₂ j)⟩
  have h₃ : (q X : E) = X - s (D.rangeRestrict X) := rfl
  have h₄ := he (e.symm (q X))
  rw [e.apply_symm_apply, h₃, sub_eq_iff_eq_add] at h₄
  simpa [h₁, hs'] using h₄

end StatementNotions.GenusOne
