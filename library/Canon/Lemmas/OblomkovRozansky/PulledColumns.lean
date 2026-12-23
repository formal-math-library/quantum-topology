/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.KoszulColumns
import Canon.MatrixFactorization.Equivariant.Morphism

/-!
# Pulled back columns

Columns on one set of points pull back along a map of points and an embedding of the form
indices. Koszul columns stay Koszul columns, and pulling back commutes with passing to the bottom
degree and with restricting the points.

## Main definitions

* `MatrixFactorization.pullColumn`.

## Main results

* `MatrixFactorization.IsKoszulColumns.pull`.
* `MatrixFactorization.bottomColumn_pullColumn`.
-/

noncomputable section

open OblomkovRozansky

namespace MatrixFactorization

variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] {Z Z' Z'' : Type*} {ι : Type}
  [LinearOrder ι] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (e : I ↪ J) (π : Z' → Z)

/-- Columns pulled back. -/
def pullColumn (col : W →ₗ[ℂ] Finset I → Z → W) : W →ₗ[ℂ] Finset J → Z' → W where
  toFun v := Forms.comap e π (col v)
  map_add' v w := by rw [map_add, Forms.comap_add]
  map_smul' c v := by
    rw [map_smul, RingHom.id_apply]
    funext T z
    simp only [Pi.smul_apply]
    by_cases h : ∃ U : Finset I, U.map e = T
    · obtain ⟨U, rfl⟩ := h
      simp [Forms.comap_apply_map]
    · push Not at h
      simp [Forms.comap_apply_of_forall_ne π _ fun U => (h U).symm]

omit [LinearOrder I] in
theorem pullColumn_apply (col : W →ₗ[ℂ] Finset I → Z → W) (v : W) :
    pullColumn e π col v = Forms.comap e π (col v) :=
  rfl

omit [LinearOrder I] in
/-- The values of pulled back columns at the image of a set and away from the images. -/
theorem pullColumn_cases {col : W →ₗ[ℂ] Finset I → Z → W} (v : W) (T : Finset J) :
    (∃ U, U.map e = T ∧ ∀ z, pullColumn e π col v T z = col v U (π z)) ∨
      ((∀ U : Finset I, T ≠ U.map e) ∧ ∀ z, pullColumn e π col v T z = 0) := by
  by_cases h : ∃ U : Finset I, U.map e = T
  · obtain ⟨U, rfl⟩ := h
    exact Or.inl ⟨U, rfl, fun z => by rw [pullColumn_apply, Forms.comap_apply_map]⟩
  · push Not at h
    refine Or.inr ⟨fun U => (h U).symm, fun z => ?_⟩
    rw [pullColumn_apply, Forms.comap_apply_of_forall_ne π (col v) fun U => (h U).symm]
    rfl

omit [LinearOrder I] in
@[simp]
theorem pullColumn_zero : pullColumn e π (0 : W →ₗ[ℂ] Finset I → Z → W) = 0 :=
  LinearMap.ext fun v => funext fun T => funext fun z => by
    obtain ⟨U, -, h⟩ | ⟨-, h⟩ := pullColumn_cases e π (col := (0 : W →ₗ[ℂ] Finset I → Z → W)) v T
    all_goals simp [h z]

omit [LinearOrder I] in
/-- Restricting the points of pulled back columns. -/
theorem pullColumn_restrict (g : Z'' → Z') (col : W →ₗ[ℂ] Finset I → Z → W) (v : W)
    (T : Finset J) (z : Z'') :
    pullColumn e (fun z => π (g z)) col v T z = pullColumn e π col v T (g z) := by
  obtain ⟨U, rfl, h⟩ | ⟨hT, h⟩ := pullColumn_cases e π (col := col) v T
  · rw [h, pullColumn_apply, Forms.comap_apply_map]
  · rw [h, pullColumn_apply, Forms.comap_apply_of_forall_ne _ (col v) hT]
    rfl

variable {Φ : W ≃ₗ[ℂ] (Finset ι → V)}

/-- Koszul columns pull back. -/
theorem IsKoszulColumns.pull {col : W →ₗ[ℂ] Finset I → Z → W} {row : ι → Z → ℂ}
    (h : IsKoszulColumns Φ col row) :
    IsKoszulColumns Φ (pullColumn e π col) fun a z => row a (π z) where
  low A A' hA v T z := by
    obtain ⟨U, -, hU⟩ | ⟨-, hU⟩ := pullColumn_cases e π (col := col) (monomialAt Φ A v) T
    · rw [hU, h.low A A' hA v U (π z)]
    · rw [hU, map_zero]
  lead A A' hA v T z := by
    obtain ⟨U, rfl, hU⟩ | ⟨hT, hU⟩ := pullColumn_cases e π (col := col) (monomialAt Φ A v) T
    · rw [hU, h.lead A A' hA v U (π z)]
      simp [Finset.map_eq_empty]
    · rw [hU, map_zero, if_neg fun hT' => hT ∅ (by rw [hT', Finset.map_empty])]

omit [LinearOrder I] in
/-- Pulling back commutes with passing to the bottom degree. -/
theorem bottomColumn_pullColumn {Y : Type*} (g : Y → Z) (col : W →ₗ[ℂ] Finset I → Z → W)
    (f : Z'' → Z') (h : Z'' → Y) (hfh : ∀ z, π (f z) = g (h z)) :
    bottomColumn Φ f (pullColumn e π col) = pullColumn e h (bottomColumn Φ g col) := by
  refine LinearMap.ext fun v => funext fun T => funext fun z => ?_
  rw [bottomColumn_apply]
  obtain ⟨U, rfl, hU⟩ | ⟨hT, hU⟩ := pullColumn_cases e π (col := col) (monomialAt Φ ∅ v) T
  · rw [hU, pullColumn_apply, Forms.comap_apply_map]
    simp only [bottomColumn_apply, hfh]
  · rw [hU, map_zero, pullColumn_apply, Forms.comap_apply_of_forall_ne h _ hT]
    rfl

end MatrixFactorization
