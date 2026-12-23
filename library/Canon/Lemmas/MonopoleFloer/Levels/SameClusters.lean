/-
Equivalences of complexes with an action whose clusters of generators agree.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterInverse

/-!
# Complexes with the same clusters

Complexes with an action have the same clusters if there is an equivalence that respects the
clusters and commutes with the action up to a homotopy.

## Main definition

* `MonopoleFloer.IsActionEquiv A a lab deg lab' deg' δ U δ' U' F`

## Main result

* `MonopoleFloer.IsActionEquiv.comp`
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

variable {R Λ G G' G'' : Type*} [CommRing R] {A : Λ → ℝ} {a : ℝ} {lab : G → Λ} {deg : G → ℤ}
  {lab' : G' → Λ} {deg' : G' → ℤ} {lab'' : G'' → Λ} {deg'' : G'' → ℤ}
  {δ U : Module.End R (G →₀ R)} {δ' U' : Module.End R (G' →₀ R)} {δ'' U'' : Module.End R (G'' →₀ R)}

/-- The map `F` is an equivalence of the complexes with the differentials `δ` and `δ'` that respects
the clusters of generators of action at most `a`.  It commutes with the actions `U` and `U'` up to a
homotopy that does not raise the action of the labels. -/
structure IsActionEquiv (A : Λ → ℝ) (a : ℝ) (lab : G → Λ) (deg : G → ℤ) (lab' : G' → Λ)
    (deg' : G' → ℤ) (δ U : Module.End R (G →₀ R)) (δ' U' : Module.End R (G' →₀ R))
    (F : (G →₀ R) →ₗ[R] (G' →₀ R)) : Prop where
  exists_inverse : ∃ F', IsClusterEquiv A a lab deg lab' deg' δ δ' F F'
  exists_homotopy : ∃ Z, IsFilteredMap A a lab lab' Z ∧ ∀ g, A (lab g) ≤ a →
    U' (F (single g 1)) - F (U (single g 1)) = δ' (Z (single g 1)) + Z (δ (single g 1))

/-- One equivalence after the other. -/
theorem IsActionEquiv.comp {F : (G →₀ R) →ₗ[R] (G' →₀ R)} {P : (G' →₀ R) →ₗ[R] (G'' →₀ R)}
    (hP : IsActionEquiv A a lab' deg' lab'' deg'' δ' U' δ'' U'' P)
    (hF : IsActionEquiv A a lab deg lab' deg' δ U δ' U' F) :
    IsActionEquiv A a lab deg lab'' deg'' δ U δ'' U'' (P ∘ₗ F) := by
  obtain ⟨⟨F', hF⟩, Z, hZ, h1⟩ := hF
  obtain ⟨⟨P', hP⟩, X, hX, h2⟩ := hP
  have hF0 := hF.isClusterMap.isFilteredMap
  refine ⟨⟨_, hF.trans hP⟩, X ∘ₗ F + P ∘ₗ Z,
    (hF0.comp hX).add (hZ.comp hP.isClusterMap.isFilteredMap), fun g hg => ?_⟩
  have h3 := hF0.congr (X := U'' ∘ₗ P - P ∘ₗ U') (Y := δ'' ∘ₗ X + X ∘ₗ δ') h2 hg
  have h4 := hZ.congr (X := P ∘ₗ δ') (Y := δ'' ∘ₗ P) hP.comp_differential hg
  have h5 := congrArg P (h1 g hg)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_add, map_sub]
    at h3 h4 h5 ⊢
  rw [← sub_add_sub_cancel _ (P (U' (F (single g 1)))), h3, h5, h4, ← hF.comp_differential g hg]
  abel

end MonopoleFloer
