/-
Maps that respect clusters of generators, and their parts within the clusters.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Supported
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Maps of clusters

The generators of a complex of bounded action fall into clusters, one for each label, and each
generator has a degree within its cluster.  The maps between such complexes keep the labels and
change the inner degrees by a constant `e`, up to terms of lower action, whose inner degrees rise by
more.  The part of a map that keeps the labels is compatible with composition.

## Main definitions

* `MonopoleFloer.IsClusterMap A a lab deg lab' deg' e F`: the map `F` respects the clusters of
  action at most `a`.
* `MonopoleFloer.IsFilteredMap A a lab lab' F`: the map `F` does not raise the action.
* `MonopoleFloer.innerPart lab lab' F`: the part of `F` that keeps the labels.

## Main results

* `MonopoleFloer.IsClusterMap.comp`: compositions.
* `MonopoleFloer.IsClusterMap.innerPart_comp_apply`: the inner part of a composition.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

variable {R Λ G G' G'' : Type*} [CommRing R] {A : Λ → ℝ} {a : ℝ} {lab : G → Λ} {lab' : G' → Λ}
  {lab'' : G'' → Λ} {deg : G → ℤ} {deg' : G' → ℤ} {deg'' : G'' → ℤ} {e e' : ℤ}
  {F F' : (G →₀ R) →ₗ[R] (G' →₀ R)} {F'' : (G' →₀ R) →ₗ[R] (G'' →₀ R)} {g : G}

/-- The map `F` keeps the labels of the generators of action at most `a` and raises their inner
degrees by `e`, up to terms of lower action, whose inner degrees rise by more. -/
def IsClusterMap (A : Λ → ℝ) (a : ℝ) (lab : G → Λ) (deg : G → ℤ) (lab' : G' → Λ) (deg' : G' → ℤ)
    (e : ℤ) (F : (G →₀ R) →ₗ[R] (G' →₀ R)) : Prop :=
  ∀ g, A (lab g) ≤ a → ∀ g', F (single g 1) g' ≠ 0 → lab' g' = lab g ∧ deg' g' = deg g + e ∨
    A (lab' g') < A (lab g) ∧ deg g + e < deg' g'

/-- The map `F` does not raise the action of the labels, for generators of action at most `a`. -/
def IsFilteredMap (A : Λ → ℝ) (a : ℝ) (lab : G → Λ) (lab' : G' → Λ)
    (F : (G →₀ R) →ₗ[R] (G' →₀ R)) : Prop :=
  ∀ g, A (lab g) ≤ a → ∀ g', F (single g 1) g' ≠ 0 → A (lab' g') ≤ A (lab g)

open Classical in
/-- The part of `F` that keeps the labels of the generators. -/
def innerPart (lab : G → Λ) (lab' : G' → Λ) (F : (G →₀ R) →ₗ[R] (G' →₀ R)) :
    (G →₀ R) →ₗ[R] (G' →₀ R) :=
  linearCombination R fun g => (F (single g 1)).filter fun g' => lab' g' = lab g

/-- A coefficient vanishes on a chain if it does on its generators. -/
theorem apply_eq_zero_of_forall {x : G →₀ R} {g' : G'}
    (h : ∀ g, x g ≠ 0 → F (single g 1) g' = 0) : F x g' = 0 := by
  suffices x ∈ LinearMap.ker (lapply g' ∘ₗ F) from this
  have hx : x ∈ supported R R {g | F (single g 1) g' = 0} := fun g hg => h g (mem_support_iff.1 hg)
  rw [supported_eq_span_single] at hx
  refine Submodule.span_le.2 ?_ hx
  rintro _ ⟨g, hg, rfl⟩
  exact hg

/-- Two maps which agree on the generators of action at most `a` agree on the values of a filtered
map. -/
theorem IsFilteredMap.congr (hF : IsFilteredMap A a lab lab' F) {X Y : (G' →₀ R) →ₗ[R] (G'' →₀ R)}
    (h : ∀ g, A (lab' g) ≤ a → X (single g 1) = Y (single g 1)) (hg : A (lab g) ≤ a) :
    X (F (single g 1)) = Y (F (single g 1)) :=
  eqOn_supported h fun g' h' => (hF g hg g' (mem_support_iff.1 h')).trans hg

/-- Compositions of filtered maps. -/
theorem IsFilteredMap.comp (hF : IsFilteredMap A a lab lab' F)
    (hF' : IsFilteredMap A a lab' lab'' F'') : IsFilteredMap A a lab lab'' (F'' ∘ₗ F) := by
  intro g hg g' h
  by_contra h0
  refine h (apply_eq_zero_of_forall (F := F'') fun g₁ h1 => by_contra fun h2 => h0 ?_)
  exact (hF' g₁ ((hF g hg g₁ h1).trans hg) g' h2).trans (hF g hg g₁ h1)

/-- Differences of filtered maps. -/
theorem IsFilteredMap.sub (hF : IsFilteredMap A a lab lab' F)
    (hF' : IsFilteredMap A a lab lab' F') : IsFilteredMap A a lab lab' (F - F') :=
  fun g hg g' h => by
    obtain h0 | h0 := eq_or_ne (F (single g 1) g') 0
    · exact hF' g hg g' fun h1 => h (by rw [LinearMap.sub_apply, sub_apply, h0, h1, sub_zero])
    · exact hF g hg g' h0

/-- The entries of the inner part of a map. -/
theorem innerPart_single_apply {g' : G'} (h : lab' g' = lab g) :
    innerPart lab lab' F (single g 1) g' = F (single g 1) g' := by
  classical
  rw [innerPart, linearCombination_single, one_smul]
  exact filter_apply_pos (fun g' => lab' g' = lab g) _ h

/-- The inner part of a map has no entries between different labels. -/
theorem innerPart_single_apply_of_ne {g' : G'} (h : lab' g' ≠ lab g) :
    innerPart lab lab' F (single g 1) g' = 0 := by
  classical
  rw [innerPart, linearCombination_single, one_smul]
  exact filter_apply_neg (fun g' => lab' g' = lab g) _ h

/-- The inner part of the value on a generator. -/
theorem innerPart_single_congr (h : F (single g 1) = F' (single g 1)) :
    innerPart lab lab' F (single g 1) = innerPart lab lab' F' (single g 1) := by
  rw [innerPart, innerPart, linearCombination_single, linearCombination_single, h]

/-- A chain of one label, and a map up to terms of other labels. -/
theorem innerPart_apply {x : G →₀ R} {l : Λ} (hx : ∀ g, x g ≠ 0 → lab g = l) {g' : G'}
    (h : lab' g' = l) : innerPart lab lab' F x g' = F x g' := by
  rw [← sub_eq_zero]
  exact apply_eq_zero_of_forall (F := innerPart lab lab' F - F) fun g hg =>
    sub_eq_zero.2 (innerPart_single_apply (h.trans (hx g hg).symm))

/-- The inner part of a map keeps the label of a chain. -/
theorem innerPart_apply_of_ne {x : G →₀ R} {l : Λ} (hx : ∀ g, x g ≠ 0 → lab g = l) {g' : G'}
    (h : lab' g' ≠ l) : innerPart lab lab' F x g' = 0 :=
  apply_eq_zero_of_forall fun g hg => innerPart_single_apply_of_ne fun h' => h (h'.trans (hx g hg))

/-- The inner part of the identity. -/
theorem innerPart_id : innerPart lab lab (LinearMap.id : (G →₀ R) →ₗ[R] (G →₀ R)) = .id := by
  refine lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun g' => ?_)
  by_cases h : lab g' = lab g
  · exact innerPart_single_apply h
  · refine (innerPart_single_apply_of_ne h).trans ?_
    exact (single_eq_of_ne fun h' => h (congrArg lab h')).symm

/-- The inner part of a sum. -/
theorem innerPart_add (F F' : (G →₀ R) →ₗ[R] (G' →₀ R)) :
    innerPart lab lab' (F + F') = innerPart lab lab' F + innerPart lab lab' F' := by
  refine lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun g' => ?_)
  simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.add_apply, add_apply]
  by_cases h : lab' g' = lab g
  · simp only [innerPart_single_apply h, LinearMap.add_apply, add_apply]
  · simp only [innerPart_single_apply_of_ne h, add_zero]

/-- The inner part of a difference. -/
theorem innerPart_sub (F F' : (G →₀ R) →ₗ[R] (G' →₀ R)) :
    innerPart lab lab' (F - F') = innerPart lab lab' F - innerPart lab lab' F' := by
  refine lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun g' => ?_)
  simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.sub_apply, sub_apply]
  by_cases h : lab' g' = lab g
  · simp only [innerPart_single_apply h, LinearMap.sub_apply, sub_apply]
  · simp only [innerPart_single_apply_of_ne h, sub_zero]

namespace IsClusterMap

/-- Maps of clusters are filtered. -/
theorem isFilteredMap (hF : IsClusterMap A a lab deg lab' deg' e F) :
    IsFilteredMap A a lab lab' F := fun g hg g' h =>
  (hF g hg g' h).elim (fun h => (congrArg A h.1).le) fun h => h.1.le

/-- The inner degrees of the entries of the inner part. -/
theorem innerPart_single_apply_ne_zero (hF : IsClusterMap A a lab deg lab' deg' e F)
    (hg : A (lab g) ≤ a) {g' : G'} (h : innerPart lab lab' F (single g 1) g' ≠ 0) :
    lab' g' = lab g ∧ deg' g' = deg g + e := by
  have h1 : lab' g' = lab g := by_contra fun h1 => h (innerPart_single_apply_of_ne h1)
  rw [innerPart_single_apply h1] at h
  exact (hF g hg g' h).resolve_right fun h2 => (h1 ▸ h2.1).false

/-- Compositions of maps of clusters. -/
theorem comp (hF : IsClusterMap A a lab deg lab' deg' e F)
    (hF' : IsClusterMap A a lab' deg' lab'' deg'' e' F'') :
    IsClusterMap A a lab deg lab'' deg'' (e + e') (F'' ∘ₗ F) := by
  intro g hg g' h
  by_contra h0
  refine h (apply_eq_zero_of_forall (F := F'') fun g₁ h1 => by_contra fun h2 => h0 ?_)
  obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := hF g hg g₁ h1
  · obtain ⟨h5, h6⟩ | ⟨h5, h6⟩ := hF' g₁ (h3 ▸ hg) g' h2
    · exact .inl ⟨h5.trans h3, by omega⟩
    · exact .inr ⟨h3 ▸ h5, by omega⟩
  · obtain ⟨h5, h6⟩ | ⟨h5, h6⟩ := hF' g₁ (h3.le.trans hg) g' h2
    · exact .inr ⟨h5 ▸ h3, by omega⟩
    · exact .inr ⟨h5.trans h3, by omega⟩

/-- **The inner part of a composition** is the composition of the inner parts. -/
theorem innerPart_comp_apply (hF : IsClusterMap A a lab deg lab' deg' e F)
    (hF' : IsClusterMap A a lab' deg' lab'' deg'' e' F'') (hg : A (lab g) ≤ a) :
    innerPart lab lab'' (F'' ∘ₗ F) (single g 1) =
      innerPart lab' lab'' F'' (innerPart lab lab' F (single g 1)) := by
  have h0 (g₁ : G') (h : innerPart lab lab' F (single g 1) g₁ ≠ 0) : lab' g₁ = lab g :=
    by_contra fun h1 => h (innerPart_single_apply_of_ne h1)
  ext g'
  by_cases h : lab'' g' = lab g
  · rw [innerPart_single_apply h, innerPart_apply h0 h, LinearMap.comp_apply, ← sub_eq_zero,
      ← sub_apply, ← map_sub]
    refine apply_eq_zero_of_forall fun g₁ h2 => by_contra fun h3 => h2 ?_
    rw [sub_apply]
    by_cases h4 : lab' g₁ = lab g
    · rw [innerPart_single_apply h4, sub_self]
    rw [innerPart_single_apply_of_ne h4, sub_zero]
    by_contra h5
    have h6 := (hF g hg g₁ h5).resolve_left fun h6 => h4 h6.1
    obtain ⟨h7, -⟩ | ⟨h7, -⟩ := hF' g₁ (h6.1.le.trans hg) g' h3
    · exact h4 (h7.symm.trans h)
    · exact (h ▸ h7).not_gt h6.1
  · rw [innerPart_single_apply_of_ne h, innerPart_apply_of_ne h0 h]

end IsClusterMap

end MonopoleFloer
