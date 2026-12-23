/-
Bounded singular cochains relative to a subset.
-/
import Canon.Lemmas.SingularHomology.SmallChainMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Maps.Basic

/-!
# Bounded cochains relative to a subset

Real cochains are functions on singular simplices.  A subset `T` of a space has bounded primitives
relative to `A` if every bounded cochain of positive degree that vanishes on the simplices in `A`
and is a cocycle on the simplices in `T` is, on those simplices, the coboundary of such a cochain.

## Main definitions

* `SingularSubdivision.cobdry`: the coboundary.
* `SingularSubdivision.IsBoundedRel`: bounded and zero on the simplices in a subset.
* `SingularSubdivision.HasBoundedPrimitives`: bounded primitives on a subset.

## Main results

* `SingularSubdivision.HasBoundedPrimitives.image`: transport along an embedding.
-/

noncomputable section

open Finsupp Set

namespace SingularSubdivision

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The coboundary of a real cochain: the alternating sum of its values on the faces. -/
def cobdry (X : Type*) [TopologicalSpace X] (n : ℕ) (f : C(Splx n, X) → ℝ)
    (σ : C(Splx (n + 1), X)) : ℝ :=
  ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * f (σ.comp (face n i))

theorem cobdry_eq_linearCombination (f : C(Splx n, X) → ℝ) (σ : C(Splx (n + 1), X)) :
    cobdry X n f σ = linearCombination ℤ f (sbdry X n (single σ 1)) := by
  simp [cobdry, sbdry_single, map_sum, linearCombination_single, zsmul_eq_mul]

theorem linearCombination_cobdry (f : C(Splx n, X) → ℝ) (c : SChain X (n + 1)) :
    linearCombination ℤ (cobdry X n f) c = linearCombination ℤ f (sbdry X n c) := by
  suffices h : linearCombination ℤ (cobdry X n f) =
      linearCombination ℤ f ∘ₗ sbdry X n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  rw [linearCombination_single, one_smul, LinearMap.comp_apply, cobdry_eq_linearCombination]

/-- The coboundary squares to zero. -/
theorem cobdry_cobdry (f : C(Splx n, X) → ℝ) (σ : C(Splx (n + 2), X)) :
    cobdry X (n + 1) (cobdry X n f) σ = 0 := by
  rw [cobdry_eq_linearCombination, linearCombination_cobdry, sbdry_sbdry, map_zero]

theorem cobdry_add (f g : C(Splx n, X) → ℝ) (σ : C(Splx (n + 1), X)) :
    cobdry X n (fun τ => f τ + g τ) σ = cobdry X n f σ + cobdry X n g σ := by
  simp [cobdry, mul_add, Finset.sum_add_distrib]

theorem cobdry_sub (f g : C(Splx n, X) → ℝ) (σ : C(Splx (n + 1), X)) :
    cobdry X n (fun τ => f τ - g τ) σ = cobdry X n f σ - cobdry X n g σ := by
  simp [cobdry, mul_sub, Finset.sum_sub_distrib]

/-- The coboundary at a simplex depends only on the values on its faces. -/
theorem cobdry_congr {f g : C(Splx n, X) → ℝ} {σ : C(Splx (n + 1), X)}
    (h : ∀ i, f (σ.comp (face n i)) = g (σ.comp (face n i))) :
    cobdry X n f σ = cobdry X n g σ :=
  Finset.sum_congr rfl fun i _ => by rw [h i]

theorem cobdry_eq_zero_of_forall {f : C(Splx n, X) → ℝ} {σ : C(Splx (n + 1), X)}
    (h : ∀ i, f (σ.comp (face n i)) = 0) : cobdry X n f σ = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]

/-- A cochain is bounded and vanishes on the simplices in `A`. -/
structure IsBoundedRel (A : Set X) (f : C(Splx n, X) → ℝ) : Prop where
  exists_bound : ∃ C, ∀ σ : C(Splx n, X), |f σ| ≤ C
  eq_zero : ∀ σ : C(Splx n, X), range σ ⊆ A → f σ = 0

theorem IsBoundedRel.zero (A : Set X) : IsBoundedRel A (fun _ : C(Splx n, X) => (0 : ℝ)) :=
  ⟨⟨0, fun _ => by simp⟩, fun _ _ => rfl⟩

theorem IsBoundedRel.add {A : Set X} {f g : C(Splx n, X) → ℝ} (hf : IsBoundedRel A f)
    (hg : IsBoundedRel A g) : IsBoundedRel A fun σ => f σ + g σ := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  exact ⟨⟨C + D, fun σ => (abs_add_le _ _).trans (add_le_add (hC σ) (hD σ))⟩,
    fun σ hσ => by rw [hf.eq_zero σ hσ, hg.eq_zero σ hσ, add_zero]⟩

theorem IsBoundedRel.sub {A : Set X} {f g : C(Splx n, X) → ℝ} (hf : IsBoundedRel A f)
    (hg : IsBoundedRel A g) : IsBoundedRel A fun σ => f σ - g σ := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  exact ⟨⟨C + D, fun σ => (abs_sub _ _).trans (add_le_add (hC σ) (hD σ))⟩,
    fun σ hσ => by rw [hf.eq_zero σ hσ, hg.eq_zero σ hσ, sub_zero]⟩

/-- Bounded cocycles of positive degree on `T`, zero on `A`, have primitives of the same kind. -/
def HasBoundedPrimitives (T A : Set X) : Prop :=
  ∀ (n : ℕ) (f : C(Splx (n + 1), X) → ℝ), IsBoundedRel A f →
    (∀ σ : C(Splx (n + 1 + 1), X), range σ ⊆ T → cobdry X (n + 1) f σ = 0) →
      ∃ g : C(Splx n, X) → ℝ, IsBoundedRel A g ∧
        ∀ σ : C(Splx (n + 1), X), range σ ⊆ T → cobdry X n g σ = f σ

/-- Bounded primitives are carried along embeddings. -/
theorem HasBoundedPrimitives.image {A' : Set Y} (hY : HasBoundedPrimitives univ A')
    (e : C(Y, X)) (he : Topology.IsEmbedding e) {A : Set X} (hA : e ⁻¹' A = A') :
    HasBoundedPrimitives (range e) A := by
  classical
  intro n f hf hcyc
  have hmaps : ∀ {m} (τ : C(Splx m, Y)), range τ ⊆ A' ↔ range (e.comp τ) ⊆ A := by
    intro m τ
    rw [← hA, ContinuousMap.coe_comp, range_comp, image_subset_iff]
  obtain ⟨g, hg, hgf⟩ := hY n (fun τ => f (e.comp τ))
    ⟨⟨hf.exists_bound.choose, fun τ => hf.exists_bound.choose_spec _⟩,
      fun τ hτ => hf.eq_zero _ ((hmaps τ).1 hτ)⟩
    (fun τ _ => by
      have h := hcyc (e.comp τ) (by rintro _ ⟨t, rfl⟩; exact ⟨τ t, rfl⟩)
      simpa [cobdry, ContinuousMap.comp_assoc] using h)
  obtain ⟨C, hC⟩ := hg.exists_bound
  -- the lift of a simplex in the image
  have hlift : ∀ {m} (σ : C(Splx m, X)), range σ ⊆ range e →
      ∃ τ : C(Splx m, Y), e.comp τ = σ := by
    intro m σ hσ
    choose l hl using fun t => hσ ⟨t, rfl⟩
    exact ⟨⟨l, he.continuous_iff.2 (by simpa only [show e ∘ l = σ from funext hl] using
      σ.continuous)⟩, ContinuousMap.ext hl⟩
  refine ⟨fun σ => if h : ∃ τ : C(Splx n, Y), e.comp τ = σ then g h.choose else 0,
    ⟨⟨|C|, fun σ => ?_⟩, fun σ hσ => ?_⟩, fun σ hσ => ?_⟩
  · split_ifs with h
    · exact (hC _).trans (le_abs_self C)
    · simp
  · split_ifs with h
    · refine hg.eq_zero _ ((hmaps _).2 ?_)
      rw [h.choose_spec]
      exact hσ
    · rfl
  · obtain ⟨τ, rfl⟩ := hlift σ hσ
    rw [← hgf τ (subset_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ∃ τ' : C(Splx n, Y), e.comp τ' = (e.comp τ).comp (face n i) :=
      ⟨τ.comp (face n i), (ContinuousMap.comp_assoc _ _ _).symm⟩
    simp only [dif_pos h]
    congr 2
    ext t
    exact he.injective (DFunLike.congr_fun h.choose_spec t)

end SingularSubdivision
