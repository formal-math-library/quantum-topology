/-
The chain map to small chains and its naturality.
-/
import Canon.Lemmas.SingularHomology.Subdivision

/-!
# The chain map to small chains

For a family `𝒰` of subsets of a space whose interiors cover it, `1 - ∂ hop - hop ∂` is a chain
map from all singular chains to the chains of small simplices that fixes small simplices. It
commutes with the homeomorphisms, and more generally the continuous maps, along which smallness
of a simplex is preserved in both directions.

## Main results

* `SingularSubdivision.sbdry_sbdry`: the singular boundary squares to zero.
* `SingularSubdivision.push_hop`: naturality of the homotopy operator.
* `SingularSubdivision.sbdry_toSmall`, `SingularSubdivision.smallSupp_toSmall`,
  `SingularSubdivision.toSmall_of_isSmall`, `SingularSubdivision.push_toSmall`.
-/

noncomputable section

open Finsupp TupleComplex

namespace SingularSubdivision

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n k : ℕ}

/-- The map of singular chains induced by a continuous map. -/
def push (φ : C(X, Y)) (n : ℕ) : SChain X n →ₗ[ℤ] SChain Y n :=
  lmapDomain ℤ ℤ fun σ : C(Splx n, X) => φ.comp σ

/-- The induced map on a single simplex. -/
theorem push_single (φ : C(X, Y)) (σ : C(Splx n, X)) (a : ℤ) :
    push φ n (single σ a) = single (φ.comp σ) a := by
  simp [push, lmapDomain_apply, mapDomain_single]

/-- The identity induces the identity on chains. -/
theorem push_id (c : SChain X n) : push (ContinuousMap.id X) n c = c := by
  suffices h : push (ContinuousMap.id X) n = LinearMap.id from LinearMap.congr_fun h c
  exact schain_hom_ext fun σ => by simp [push_single]

/-- Induced maps commute with boundaries. -/
theorem push_sbdry (φ : C(X, Y)) (c : SChain X (n + 1)) :
    push φ n (sbdry X n c) = sbdry Y n (push φ (n + 1) c) := by
  suffices h : push φ n ∘ₗ sbdry X n = sbdry Y n ∘ₗ push φ (n + 1) from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, push_single, sbdry_single, map_sum, map_smul]
  rfl

/-- Induced maps commute with the push-forward of tuples. -/
theorem push_real (φ : C(X, Y)) (σ : C(Splx n, X)) (c : Chain (Splx n) (k + 1)) :
    push φ k (real σ k c) = real (φ.comp σ) k c := by
  suffices h : push φ k ∘ₗ real σ k = real (φ.comp σ) k from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, real_single, push_single]
  rfl

/-- Induced maps commute with subdivision. -/
theorem push_Sd (φ : C(X, Y)) (c : SChain X n) :
    push φ n (Sd X n c) = Sd Y n (push φ n c) := by
  suffices h : push φ n ∘ₗ Sd X n = Sd Y n ∘ₗ push φ n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, Sd_single, push_single, push_real]

/-- Induced maps commute with the homotopy of subdivision. -/
theorem push_Th (φ : C(X, Y)) (c : SChain X n) :
    push φ (n + 1) (Th X n c) = Th Y n (push φ n c) := by
  suffices h : push φ (n + 1) ∘ₗ Th X n = Th Y n ∘ₗ push φ n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, Th_single, push_single, push_real]

/-- Induced maps commute with the partial sums of the homotopy. -/
theorem push_Dsum (φ : C(X, Y)) (m : ℕ) (c : SChain X n) :
    push φ (n + 1) (Dsum X n m c) = Dsum Y n m (push φ n c) := by
  have h : ∀ i, push φ n ((Sd X n)^[i] c) = (Sd Y n)^[i] (push φ n c) := fun i =>
    Function.Semiconj.iterate_right (f := push φ n) (fun c => push_Sd φ c) i c
  simp only [Dsum_apply, map_sum, push_Th, h]

variable {𝒰 : Set (Set X)} {𝒱 : Set (Set Y)}

/-- The homotopy operator commutes with maps along which smallness is unchanged. -/
theorem push_hop (φ : C(X, Y))
    (hφ : ∀ (k : ℕ) (σ : C(Splx k, X)), IsSmall 𝒱 (φ.comp σ) ↔ IsSmall 𝒰 σ) (c : SChain X n) :
    push φ (n + 1) (hop 𝒰 n c) = hop 𝒱 n (push φ n c) := by
  have hd : ∀ σ : C(Splx n, X), depth 𝒱 (φ.comp σ) = depth 𝒰 σ := fun σ => by
    simp only [depth, Fine, ContinuousMap.comp_assoc, hφ]
  suffices h : push φ (n + 1) ∘ₗ hop 𝒰 n = hop 𝒱 n ∘ₗ push φ n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, hop_single, push_single, push_Dsum, hd]

/-- A simplex whose image lies in a set of points is carried there by its faces. -/
theorem range_comp_subset {σ : C(Splx n, X)} {U : Set X} (h : Set.range σ ⊆ U)
    (f : C(Splx k, Splx n)) : Set.range (σ.comp f) ⊆ U := by
  rintro _ ⟨t, rfl⟩
  exact h ⟨f t, rfl⟩

/-- The singular boundary squares to zero. -/
theorem sbdry_sbdry (c : SChain X (n + 2)) : sbdry X n (sbdry X (n + 1) c) = 0 := by
  suffices h : sbdry X n ∘ₗ sbdry X (n + 1) = 0 by simpa using LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [← real_vertices σ, sbdry_real, sbdry_real, bdry_bdry, map_zero]

variable (𝒰)

/-- The chain map `1 - ∂ hop - hop ∂` to the chains of small simplices. -/
def toSmall : ∀ n, SChain X n →ₗ[ℤ] SChain X n
  | 0 => LinearMap.id - sbdry X 0 ∘ₗ hop 𝒰 0
  | n + 1 => LinearMap.id - sbdry X (n + 1) ∘ₗ hop 𝒰 (n + 1) - hop 𝒰 n ∘ₗ sbdry X n

variable {𝒰}

/-- The chain map to small chains is a chain map. -/
theorem sbdry_toSmall (c : SChain X (n + 1)) :
    sbdry X n (toSmall 𝒰 (n + 1) c) = toSmall 𝒰 n (sbdry X n c) := by
  cases n <;> simp [toSmall, sbdry_sbdry]

/-- Its values are chains of small simplices. -/
theorem smallSupp_toSmall (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (c : SChain X n) :
    SmallSupp 𝒰 (toSmall 𝒰 n c) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact smallSupp_zero
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | single σ m =>
    have : (single σ m : SChain X n) = m • single σ 1 := by simp
    rw [this, map_smul]
    refine SmallSupp.zsmul ?_ m
    cases n with
    | zero => exact smallSupp_step_zero h𝒰 σ
    | succ n => exact smallSupp_step h𝒰 σ

/-- It fixes small simplices. -/
theorem toSmall_of_isSmall {σ : C(Splx n, X)} (h : IsSmall 𝒰 σ) :
    toSmall 𝒰 n (single σ 1) = single σ 1 := by
  cases n with
  | zero => simp [toSmall, hop_single_of_isSmall h]
  | succ n =>
    have hz : hop 𝒰 n (sbdry X n (single σ 1)) = 0 := by
      rw [sbdry_single, map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul, hop_single_of_isSmall (h.comp _), smul_zero]
    simp [toSmall, hop_single_of_isSmall h, hz]

/-- It commutes with maps along which smallness is unchanged. -/
theorem push_toSmall (φ : C(X, Y))
    (hφ : ∀ (k : ℕ) (σ : C(Splx k, X)), IsSmall 𝒱 (φ.comp σ) ↔ IsSmall 𝒰 σ) (c : SChain X n) :
    push φ n (toSmall 𝒰 n c) = toSmall 𝒱 n (push φ n c) := by
  cases n <;> simp only [toSmall, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    map_sub, push_sbdry, push_hop φ hφ]

end SingularSubdivision
