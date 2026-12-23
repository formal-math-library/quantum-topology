/-
Homotopic maps and singular chains with boundary.
-/
import Canon.Lemmas.SingularHomology.HomotopyBoundary

/-!
# Homotopic images of chains

The images of a singular chain of positive degree under the two ends of a homotopy differ by a
boundary and by a chain in the track of the boundary of the chain.

## Main results

* `SingularSubdivision.exists_sbdry_add_eq_push_sub_push`
-/

noncomputable section

open Finsupp Set

namespace SingularSubdivision

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The simplices of a prism lie in the images of the doubled simplices. -/
theorem exists_range_subset_of_mem_support_prismChain
    {H : ∀ n, C(Splx n, X) → C(Splx (n + 1 + n), X)} {c : SChain X n} {τ : C(Splx (n + 1), X)}
    (hτ : τ ∈ (prismChain H n c).support) : ∃ σ ∈ c.support, range τ ⊆ range (H n σ) := by
  classical
  rw [prismChain, linearCombination_apply] at hτ
  obtain ⟨σ, hσ, h⟩ := Finset.mem_biUnion.1 (support_sum hτ)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support (support_smul h))
  exact ⟨σ, hσ, range_comp_subset subset_rfl _⟩

/-- **Homotopic images of chains.**  The images of a chain under homotopic maps differ by a boundary
and a chain in the track of the boundary. -/
theorem exists_sbdry_add_eq_push_sub_push (F : C(ℝ × X, Y)) (z : SChain X (n + 1)) {C : Set X}
    (hC : ∀ τ ∈ (sbdry X n z).support, range τ ⊆ C) :
    ∃ w v, sbdry Y (n + 1) w + v =
        push (F.comp ((ContinuousMap.const X 1).prodMk (.id X))) (n + 1) z -
          push (F.comp ((ContinuousMap.const X 0).prodMk (.id X))) (n + 1) z ∧
      ∀ τ ∈ v.support, range τ ⊆ F '' (univ ×ˢ C) := by
  classical
  let i₀ : C(X, ℝ × X) := (ContinuousMap.const X 0).prodMk (.id X)
  let T : C(ℝ × X, ℝ × X) := ⟨fun p => (1 + p.1, p.2), by fun_prop⟩
  have h := sbdry_prismChain (H := translatePrism (X := X)) n (c := push i₀ (n + 1) z)
    fun σ _ => ⟨ContinuousMap.ext fun t =>
        (translatePrism_half σ Sum.inl 0 rfl (fun _ => rfl) t).trans (by simp),
      fun i => ContinuousMap.ext fun x => by
        simp [translatePrism, Manifold.secondWeight_doubledFace, Manifold.collapse_doubledFace]⟩
  have hm : moveChain (translatePrism (X := X)) (n + 1) = push T (n + 1) := by
    refine schain_hom_ext fun σ => ?_
    simp only [moveChain, linearCombination_single, one_smul, push_single]
    exact congrArg (fun τ => single τ (1 : ℤ)) (ContinuousMap.ext fun t =>
      translatePrism_half σ Sum.inr 1 rfl (fun _ => rfl) t)
  rw [← push_sbdry, hm, push_push] at h
  refine ⟨push F (n + 2) (prismChain translatePrism (n + 1) (push i₀ (n + 1) z)),
    push F (n + 1) (prismChain translatePrism n (push i₀ n (sbdry X n z))), ?_, fun τ hτ => ?_⟩
  · rw [← push_sbdry, ← map_add, h, map_sub, push_push, push_push]
    congr 3
    exact ContinuousMap.ext fun x => congrArg F (by simp [T, i₀])
  · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    obtain ⟨ρ', hρ', h'⟩ := exists_range_subset_of_mem_support_prismChain hρ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hρ')
    rintro _ ⟨t, rfl⟩
    obtain ⟨x, hx⟩ := h' ⟨t, rfl⟩
    exact ⟨ρ t, ⟨mem_univ _, hC σ hσ ⟨_, congrArg Prod.snd hx⟩⟩, rfl⟩

end SingularSubdivision
