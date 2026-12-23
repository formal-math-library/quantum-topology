/-
The multiplicities of the tensor products of the modules `V_α` over `U_q sl(2)`.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.Simples
import Canon.Lemmas.QuantumGroup.UnrolledTensorDecomposition

/-!
# Fusion of the generic modules over `U_q sl(2)`

For `β`, `γ` and `α + β` not integers the linear maps `V_γ → V_α ⊗ V_β` commuting with `E`, `F`,
`K` form a line when `γ - (α + β + r - 1)` is an even integer and are zero otherwise: this is the
tensor product formula of Geer, Patureau-Mirand and Turaev for the algebra without `H`, by which
the constant `r⁻²` is a map `b` as in their state sum.

## Main results

* `QuantumGroup.SemiRestricted.exists_eq_smul_intertwiner`: the multiplicity is `1`.
* `QuantumGroup.SemiRestricted.intertwiner_eq_zero`: or `0`.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2 UnrolledSl2.WeightModuleB

variable {r : ℕ} [NeZero r] {α β γ : ℂ}

/-- A map `V_γ → V_α ⊗ V_β` commuting with `E`, `F`, `K`, in the decomposition of the target: it
is a multiple of the inclusions of the summands congruent to `γ` modulo `2 r`. -/
theorem intertwiner_eq_sum (hαβ : ∀ a : ℤ, α + β ≠ a)
    (ι : ∀ j : Fin r, typicalModule r (α + β + r - 1 - 2 * (j : ℕ)) ⟶
      typicalModule r α ⊗ typicalModule r β)
    (π : ∀ j : Fin r, typicalModule r α ⊗ typicalModule r β ⟶
      typicalModule r (α + β + r - 1 - 2 * (j : ℕ)))
    (h3 : ∑ j, π j ≫ ι j = 𝟙 (typicalModule r α ⊗ typicalModule r β))
    (f : (Fin r → ℂ) →ₗ[ℂ] (typicalModule r α ⊗ typicalModule r β).obj.V)
    (hf : ∀ g ∈ ({E, F, K} : Set (UnrolledSl2 ℂ (rootQ r))),
      f ∘ₗ (typicalModule r γ).obj.ρ g =
        (typicalModule r α ⊗ typicalModule r β).obj.ρ g ∘ₗ f) :
    ∃ c : Fin r → ℂ, f = ∑ j, c j • (ι j).hom.1 ∧
      ∀ j, c j ≠ 0 → ∃ m : ℤ, α + β + r - 1 - 2 * ((j : ℕ) : ℂ) = γ + 2 * r * m := by
  have hr : 0 < r := NeZero.pos r
  have hδ : ∀ (j : Fin r) (a : ℤ), α + β + r - 1 - 2 * ((j : ℕ) : ℂ) ≠ a := fun j a h =>
    hαβ (a - r + 1 + 2 * (j : ℕ)) (by push_cast; linear_combination h)
  have hπf : ∀ (j : Fin r), ∀ g ∈ ({E, F, K} : Set (UnrolledSl2 ℂ (rootQ r))),
      ((π j).hom.1 ∘ₗ f) ∘ₗ (typicalModule r γ).obj.ρ g =
        (typicalModule r (α + β + r - 1 - 2 * (j : ℕ))).obj.ρ g ∘ₗ ((π j).hom.1 ∘ₗ f) := by
    intro j g hg
    rw [LinearMap.comp_assoc, hf g hg, ← LinearMap.comp_assoc, (π j).hom.2 g,
      LinearMap.comp_assoc]
  refine ⟨fun j => ((π j).hom.1 ∘ₗ f) (Pi.single ⟨0, hr⟩ 1) ⟨0, hr⟩, ?_, fun j hj => ?_⟩
  · refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun (congrArg (fun φ : typicalModule r α ⊗ typicalModule r β ⟶
      typicalModule r α ⊗ typicalModule r β => φ.hom.1) h3) (f x)
    rw [sum_hom_apply] at h
    refine ((h.trans rfl).symm.trans (Finset.sum_congr rfl fun j _ => ?_)).trans
      (LinearMap.sum_apply Finset.univ _ x).symm
    have h2 := LinearMap.congr_fun (typicalModule_linearMap_eq hr (hδ j)
      (hπf j E (Set.mem_insert _ _)) (hπf j F (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) x
    rw [LinearMap.smul_apply]
    change (ι j).hom.1 ((π j).hom.1 (f x)) = _
    exact (congrArg (ι j).hom.1 h2).trans ((ι j).hom.1.map_smul _ x)
  · refine exists_eq_add_of_linearMap_ne_zero hr (hδ j) (hπf j E (Set.mem_insert _ _))
      (hπf j F (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (hπf j K (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))) fun h => hj ?_
    dsimp only
    rw [h]
    rfl

/-- For `γ - (α + β + r - 1)` an even integer the maps `V_γ → V_α ⊗ V_β` commuting with `E`, `F`
and `K` are the multiples of one non-zero map. -/
theorem exists_eq_smul_intertwiner (hβ : ∀ a : ℤ, β ≠ a) (hαβ : ∀ a : ℤ, α + β ≠ a) (a : ℤ)
    (hγ : γ = α + β + r - 1 + 2 * a) :
    ∃ f₀ : (Fin r → ℂ) →ₗ[ℂ] (typicalModule r α ⊗ typicalModule r β).obj.V, f₀ ≠ 0 ∧
      (∀ g ∈ ({E, F, K} : Set (UnrolledSl2 ℂ (rootQ r))),
        f₀ ∘ₗ (typicalModule r γ).obj.ρ g =
          (typicalModule r α ⊗ typicalModule r β).obj.ρ g ∘ₗ f₀) ∧
      ∀ f : (Fin r → ℂ) →ₗ[ℂ] (typicalModule r α ⊗ typicalModule r β).obj.V,
        (∀ g ∈ ({E, F, K} : Set (UnrolledSl2 ℂ (rootQ r))),
          f ∘ₗ (typicalModule r γ).obj.ρ g =
            (typicalModule r α ⊗ typicalModule r β).obj.ρ g ∘ₗ f) →
        ∃ c : ℂ, f = c • f₀ := by
  have hr : 0 < r := NeZero.pos r
  obtain ⟨ι, π, h1, -, h3⟩ := exists_typicalModule_tensor_decomposition (r := r) α (Or.inl hβ) hαβ
  obtain ⟨j, ⟨m, hm⟩, huniq⟩ := existsUnique_shift (r := r) hr (0 : ℂ) (-a)
  have hj : α + β + r - 1 - 2 * ((j : ℕ) : ℂ) = γ + 2 * r * m := by
    push_cast at hm
    linear_combination hm - hγ
  obtain ⟨hE, hK, -⟩ := typicalModule_rho_add hr.ne' γ m
  have hg : ∀ g ∈ ({E, F, K} : Set (UnrolledSl2 ℂ (rootQ r))),
      (typicalModule r (α + β + r - 1 - 2 * (j : ℕ))).obj.ρ g = (typicalModule r γ).obj.ρ g := by
    rintro g (rfl | rfl | rfl)
    · rw [highestWeightRep_E, highestWeightRep_E, hj, hE]
    · rw [highestWeightRep_F, highestWeightRep_F]
    · rw [highestWeightRep_K, highestWeightRep_K, hj, hK]
  refine ⟨(ι j).hom.1, fun h0 => ?_, fun g hgm => ?_, fun f hf => ?_⟩
  · have h := LinearMap.congr_fun (congrArg (fun φ : typicalModule r (α + β + r - 1 - 2 * (j : ℕ)) ⟶
      typicalModule r (α + β + r - 1 - 2 * (j : ℕ)) => φ.hom.1) (h1 j))
      (Pi.single ⟨0, hr⟩ 1)
    change (π j).hom.1 ((ι j).hom.1 (Pi.single ⟨0, hr⟩ 1)) = Pi.single ⟨0, hr⟩ 1 at h
    rw [h0, LinearMap.zero_apply, map_zero] at h
    have h' : (0 : ℂ) = (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) ⟨0, hr⟩ := congrFun h ⟨0, hr⟩
    simp at h'
  · rw [← hg g hgm]
    exact (ι j).hom.2 g
  · obtain ⟨c, hc, hcj⟩ := intertwiner_eq_sum hαβ ι π h3 f hf
    refine ⟨c j, hc.trans (Finset.sum_eq_single j (fun i _ hi => ?_) fun h => ?_)⟩
    · by_contra h
      obtain ⟨m', hm'⟩ := hcj i fun h0 => h (by rw [h0, zero_smul])
      exact hi (huniq i ⟨m', by push_cast; linear_combination hγ + hm'⟩)
    · exact absurd (Finset.mem_univ _) h

/-- For `γ - (α + β + r - 1)` not an even integer every map `V_γ → V_α ⊗ V_β` commuting with `E`,
`F` and `K` is zero. -/
theorem intertwiner_eq_zero (hβ : ∀ a : ℤ, β ≠ a) (hαβ : ∀ a : ℤ, α + β ≠ a)
    (hγ : ∀ a : ℤ, γ ≠ α + β + r - 1 + 2 * a)
    (f : (Fin r → ℂ) →ₗ[ℂ] (typicalModule r α ⊗ typicalModule r β).obj.V)
    (hf : ∀ g ∈ ({E, F, K} : Set (UnrolledSl2 ℂ (rootQ r))),
      f ∘ₗ (typicalModule r γ).obj.ρ g =
        (typicalModule r α ⊗ typicalModule r β).obj.ρ g ∘ₗ f) :
    f = 0 := by
  obtain ⟨ι, π, -, -, h3⟩ := exists_typicalModule_tensor_decomposition (r := r) α (Or.inl hβ) hαβ
  obtain ⟨c, hc, hcj⟩ := intertwiner_eq_sum hαβ ι π h3 f hf
  refine hc.trans (Finset.sum_eq_zero fun j _ => ?_)
  by_contra h
  obtain ⟨m, hm⟩ := hcj j fun h0 => h (by rw [h0, zero_smul])
  exact hγ (-(j : ℤ) - r * m) (by push_cast; linear_combination -hm)

end SemiRestricted

end QuantumGroup
