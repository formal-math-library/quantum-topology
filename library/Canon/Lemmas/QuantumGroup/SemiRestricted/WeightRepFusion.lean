/-
The multiplicities of the tensor products of simple weight modules of generic degree of the
semi-restricted quantum group of `sl(2)`.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepModules
import Canon.Lemmas.QuantumGroup.SemiRestricted.Fusion

/-!
# The constant `r⁻²` of the state sum

In generic degrees every multiplicity of a simple module in a tensor product of two simple
modules is `1`, so that `r² = ∑ᵢⱼ` of them: the constant `b = r⁻²` satisfies the fusion condition
of the state sum of Geer, Patureau-Mirand and Turaev.

## Main results

* `QuantumGroup.SemiRestricted.WeightRep.finrank_hom_typical_tensor`: the multiplicity is `1`.
* `QuantumGroup.SemiRestricted.WeightRep.sum_inv_sq_finrank`: the fusion condition for `r⁻²`.
-/

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace SemiRestricted

namespace WeightRep

open UnrolledSl2 (rootQ)

variable {r : ℕ} [NeZero r]

/-- The tensor product of two modules `V_α`, `V_β` is the restriction of that of the unrolled
quantum group. -/
theorem typical_tensor_rho (α β : ℂ) (a : QuantumSlTwo (rootQ r)) :
    (typical r α ⊗ typical r β).obj.ρ a =
      (UnrolledSl2.typicalModule r α ⊗ UnrolledSl2.typicalModule r β).obj.ρ
        (toUnrolled (rootQ r) a) :=
  AlgHom.congr_fun
    (tensorRep_comp_toUnrolled (Δ := Bialgebra.comulAlgHom ℂ (QuantumSlTwo (rootQ r)))
      (UnrolledSl2.typicalModule r α).obj.ρ (UnrolledSl2.typicalModule r β).obj.ρ
      (QuantumSlTwo.comul_E _) (QuantumSlTwo.comul_F _) (QuantumSlTwo.comul_K _)) a

/-- For `β`, `α + β` not integers and `γ ∈ α + β + r - 1 + 2ℤ` the morphisms
`V_γ → V_α ⊗ V_β` form a line. -/
theorem finrank_hom_typical_tensor {α β γ : ℂ} (hβ : ∀ n : ℤ, β ≠ n)
    (hαβ : ∀ n : ℤ, α + β ≠ n) (a : ℤ) (hγ : γ = α + β + r - 1 + 2 * a) :
    Module.finrank ℂ (typical r γ ⟶ typical r α ⊗ typical r β) = 1 := by
  obtain ⟨f₀, hne, hcomm, huniq⟩ := exists_eq_smul_intertwiner (r := r) hβ hαβ a hγ
  obtain ⟨h1, h2, h3, -⟩ := toUnrolled_generators (q := rootQ r)
  let T : (typical r γ).obj.V →ₗ[ℂ] (typical r α ⊗ typical r β).obj.V := f₀
  have key : ∀ (b : QuantumSlTwo (rootQ r)) (u : UnrolledSl2 ℂ (rootQ r)),
      toUnrolled (rootQ r) b = u →
      f₀ ∘ₗ (UnrolledSl2.typicalModule r γ).obj.ρ u =
        (UnrolledSl2.typicalModule r α ⊗ UnrolledSl2.typicalModule r β).obj.ρ u ∘ₗ f₀ →
      T ∘ₗ (typical r γ).obj.ρ b = (typical r α ⊗ typical r β).obj.ρ b ∘ₗ T := by
    intro b u hu hc
    subst hu
    rw [typical_tensor_rho]
    exact hc
  let F₀ : typical r γ ⟶ typical r α ⊗ typical r β :=
    ObjectProperty.homMk ⟨T, (hopfGenerators r).isRepHom_of_comm
      (key _ _ h1 (hcomm _ (Set.mem_insert _ _)))
      (key _ _ h2 (hcomm _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (key _ _ h3 (hcomm _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))⟩
  refine (finrank_eq_one_iff_of_nonzero' F₀
    fun h0 => hne (congrArg (fun t : typical r γ ⟶ _ => t.hom.1) h0)).mpr fun w => ?_
  obtain ⟨c, hc⟩ := huniq w.hom.1 fun u hu => by
    rcases hu with rfl | rfl | rfl
    · have h := w.hom.2 (QuantumSlTwo.E (rootQ r))
      rw [typical_tensor_rho, h1] at h
      rw [← h1] at h ⊢
      exact h
    · have h := w.hom.2 (QuantumSlTwo.F (rootQ r))
      rw [typical_tensor_rho, h2] at h
      rw [← h2] at h ⊢
      exact h
    · have h := w.hom.2 (QuantumSlTwo.K (rootQ r))
      rw [typical_tensor_rho, h3] at h
      rw [← h3] at h ⊢
      exact h
  exact ⟨c, ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext hc.symm)⟩

/-- The constant `r⁻²` satisfies `b(V) = ∑ b(V₁) b(V₂) dim Hom (V, V₁ ⊗ V₂)` for the simple modules
`V` of a degree `g₁ + g₂` with `g₁`, `g₂`, `g₁ + g₂` generic. -/
theorem sum_inv_sq_finrank {g₁ g₂ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h₂ : g₂ ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (h₁₂ : g₁ + g₂ ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (α β : Fin r → ℂ) (hα : ∀ i, ((α i + r - 1 : ℂ) : ℂ ⧸ _) = g₁)
    (hβ : ∀ i, ((β i + r - 1 : ℂ) : ℂ ⧸ _) = g₂) {V : WeightRep r}
    (hdeg : hasDegree r (g₁ + g₂) V) (hV : ModifiedTrace.IsSimple ℂ V) :
    ((r : ℂ) ^ 2)⁻¹ = ∑ i, ∑ j, ((r : ℂ) ^ 2)⁻¹ * ((r : ℂ) ^ 2)⁻¹ *
      (Module.finrank ℂ (V ⟶ typical r (α i) ⊗ typical r (β j)) : ℂ) := by
  have hr : 0 < r := NeZero.pos r
  obtain ⟨γ, hγ, hγg, ⟨e⟩⟩ := exists_iso_typical_of_isSimple hr h₁₂ hdeg hV
  have hone : ∀ i j, Module.finrank ℂ (V ⟶ typical r (α i) ⊗ typical r (β j)) = 1 := by
    intro i j
    have hsum : ((α i + r - 1 + (β j + r - 1) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
        g₁ + g₂ := by
      rw [QuotientAddGroup.mk_add, hα i, hβ j]
    rw [← hγg, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hsum
    obtain ⟨n, hn⟩ := hsum
    rw [zsmul_eq_mul] at hn
    rw [LinearEquiv.finrank_eq (Linear.homCongr ℂ e (Iso.refl _))]
    refine finrank_hom_typical_tensor (parameter_ne_intCast h₂ (hβ j))
      (fun m hm => hγ (m + r - 1 + n * 2) ?_) n ?_
    · push_cast
      linear_combination hm - hn
    · linear_combination -hn
  have hr2 : ((r : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hr.ne')
  simp only [hone, Nat.cast_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

end WeightRep

end SemiRestricted

end QuantumGroup
