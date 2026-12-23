import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellCharacters
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeSections
import Canon.Lemmas.MainEquivalence.ParabolicComodules.SemiInvariants

/-!
# The degrees of the functions on the cone of a highest weight vector

## Main results

* `MainEquivalence.IsCellFunction.coeff_eq`: no function has a negative degree, and the functions of
  degree zero are constant.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {l : X →+ ℤ} (hH : IsReductive k H) (B : BorelTorus k H X)
  (hl : B.IsDominant l)

include hH hl

/-- The cone has no functions of negative degree, and those of degree zero are constant. -/
theorem IsCellFunction.coeff_eq {d : H} {g : GroupLike k (ParabolicFunctions B.torus l)}
    (hd : IsCellFunction B.torus l d g) {μ : X} (hμ : B.torus d = AddMonoidAlgebra.single μ 1)
    (hlμ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c μ = 0))
    (hl₀ : ∃ α ∈ B.roots, l α ≠ 0) {F : H ⊗[k] AddMonoidAlgebra k ℤ}
    (hF : F ∈ rightInvariants (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l)) g)) :
    (∀ n < 0, FDComod.monoidAlgebraCoeffs H F n = 0) ∧
      ∃ a, FDComod.monoidAlgebraCoeffs H F 0 = algebraMap k H a := by
  have := isDomain_of_connectedSpace k H
  have hF' := mem_rightInvariants_graphHom.1 hF
  obtain ⟨ω, hω, hωv⟩ := exists_weightHom B.torus l
  have hωg : (ω g).toAdd = μ := AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k))
    ((hω d g hd.mk_eq).symm.trans hμ)
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  have hdom {χ : GroupLike k (ParabolicFunctions B.torus l)} {f : H} (hf₀ : f ≠ 0)
      (hf : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor H
        (Coalgebra.comul f) = f ⊗ₜ[k] (χ : ParabolicFunctions B.torus l)) :
      B.IsDominantWeight (ω χ).toAdd := by
    obtain ⟨V, _, v, -, hv, hvχ, -⟩ := exists_simple_of_semiInvariant hH B hl hf₀ hf
    exact BorelTorus.isDominantWeight_of_isHighestWeight D
      ⟨_, isStableLine_of_coact_eq hH B hl hv hvχ,
        (Submodule.span_singleton_le_iff_mem _ _).2 (hωv χ V v hvχ)⟩
  refine ⟨fun n hn => by_contra fun h => ?_, ?_⟩
  · have h1 := hdom h (hF' n)
    have h2 := hdom hd.ne_zero hd.lTensor_comul
    rw [map_zpow, toAdd_zpow, hωg] at h1
    rw [hωg] at h2
    obtain ⟨b, hb, hR⟩ := D.exists_hasBasedRootDatum
    have h3 (i : ι) (hi : b.IsPos i) : l (R.root i) = 0 := by
      have hi' : R.root i ∈ B.positiveRoots := D.positiveRoots_eq hb ▸ Set.mem_image_of_mem _ hi
      have h4 := h1 _ ⟨_, hi', hR.isCoroot i⟩
      rw [map_zsmul, smul_eq_mul] at h4
      exact (hlμ _ hi' _ (hR.isCoroot i)).2
        (le_antisymm (nonpos_of_mul_nonneg_right h4 hn) (h2 _ ⟨_, hi', hR.isCoroot i⟩))
    obtain ⟨α, hα, hlα⟩ := hl₀
    obtain ⟨i, rfl⟩ := hR.range_root.symm ▸ hα
    by_cases hi : b.IsPos i
    · exact hlα (h3 i hi)
    · let := R.indexNeg
      have h4 := h3 _ ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi)
      simp at h4
      exact hlα h4
  · have h0 : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor k
        ((𝟙_ (FDComod k H)).coact (1 : k)) =
          (1 : k) ⊗ₜ[k] ((g ^ (0 : ℤ) : GroupLike k _) : ParabolicFunctions B.torus l) := by
      refine (congrArg _ (FDComod.unitObj_coact_apply 1)).trans ?_
      rw [LinearMap.lTensor_tmul, zpow_zero]
      exact congrArg _ (map_one (Ideal.Quotient.mk _))
    obtain ⟨ξ, hξ, -⟩ := existsUnique_dual_eq hH B hl (V := 𝟙_ (FDComod k H)) one_ne_zero h0 (hF' 0)
    refine ⟨ξ (1 : k), hξ.symm.trans ?_⟩
    refine (congrArg _ (congrArg _ (FDComod.unitObj_coact_apply 1))).trans ?_
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Algebra.algebraMap_eq_smul_one]

end MainEquivalence
