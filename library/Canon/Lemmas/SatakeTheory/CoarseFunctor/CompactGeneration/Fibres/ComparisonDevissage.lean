import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ComparisonSequence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ConstantAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Devissage

/-!
# The comparison map for all modules over differential operators

Let `h i` be finitely many functions that generate the unit ideal of a flat algebra `C`.  The
comparison map of polynomials with coefficients in `E ⊗ M` and `C ⊗ E ⊗ M` is a quasi-isomorphism on
forms for all modules `M` over differential operators if it is so where one of the `h i` is
invertible and forms with values in `E ⊗ M` are exact for `M` supported on the common zeros.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.subsingleton_tensorProduct`: modules with support.
* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.quasiIso_formsComparison_representation`
-/

universe u v w

open CategoryTheory ClassicalLanglands
open scoped TensorProduct

noncomputable section

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Fibres

/-- Functions that generate the unit ideal of `C` and of which powers kill each element of `N` make
`C ⊗ N` zero. -/
theorem subsingleton_tensorProduct {S C N ι : Type*} [CommRing S] [CommRing C] [Algebra S C]
    [AddCommGroup N] [Module S N] {h : ι → S}
    (hC : Ideal.span (Set.range fun i => algebraMap S C (h i)) = ⊤)
    (hN : ∀ i (n : N), ∃ j, h i ^ j • n = 0) : Subsingleton (C ⊗[S] N) := by
  suffices key : ∀ n : N, (1 : C) ⊗ₜ[S] n = 0 from
    ⟨fun t t' => by
      have h (t : C ⊗[S] N) : t = 0 := by
        induction t using TensorProduct.induction_on with
        | zero => rfl
        | tmul a n => rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', key, smul_zero]
        | add t t' h h' => rw [h, h', add_zero]
      rw [h t, h t']⟩
  intro n
  choose j hj using fun i => hN i n
  choose i hi using fun x : Set.range fun i => algebraMap S C (h i) => x.2
  have h₁ : (1 : C) ∈ LinearMap.ker (LinearMap.toSpanSingleton C (C ⊗[S] N) (1 ⊗ₜ n)) := by
    refine (Ideal.span_le.2 ?_ : Ideal.span (Set.range fun x => x.1 ^ j (i x)) ≤ _)
      (Ideal.span_range_pow_eq_top _ hC (fun x => j (i x)) ▸ Submodule.mem_top)
    rintro _ ⟨x, rfl⟩
    have h₂ : algebraMap S C (h (i x) ^ j (i x)) ⊗ₜ[S] n = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, hj, TensorProduct.tmul_zero]
    rw [map_pow] at h₂
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (congrArg (fun a => (a ^ j (i x)) ⊗ₜ[S] n) (hi x)).symm.trans h₂
  simpa using h₁

namespace PolynomialExtension

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L]
  [LieRingModule L A] [LieRinehartRing A L] [Module.Finite A L] [Module.Free A L]
  {S C D E : Type w} [CommRing S] [Algebra A S] [LieRingModule L S] [IsFlatConnection A L S]
  [CommRing C] [Algebra A C] [Algebra S C] [IsScalarTower A S C] [LieRingModule L C]
  [IsEquivariantModule C L C] [IsEquivariantModule S L C] [IsFlatConnection A L C]
  [Module.Flat S C] [Ring D] {n : ℕ} (Φ : DifferentialFrame S D n) (ρ : ConstantAction A S L D)
  (hρ : ρ.coeff = Φ.coeff) [AddCommGroup E] [Module S E] [Module.Flat S E] [Module A E]
  [IsScalarTower A S E] [LieRingModule L E] [IsEquivariantModule S L E] [IsFlatConnection A L E]
  {ι κ σ : Type} [Fintype ι] [Fintype κ] [Finite σ] (c : ι → oneCocycles A L S)
  (y : ι → C) (l : κ → oneCocycles A L C)
  (hy : ∀ (x : L) j, ⁅x, y j⁆ = algebraMap S C ((c j).1 x)) (h : σ → S)

include hρ in
/-- **Dévissage of the comparison map.** -/
theorem quasiIso_formsComparison_representation
    (hC : Ideal.span (Set.range fun i => algebraMap S C (h i)) = ⊤)
    (hunit : ∀ (i : σ) (M : Type w) [AddCommGroup M] [Module D M],
      (Function.Bijective fun t : E ⊗[S] ρ.Representation M => h i • t) →
        QuasiIso (formsComparison c y l (E ⊗[S] ρ.Representation M) hy))
    (htorsion : ∀ (M : Type w) [AddCommGroup M] [Module D M],
      (∀ (i : σ) (m : M), ∃ j : ℕ, Φ.coeff (h i ^ j) • m = 0) →
        (formsComplex A ℤ L (PolynomialExtension c (E ⊗[S] ρ.Representation M))).Acyclic)
    (M : Type w) [AddCommGroup M] [Module D M] :
    QuasiIso (formsComparison c y l (E ⊗[S] ρ.Representation M) hy) := by
  have hmap {M M' : Type w} [AddCommGroup M] [Module D M] [AddCommGroup M'] [Module D M']
      (f : M →ₗ[D] M') : IsHorizontal ℤ L ((ρ.map f).lTensor E) :=
    ⟨Fibres.map_lie (fun _ _ => rfl) (ρ.map_lie f), fun r t => map_zsmul _ r t⟩
  refine Φ.forall_of_devissage h
    (fun M _ _ => QuasiIso (formsComparison c y l (E ⊗[S] ρ.Representation M) hy))
    (fun f g hf hfg hg h₂ h₃ => ?_) (fun f g hf hfg hg h₁ h₃ => ?_) (fun i M _ _ hM => ?_)
    (fun M _ _ hM => ?_) M
  · exact quasiIso_formsComparison_left c y l hy (hmap f) (hmap g)
      (Module.Flat.lTensor_preserves_injective_linearMap (ρ.map f) hf)
      (lTensor_exact E (f := ρ.map f) (g := ρ.map g) hfg hg)
      (LinearMap.lTensor_surjective E (g := ρ.map g) hg) h₂ h₃
  · exact quasiIso_formsComparison_middle c y l hy (hmap f) (hmap g)
      (Module.Flat.lTensor_preserves_injective_linearMap (ρ.map f) hf)
      (lTensor_exact E (f := ρ.map f) (g := ρ.map g) hfg hg)
      (LinearMap.lTensor_surjective E (g := ρ.map g) hg) h₁ h₃
  · have hb : Function.Bijective (DistribSMul.toLinearMap S (ρ.Representation M) (h i)) := by
      rw [← hρ] at hM
      exact hM
    let e := (LinearEquiv.ofBijective _ hb).lTensor E
    have he : ⇑e = fun t => h i • t :=
      funext (LinearMap.congr_fun (LinearMap.lTensor_smul_action E _ (h i)))
    exact hunit i M (he ▸ e.bijective)
  · have hE (i : σ) (t : E ⊗[S] ρ.Representation M) : ∃ j, h i ^ j • t = 0 := by
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, smul_zero _⟩
      | tmul e m =>
        obtain ⟨j, hj⟩ := hM i (ρ.toRepresentation.symm m)
        rw [← hρ] at hj
        have hj : h i ^ j • m = 0 := hj
        exact ⟨j, by rw [← TensorProduct.tmul_smul, hj, TensorProduct.tmul_zero]⟩
      | add t t' ht ht' =>
        obtain ⟨j, hj⟩ := ht
        obtain ⟨j', hj'⟩ := ht'
        exact ⟨j' + j, by rw [smul_add, pow_add, mul_smul, hj, smul_zero, zero_add, mul_comm,
          mul_smul, hj', smul_zero]⟩
    have := subsingleton_tensorProduct hC hE
    have (p : ℕ) : Subsingleton (L [⋀^Fin p]→ₗ[A]
        PolynomialExtension l (C ⊗[S] (E ⊗[S] ρ.Representation M))) :=
      ⟨fun θ θ' => AlternatingMap.ext fun v => ext fun m => Subsingleton.elim _ _⟩
    exact (quasiIso_iff _).2 fun i => (quasiIsoAt_iff_exactAt _ i (htorsion M hM i)).2
      (acyclic_forms_iff.2 ⟨fun θ _ => Subsingleton.elim _ _, fun p θ _ =>
        ⟨0, Subsingleton.elim _ _⟩⟩ i)

end PolynomialExtension

end SatakeTheory.CoarseFunctor.Fibres
