import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ComparisonDevissage

/-!
# Finitely generated cohomology of forms on fibres

Let a Lie–Rinehart ring `L` act on `S`, on a flat `S`-algebra `C`, on a finitely generated flat
module `E` and on a ring `D` of differential operators of `S`.  If the comparison map of `C` with
polynomials in central variables is a quasi-isomorphism, the cohomology of forms with values in
`C ⊗ E ⊗ D` is finitely generated over `D` acting from the right.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.finite_homology_of_quasiIso`
* `SatakeTheory.CoarseFunctor.Fibres.finite_homology_representation`
-/

universe u v w t

open CategoryTheory ClassicalLanglands
open scoped TensorProduct

noncomputable section

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Fibres

attribute [local instance] rightModule rightModule_smulCommClass rightModule_isHorizontalSMul

/-- The tensor product of a finitely generated module with one that is finitely generated from the
right is finitely generated from the right. -/
theorem finite_tensorProduct {S E N R : Type*} [CommRing S] [AddCommGroup E] [Module S E]
    [Module.Finite S E] [AddCommGroup N] [Module S N] [Ring R] [Module Rᵐᵒᵖ N]
    [SMulCommClass S Rᵐᵒᵖ N] [Module.Finite Rᵐᵒᵖ N] : Module.Finite Rᵐᵒᵖ (E ⊗[S] N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S E
  let g : (Fin n → N) →ₗ[Rᵐᵒᵖ] E ⊗[S] N :=
    { toFun := fun v => ∑ i, f (Pi.single i 1) ⊗ₜ v i
      map_add' := fun v w => by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, op_smul_tmul] }
  refine Module.Finite.of_surjective g fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero g⟩
  | tmul e n =>
    obtain ⟨a, rfl⟩ := hf e
    refine ⟨fun i => a i • n, ?_⟩
    change ∑ i, f (Pi.single i 1) ⊗ₜ[S] (a i • n) = f a ⊗ₜ[S] n
    simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, ← map_smul, ← map_sum,
      ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  | add t t' h h' =>
    obtain ⟨v, rfl⟩ := h
    obtain ⟨v', rfl⟩ := h'
    exact ⟨v + v', map_add g v v'⟩

namespace PolynomialExtension

variable {A : Type u} [CommRing A] [Algebra ℚ A] {L : Type v} [LieRing L] [Module A L]
  [LieRingModule L A] [LieRinehartRing A L] [Module.Finite A L] [Module.Free A L]
  {S C N : Type w} [CommRing S] [Algebra A S] [LieRingModule L S]
  [CommRing C] [Algebra A C] [Algebra S C] [IsScalarTower A S C] [LieRingModule L C]
  [IsEquivariantModule C L C] [IsEquivariantModule S L C] [IsFlatConnection A L C]
  [AddCommGroup N] [Module A N] [Module S N] [IsScalarTower A S N] [LieRingModule L N]
  [IsEquivariantModule S L N] [IsFlatConnection A L N]
  {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → oneCocycles A L S)
  (y : ι → C) (l : Unit → oneCocycles A L C)
  (hy : ∀ (x : L) j, ⁅x, y j⁆ = algebraMap S C ((c j).1 x))
  {R : Type t} [Ring R] [IsNoetherianRing Rᵐᵒᵖ] [Module Rᵐᵒᵖ N] [Module.Finite Rᵐᵒᵖ N]
  [SMulCommClass A Rᵐᵒᵖ N] [SMulCommClass S Rᵐᵒᵖ N] [IsHorizontalSMul Rᵐᵒᵖ L N]

/-- **Finitely generated cohomology by comparison** with polynomials in variables that have dual
central elements. -/
theorem finite_homology_of_quasiIso {z : ι → L} (hz : ∀ (x : L) i, ⁅x, z i⁆ = 0)
    (hc : ∀ i j, (c i).1 (z j) = if i = j then 1 else 0) (hN : ∀ i (n : N), ⁅z i, n⁆ = 0)
    (h : QuasiIso (formsComparison c y l N hy)) (p : ℕ) :
    Module.Finite Rᵐᵒᵖ ((formsComplex A Rᵐᵒᵖ L (C ⊗[S] N)).homology p) := by
  have h₁ := (isOntoOnForms_constants c N hz hc hN).finite_homology
    (isHorizontal_constants (Λ := Rᵐᵒᵖ) c N) finite_homology_forms
  have h₂ : IsOntoOnForms L (comparison c y l N) := (isOntoOnForms_iff _).2 fun p =>
    (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyMap (formsComparison c y l N hy) p)).1
      inferInstance
  exact finite_homology (c := l)
    (h₂.finite_homology (isHorizontal_comparison c y l hy op_smul_tmul) h₁) p

end PolynomialExtension

section Representation

open PolynomialExtension

variable {A : Type u} [CommRing A] [Algebra ℚ A] {L : Type v} [LieRing L] [Module A L]
  [LieRingModule L A] [LieRinehartRing A L] [Module.Finite A L] [Module.Free A L]
  {S C D E : Type w} [CommRing S] [Algebra A S] [LieRingModule L S] [IsFlatConnection A L S]
  [CommRing C] [Algebra A C] [Algebra S C] [IsScalarTower A S C] [LieRingModule L C]
  [IsEquivariantModule C L C] [IsEquivariantModule S L C] [IsFlatConnection A L C]
  [Module.Flat S C] [Ring D] [IsNoetherianRing Dᵐᵒᵖ] {n : ℕ} (Φ : DifferentialFrame S D n)
  (ρ : ConstantAction A S L D) (hρ : ρ.coeff = Φ.coeff) [AddCommGroup E] [Module S E]
  [Module.Finite S E] [Module.Flat S E] [Module A E] [IsScalarTower A S E] [LieRingModule L E]
  [IsEquivariantModule S L E] [IsFlatConnection A L E]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] [Finite σ] (c : ι → oneCocycles A L S) (y : ι → C)
  (l : Unit → oneCocycles A L C) (hy : ∀ (x : L) j, ⁅x, y j⁆ = algebraMap S C ((c j).1 x))
  (h : σ → S)

include hρ in
/-- **Finitely generated cohomology on fibres**, if the comparison map is a quasi-isomorphism on
modules on which one of the functions `h i` is invertible and forms with values in `E ⊗ M` are exact
for the modules `M` supported where all of them vanish. -/
theorem finite_homology_representation {z : ι → L} (hz : ∀ (x : L) i, ⁅x, z i⁆ = 0)
    (hc : ∀ i j, (c i).1 (z j) = if i = j then 1 else 0) (hE : ∀ i (e : E), ⁅z i, e⁆ = 0)
    (hD : ∀ i, ρ.field (z i) = 0)
    (hC : Ideal.span (Set.range fun i => algebraMap S C (h i)) = ⊤)
    (hunit : ∀ (i : σ) (M : Type w) [AddCommGroup M] [Module D M],
      (Function.Bijective fun t : E ⊗[S] ρ.Representation M => h i • t) →
        QuasiIso (formsComparison c y l (E ⊗[S] ρ.Representation M) hy))
    (htorsion : ∀ (M : Type w) [AddCommGroup M] [Module D M],
      (∀ (i : σ) (m : M), ∃ j : ℕ, Φ.coeff (h i ^ j) • m = 0) →
        (formsComplex A ℤ L (E ⊗[S] ρ.Representation M)).Acyclic) (p : ℕ) :
    Module.Finite Dᵐᵒᵖ
      ((formsComplex A Dᵐᵒᵖ L (C ⊗[S] (E ⊗[S] ρ.Representation D))).homology p) := by
  have hN (M : Type w) [AddCommGroup M] [Module D M] (i : ι) (t : E ⊗[S] ρ.Representation M) :
      ⁅z i, t⁆ = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => exact lie_zero _
    | tmul e m =>
      have hm : ⁅z i, m⁆ = 0 := (congrArg (· • m) (hD i)).trans (zero_smul D m)
      rw [lie_tmul, hE, hm, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    | add t t' ht ht' => rw [lie_add, ht, ht', add_zero]
  have : Module.Finite Dᵐᵒᵖ (ρ.Representation D) := .of_surjective
    (LinearMap.toSpanSingleton Dᵐᵒᵖ (ρ.Representation D) (ρ.toRepresentation 1))
    fun d => ⟨.op (ρ.toRepresentation.symm d), one_mul (ρ.toRepresentation.symm d)⟩
  have := finite_tensorProduct (S := S) (E := E) (N := ρ.Representation D) (R := D)
  exact finite_homology_of_quasiIso c y l hy hz hc (hN D)
    (quasiIso_formsComparison_representation Φ ρ hρ c y l hy h hC hunit (fun M _ _ hM =>
      (isOntoOnForms_constants c _ hz hc (hN M)).acyclic (Λ := ℤ)
        (fun x n => (lie_monomial_zero x n).symm) (htorsion M hM)) D) p

end Representation

end SatakeTheory.CoarseFunctor.Fibres
