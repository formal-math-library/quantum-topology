/-
The quantum group in the moduli algebra of genus one near a commuting pair.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily
import Canon.Lemmas.StatementNotions.GenusOne.LoopPoint

/-!
# The quantum group near a commuting pair

Near a pair of commuting points `(x, y)` of the group with `x` in the torus, the matrices of the
loop `x` and those of the boundary in the moduli algebra of genus one are the values of `R₂₁ R`
under two homomorphisms from the quantum group.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_loop_moment`
-/

open IsLocalRing TensorProduct QuantumGroup ChainFactorization ClassicalCharacterVariety
open FurtherTheory.CharacterVariety FurtherNotions.ModuliAlgebra

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q}

/-- **The quantum group in the moduli algebra near a commuting pair** `(x, y)` with `x` in the
torus: the matrices of the loop `x` and of the boundary are those of two homomorphisms `l`, `m`. -/
theorem HalfRMatrix.IsRMatrix.exists_loop_moment (hP : P.IsRMatrix) (hq : G.IsFrobeniusOrder q)
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    {D : RibbonDatum G ℂ q} (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1} (hFr : IsFrobeniusMap D 1 Fr)
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}
    (hχ : relationIdeal (ClassicalFunctions G) 1 ≤ RingHom.ker χ) {t : Multiplicative Λ →* ℂˣ}
    (ht : ∀ f x, φ₀ f = AddMonoidAlgebra.single x 1 →
      χ ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom f) = ((t (.ofAdd x))⁻¹ ^ 2 : ℂˣ))
    {S B : Type*} [CommRing S] [HenselianLocalRing S] [Algebra ℂ S]
    [Algebra (FramedRing (ClassicalFunctions G) 1) S]
    [IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) S]
    (hS : RingHom.ker χ ≤ (maximalIdeal S).comap (algebraMap _ S)) [Ring B] [Algebra ℂ B]
    [Algebra S B] [IsScalarTower ℂ S B] {e : moduliAlgebra D 1 →ₐ[ℂ] B}
    (he : ∀ f, e (Fr f) = algebraMap S B (algebraMap _ S f)) :
    ∃ (l m : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B) (c d : Multiplicative Λ →* Sˣ),
      ((∀ V, secondLeg _ l (P.matrix V) = secondLeg _ e (loopMatrix D 1 (.b 0) V)) ∧
        (∀ y, l (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) =
          algebraMap S B (c (.ofAdd y))) ∧
        ∀ y, residue S (c y) = algebraMap ℂ _ (t y : ℂ)) ∧
      (∀ V, secondLeg _ m (P.matrix V) = secondLeg _ e (momentMatrix D 1 V)) ∧
        (∀ y, m (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) =
          algebraMap S B (d (.ofAdd y))) ∧
        ∀ y, residue S (d y) = 1 := by
  have hl : (.b 0 : SurfaceLoop 1) ∈ ModuliGenerators.positiveLoops 1 := by
    simp [ModuliGenerators.positiveLoops]
  obtain ⟨φ, hφ⟩ := exists_algHom_of_isLoopFamily (D := D) hl (hP.isLoopFamily D)
  obtain ⟨j, hj, hj', -⟩ := P.exists_isClassicalMap hq hFr 0 hφ
  -- the residues are the values at `χ`
  have hres (f) : residue S (algebraMap _ S f) = algebraMap ℂ _ (χ f) := by
    have h : f - algebraMap ℂ _ (χ f) ∈ RingHom.ker χ := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    have h := (residue_eq_zero_iff _).2 (hS h)
    rwa [map_sub, map_sub, sub_eq_zero, ← IsScalarTower.algebraMap_apply] at h
  obtain ⟨l, c, hl₁, hl₂, hl₃⟩ := hP.exists_algHom_of_point hj hj' hφ₀ D
    (isLoopFamily_onEntries e (isLoopFamily_loopMatrix hl))
    (w := (IsScalarTower.toAlgHom ℂ _ S).comp (universalPoint _ 1 (.inl 0)).hom)
    (fun V _ v ψ => by
      obtain ⟨_, h⟩ := hFr
      rw [entriesOf_map]
      exact (congrArg e (h V ‹_› 0 v ψ).1.symm).trans (he _))
    ((Units.map (algebraMap ℂ (ResidueField S)).toMonoidHom).comp t)
    (fun f x hf => (hres _).trans ((congrArg _ (ht f x hf)).trans (by simp)))
  obtain ⟨m, d, hm₁, hm₂, hm₃⟩ := hP.exists_algHom_of_point hj hj' hφ₀ D
    (isLoopFamily_onEntries e (isLoopFamily_momentMatrix D 1))
    (w := (IsScalarTower.toAlgHom ℂ _ S).comp (momentMap (ClassicalFunctions G) 1))
    (fun V _ v ψ => by
      rw [entriesOf_map, ← entriesOf_coeffMatrix_applyₗ]
      refine (congrArg e ?_).trans (he _)
      exact (congrArg (fun X => entriesOf X (ψ ∘ₗ LinearMap.applyₗ (R := ℂ) v))
        (IsFrobeniusMap.map_momentMap hq V hFr hD).symm).trans
          ((entriesOf_map _ _ _).trans (congrArg Fr (entriesOf_map _ _ _)))) 1
    (fun f x hf => (hres _).trans (by
      have h := hχ (Ideal.subset_span ⟨f, rfl⟩)
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at h
      have h1 := CoalgHomClass.counit_comp_apply φ₀ f
      rw [hf, AddMonoidAlgebra.counit_single] at h1
      refine (congrArg _ (h.trans (congrArg _ h1.symm))).trans ?_
      simp))
  exact ⟨l, m, c, d, ⟨hl₁, hl₂, hl₃⟩, hm₁, hm₂, hm₃⟩

end StatementNotions.GenusOne

end
