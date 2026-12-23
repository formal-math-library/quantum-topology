/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConfigurationSection
import Canon.Lemmas.OblomkovRozansky.KernelColumns
import Canon.Lemmas.OblomkovRozansky.PushLocusTop
import Canon.Lemmas.OblomkovRozansky.Resolution

/-!
# Resolutions of pushed factorisations

A factorisation pushed along a projection resolves, after trivialising `G`, the forms on the
whole space upstairs fixed by the torus of the forgotten copy, and each augmentation of a relative
Koszul model upstairs gives an acyclic map of fixed forms. Chains of stages thus turn a
convolution into the forms on a locus.

## Main results

* `MatrixFactorization.BorelSpace.Projection.locusInvariantsAction_smul`,
  `MatrixFactorization.BorelSpace.Projection.isSemilinearFactor_fixedEnd_of_comp`.
* `MatrixFactorization.RelativeAugmentation.isAcyclicMap_fixedAugmentation`.
* `OblomkovRozansky.exists_convolutionObj_isResolvedBy`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization

open EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (π : BorelSpace.Projection S' S)
  {F : S.Point → ℂ} {Z Z₂ : SubMulAction (EquivGroup G n (ℓ + 1)) S'.Point} {W : Type*}
  [AddCommGroup W] [Module ℂ W] {ρ : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ W}

namespace BorelSpace.Projection

/-- The actions on the invariant forms downstairs and on the fixed forms are compatible. -/
theorem locusInvariantsAction_smul (s : ScaledTorus n ℓ × ℤˣ) (ω : S.InvariantForms)
    (x : π.locusInvariants Z ρ) :
    π.locusInvariantsAction Z ρ s (ω • x) =
      S.invariantAction s ω • π.locusInvariantsAction Z ρ s x :=
  (π.isFixedPart_locusInvariants Z ρ).map_action_smul π.invariantComap_invariantAction
    (locusAction_smul ρ) s ω x

/-- An operator squaring to the pulled back potential squares to the potential on fixed forms. -/
theorem isSemilinearFactor_fixedEnd_of_comp (hF : F ∈ S.leftInvariants)
    {D : Module.End ℂ (S'.LocusForms Z W)}
    (hD : IntertwinesUpTo (S'.locusAction Z ρ) (S'.locusAction Z ρ)
      (degreeCharacter n (ℓ + 1) 1) D)
    (hN : IsSemilinearFactor ScalarForms.parity S'.invariantCe
      (invariantPotential (π.toMorphism.comp_mem_leftInvariants hF)) D) :
    IsSemilinearFactor ScalarForms.parity S.invariantCe (invariantPotential hF) (π.fixedEnd hD) :=
  π.isSemilinearFactor_fixedEnd hD (by rwa [π.toMorphism.invariantComap_invariantPotential hF])

end BorelSpace.Projection

namespace RelativeAugmentation

variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {D : Module.End ℂ (S'.LocusForms Z W)} {Φ : W ≃ₗ[ℂ] (Finset ι → V)}
  {row : ι → S'.leftInvariants}

/-- The fixed augmentation is an acyclic map. -/
theorem isAcyclicMap_fixedAugmentation (hF : F ∈ S.leftInvariants)
    (hM : IsRelativeKoszulModel (π.toMorphism.invariantComap (invariantPotential hF)) D ρ Φ row)
    (hP : IsRelativePresentation S' Z Z₂ row) :
    IsAcyclicMap F (π.locusInvariantsAction Z ρ) (π.locusInvariantsAction Z₂ (bottomAction hM))
      (π.fixedEnd hM.weight) (π.fixedEnd (intertwinesUpTo_bottomTotal hM hP))
      (fixedAugmentation π hM hP) :=
  ⟨isModuleHom_fixedAugmentation π hM hP, fun Q hQ =>
    isTotallyAcyclicFrom_fixedAugmentation π hM hP (parity_invariantPotential hF)
      Q.iSup_weightVectors_generatorAction (intertwinesUpTo_freeTotal hQ)
      (isSemilinearFactor_freeTotal hQ hF)⟩

end RelativeAugmentation

end MatrixFactorization

namespace OblomkovRozansky

open MatrixFactorization EquivariantFactorization

variable {n : ℕ} {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
  (hX : X.LeftTrivial) (hY : Y.LeftTrivial)

/-- A convolution, with `G` trivialised, resolves the fixed forms of its kernel on the whole
space. -/
theorem exists_convolutionObj_isResolvedBy
    (hF : (fun z => potential n ((proj13 n).toMorphism.toFun z)) ∈
      (configurationSpace n 3).leftInvariants) :
    ∃ C : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty (C ≅ convolutionObj X Y) ∧
      C.IsResolvedBy ((proj13 n).locusInvariantsAction ⊤ (convolutionKernel X Y).generatorAction)
        ((proj13 n).fixedEnd
          (intertwinesUpTo_locusTotal (leftTrivial_convolutionKernel hX hY) hF ⊤)) := by
  obtain ⟨C, e, hC⟩ : ∃ (C : MixedFactorization (configurationSpace n 2) (potential n))
      (_ : C ≅ (proj13 n).pushObj (convolutionKernel X Y)), C.LeftTrivial :=
    ⟨_, ((coordinateSection (n := n) (0 : Fin 2)).trivialiseIso _).symm,
      (coordinateSection (n := n) (0 : Fin 2)).trivialise_rep_left _⟩
  refine ⟨C, ⟨e⟩, hC, _, (proj13 n).isModuleHom_pushLocusTop e hC
    (leftTrivial_convolutionKernel hX hY) hF, fun Q hQ => ?_⟩
  exact (proj13 n).isTotallyAcyclicFrom_pushLocusTop e hC (leftTrivial_convolutionKernel hX hY) hF

end OblomkovRozansky
