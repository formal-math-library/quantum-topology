import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.ColourPoles
import Canon.Lemmas.MainEquivalence.HighestParts.HighestValues
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.HighestKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelPoles

/-!
# The poles of kernels of exterior products

At a chain where the kernel of an exterior product of irreducible representations of the dual group
does not vanish, the first bundle is a modification of the last one with small poles: in an
irreducible representation of the group with the highest weight `ψ` their orders are at most the
values at `ψ` of the highest weights.

## Main results

* `MainEquivalence.IsHighestKernel.hasKernelPoles`: the statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry ClassicalLanglands LanglandsTheory
  LanglandsStatement LanglandsStatement.HeckeActionOperad SSet SatakeTheory SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses)

namespace MainEquivalence

variable {k H Hd Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd]
  [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Kernels of exterior products have small poles**: at a chain where the kernel of irreducible
representations with the highest weights `μ` does not vanish, the poles in an irreducible
representation of `G` with the highest weight `ψ` are at most the sums of the `μ i ψ`. -/
theorem IsHighestKernel.hasKernelPoles (hH : IsReductive k H) (hHd : IsReductive k Hd)
    (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {ψ : Λ} {W : FDComod.{u, u} k H}
    [Simple W] (hW : P.toBorelTorus.IsHighestWeight W ψ) {m : ℕ} {c : Fin m → Fin m → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (hcW : ∀ a b, ∃ (f : W →ₗ[k] k) (w : W), c a b = FDComod.coeffMap W f w) {n s : ℕ}
    {e : Fin (n + 1) → Fin s} {μ : Fin (n + 1) → Module.Dual ℤ Λ}
    {f : SheafClasses (labelsActionFibre L e).deRham}
    (h : IsHighestKernel Pd.toBorelTorus η S hG e μ f) :
    HasKernelPoles (fun j ↦ ∑ i with e i = j, μ i ψ) c f := by
  obtain ⟨b, hb, A, a, hA, ha, rfl⟩ := h
  choose V hV hμ hVb using hb
  obtain ⟨v₀, hv₀, hv⟩ := exists_labelsSection ((toFullFibre (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points)).app _ a)
  have h₁ : (chainSheaves hG e).app _ a = labelsChainSheaf hG e hv₀ :=
    congrArg ((Prestack.underlyingPullback (deRhamMap (labelsChainColour hG e))).app _)
      (colourSheaves_app_eq hG s hv₀ hv)
  intro Y hY hf v y hy
  rw [h₁] at hf
  refine hasPolesLE_of_not_vanishesAt (leftFibrations_chains hH).1 hG (ν := fun i => μ i ψ)
    (fun _ => rfl) hc (fun {K _ _ z} i hz p q => ?_) hY hf hy
  obtain ⟨g, w, hgw⟩ := hcW p q
  rw [hgw]
  refine hasMovesLE_of_not_vanishesAt hH hHd hdual hη hS (fun _ _ => le_rfl) hW
    (U := fun i => V i.down) (ν := fun i => μ i.down ψ) (fun i => hVb i.down)
    (hA.trans (Fintype.prod_equiv Equiv.ulift.symm _ _ fun _ => rfl)) (fun i => ?_)
    ((congrArg Subtype.val ha).symm.trans hv) i hz g w
  exact hasWeightsLE_comp_iff.2 fun ν hν => by_contra fun h => hν.not_ge
    (hdual.apply_le_of_isHighestWeight hH hHd hW (hμ i.down) h)

end MainEquivalence

end
