import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedOuterChains
import Canon.Lemmas.SatakeTheory.Existence.Disjoint.SeparateSteps

/-!
# Chains with a lift of their outer part, at fields

For an operation whose labels do not precede one another, a chain of modifications with a lift of
its outer part along an isogeny lifts: the modifications happen at disjoint points, so that the
chain is glued from its outer part.

## Main results

* `MainEquivalence.not_mem_pointsOff_toOuterLifts`: the statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet DerivedGeometry LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke ClassicalLanglands FactorisationOperation
open SatakeTheory (JoinsApart joinsApart_toOutputPart)

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] {φ : H₂ →ₐc[k] H₁}
  {hφ : DetTransfer.{u, u + 1} φ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X))}
  {hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X))}
  {ρ : FactorisationOperation.{u + 1}}

/-- **Chains with a lift of their outer part lift** if no label precedes another. -/
theorem not_mem_pointsOff_toOuterLifts (hH₂ : IsReductive k H₂) (hρ : ∀ a a', ¬ Precedes ρ a a')
    (b : (outerLifts hφ hL₁ hL₂ (toOutputPart ρ)).obj)
    (hb : Nontrivial ((outerLifts hφ hL₁ hL₂ (toOutputPart ρ)).p.obj b)) :
    b ∉ pointsOff (toOuterLifts hφ hL₁ hL₂ (toOutputPart ρ)) := by
  have : Algebra.FinitePresentation k H₁ :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have h {i a b} (ha : FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i a)
      (hb : FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i b) : a = b := by
    by_contra hne
    rcases ρ.hom.before_total ρ.root i a b ha hb hne with hlt | hlt
    · exact hρ a b ⟨i, hlt⟩
    · exact hρ b a ⟨i, hlt⟩
  have hl {τ : FactorisationOperation.{u + 1}} (e : outputPart ρ = τ) :
      Function.Injective (labelMap (toOutputPart ρ ≫ eqToHom e)) ∧ ∀ {i j}, (colour τ).cluster i j →
        (colour ρ).cluster (labelMap (toOutputPart ρ ≫ eqToHom e) i)
          (labelMap (toOutputPart ρ ≫ eqToHom e) j) := by
    subst e
    rw [eqToHom_refl, Category.comp_id]
    exact ⟨fun _ _ => id, id⟩
  obtain ⟨P, eP, eA, c, hc, hm⟩ := ((joinsApart_toOutputPart h).of_eq rfl b.snd.2.symm
    (Category.id_comp (toOutputPart ρ ≫ eqToHom b.snd.2.symm)).symm).exists_chain
      (Y := b.snd.1.chain) (fun i j hij => congrArg _ ((hl b.snd.2.symm).1 hij))
        fun i j hij => b.snd.1.chain.disjoint i j fun h' => hij ((hl b.snd.2.symm).2 h')
  let F := chainFunctor φ X
  let t := RootedChainPoint.Hom.chain (outerMap b)
  have i₀ : IsIso (ChainPoint.Hom.map (F.map c)) := (congrArg IsIso hm).mpr inferInstance
  have i₁ : JoinsApart (ChainPoint.Hom.operation (F.map c)) :=
    (joinsApart_toOutputPart h).of_eq eP b.snd.2.symm hc
  have i₂ : IsIso (ChainPoint.Hom.map t) := isIso_map_outerMap b
  obtain ⟨χ, ⟨h₁, h₂, h₃⟩, -⟩ := i₁.existsUnique_chainHom (A := b.fst.1.chain) (g := t)
    (eqToHom (b.fst.2.trans eP.symm)) (ChainPoint.Hom.map t ≫ eqToHom eA.symm)
      ((congrArg (_ ≫ ·) hc).trans ((eqToHom_trans_assoc _ _ _).trans (operation_outerMap b).symm))
        ((congrArg (_ ≫ ·) hm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))))
  refine not_mem_pointsOff_of_chain hH₂ ?_ eP c χ h₁ ((congrArg IsIso h₂).mpr ?_) h₃
  · exact (congrArg (fun R : CommAlgCat.{u} k => Nontrivial R) (eA.trans b.base_eq)).mpr hb
  · have i₃ : IsIso (eqToHom eA.symm) := inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ (ChainPoint.Hom.map t) (eqToHom eA.symm) i₂ i₃

end MainEquivalence
