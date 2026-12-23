import Canon.Lemmas.LanglandsTheory.LoopFamilies.NodeTransport
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedOuterChains
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ReachedCuts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ConstantValues

/-!
# Two steps with a lift of their outer part, at fields

Let a homomorphism of groups be given along which arcs split.  Take a chain of two modifications
at a point for the second group, with a lift of the chain of its ends to the first group, and let
one of the two steps lift as well.  Then the chain lifts.  So no step of a chain that does not lift
at any field does so.

## Main results

* `MainEquivalence.not_mem_pointsOff_of_isAlgClosed`: over algebraically closed fields.
* `MainEquivalence.isEmpty_hom_rootedFunctor_of_pointsOff`: the statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet DerivedGeometry LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke ClassicalLanglands FactorisationOperation
open LanglandsTheory.LoopFamilies (facts_transport isHecke_of_eq)
open SatakeTheory.CoarseFunctor (exists_algHom_ker_eq)
open SatakeTheory.MainEquivalence (isogenyHom)

namespace MainEquivalence

/-- One input lies below a part after an identification if this holds before. -/
theorem exists_inputsBelow_eq {ρ σ τ : FactorisationOperation.{u + 1}} (e : ρ = σ) {f : σ ⟶ τ}
    (h : ∃ a, inputsBelow f = {a}) : ∃ a, inputsBelow (eqToHom e ≫ f) = {a} := by
  subst e
  simpa using h

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hφ : DetTransfer.{u, u + 1} φ}
  {hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X))}
  {hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X))} (hs : SplitsArcs φ X)
  (hi : IsIntegralHom (isogenyHom φ).left) (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)

include hs hi h₁ h₂

/-- **Two steps over an algebraically closed field lift** if the chain of their ends and one of them
do. -/
theorem not_mem_pointsOff_of_isAlgClosed {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    {b : (outerLifts hφ hL₁ hL₂ (toOutputPart twoSteps)).obj}
    (e : b.fst.1.chain.algebra ≅ CommAlgCat.of k K) {F : ChainPoint.{u, u + 1} X (hopfGroup k H₁)}
    (m : b.fst.1.chain ⟶ (chainFunctor φ X).obj F) (hm : IsIso (ChainPoint.Hom.map m)) {a}
    (ha : inputsBelow (ChainPoint.Hom.operation m) = {a}) :
    b ∉ pointsOff (toOuterLifts hφ hL₁ hL₂ (toOutputPart twoSteps)) := by
  let A := b.fst.1.chain
  let B := b.snd.1.chain
  let t := RootedChainPoint.Hom.chain (outerMap b)
  have ht : IsIso (ChainPoint.Hom.map t) := isIso_map_outerMap b
  have hA : A.operation = twoSteps := b.fst.2
  have hA' : Subsingleton (Label A.operation) := by
    rw [hA]
    exact inferInstanceAs (Subsingleton (Fin 1))
  have : Subsingleton (Label B.operation) := by
    rw [show B.operation = outputPart twoSteps from b.snd.2]
    exact inferInstanceAs (Subsingleton (Fin 1))
  have hB : (colour B.operation).isHecke = true := isHecke_of_eq b.snd.2 rfl
  have hF : (colour F.operation).isHecke = true := by
    obtain ⟨hk, a', -, ha', hr⟩ := ha.ge (rfl : a = a)
    exact F.operation.hom.hecke_of_meets hr
      ((ChainPoint.Hom.operation m).pre.hecke_of_meets ha' hk)
  have hb := facts_transport hA.symm b.snd.2.symm (operation_outerMap b)
    (inputsBelow_toOutputPart _) (fun i => ⟨i, labelMap_toOutputPart twoSteps i⟩)
  obtain ⟨l, hl, r, hr, hall⟩ := exists_forall_isReached hs e hA (isHecke_of_eq hA rfl) t ht hB
    hb.1 m hm hF ha
  obtain ⟨P, eo, ea, χ, hχ, hχ'⟩ := exists_chain_of_isReached hall
  obtain ⟨g, ⟨-, hg', hg⟩, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor χ t
    (eqToHom eo ≫ ChainPoint.Hom.operation t) (eqToHom ea ≫ ChainPoint.Hom.map t)
    ((congrArg (· ≫ _) hχ).trans ((eqToHom_trans_assoc eo.symm eo _).trans (Category.id_comp _)))
    ((congrArg (· ≫ _) hχ').trans ((eqToHom_trans_assoc ea.symm ea _).trans (Category.id_comp _)))
  have : Subsingleton (Label P.operation) := eo ▸ hA'
  have := h₁.1
  have i : IsIso (eqToHom ea) := inferInstance
  have i' : IsIso (eqToHom ea.symm) := inferInstance
  obtain ⟨c, d, hd, hd', hc⟩ := exists_map_eq_of_isAlgClosed hs hi (c := ChainPoint.startNode hB)
    (card_points_disc B.points Set.univ_nonempty) ((asIso (ChainPoint.Hom.map t)).symm ≪≫ e) g
      ((congrArg IsIso hg').mpr (IsIso.comp_isIso' i ht))
      fun j => ⟨(0 : Fin ((colour B.operation).size + 1)), Subsingleton.elim _ _⟩
  exact not_mem_pointsOff_of_chain h₂
    (CommAlgCat.algEquivOfIso (eqToIso ea ≪≫ e)).toEquiv.nontrivial (eo.trans hA) c (χ ≫ d)
      ((congrArg (ChainPoint.Hom.operation χ ≫ ·) hd).trans ((Category.comp_id _).trans hχ))
      ((congrArg IsIso ((congrArg (ChainPoint.Hom.map χ ≫ ·) hd').trans
        ((Category.comp_id _).trans hχ'))).mpr i')
      ((Category.assoc _ _ _).trans ((congrArg (χ ≫ ·) hc).trans hg))

/-- **A step of two steps that do not lift does not lift**, when the chain of their ends does. -/
theorem isEmpty_hom_rootedFunctor_of_pointsOff
    {b : (outerLifts hφ hL₁ hL₂ (toOutputPart twoSteps)).obj}
    (hb : b ∈ pointsOff (toOuterLifts hφ hL₁ hL₂ (toOutputPart twoSteps)))
    {F : RootedChainPoint.{u, u + 1} k H₁ X} (hF : IsField F.chain.algebra)
    (m : b.fst.1 ⟶ (rootedFunctor hφ X).obj F)
    (hm : ∃ a, inputsBelow (RootedChainPoint.Hom.chain m).operation = {a}) : False := by
  have := hF.nontrivial
  obtain ⟨I, hI⟩ := Ideal.exists_maximal F.chain.algebra
  obtain ⟨K, _, _, _, q, -⟩ := exists_algHom_ker_eq (k := k) I
  let ψ : F.chain.algebra ⟶ CommAlgCat.of k K := CommAlgCat.ofHom q
  let m₀ := RootedChainPoint.Hom.chain m
  let D := outerLifts hφ hL₁ hL₂ (toOutputPart twoSteps)
  let g₀ : D.p.obj b ⟶ CommAlgCat.of k K := ChainPoint.Hom.map m₀ ≫ ψ
  obtain ⟨b', n, hn⟩ := D.exists_lift b g₀
  have hb' : b' ∈ pointsOff (toOuterLifts hφ hL₁ hL₂ (toOutputPart twoSteps)) := fun a ha =>
    ⟨fun l => (hb a ha).false (n ≫ l)⟩
  have e : b'.fst.1.chain.algebra = CommAlgCat.of k K := IsHomLift.codomain_eq D.p g₀ n
  let l := LanglandsSpectral.ChainPoint.toPush F.chain (𝟙 _) ψ
  let g := eqToHom (b'.fst.2.trans b.fst.2.symm) ≫ ChainPoint.Hom.operation m₀
  let m₁ : b.fst.1.chain ⟶ (chainFunctor φ X).obj
    (LanglandsSpectral.ChainPoint.push F.chain (𝟙 _) ψ) := m₀ ≫ (chainFunctor φ X).map l
  obtain ⟨m', ⟨e₁, e₂, -⟩, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor
    (RootedChainPoint.Hom.chain n.fst.1) m₁ g (eqToHom e)
    ((congrArg (· ≫ g) (fiber_map_fst (RootedChainPoint.toBase k H₂ X) n.fst)).trans
      ((eqToHom_trans_assoc _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)))
    ((IsHomLift.fac D.p g₀ n).trans (Category.id_comp _)).symm
  obtain ⟨a, ha⟩ : ∃ a, inputsBelow g = {a} := exists_inputsBelow_eq _ hm
  have i : IsIso (eqToHom e) := inferInstance
  exact not_mem_pointsOff_of_isAlgClosed hs hi h₁ h₂ (eqToIso e) m' ((congrArg IsIso e₂).mpr i)
    (e₁ ▸ ha) hb'

end MainEquivalence
