/-
The conjugation involution of a Heegaard pair with a symmetry that exchanges the handlebodies.
-/
import Canon.Lemmas.FloerTheory.InvolutiveInvariance.ChainPush
import Canon.Lemmas.FloerTheory.Naturality.System.InducedMaps
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.HeegaardFloer.Conjugation.Eta
import Canon.StatementNotions.ChainNaturality

/-!
# Pairs with an exchange of the handlebodies

Let a diffeomorphism `e` isotopic to the identity carry a Heegaard pair to its conjugate, `ν` being
the identity of the surface read on the surface of the pair.  Then following `η` by the map back
along `e` gives a conjugation involution, which sends `[x, i]` to `[ν x, i]`.

## Main results

* `StatementNotions.ChainNaturality.isNaturalityMap_pushChains_symm`: the map back.
* `StatementNotions.ChainNaturality.isConjugationInvolution_of_exchange`: the statement above.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace StatementNotions.ChainNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s s' : X.SpinClass} {e : BasedDiffeomorphism X X}

/-- The isomorphism to the complex of a carried vertex is the map `[x, i] ↦ [x, i]`. -/
theorem pushChains_eq_sameGenerators (m : FloerVertex X f s) (he : e.PushesForward s s) :
    (m.pushChains he).toLinearMap = sameGenerators (D := m.diagram)
      (D' := (m.push e he).diagram) f s (Homeomorph.refl m.diagram.Surface) := by
  have h := levelMap_pointCoefficient_equiv (Equiv.setCongr (m.spinGenerators_push he))
    (r := fun x y => Carries (Homeomorph.refl m.diagram.Surface) x.1.1 y.1.1)
    (fun x y => (carries_id_iff _ _).trans ⟨fun h => Subtype.ext (Subtype.ext h),
      fun h => h ▸ rfl⟩) f.levels
  refine Eq.trans ?_ h.symm
  refine Finsupp.lhom_ext fun p r => ?_
  exact (Finsupp.domLCongr_single _ _ _).trans Finsupp.mapDomain_single.symm

/-- The isomorphism to the complex of a carried vertex and its inverse are homotopy inverses. -/
theorem isHomotopyInverse_pushChains (m : FloerVertex X f s) (he : e.PushesForward s s) :
    m.IsHomotopyInverse (m.push e he) (m.pushChains he).toLinearMap
      (m.pushChains he).symm.toLinearMap := by
  have hE : IsEquivariantChainMap m.chainU m.chainDifferential (m.push e he).chainU
      (m.push e he).chainDifferential (m.pushChains he).toLinearMap :=
    ⟨m.pushChains_chainU he, m.pushChains_chainDifferential he⟩
  refine ⟨hE, ⟨(symm_comp_eq_of_comp_eq hE.1).symm, (symm_comp_eq_of_comp_eq hE.2).symm⟩, ?_, ?_⟩
  · rw [LinearEquiv.symm_comp]
    exact IsEquivariantChainMap.id.homotopic
  · rw [LinearEquiv.comp_symm]
    exact IsEquivariantChainMap.id.homotopic

/-- That isomorphism is homotopic to the map `[x, i] ↦ [x, i]`. -/
theorem areHomotopic_pushChains (m : FloerVertex X f s) (he : e.PushesForward s s) :
    m.AreHomotopic (m.push e he) (m.pushChains he).toLinearMap (sameGenerators (D := m.diagram)
      (D' := (m.push e he).diagram) f s (Homeomorph.refl m.diagram.Surface)) := by
  rw [← pushChains_eq_sameGenerators m he]
  exact (isHomotopyInverse_pushChains m he).1.homotopic

/-- The map back along a diffeomorphism isotopic to the identity is a naturality map. -/
theorem isNaturalityMap_pushChains_symm (m : FloerVertex X f s) (he : e.IsIsotopicToId) :
    IsNaturalityMap (m.push e (FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId he s)) m
      (m.pushChains (FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId he
        s)).symm.toLinearMap :=
  have hp := FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId he s
  have h : IsNaturalityMap m (m.push e hp) (m.pushChains hp).toLinearMap :=
    .diffeomorphism (n := m) (n' := m.push e hp) e he (Homeomorph.refl m.diagram.Surface)
      (isTransport_carriedDiagram e m.diagram m.path) _ (areHomotopic_pushChains m hp)
  h.symm _ (isHomotopyInverse_pushChains m hp)

/-- The map that carries the tuples to a carried vertex, followed by the isomorphism back. -/
theorem pushChains_symm_comp_carryTuples {n : FloerVertex X f s} {m : FloerVertex X f s'}
    (he : e.PushesForward s' s') (ν : n.diagram.Surface ≃ₜ m.diagram.Surface) :
    (m.pushChains he).symm.toLinearMap ∘ₗ n.carryTuples (m.push e he) ν = n.carryTuples m ν := by
  have h := chainsCongr_comp_levelMap (A := n.diagram.spinGenerators s) rfl
    (m.spinGenerators_push he) f.levels
    (pointCoefficient fun (x : n.diagram.spinGenerators s) (y : m.diagram.spinGenerators s') =>
      Carries ν x.1.1 y.1.1)
    (pointCoefficient fun (x : n.diagram.spinGenerators s)
      (y : (carriedDiagram e m.diagram).spinGenerators s') => Carries ν x.1.1 y.1.1)
    fun _ _ _ => rfl
  rw [chainsCongr_rfl] at h
  exact ((LinearEquiv.eq_toLinearMap_symm_comp _ _).2 h).symm

/-- **The conjugation involution of a pair with an exchange.** -/
theorem isConjugationInvolution_of_exchange {n : FloerVertex X f s} {m : FloerVertex X f s'}
    (hs : SmoothEulerStructure.conj s = s')
    (hm : (⟨m.diagram, m.path⟩ : (D : AnalyticDiagram X.orientation) × D.StructurePath) =
      ⟨n.diagram, n.path⟩) (he : e.IsIsotopicToId)
    {ν : n.diagram.Surface ≃ₜ m.diagram.Surface}
    (hc : n.IsConjugate
      (m.push e (FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId he s')) ν) :
    IsConjugationInvolution n m (n.carryTuples m ν) := by
  refine ⟨hs, hm, m.push e _, ν, _, hc, isNaturalityMap_pushChains_symm m he, ?_⟩
  rw [← pushChains_symm_comp_carryTuples
    (FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId he s'), ← hc.conjugationIso_eq hs]
  exact ((isHomotopyInverse_pushChains m _).2.1.comp (hc.isEquivariantChainMap_conjugationIso hs
    (hs ▸ Conjugation.conj_conj_class s))).homotopic

end StatementNotions.ChainNaturality

end
