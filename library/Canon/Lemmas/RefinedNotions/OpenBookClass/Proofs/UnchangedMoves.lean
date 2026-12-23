/-
Small changes of the analytic choices of a hat vertex are moves modulo two.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PointMoves
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThirdCircles
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.UnchangedReadings
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.AnyMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.Proofs.HomologySystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.Proofs.SideLinks
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops
import Canon.Lemmas.StatementNotions.SignedPerturbation.MatchedGenerators

/-!
# Small changes are moves modulo two

Two vertices of the hat flavour may have one embedded diagram, with complex structures and paths
that are joined by small changes.  Modulo two the map of the generators is then, on the Floer
groups, a composite of the maps of moves.

## Main result

* `RefinedNotions.OpenBookClass.exists_isMovesMap_of_areJoinedBySmallChanges`: the composite.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.ContactClass StatementNotions
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **Moves of a naturality map.**  The map of Floer groups that a naturality map induces is
composed of the maps of moves. -/
theorem exists_isMovesMap_inducesOnHomology {f : Flavour} {n n' : FloerVertex X f s}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsNaturalityMap n n' φ) :
    ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsMovesMap n n' m ∧ InducesOnHomology φ m.toLinearMap := by
  have S : HasNaturalityMaps f s := hasNaturalityMaps s
  have key : ∀ {n' : FloerVertex X f s} {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup},
      IsMovesMap n n' m → ∃ ψ, IsNaturalityMap n n' ψ ∧ InducesOnHomology ψ m.toLinearMap := by
    intro n' m hm
    induction hm with
    | refl => exact ⟨_, .refl n, .id⟩
    | tail _ he ih =>
      obtain ⟨ψ, hψ, hi⟩ := ih
      obtain ⟨χ, hχ, hj⟩ := exists_isNaturalityMap_of_isStepMap S.exists_map S.areHomotopic he
      exact ⟨_, hψ.trans hχ, hj.comp hi⟩
  obtain ⟨m, hm⟩ := exists_isMovesMap n n'
  obtain ⟨ψ, hψ, hi⟩ := key hm
  exact ⟨m, hm, inducesOnHomology_of_areHomotopic hi (S.areHomotopic _ _ _ _ hψ hφ)⟩

variable {n n' : FloerVertex X .hat s}

/-- Without circles the map of the generators is that of moves. -/
theorem exists_isMovesMap_of_genus_eq_zero {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h)
    (h0 : n.diagram.genus = 0) :
    ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsMovesMap n n' m ∧ InducesOnHomology (sameGenerators .hat s h) m.toLinearMap := by
  have h0' : n'.diagram.genus = 0 := hh.1.trans h0
  have := subsingleton_spinGenerators (s := s) h0'
  obtain ⟨m, hm⟩ := exists_isMovesMap n n'
  obtain ⟨g, hg⟩ := exists_equiv_spinGenerators s hh
  have e : sameGenerators .hat s h = (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2)
    (g.prodCongr (Equiv.refl Flavour.hat.levels))).toLinearMap :=
    (levelMap_pointCoefficient_equiv g hg Flavour.hat.levels).trans
      (LinearMap.ext fun v => (Finsupp.equivMapDomain_eq_mapDomain (g.prodCongr (.refl _)) v).symm)
  have hc : n.AreHomotopic n' (sameGenerators .hat s h) (sameGenerators .hat s h) :=
    areHomotopic_of_genus_eq_zero h0 h0' _
  rw [e] at hc ⊢
  obtain ⟨q, hq⟩ : ∃ q : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
    InducesOnHomology _ q.toLinearMap := exists_equiv_inducesOnHomology _ hc.1.2 hc.1.1
  suffices h : m = q from ⟨m, hm, h ▸ hq⟩
  refine LinearEquiv.ext fun a => ?_
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
  · exact eq_of_ne_zero_of_subsingleton (G := n'.diagram.spinGenerators s)
      (m.map_ne_zero_iff.2 ha) (q.map_ne_zero_iff.2 ha)

/-- **Small changes are moves modulo two.** -/
theorem exists_isMovesMap_of_areJoinedBySmallChanges
    (small : AreJoinedBySmallChanges .hat s n.path n'.path)
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h) :
    ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsMovesMap n n' m ∧ InducesOnHomology (sameGenerators .hat s h) m.toLinearMap := by
  obtain h0 | hg := Nat.eq_zero_or_pos n.diagram.genus
  · exact exists_isMovesMap_of_genus_eq_zero hh h0
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  have hb : n.diagram.lowerBody = n'.diagram.lowerBody := by
    simpa using hh.2.1
  obtain ⟨φ, -, hφ, -⟩ := areSurfaceLinked_of_lowerBody_eq hg hb
  obtain ⟨m, hm, hi⟩ := exists_isMovesMap_inducesOnHomology hφ.isNaturalityMap
  have hd : 0 < n.diagram.genus + 1 - 1 := hg
  exact ⟨m, hm, inducesOnHomology_of_areHomotopic hi (areHomotopic_sameGenerators
    (isSidedClass_spinTuples hd hχ) (hasReferences_spinTuples hd hχ) small hh
    (fun v A => exists_thirdCircles hχ v A) (hφ.isIdentification _ _ hχ (isOver_self hd)))⟩

end RefinedNotions.OpenBookClass
