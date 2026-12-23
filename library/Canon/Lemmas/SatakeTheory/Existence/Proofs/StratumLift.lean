import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence
import Canon.Lemmas.LanglandsTheory.RunMul.RunCompositeAssociative
import Canon.Lemmas.LanglandsTheory.RunMul.RunSwap
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.SatakeTheory.Existence.PartitionStratum
import Canon.Lemmas.SatakeTheory.Existence.ReachedChains
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# Chains over a colour at points of a stratum

Let any two points of a chain over a colour be equal or have disjoint graphs.  For a connected
reductive group the chain then comes from one over a restriction of the colour to a stratum, that of
the partition of its labels by their points.

## Main results

* `SatakeTheory.LocalHecke.exists_isMapOver_of_reachesSteps`: chains over parts whose labels reach
  those of the whole.
* `SatakeTheory.LocalHecke.exists_isMapOver_stratum`: the lift.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke HopfAlgebra
open LanglandsStatement.FactorisationOperation (labelMap labelMap_id colour Label)

namespace SatakeTheory.LocalHecke

section Steps

variable {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} {r : Fin Y.index.card}
  {s : Fin W.index.card}

/-- The map from a restriction to a stratum to the identity of its input reaches the steps. -/
theorem reachesSteps_toInputIdentity (hf : IsStratumMap f) (h : f.index r = some s) :
    ReachesSteps (toInputIdentity (f := f) h) where
  surjective := hf.surjective r s h
  subset_inputsBelow := fun a ha => by
    obtain rfl := (hf.existsUnique s).unique ha.2 h
    exact ⟨ha.1, a, trivial, rfl, rfl⟩
  eq_of_index := fun ha hb _ _ => (hf.existsUnique s).unique ha.2 hb.2

end Steps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)

include hH

/-- **Chains over a part whose labels reach those of the whole**, at points that agree and are
disjoint as those of the whole, receive a map from a chain over the whole. -/
theorem exists_isMapOver_of_reachesSteps {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (h : ReachesSteps f) (b : RootedChainPoint.{u, u + 1} k H X) (hb : b.chain.operation = σ)
    (hf : ∀ i j, labelMap f i = labelMap f j →
      b.chain.points (labelMap (eqToHom hb) i) = b.chain.points (labelMap (eqToHom hb) j))
    (hd : ∀ i j, ¬ (colour ρ).cluster (labelMap f i) (labelMap f j) →
      LiesOffGraphs (fun _ : PUnit.{1} => (b.chain.points (labelMap (eqToHom hb) i)).left) (𝟙 _)
        (b.chain.points (labelMap (eqToHom hb) j)).left) :
    ∃ (a : RootedChainPoint.{u, u + 1} k H X) (m : a ⟶ b),
      IsMapOver (RootedChainPoint.toBase k H X) f m := by
  subst hb
  simp only [eqToHom_refl, labelMap_id] at hf hd
  obtain ⟨a, m, ea, aa, ho, hm⟩ := h.exists_rootedLift (invertible_runDet_chainPoint hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P {_ _ _} h => RunMul.exists_bijective_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
    (fun P {_ _ _ _ _ _} h₁₂ h h₂₃ h' {_ _ _ _ _ _} =>
      RunMul.isRunComposite_assoc hH P h₁₂ h h₂₃ h')
    (fun P {_ _ _} h h' {_ _ _} => RunMul.isRunComposite_swap P hH h h') hf hd
  exact ⟨a, m, ea, rfl, aa, Prod.ext
    (ho.trans (congrArg (eqToHom ea ≫ ·) (Category.comp_id f).symm)) hm⟩

/-- **Chains over a colour any two points of which are equal or have disjoint graphs** come from a
restriction of the colour to a stratum. -/
theorem exists_isMapOver_stratum {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}
    (b : RootedChainPoint.{u, u + 1} k H X) (hb : b.chain.operation = colourIdentity Y r)
    (hd : ∀ i j : (Y.colour r).Label,
      b.chain.points (labelMap (eqToHom hb) i) = b.chain.points (labelMap (eqToHom hb) j) ∨
        LiesOffGraphs (fun _ : PUnit.{1} => (b.chain.points (labelMap (eqToHom hb) i)).left) (𝟙 _)
          (b.chain.points (labelMap (eqToHom hb) j)).left) :
    ∃ (W : FactorisationOperad.{u + 1}) (f : Y ⟶ W) (s : Fin W.index.card)
      (h : f.index r = some s), IsStratumMap f ∧
        ∃ (a : RootedChainPoint.{u, u + 1} k H X) (m : a ⟶ b),
          IsMapOver (RootedChainPoint.toBase k H X) (toInputIdentity (f := f) h) m := by
  let x := fun i : (Y.colour r).Label => b.chain.points (labelMap (eqToHom hb) i)
  obtain ⟨W, f, s, h, hf, hR⟩ := exists_stratumMap Y r (R := (Y.colour r).cluster ⊓ Setoid.ker x)
    fun i j h => h.1
  refine ⟨W, f, s, h, hf, exists_isMapOver_of_reachesSteps hH (reachesSteps_toInputIdentity hf h)
    b hb (fun i j hij => ((hR i j).1 hij).2) fun i j hij => ?_⟩
  by_cases hc : (Y.colour r).cluster i j
  · refine (hd i j).resolve_left fun hx => hij ?_
    change (W.colour s).cluster (f.label r s h i) (f.label r s h j)
    rw [(hR i j).2 ⟨hc, hx⟩]
  · exact b.chain.disjoint _ _ fun h => hc ((eqToHom hb).post.reflects _ _ _ i j h)

end SatakeTheory.LocalHecke

end
