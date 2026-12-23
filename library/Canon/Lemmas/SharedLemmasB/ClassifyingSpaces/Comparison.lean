/-
The two constructions of the classifying space and of homotopy orbits.
-/
import Canon.Lemmas.SharedLemmasB.ClassifyingSpaces.OrbitHomotopy
import Canon.Lemmas.SharedLemmasB.ClassifyingSpaces.Slices
import Canon.Lemmas.Topology.TwoSidedBarContinuousSMul
import Canon.Lemmas.Topology.TwoSidedBarUniversal
import Canon.Topology.BorelConstruction
import Canon.Topology.HomotopyOrbitSpace

/-!
# Milnor's join and the bar construction

For a discrete group, for the circle and for the unitary groups the orbit space of Milnor's join is
homotopy equivalent to the classifying space of the bar construction, and the homotopy orbits of
every action formed with the join are homotopy equivalent to those formed with the bar
construction.  Both follow from an equivariant map of the universal space to the join.

## Main results

* `SharedLemmasB.nonempty_homotopyEquiv_classifyingSpace`, with the cases
  `SharedLemmasB.nonempty_homotopyEquiv_classifyingSpace_of_discreteTopology`,
  `SharedLemmasB.nonempty_homotopyEquiv_classifyingSpace_circle`,
  `SharedLemmasB.nonempty_homotopyEquiv_classifyingSpace_unitaryGroup`.
* `SharedLemmasB.nonempty_homotopyEquiv_homotopyOrbitSpace`, with the cases
  `SharedLemmasB.nonempty_homotopyEquiv_homotopyOrbitSpace_of_discreteTopology`,
  `SharedLemmasB.nonempty_homotopyEquiv_homotopyOrbitSpace_circle`,
  `SharedLemmasB.nonempty_homotopyEquiv_homotopyOrbitSpace_unitaryGroup`.
-/

universe u

open Set Function Topology MulAction

noncomputable section

namespace SharedLemmasB

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The orbit map of Milnor's join is a universal principal bundle. -/
theorem isUniversalPrincipalBundle_milnorJoin :
    IsUniversalPrincipalBundle G (Quotient.mk (orbitRel G (MilnorJoin.Point G))) :=
  isUniversalPrincipalBundle_of_joinMap (ContinuousMap.id _) fun _ _ => rfl

variable [LocallyCompactSpace G] [T2Space G]

/-- A locally compact group acts continuously on its universal space. -/
theorem continuousSMul_universalSpace : ContinuousSMul G (UniversalSpace G) where
  continuous_smul := by
    let e := TwoSidedBar.homeomorphUniversalSpace (G := G)
    have h := e.continuous.comp ((TwoSidedBar.continuous_smul (Γ := G) (H := G) (G := G)
      (F := PUnit.{u + 1})).comp (continuous_id.prodMap e.symm.continuous))
    refine h.congr fun q => ?_
    show e (q.1 • e.symm q.2) = q.1 • q.2
    rw [TwoSidedBar.homeomorphUniversalSpace_smul, Homeomorph.apply_symm_apply]

/-- **The two classifying spaces.**  When the universal space has an equivariant map to Milnor's
join, the two classifying spaces are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_classifyingSpace (f : C(UniversalSpace G, MilnorJoin.Point G))
    (hf : ∀ (g : G) p, f (g • p) = g • f p) :
    Nonempty (ContinuousMap.HomotopyEquiv (MilnorJoin.Base G) (ClassifyingSpace G)) := by
  have := continuousSMul_universalSpace (G := G)
  exact (isUniversalPrincipalBundle_of_joinMap f hf).nonempty_homotopyEquiv
    isUniversalPrincipalBundle_milnorJoin

/-- **The two spaces of homotopy orbits.**  When the universal space has an equivariant map to
Milnor's join, the two spaces of homotopy orbits of every action are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_homotopyOrbitSpace (f : C(UniversalSpace G, MilnorJoin.Point G))
    (hf : ∀ (g : G) p, f (g • p) = g • f p) (X : Type u) [TopologicalSpace X] [MulAction G X] :
    Nonempty (ContinuousMap.HomotopyEquiv (borelSpace G X) (homotopyOrbitSpace G X)) := by
  have : ContinuousSMul G (TwoSidedBar G G PUnit.{u + 1}) := ⟨TwoSidedBar.continuous_smul⟩
  have := TwoSidedBar.contractibleSpace (G := G)
  let e := TwoSidedBar.homeomorphUniversalSpace (G := G)
  show Nonempty (ContinuousMap.HomotopyEquiv (Quot (DiagonalRel G (MilnorJoin.Point G) X))
    (Quot (DiagonalRel G (TwoSidedBar G G PUnit.{u + 1}) X)))
  exact nonempty_homotopyEquiv_orbits X isUniversalPrincipalBundle_milnorJoin
    (isUniversalPrincipalBundle_of_joinMap (f.comp ⟨e, e.continuous⟩) fun g p => by
      show f (e (g • p)) = g • f (e p)
      rw [TwoSidedBar.homeomorphUniversalSpace_smul, hf])

end General

section Discrete

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The two classifying spaces of a discrete group are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_classifyingSpace_of_discreteTopology :
    Nonempty (ContinuousMap.HomotopyEquiv (MilnorJoin.Base G) (ClassifyingSpace G)) :=
  have ⟨f, hf⟩ := StepAverage.exists_joinMap_of_discreteTopology G
  nonempty_homotopyEquiv_classifyingSpace f hf

/-- The two spaces of homotopy orbits of a discrete group are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_homotopyOrbitSpace_of_discreteTopology (X : Type u)
    [TopologicalSpace X] [MulAction G X] :
    Nonempty (ContinuousMap.HomotopyEquiv (borelSpace G X) (homotopyOrbitSpace G X)) :=
  have ⟨f, hf⟩ := StepAverage.exists_joinMap_of_discreteTopology G
  nonempty_homotopyEquiv_homotopyOrbitSpace f hf X

end Discrete

/-- The two classifying spaces of the circle are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_classifyingSpace_circle :
    Nonempty (ContinuousMap.HomotopyEquiv (MilnorJoin.Base Circle) (ClassifyingSpace Circle)) :=
  have ⟨f, hf⟩ := StepAverage.exists_joinMap_circle
  nonempty_homotopyEquiv_classifyingSpace f hf

/-- The two spaces of homotopy orbits of an action of the circle are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_homotopyOrbitSpace_circle (X : Type) [TopologicalSpace X]
    [MulAction Circle X] :
    Nonempty (ContinuousMap.HomotopyEquiv (borelSpace Circle X) (homotopyOrbitSpace Circle X)) :=
  have ⟨f, hf⟩ := StepAverage.exists_joinMap_circle
  nonempty_homotopyEquiv_homotopyOrbitSpace f hf X

/-- The unitary groups are locally compact. -/
theorem locallyCompactSpace_unitaryGroup (n : ℕ) :
    LocallyCompactSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  isClosed_unitary.isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The two classifying spaces of a unitary group are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_classifyingSpace_unitaryGroup (n : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (MilnorJoin.Base (Matrix.unitaryGroup (Fin n) ℂ))
      (ClassifyingSpace (Matrix.unitaryGroup (Fin n) ℂ))) :=
  have := locallyCompactSpace_unitaryGroup n
  have ⟨f, hf⟩ := StepAverage.exists_joinMap_unitaryGroup n
  nonempty_homotopyEquiv_classifyingSpace f hf

/-- The two spaces of homotopy orbits of an action of a unitary group are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_homotopyOrbitSpace_unitaryGroup (n : ℕ) (X : Type)
    [TopologicalSpace X] [MulAction (Matrix.unitaryGroup (Fin n) ℂ) X] :
    Nonempty (ContinuousMap.HomotopyEquiv (borelSpace (Matrix.unitaryGroup (Fin n) ℂ) X)
      (homotopyOrbitSpace (Matrix.unitaryGroup (Fin n) ℂ) X)) :=
  have := locallyCompactSpace_unitaryGroup n
  have ⟨f, hf⟩ := StepAverage.exists_joinMap_unitaryGroup n
  nonempty_homotopyEquiv_homotopyOrbitSpace f hf X

end SharedLemmasB
