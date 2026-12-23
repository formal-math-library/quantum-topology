/-
The test of integral classes of a closed input.
-/
import Canon.Bridge.Proofs.Manifold.FirstCohomology
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.NormalSurface.Gluing.NoReversedEdge
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.TopologicalHaken.Proofs.Assembly
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryCase
import Canon.Manifold3.TopologicalHaken.Proofs.CohomologyTest.CycleList
import Canon.Manifold3.TopologicalHaken.Proofs.CohomologyTest.Homs

/-!
# The test of integral classes

The first integral cohomology of a connected closed gluing is nontrivial exactly when an integral
cocycle has a closed walk with sum not zero.  Then the manifold is Haken, and otherwise all
cocycles are exact for some prime modulus.

## Main definitions

* `NormalSurfaces.Haken.classTest`: the test of one certificate.

## Main results

* `NormalSurfaces.Haken.computable₂_classTest`.
* `NormalSurfaces.Haken.isPi1Haken_of_classTest`,
  `NormalSurfaces.Haken.exists_modulus_of_classTest`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Manifold3

namespace NormalSurfaces.Haken

/-- The code of a cocycle and a closed walk on which its sum is not zero. -/
def classTest (c s : List ℕ) : Bool :=
  ((Encodable.decode (α := List ℕ × (ℕ × ℕ) × List ℕ) s.headI).map (hasCycleList c)).getD false

/-- The class test is computable. -/
theorem computable₂_classTest : Computable₂ classTest :=
  (Computable.option_getD
    (Computable.option_map
      (Computable.decode.comp (Primrec.list_headI.to_comp.comp Computable.snd))
      (primrec_hasCycleList.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂)
    (Computable.const false)).to₂

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

/-- The first cohomology of a closed connected gluing, against its cocycles. -/
theorem cohomology_dichotomy [ConnectedSpace g.space]
    (hM : TopManifold.IsClosedManifold 3 g.space) :
    ((∃ (x : g.space) (ψ : Additive (FundamentalGroup g.space x) →+ ℤ), ψ ≠ 0) →
        Nontrivial (AlgebraicTopology.singularCohomologyB ℤ g.space ℤ 1) ∧
          ∃ w : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g w ∧ ¬ IsExactCocycle g w) ∧
      ((∀ (x : g.space) (ψ : Additive (FundamentalGroup g.space x) →+ ℤ), ψ = 0) →
        ∀ N, ∃ p, N < p ∧ p.Prime ∧
          ∀ z : Fin n → Fin 4 → Fin 4 → ZMod p, IsEdgeCocycle g z → IsExactCocycle g z) := by
  have hT := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hM).1
  have := hM.1
  have := hM.2.1
  have := hT.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace g.space := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hsl := hT.semilocallySimplyConnected
  refine ⟨fun ⟨x, ψ, hψ⟩ => ⟨?_, ?_⟩, fun h0 N => ?_⟩
  · exact (AlgebraicTopology.singularCohomologyOneEquivHom ℤ g.space ℤ
      x).toEquiv.nontrivial_congr.2
      ⟨⟨ψ, 0, hψ⟩⟩
  · by_contra! hw
    exact hψ (addHom_eq_zero_of_forall_isExactCocycle hsl hw x ψ)
  · obtain ⟨x⟩ := (inferInstance : Nonempty g.space)
    have := hsl.fundamentalGroup_fg x
    obtain ⟨p, hp, hpp, hφ⟩ := exists_prime_forall_addHom_eq_zero (h0 x) N
    have : NeZero p := ⟨hpp.ne_zero⟩
    refine ⟨p, hp, hpp, forall_isExactCocycle_of_addHom_eq_zero
      (g.hasNoReversedEdge_of_isClosedManifold hM) fun y φ => ?_⟩
    let m := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x y)
    refine AddMonoidHom.ext fun γ => ?_
    obtain ⟨δ, hδ⟩ := m.surjective (Additive.toMul γ)
    have hy : φ (Additive.ofMul (m δ)) = 0 :=
      DFunLike.congr_fun (hφ (φ.comp m.toMonoidHom.toAdditive)) (Additive.ofMul δ)
    rwa [hδ, ofMul_toMul] at hy

/-- **A class makes the manifold Haken.** -/
theorem isPi1Haken_of_classTest (hg : IsHakenInput g) {s : List ℕ}
    (hs : classTest g.numberList s = true) : IsPi1Haken g.space := by
  have := hg.connected
  have := hg.closed.1
  obtain ⟨q, hq⟩ : ∃ q, hasCycleList g.numberList q = true := by
    revert hs
    rw [classTest]
    cases Encodable.decode (α := List ℕ × (ℕ × ℕ) × List ℕ) s.headI with
    | none => exact fun h => absurd h Bool.false_ne_true
    | some q => exact fun h => ⟨q, h⟩
  obtain ⟨N, hN⟩ := exists_bound_of_hasCycleList hq
  obtain ⟨hne, hnot⟩ := cohomology_dichotomy hg.closed
  obtain ⟨x, ψ, hψ⟩ : ∃ (x : g.space) (ψ : Additive (FundamentalGroup g.space x) →+ ℤ), ψ ≠ 0 := by
    by_contra! h
    obtain ⟨p, hp, -, hex⟩ := hnot h N
    exact hN p hp hex
  refine isPi1Haken_of_boundary_or_cohomology
    (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hg.closed).1 hg.orientable
    hg.irreducible (fun ⟨e⟩ => hψ ?_) (Or.inr (hne ⟨x, ψ, hψ⟩).1)
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : SimplyConnectedSpace g.space := e.toHomotopyEquiv.simplyConnectedSpace
  refine AddMonoidHom.ext fun γ => ?_
  rw [show γ = 0 from congrArg Additive.ofMul (Subsingleton.elim (Additive.toMul γ) 1), map_zero,
    AddMonoidHom.zero_apply]

/-- **Without a class some modulus has all cocycles exact.** -/
theorem exists_modulus_of_classTest (hg : IsHakenInput g)
    (hs : ∀ s, classTest g.numberList s = false) :
    ∃ p, 2 ≤ p ∧ hasExactCocyclesList g.numberList p = true := by
  have := hg.connected
  obtain ⟨hne, hnot⟩ := cohomology_dichotomy hg.closed
  have h0 : ∀ (x : g.space) (ψ : Additive (FundamentalGroup g.space x) →+ ℤ), ψ = 0 := by
    intro x ψ
    by_contra hψ
    obtain ⟨-, w, hw, hw'⟩ := hne ⟨x, ψ, hψ⟩
    obtain ⟨q, hq⟩ := exists_hasCycleList hw hw'
    have h := hs [Encodable.encode q]
    rw [classTest, List.headI_cons, Encodable.encodek] at h
    simp [hq] at h
  obtain ⟨p, -, hpp, hex⟩ := hnot h0 0
  have : NeZero p := ⟨hpp.ne_zero⟩
  exact ⟨p, hpp.two_le, (hasExactCocyclesList_iff p).2 hex⟩

end NormalSurfaces.Haken
