/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Solution.IsotropicCocycles
import Canon.Lemmas.TopologicalTheories.Rho.Solution.RankBound
import Canon.Lemmas.TopologicalTheories.Rho.Transport
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Solutions have signature zero

The cocycles of the Lagrangian of an `(n.5)`-solution are isotropic, and their number is half the
second Betti number. So the twisted signature is zero as soon as their rows are independent: with a
system trivial on loops by the lifted dual cocycles, and in general when absolute cocycles are
relative up to torsion.

## Main results

* `FarTopology.Rho.rowsIndependent_of_torsion`: absolute cocycles relative up to torsion.
* `FarTopology.Rho.rowsIndependent_of_trivial`: a system trivial on loops.
* `FarTopology.Rho.hasPairingSignature_zero_of_isotropic`: the signature.
-/

open Supplements
open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing Set SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.Rho

variable {M W : Type} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
  [TopologicalSpace W] {Γ : Type} [Group Γ] {n : ℕ} {i : C(M, W)} {a : singularCochain W Γ 1}
  {z : singularChain W 4}

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

/-- **The signature is zero** once isotropic cocycles with independent rows are half as many as the
second Betti number. -/
theorem hasPairingSignature_zero_of_isotropic (hW : IsTopologicalManifold 4 W) [CompactSpace W]
    (hG : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    (hz : singularChainBoundary W 4 z ∈ singularChainsIn W (boundary 4 W) 3) {k : ℕ}
    (hk : Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * k)
    {x : Fin k → equivariantCocycles a (boundary 4 W)}
    (hiso : ∀ j l, cupValue a 2 2 4 z (x j).1 (x l).1 = 0)
    (hx : RowsIndependent (cocyclePairing a z (boundary 4 W)) x) :
    HasPairingSignature (cocyclePairing a z (boundary 4 W)) 0 := by
  have := hW.t2Space
  have := hW.1
  let _ := TopologicalSpace.metrizableSpaceMetric W
  have hF := hasFolnerSets_of_isPolyTorsionFreeAbelian hG
  have hB : ∀ x y, cocyclePairing a z (boundary 4 W) x y =
      adjointElement (cocyclePairing a z (boundary 4 W) y x) := fun x y =>
    equivariantPairing_symm ha hz x.2 y.2
  have hrank : ∀ v : Fin (2 * k + 1) → equivariantCocycles a (boundary 4 W),
      ¬RowsIndependent (cocyclePairing a z (boundary 4 W)) v :=
    not_rowsIndependent_of_rank_le hW hG ha hz (hk.trans (by norm_cast)).le
  exact (hasPairingSignature_iff_stable hF hB hrank).2
    (stable_isL2Signature_zero_of_isotropic hF hB hrank x hx hiso)

/-- **When absolute cocycles are relative up to torsion** cocycles with augmented duals have
independent rows. -/
theorem rowsIndependent_of_torsion (hi : IsH1Bordism i)
    (hG : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    (hz : IsRelativeFundamentalCycle z) {k : ℕ}
    {x : Fin k → equivariantCocycles a (boundary 4 W)} {ψ : Fin k → singularCochain W ℂ 2}
    (hψ : ∀ l, singularCoboundary ℂ W ℂ 2 (ψ l) = 0)
    (hpair : ∀ j l, linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4
      (fun σ => starRingEnd ℂ (augmentCochain (x j).1 σ)) (ψ l)) z = if j = l then 1 else 0)
    (htors : ∀ y : singularCochain W (MonoidAlgebra ℂ Γ) 2, equivariantCoboundary a y = 0 →
      ∃ t : MonoidAlgebra ℂ Γ, t ≠ 0 ∧ ∃ x ∈ equivariantCocycles a (boundary 4 W),
        ∃ w, equivariantCoboundary a w = x - MulOpposite.op t • y) :
    RowsIndependent (cocyclePairing a z (boundary 4 W)) x := by
  have hW := hi.1.1
  have := hi.1.2.1
  have := hW.t2Space
  have := hW.1
  let _ := TopologicalSpace.metrizableSpaceMetric W
  intro r hr
  refine eq_zero_of_forall_cupValue_eq_zero hW hG ha hz.1 x hψ hpair
    (fun φ hφ => exists_coboundary_eq_three hi hφ) fun y hy => ?_
  obtain ⟨t, ht, y', hy', w, hw⟩ := htors y hy
  have h : (∑ j, r j * cupValue a 2 2 4 z (x j).1 y) * t = 0 := by
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hr ⟨y', hy'⟩)
    rw [mul_assoc]
    refine congrArg (r j * ·) ?_
    show _ = cupValue a 2 2 4 z (x j).1 y'
    rw [show y' = MulOpposite.op t • y + equivariantCoboundary a w by rw [hw, add_sub_cancel],
      map_add, cupValue_coboundary_eq_zero ha hz.1 (x j).2, add_zero, map_smul]
    rfl
  exact (mul_eq_zero.1 h).resolve_right ht

omit [ConnectedSpace M] [CompactSpace M] [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
/-- **With a system trivial on loops** cocycles with augmented relative duals have independent
rows: the duals lift to relative twisted cocycles. -/
theorem rowsIndependent_of_trivial (hi : IsH1Bordism i)
    (hG : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a) {x₀ : W}
    (htriv : ∀ γ : Path x₀ x₀, a (ofPath γ) = 1) {k : ℕ}
    {x : Fin k → equivariantCocycles a (boundary 4 W)} {ψ : Fin k → singularCochain W ℂ 2}
    (hψ : ∀ l, singularCoboundary ℂ W ℂ 2 (ψ l) = 0 ∧ IsVanishingOn (ψ l) (boundary 4 W))
    (hpair : ∀ j l, linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4
      (fun σ => starRingEnd ℂ (augmentCochain (x j).1 σ)) (ψ l)) z = if j = l then 1 else 0) :
    RowsIndependent (cocyclePairing a z (boundary 4 W)) x := by
  classical
  have := hi.2.1
  have := hi.1.1.pathConnectedSpace
  have h1 : IsGroupCocycle fun _ : (TopCat.toSSet.obj (TopCat.of W)) _⦋1⦌ => (1 : Γ) :=
    fun _ => one_mul 1
  obtain ⟨u, hu⟩ := (isCocycle_of_isGroupCocycle h1).exists_gauge_of_loops_eq
    (isCocycle_of_isGroupCocycle ha) x₀ fun γ => (htriv γ).symm
  subst hu
  intro r hr
  let y : Fin k → equivariantCocycles (Twisted.gauge u fun _ => (1 : Γ)) (boundary 4 W) := fun l =>
    ⟨gaugeCochain u fun σ => MonoidAlgebra.single 1 (ψ l σ),
      gaugeCochain_mem_equivariantCocycles u ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
        rw [(hψ l).2 σ hσ, MonoidAlgebra.single_zero], by
      funext σ
      have h := congrArg (MonoidAlgebra.singleAddHom (1 : Γ)) (congrFun (hψ l).1 σ)
      rw [singularCoboundary_apply, map_sum, Fin.sum_univ_succ] at h
      simpa [equivariantCoboundary, edgeValue, MonoidAlgebra.single_mul_single, map_zsmul]
        using h⟩⟩
  have := uniqueProds_of_isPolyTorsionFreeAbelian hG
  refine (augmentationInjective_of_isPolyTorsionFreeAbelian ℂ hG).eq_zero_of_vecMul
    (Matrix.of fun j l => cocyclePairing _ z (boundary 4 W) (x j) (y l))
    (fun v hv => ?_) (funext fun l => hr (y l))
  have h : (Matrix.of fun j l => cocyclePairing _ z (boundary 4 W) (x j) (y l)).map
      (MonoidAlgebra.lift ℂ ℂ Γ 1) = 1 := Matrix.ext fun j l => by
    show MonoidAlgebra.lift ℂ ℂ Γ 1 (cupValue _ 2 2 4 z (x j).1 (y l).1) = _
    rw [lift_cupValue, Matrix.one_apply, ← hpair j l]
    refine congrArg (fun φ => linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4 _ φ) z)
      (funext fun σ => ?_)
    simp [augmentCochain, y, gaugeCochain]
  simpa [h] using hv

/-- The constant system gives signature zero. -/
theorem hasPairingSignature_zero_one (hi : IsH1Bordism i) {b : ℕ}
    (hL : HasDualClasses n b W) (hG : Group.IsPolyTorsionFreeAbelian Γ) (hΓ : derivedSeries Γ n = ⊥)
    (hz : IsRelativeFundamentalCycle z) :
    HasPairingSignature (cocyclePairing (fun _ => (1 : Γ)) z (boundary 4 W)) 0 := by
  have := hi.1.2.1
  have := hi.2.1
  obtain ⟨x₀⟩ : Nonempty W := inferInstance
  have ha : IsGroupCocycle fun _ : (TopCat.toSSet.obj (TopCat.of W)) _⦋1⦌ => (1 : Γ) :=
    fun _ => one_mul 1
  obtain ⟨k, x, ψ, hk, hiso, hψ, hpair⟩ := exists_isotropicCocycles hi hL hΓ ha hz
  exact hasPairingSignature_zero_of_isotropic hi.1.1 hG ha hz.1 hk hiso
    (rowsIndependent_of_trivial hi hG ha (x₀ := x₀) (fun _ => rfl) hψ hpair)

end FarTopology.Rho

end
