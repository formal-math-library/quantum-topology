/-
The isotropic twisted cocycles of dual classes.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Linking.LoopCocycle
import Canon.Lemmas.TopologicalTheories.Rho.ClassCocycles
import Canon.Lemmas.TopologicalTheories.Rho.Solution.AbsoluteIndependence
import Canon.Lemmas.TopologicalTheories.Rho.Solution.DualCocycles
import Canon.Lemmas.Knot.Solvable.LagrangianPieces
import Canon.Lemmas.Knot.Solvable.WallNumber

/-!
# The isotropic cocycles of dual classes

Let an `H₁`-bordism have dual classes of the levels `n` and `b`.  A system of coefficients in a
group with trivial `n`-th derived subgroup is trivial on the loops of the covering that belongs to
the `n`-th derived subgroup.  So the classes of this covering give twisted cocycles relative to the
boundary.  The twisted products of these cocycles vanish, as the intersection form of the covering
does on the classes, and the duals show that their augmentations are independent.

## Main results

* `FarTopology.Rho.exists_isotropicCocycles`: the cocycles and the duals of their augmentations.
-/

open Supplements CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open TopManifold.IsRhoInvariant MixedLemmas SingularHomology
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.Rho

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {Γ : Type} [Group Γ]
  {a : singularCochain W Γ 1} {z : singularChain W 4} {n : ℕ} {i : C(M, W)}

/-- A system of coefficients in a group with trivial `n`-th derived subgroup is trivial on the loops
of the covering that belongs to the `n`-th derived subgroup. -/
theorem eq_one_of_range_eq_derivedSeries (ha : IsGroupCocycle a) (hΓ : derivedSeries Γ n = ⊥)
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {p : C(E, W)} {e : E}
    (hp : (FundamentalGroup.Concat.map p (rfl : p e = p e)).range = derivedSeries _ n) {e₁ : E}
    (γ : Path e₁ e₁) : a (ofPath (γ.map p.continuous)) = 1 := by
  have hc := isCocycle_of_isGroupCocycle ha
  let δ := PathConnectedSpace.somePath e e₁
  have h : Rank.Linking.cocycleHom ha (p e) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((δ.trans γ).trans δ.symm).map p.continuous))) ∈
        derivedSeries Γ n := map_derivedSeries_le_derivedSeries _ n
    ⟨_, (range_map_eq_derivedSeries hp).le ⟨FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((δ.trans γ).trans δ.symm)), rfl⟩, rfl⟩
  rwa [hΓ, Subgroup.mem_bot, Rank.Linking.cocycleHom_mk, inv_eq_one, Path.map_trans, Path.map_trans,
    ← Path.map_symm, hc.ofPath_trans, hc.ofPath_trans, hc.ofPath_symm, mul_inv_eq_one,
    mul_eq_left] at h

/-- **The isotropic cocycles of a Lagrangian** with their duals. -/
theorem exists_isotropicCocycles [ConnectedSpace M] [CompactSpace M] (hi : IsH1Bordism i) {b : ℕ}
    (hL : HasDualClasses n b W) (hΓ : derivedSeries Γ n = ⊥) (ha : IsGroupCocycle a)
    (hz : IsRelativeFundamentalCycle z) :
    ∃ (k : ℕ) (x : Fin k → equivariantCocycles a (boundary 4 W))
      (ψ : Fin k → singularCochain W ℂ 2), Module.rank ℤ (integralH2 W) = 2 * k ∧
      (∀ j l, cupValue a 2 2 4 z (x j).1 (x l).1 = 0) ∧
      (∀ l, singularCoboundary ℂ W ℂ 2 (ψ l) = 0 ∧ IsVanishingOn (ψ l) (boundary 4 W)) ∧
      ∀ j l, linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4
        (fun σ => starRingEnd ℂ (augmentCochain (x j).1 σ)) (ψ l)) z = if j = l then 1 else 0 := by
  classical
  obtain ⟨E', E, _, _, r, q, e, o', o, k, l, d, hl, hd, hrank⟩ := hL
  refine ⟨k, ?_⟩
  obtain rfl | hk := k.eq_zero_or_pos
  · exact ⟨Fin.elim0, Fin.elim0, hrank, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  have hW := hi.1.1
  have := hi.1.2.1
  have := hi.2.1
  have := hW.pathConnectedSpace
  obtain ⟨hp, hs, hE', ⟨oW, ho⟩, hN, -⟩ := hl ⟨0, hk⟩ ⟨0, hk⟩
  obtain ⟨hq, -, hE, -, -, -⟩ := hd ⟨0, hk⟩ ⟨0, hk⟩
  have hl' : ∀ i j (τ : deckTransformations (q.comp r)),
      MixedLemmas.IsIntersectionNumber o' (l i) (integralH2Map (τ.1 : C(E', E')) (l j)) 0 :=
    fun i j τ => by
      have h : FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r) (e₀ := e) (derivedSeries _ n)
        (l i) (l j) (if False then 1 else 0) := by simpa using hl i j
      simpa using h.deck τ
  obtain ⟨x, t, _, _, -, -, hx, ht, htb⟩ := exists_twistedCocycles hW hz hp hs ho ha
    (fun _ γ => eq_one_of_range_eq_derivedSeries ha hΓ hN γ) (l := l) fun j => ⟨_, _, hl' j j 1⟩
  -- the duals as cycles of the interior
  choose c hc hcd using fun j => exists_interior_chainClass_eq hW (integralH2Map q (d j))
  have hcb : ∀ j, singularChainBoundary W 2
      (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ (c j)) = 0 := fun j =>
    (singularChainBoundary_singularChainPush 2 _ (c j)).trans (by rw [hc, map_zero])
  obtain ⟨u, hu⟩ := HalfSolvable.exists_isIntersectionNumber_lift hW hW hq
    (Homeomorph.refl W).isCoveringMap (f := .id W)
    hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal (J := q) rfl o oW
  have htd : ∀ i j, linearCombination ℤ (t i)
      (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ (c j)) =
        if i = j then ((u : ℤ) : ℚ) else 0 := fun i j => by
    have h := hu q rfl _ _ _ (hd i j).deck
    have hτ : ∀ τ : deckTransformations q, q.comp (τ.1 : C(E, E)) = q := fun τ =>
      ContinuousMap.ext (congrFun τ.2)
    simp only [hτ, Set.ofPred_true, finsum_mem_univ] at h
    rw [← hcd, ← integralH2Map_comp, finsum_eq_single _ 1 fun τ hτ => if_neg fun h => hτ h.2] at h
    refine (htb i _ (hcb j)
      (singularChainPush_mem_singularChainsIn_of_forall 2 _ Subtype.coe_prop _) _ h).trans ?_
    split_ifs <;> simp_all
  obtain ⟨ψ, hψ, hpair⟩ := exists_dualCocycles hi hz (fun j => ⟨(ht j).1, (ht j).2.1⟩)
    (d := fun j => singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ (c j))
    (fun j => ⟨hcb j, singularChainPush_mem_singularChainsIn_of_forall 2 _ Subtype.coe_prop _⟩)
    (fun j l h => (htd j l).trans (if_neg h))
    (fun j => by rw [htd, if_pos rfl]; exact_mod_cast u.ne_zero)
  refine ⟨x, ψ, hrank, fun j l => ?_, hψ, fun j l => ?_⟩
  · rw [(hx j l (fun _ => 0) (hl' j l)).2]
    simp
  obtain ⟨η, hη0, hηj⟩ := (ht j).2.2
  let η' : singularCochain W ℂ 1 := fun σ => starRingEnd ℂ (η σ)
  have hx : (fun σ => starRingEnd ℂ (augmentCochain (x j).1 σ) : singularCochain W ℂ 2) =
      complexCochain (t j) + singularCoboundary ℂ W ℂ 1 η' := by
    funext σ
    have h := congrArg (starRingEnd ℂ) (congrFun hηj σ)
    simp only [singularCoboundary_apply, map_sum, map_zsmul, Pi.sub_apply, map_sub] at h
    rw [Pi.add_apply, singularCoboundary_apply, h]
    simp [augmentCochain]
  rw [hx, map_add, LinearMap.add_apply, linearCombination_add_cochain, hpair, add_eq_left]
  have h := linearCombination_cochainCupAux_boundary (R := ℂ) (LinearMap.mul ℂ ℂ)
    (show 4 = 1 + 2 + 1 by norm_num) η' (ψ l) z
  have hv : IsVanishingOn η' (boundary 4 W) := fun σ hσ => by simp [η', hη0 σ hσ]
  rw [(hψ l).1, (hv.cochainCupAux_left (LinearMap.mul ℂ ℂ) 2 3 (ψ l)).linearCombination_eq_zero
    hz.1] at h
  simpa [linearCombination_zero_cochain] using h.symm

end FarTopology.Rho
