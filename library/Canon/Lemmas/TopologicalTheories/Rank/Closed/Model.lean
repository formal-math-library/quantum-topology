/-
The closed model of a solution and a tower exists.
-/
import Canon.Knot.Solvable.Lagrangian
import Canon.Lemmas.TopologicalTheories.Rank.Assembly.ClosedModel
import Canon.Lemmas.TopologicalTheories.Rank.Closed.Cycle
import Canon.Lemmas.TopologicalTheories.Rank.Closed.SeamHomology
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.Agrees
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.FundamentalCycle
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.SphereProductHomology
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Existence of the closed model

A solution and a tower on a path connected space whose fundamental group maps onto an infinite
cyclic group glue to a closed model.

Route: the chains glue to a cycle generating everywhere, which agrees up to sign with both.  By
Mayer–Vietoris the two pieces carry the second homology, as the seam injects into the solution in
degree one, and the tower injects in degree one.

## Main results

* `FarTopology.Rank.notLoopIn_one_of_injective`: a generator stays outside the first term.
* `FarTopology.Rank.exists_closedModel`: the closed model.
-/

open CategoryTheory AlgebraicTopology Function Set Topology SingularHomology
open TopManifold TopManifold.IsRhoInvariant TopologicalFour TopologicalFour.InfiniteRank
open TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rank

/-- A loop that generates the abelianisation of `W` stays outside the first rational derived
term of `Y`, if `W` injects on first homology and receives injectively the first homology of a
space with a non-trivial character. -/
theorem notLoopIn_one_of_injective {M W Y : Type} [TopologicalSpace M] [TopologicalSpace W]
    [TopologicalSpace Y] [PathConnectedSpace M] [PathConnectedSpace W] [PathConnectedSpace Y]
    {i : C(M, W)} (hi : Injective (integralH1.map i)) {e : C(W, Y)}
    (he : Injective (integralH1.map e)) {m : M} {χ : FundamentalGroup M m →* Multiplicative ℤ}
    (hχ : χ ≠ 1) {β : C(Circle, W)} (hβ : Generates β) : ¬ LoopIn 1 (e.comp β) := by
  intro hin
  let ψ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  set g := Rank.loopClass β
  have hin' : FundamentalGroup.map e (β 1) g ∈
      rationalDerivedSeries (FundamentalGroup Y (e (β 1))) 1 := by
    have h : Rank.loopClass (e.comp β) = FundamentalGroup.map e (β 1) g := by
      rfl
    rw [← h]
    exact hin
  obtain ⟨-, k, hk, hcomm⟩ := mem_rationalDerivedSeries_succ.1 hin'
  -- a power of the generator dies in the abelianisation of `W`
  have hW : Hurewicz.loopClass ψ (β 1) (Additive.ofMul (g ^ k)) = 0 := by
    refine he ?_
    rw [map_zero]
    refine (Hurewicz.loopClass_map ψ e (β 1) _).trans ?_
    rw [Hurewicz.loopClass_eq_zero_iff]
    rw [toMul_ofMul, map_pow, commutator_def]
    exact hcomm
  have hg : Abelianization.of g ^ k = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, Abelianization.ker_of]
    exact (Hurewicz.loopClass_eq_zero_iff ψ _ _).1 hW
  -- so does the same power of every loop
  have hall : ∀ h : FundamentalGroup W (β 1), Abelianization.of h ^ k = 1 := fun h => by
    have h1 := DFunLike.congr_fun (hβ.2 _ ((QuotientGroup.mk' (Subgroup.zpowers
      (Abelianization.of g))).comp Abelianization.of)
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _))) h
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq_one_iff _).1 h1)
    rw [← hl, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]
  refine hχ (MonoidHom.ext fun h => ?_)
  -- pull back to the space with the character
  have hM : Hurewicz.loopClass ψ m (Additive.ofMul (h ^ k)) = 0 := by
    obtain ⟨p, hp⟩ := Hurewicz.loopClass_surjective ψ (β 1)
      (integralH1.map i (Hurewicz.loopClass ψ m (Additive.ofMul h)))
    refine hi ?_
    rw [map_zero, ofMul_pow, map_nsmul, map_nsmul, ← hp, ← map_nsmul]
    exact (Hurewicz.loopClass_eq_zero_iff ψ _ (p.toMul ^ k)).2
      (by rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_pow, hall])
  have h2 := (Hurewicz.loopClass_eq_zero_iff ψ _ _).1 hM
  have h3 := Abelianization.commutator_subset_ker χ h2
  rw [MonoidHom.mem_ker, map_pow] at h3
  exact (pow_eq_one_iff_left hk.ne').1 h3

/-- A module covered by differences of the images of two modules of finite rank has rank at most the
sum of their ranks. -/
theorem rank_le_add_of_sub_surjective {R A B C : Type} [CommRing R] [IsDomain R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (hA : Module.rank R A < Cardinal.aleph0) (hB : Module.rank R B < Cardinal.aleph0) (f : A →ₗ[R] C) (g : B →ₗ[R] C)
    (h : ∀ x, ∃ u v, f u - g v = x) :
    Module.rank R C ≤ ((Module.finrank R A + Module.finrank R B : ℕ) : Cardinal) := by
  have h1 : Function.Surjective (f.range.mkQ.comp g) := fun x => by
    obtain ⟨x, rfl⟩ := f.range.mkQ_surjective x
    obtain ⟨u, v, rfl⟩ := h x
    exact ⟨-v, (Submodule.Quotient.eq _).2 ⟨-u, by rw [map_neg, map_neg]; abel⟩⟩
  rw [Nat.cast_add, Module.finrank, Module.finrank, Cardinal.cast_toNat_of_lt_aleph0 hA,
    Cardinal.cast_toNat_of_lt_aleph0 hB, ← Submodule.rank_quotient_add_rank f.range, add_comm]
  exact add_le_add (LinearMap.rank_le_of_surjective _ f.surjective_rangeRestrict)
    (LinearMap.rank_le_of_surjective _ h1)

/-- The glued manifold of two path connected pieces with a point on the seam is path connected. -/
theorem pathConnectedSpace_glued {M V W Y : Type} [TopologicalSpace M] [TopologicalSpace V]
    [TopologicalSpace W] [TopologicalSpace Y] [PathConnectedSpace V] [PathConnectedSpace W]
    [Nonempty M] {iV : C(M, V)} {iW : C(M, W)} (G : Rho.Glued iV iW Y) :
    PathConnectedSpace Y := by
  have h := (isPathConnected_range G.eA.continuous).union (isPathConnected_range G.eB.continuous)
    (by
      obtain ⟨y⟩ := ‹Nonempty M›
      exact ⟨G.seam.mid y, ⟨iV y, ContinuousMap.congr_fun G.eA_comp y⟩,
        ⟨iW y, ContinuousMap.congr_fun G.eB_comp y⟩⟩)
  rw [G.range_eA, G.range_eB, G.seam.union] at h
  exact pathConnectedSpace_iff_univ.2 h

/-- **The closed model exists.** -/
theorem exists_closedModel {M V W : Type} [TopologicalSpace M] [TopologicalSpace V]
    [TopologicalSpace W] [PathConnectedSpace M] {iV : C(M, V)} {iW : C(M, W)}
    (hV : IsH1Bordism iV) (hW : IsH1Bordism iW)
    (hrV : Module.rank ℤ (integralH2 V) < Cardinal.aleph0)
    (hrW : Module.rank ℤ (integralH2 W) < Cardinal.aleph0)
    {zW : singularChain W 4} (hzW : IsRelativeFundamentalCycle zW)
    (hM : ∃ (m : M) (χ : FundamentalGroup M m →* Multiplicative ℤ), χ ≠ 1) :
    ∃ (zV : singularChain V 4) (Y : Type) (_ : TopologicalSpace Y), CompactSpace Y ∧ T2Space Y ∧
      SecondCountableTopology Y ∧ PathConnectedSpace Y ∧ IsRelativeFundamentalCycle zV ∧
        Nonempty (ClosedModel iV iW zV zW Y) := by
  obtain ⟨⟨hVm, hVc, ⟨oV⟩, -⟩, hVconn, hiV, hbV, hVbij⟩ := hV
  obtain ⟨⟨hWm, hWc, -, -⟩, hWconn, hiW, hbW, hWbij⟩ := hW
  obtain ⟨Y, tY, hYc, hYt, hYs, ⟨G⟩⟩ := Rho.exists_glued hVm hWm hiV hiW hbV hbW
  have := compactSpace_of_range_eq_boundary (n := 3) hWm hiW hbW
  have := hVm.pathConnectedSpace
  have := hWm.pathConnectedSpace
  have hY := pathConnectedSpace_glued G
  obtain ⟨zV, hzV⟩ := exists_isRelativeFundamentalCycle hVm oV
  obtain ⟨z, hz⟩ := exists_isLocallyGenerating_glued hVm hWm G hbV hbW hzV hzW
  obtain ⟨heA, heB⟩ := isPiece_glued G hbV hbW
  have hYm : IsTopologicalManifold 4 Y :=
    isTopologicalManifold_of_forall_exists_euclidean_chart G.exists_chart
  have hzY : IsRelativeFundamentalCycle z := ⟨by rw [hz.1]; exact zero_mem _, fun x _ c hc => by
    obtain ⟨m, hm⟩ := hz.2 x c hc
    obtain ⟨w, u, hu, hw⟩ := hm.symm
    exact ⟨m, w, u, hu, hw⟩⟩
  obtain ⟨sV, hsV, hagV⟩ := exists_agrees hVm hYm heA hzV hzY
  obtain ⟨sW, hsW, hagW⟩ := exists_agrees hWm hYm heB hzW hzY
  have hinjW : Injective (integralH1.map G.eB) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨y, hy, rfl⟩ := (map_eA_eq_map_eB_iff G (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 0 v).1
      ((map_zero _).trans hv.symm)
    rw [hVbij.1 (hy.trans (map_zero _).symm)]
    exact map_zero _
  obtain ⟨m, χ, hχ⟩ := hM
  refine ⟨zV, Y, tY, hYc, hYt, hYs, hY, hzV, ⟨{
    z := z, eV := G.eA, eW := G.eB, sV := sV, sW := sW
    exists_chart := G.exists_chart
    isLocallyGenerating := hz
    isPiece_eV := heA
    isPiece_eW := heB
    disjoint_eV := ?_
    disjoint_eW := ?_
    sV_unit := Int.isUnit_iff.1 hsV
    sW_unit := Int.isUnit_iff.1 hsW
    agrees_eV := hagV
    agrees_eW := hagW
    rank_homology := ?_
    notLoopIn_one := fun β hβ => notLoopIn_one_of_injective hWbij.1 hinjW hχ hβ }⟩⟩
  · rw [G.range_eA, image_compl_boundary_eB G hbW]
    exact disjoint_compl_right
  · rw [G.range_eB, image_compl_boundary_eA G hbV]
    exact disjoint_compl_right
  · exact rank_le_add_of_sub_surjective hrV hrW _ _
      (exists_map_sub_map_eq_succ G (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 hVbij.1)

end FarTopology.Rank

end
