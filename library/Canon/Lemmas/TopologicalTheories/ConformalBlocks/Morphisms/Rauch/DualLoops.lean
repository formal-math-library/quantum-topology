/-
A class with a dual loop has one off any finite set.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.LoopsAvoid

/-!
# Moving a dual loop off finitely many points

A dual loop is carried along a path to a base point off the given points, which does not change its
homology class, and then made to avoid them by a homotopy with fixed base point.

## Main results

* `FarTopology.ConformalBlocks.IsDualLoop.exists_compl`: the loop.
-/

open AlgebraicTopology BordismB Set
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2}

/-- **A class with a dual loop has one off any finite set.** -/
theorem IsDualLoop.exists_compl {a : singularCohomologyB ℤ S.carrier ℤ 1} {γ : ℝ → S.carrier}
    (h : IsDualLoop S a γ) {Q : Set S.carrier} (hQ : Q.Finite) :
    ∃ γ', IsDualLoop S a γ' ∧ range γ' ⊆ Qᶜ := by
  obtain ⟨hs, hper, hc, hd⟩ := h
  obtain ⟨-, hcl⟩ := loopHomologyClass_eq_cycleClass hc hper
  rw [hcl] at hd
  set q : Path (γ 0) (γ 0) :=
    (Manifold.segmentImage hc 0 1).cast rfl (by simpa using (hper 0).symm)
  have hq : S.IsPoincareDual (q := 1) (p := 1) a
      (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm
          (Finsupp.single (Hurewicz.pathSimplex q) 1))) := hd
  obtain ⟨x, hxp, hxQ⟩ := exists_mem_connectedComponent_notMem (γ 0) hQ
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  rw [← pathComponent_eq_connectedComponent] at hxp
  set δ : Path (γ 0) x := Joined.somePath hxp
  have := hQ.to_subtype
  set p : Path x x := δ.symm.trans (q.trans δ)
  obtain ⟨q', hq', hh⟩ := Manifold.exists_homotopic_path_avoid (n := 2)
    (P := EuclideanSpace ℝ (Fin 0)) (D := Qᶜ) (ι := Q) (g := fun i _ => (i : S.carrier))
    (W := fun _ => univ) (by simp) (fun _ => isOpen_univ) (fun _ => contMDiffOn_const)
    (fun z hz => mem_iUnion.2 ⟨⟨z, not_not.1 hz⟩, 0, mem_univ _, rfl⟩) p hxQ hxQ
  refine exists_isDualLoop_of_path hQ.isClosed.isOpen_compl q' hq' ?_
  refine (congrArg (S.IsPoincareDual (q := 1) (p := 1) a) ?_).mp hq
  refine (Hurewicz.cycleClass_single_pathSimplex q).2.trans
    (Eq.trans ?_ (Hurewicz.cycleClass_single_pathSimplex q').2.symm)
  have h := Hurewicz.loopClass_fundamentalGroupMulEquivOfPath
    (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) (ULift.moduleEquiv (R := ℤ) (M := ℤ)) δ
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)))
  have e : FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := rfl
  rw [toMul_ofMul, e] at h
  exact h.symm.trans (congrArg (fun c => Hurewicz.loopClass _ _
    (Additive.ofMul (FundamentalGroup.fromPath c))) (Quotient.sound hh))

end FarTopology.ConformalBlocks

end
