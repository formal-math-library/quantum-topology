import Canon.Other.Proofs.Lemmas.FiniteGauge.UnionBundle
import Canon.Other.Proofs.Lemmas.Manifold.Cup.CocycleClass
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Properties of the cup product form of a surface

The cup product form is alternating, and on a disjoint union it is the sum of the forms of the
two parts.
-/

noncomputable section

open scoped Manifold

namespace Canon

namespace ClosedOrientedManifold

/-- The cup product form is alternating. -/
theorem cupForm_isAlt (S : ClosedOrientedManifold 2) : S.cupForm.IsAlt := fun u => by
  have ha := S.isRepresentedBy_representingCochain u
  have hc := S.isFundamentalCycle_surfaceCycle
  have hcyc := isRealOneCocycle_of_cycleClass ha
  rw [S.cupForm_eq_evalChain hc ha ha]
  have := evalChain_realCupCochain_swap hcyc hcyc (isSingularCycle_succ.1 hc.isSingularCycle)
  linarith

/-- The cup product form of a disjoint union is the sum of those of the parts. -/
theorem cupForm_disjointUnion (S T : ClosedOrientedManifold 2)
    (u v : RealFirstCohomology (S.disjointUnion T).carrier) :
    (S.disjointUnion T).cupForm u v =
      S.cupForm (RealFirstCohomology.map inlMap u) (RealFirstCohomology.map inlMap v) +
        T.cupForm (RealFirstCohomology.map inrMap u) (RealFirstCohomology.map inrMap v) := by
  have hu := (S.disjointUnion T).isRepresentedBy_representingCochain u
  have hv := (S.disjointUnion T).isRepresentedBy_representingCochain v
  rw [(S.disjointUnion T).cupForm_eq_evalChain
      (S.isFundamentalCycle_surfaceCycle.union T.isFundamentalCycle_surfaceCycle) hu hv,
    S.cupForm_eq_evalChain S.isFundamentalCycle_surfaceCycle (hu.map inlMap) (hv.map inlMap),
    T.cupForm_eq_evalChain T.isFundamentalCycle_surfaceCycle (hu.map inrMap) (hv.map inrMap),
    map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine DFunLike.congr_fun (singularChains_addHom_ext (f := (evalChain (realCupCochain _ _)).comp
      (pushChain inlMap 2)) fun σ => ?_) S.surfaceCycle
    simp [pushChain_toChain, realCupCochain, SingularSimplex.face, ContinuousMap.comp_assoc]
  · refine DFunLike.congr_fun (singularChains_addHom_ext (f := (evalChain (realCupCochain _ _)).comp
      (pushChain inrMap 2)) fun σ => ?_) T.surfaceCycle
    simp [pushChain_toChain, realCupCochain, SingularSimplex.face, ContinuousMap.comp_assoc]

end ClosedOrientedManifold

end Canon

end
