/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.LinkingClassSymm
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Algebraically split links in the 3-sphere

A link in an integral homology sphere is algebraically split when each component is null-homologous
in the complement of each other one, `Manifold3.IsAlgebraicallySplit`.  In the 3-sphere these are
the links with linking numbers zero, `Knot.Link.IsAlgebraicallySplit`.
-/

open scoped Manifold

namespace SharedLemmasB.AlgebraicallySplitLinks

/-- A link in the 3-sphere has null-homologous components, each in the complement of each other one,
exactly when its linking numbers are zero. -/
theorem isAlgebraicallySplit_iff {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Manifold3.IsAlgebraicallySplit L ↔ L.IsAlgebraicallySplit := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h : Manifold3.IsIntegralHomologySphere (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩
  exact (and_iff_right h).trans (forall₃_congr fun _ _ hij =>
    Manifold3.linkingHomology_eq_one_iff_sphereLinkingNumber hij)

end SharedLemmasB.AlgebraicallySplitLinks
