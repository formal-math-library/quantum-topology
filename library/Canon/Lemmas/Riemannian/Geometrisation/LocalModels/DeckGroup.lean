/-
The fundamental group of a space with a non-negatively curved universal covering.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.VirtuallyAbelian
import Mathlib.Topology.Homotopy.Lifting

/-!
# Fundamental groups of non-negatively curved models

`LocalModels.exists_abelian_finiteIndex_fundamentalGroup`: a space with a simply connected
quotient covering whose total space is proper and non-negatively curved, the deck group acting
by isometries, has a finitely generated fundamental group with an abelian subgroup of finite
index.  This is the hypothesis of `LocalModels.exists_isCyclic_of_exhaustion`.
-/

open Metric Set Topology

namespace LocalModels

variable {Y X G : Type*} [MetricSpace Y] [ProperSpace Y] [TopologicalSpace X] [Group G]
  [MulAction G Y] [IsIsometricSMul G Y] {p : Y → X}

/-- Only finitely many deck transformations move a point a bounded distance. -/
theorem finite_setOf_dist_smul_le (hp : IsQuotientCoveringMap p G) (e : Y) (R : ℝ) :
    {g : G | dist (g • e) e ≤ R}.Finite := by
  have := hp.isCancelSMul
  obtain ⟨U, hU, hdisj⟩ := hp.disjoint e
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hsep : ∀ g h : G, dist (g • e) (h • e) < r → g = h := fun g h hd => by
    rw [← dist_smul h⁻¹, inv_smul_smul, smul_smul, ← mem_ball] at hd
    exact (inv_mul_eq_one.1 (hdisj _ ⟨_, ⟨e, hrU (mem_ball_self hr), rfl⟩, hrU hd⟩)).symm
  obtain ⟨t, -, htf, ht⟩ := finite_cover_balls_of_compact (isCompact_closedBall e R) (half_pos hr)
  have hc : ∀ g ∈ {g : G | dist (g • e) e ≤ R}, ∃ c ∈ t, dist (g • e) c < r / 2 := fun g hg => by
    simpa using mem_iUnion₂.1 (ht (mem_closedBall.2 hg))
  have : Nonempty Y := ⟨e⟩
  choose! c hct hcd using hc
  refine Finite.of_finite_image (htf.subset (image_subset_iff.2 hct)) fun g hg h hh hgh => ?_
  refine hsep g h ?_
  have h1 := hcd g hg
  have h2 := hcd h hh
  rw [← hgh] at h2
  linarith [dist_triangle (g • e) (c g) (h • e), dist_comm (h • e) (c g)]

/-- **The fundamental group of a non-negatively curved model.** If the total space of a simply
connected quotient covering is proper and non-negatively curved and the deck group acts by
isometries, the fundamental group of the base is finitely generated and has an abelian subgroup
of finite index. -/
theorem exists_abelian_finiteIndex_fundamentalGroup [SimplyConnectedSpace Y]
    (hY : IsNonnegCurved Y) (hp : IsQuotientCoveringMap p G) {x : X} (e : p ⁻¹' {x}) :
    Group.FG (FundamentalGroup X x) ∧ ∃ A : Subgroup (FundamentalGroup X x), A.FiniteIndex ∧
      ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  obtain ⟨hfg, H, hH, hcomm⟩ := exists_abelian_finiteIndex (Γ := G) hY (e : Y)
    (finite_setOf_dist_smul_le hp e)
  let f : FundamentalGroup X x ≃* G :=
    (hp.fundamentalGroupEquiv e).trans (MulEquiv.inv' G).symm
  refine ⟨(Group.fg_of_surjective (hG := hfg) (f := f.symm.toMonoidHom) f.symm.surjective),
    H.comap f.toMonoidHom, ⟨?_⟩, fun a ha b hb => f.injective ?_⟩
  · rw [Subgroup.index_comap_of_surjective _ f.surjective]
    exact hH.index_ne_zero
  · rw [map_mul, map_mul]
    exact hcomm _ ha _ hb

end LocalModels
