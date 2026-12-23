import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The closed disc as a surface

A space homeomorphic to the closed disc is a surface of genus zero with one boundary circle.
-/

noncomputable section

open Set Topology Metric

namespace Canon.DiscSurface

open Classical in
/-- The open disc as a chart of the closed disc, by inclusion in the plane. -/
def interiorChart :
    OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (EuclideanSpace ℝ (Fin 2)) where
  toFun y := y.1
  invFun y := if h : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then ⟨y, h⟩
    else ⟨0, mem_closedBall_self zero_le_one⟩
  source := {y | ‖y.1‖ < 1}
  target := ball 0 1
  map_source' y hy := mem_ball_zero_iff.2 hy
  map_target' y hy := by
    simp only [mem_ofPred_eq, dif_pos (ball_subset_closedBall hy)]
    exact mem_ball_zero_iff.1 hy
  left_inv' y _ := dif_pos y.2
  right_inv' y hy := by simp only [dif_pos (ball_subset_closedBall hy)]
  open_source := isOpen_lt continuous_subtype_val.norm continuous_const
  open_target := isOpen_ball
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    ((continuousOn_id (s := ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).congr fun y hy => by
      simp only [Function.comp_apply, dif_pos (ball_subset_closedBall hy), id])

theorem isOrientableManifold_closedDisc :
    IsOrientableManifold 2 (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨isTopologicalManifoldWithBoundary_closedBall, {interiorChart}, fun x hx => ?_, ?_⟩
  · refine ⟨_, rfl, lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun h => ?_⟩
    exact mem_manifoldBoundary_closedBall_iff.2 h hx
  · rintro _ rfl _ rfl x ⟨hx, -⟩
    refine isOrientationPreservingAt_iff.2 (HasLocalClass.congr
      (isOrientationPreservingAt_iff.1 (hasLocalClass_id (interiorChart x))) ?_)
    filter_upwards [interiorChart.open_target.mem_nhds (interiorChart.map_source hx)] with u hu
    exact (interiorChart.right_inv hu).symm

theorem isConnected_manifoldBoundary_closedDisc :
    IsConnected (manifoldBoundary 2 (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  constructor
  · exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩,
      mem_manifoldBoundary_closedBall_iff.2 (by simp)⟩
  · refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have h : Subtype.val '' manifoldBoundary 2 (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        sphere 0 1 := by
      ext y
      refine ⟨fun ⟨z, hz, e⟩ => by
        subst e; exact mem_sphere_zero_iff_norm.2 (mem_manifoldBoundary_closedBall_iff.1 hz),
        fun hy => ?_⟩
      have hy' : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
      exact ⟨⟨y, mem_closedBall_zero_iff.2 hy'.le⟩, mem_manifoldBoundary_closedBall_iff.2 hy',
        rfl⟩
    rw [h]
    exact isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1

/-- A space homeomorphic to the closed disc is a surface of type `(0, 1)`. -/
theorem isSurfaceOfType_of_homeomorph_closedDisc {S : Type*} [TopologicalSpace S]
    (h : S ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : IsSurfaceOfType 0 1 S where
  orientable := isOrientableManifold_closedDisc.of_homeomorph h.symm
  compactSpace :=
    haveI : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    h.symm.compactSpace
  connectedSpace :=
    haveI : ConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isConnected_iff_connectedSpace.1 ((convex_closedBall _ _).isConnected ⟨0, by simp⟩)
    h.symm.surjective.connectedSpace h.symm.continuous
  boundaryComponents := by
    have hc : IsConnected (manifoldBoundary 2 S) := by
      rw [← image_manifoldBoundary h.symm]
      exact isConnected_manifoldBoundary_closedDisc.image _ h.symm.continuous.continuousOn
    have := isConnected_iff_connectedSpace.1 hc
    have : Subsingleton (ConnectedComponents (manifoldBoundary 2 S)) :=
      ⟨fun a b => by
        induction a using Quotient.inductionOn with
        | h x => induction b using Quotient.inductionOn with
          | h y => exact ConnectedComponents.coe_eq_coe.2 (by
              rw [PreconnectedSpace.connectedComponent_eq_univ,
                PreconnectedSpace.connectedComponent_eq_univ])⟩
    obtain ⟨x⟩ : Nonempty (manifoldBoundary 2 S) := inferInstance
    have : Unique (ConnectedComponents (manifoldBoundary 2 S)) :=
      uniqueOfSubsingleton (x : ConnectedComponents _)
    exact ⟨Equiv.ofUnique _ _⟩
  firstHomology x := by
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      Convex.contractibleSpace (convex_closedBall _ _) ⟨0, by simp⟩
    have : ContractibleSpace S := h.contractibleSpace
    have : SimplyConnectedSpace S := inferInstance
    have hc : Subsingleton (Abelianization (FundamentalGroup S x)) :=
      ⟨fun a b => by
        induction a using QuotientGroup.induction_on with
        | _ a => induction b using QuotientGroup.induction_on with
          | _ b => rw [Subsingleton.elim a b]⟩
    have : Subsingleton (AbelianizedFundamentalGroup S x) := Additive.toMul.injective.subsingleton
    have : Subsingleton (Fin (2 * 0 + (1 - 1)) → ℤ) :=
      ⟨fun a b => funext fun i => absurd i.isLt (by simp)⟩
    exact ⟨AddEquiv.ofBijective (0 : _ →+ _)
      ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩⟩

end Canon.DiscSurface
