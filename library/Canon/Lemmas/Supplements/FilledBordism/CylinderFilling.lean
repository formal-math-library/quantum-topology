/-
The cylinder over the boundary of a manifold, with a copy of the manifold at each end, bounds the
product of a segment and the manifold.
-/
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.BordismPresentation.Signature.Product.HomProduct
import Canon.Lemmas.BordismPresentation.Signature.Unique
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.SegmentSignature

/-!
# The product of a segment and a manifold with boundary

The cylinder over the boundary of a compact manifold `H`, closed up by `H` at one end and by `-H` at
the other, bounds the product `[0, 1] × H` with its corners smoothed.

## Main results

* `Supplements.exists_bounding_cylinder`: the bounding manifold.
-/

open Set BordismB BordismPresentation.Signature
open Manifold (halfLineMk)
open BordismB.ClosedOrientedManifold (empty)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

/-- **The cylinder over the boundary of `H` bounds the product of a segment and `H`.**  The product
and the bounding manifold are homeomorphic, by a local diffeomorphism away from the corners.  The
signature is zero. -/
theorem exists_bounding_cylinder {m : ℕ} {Y : ClosedOrientedManifold m}
    (H : BordismB (empty m) Y) :
    ∃ (V : Bounding (𝓡∂ (m + 1)) (glue (glue H (cylinder Y)) H.reverse).carrier
        (glue (glue H (cylinder Y)) H.reverse).orientation)
      (e : Icc (0 : ℝ) 1 × H.carrier ≃ₜ V.carrier),
      (∀ q, (q.1 ≠ 0 ∧ q.1 ≠ 1) ∨ q.2 ∉ range H.outEnd →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ e q ∧
        ((-Manifold.Orientation.icc 0 1).prod H.orientation).PreservesAt V.orientation e q) ∧
      (∀ p, e (0, p) = V.collar (halfLineMk 0, glueInl _ _ (glueInl _ _ p))) ∧
      (∀ p, e (1, p) = V.collar (halfLineMk 0, glueInr (glue H (cylinder Y)) H.reverse p)) ∧
      (∀ q : Icc (0 : ℝ) 1 × Y.carrier, e (q.1, H.outEnd q.2) = V.collar (halfLineMk 0,
        glueInl _ _ (glueInr _ _ ((cylinderDiffeomorph Y).symm q)))) ∧
      ∀ k, m + 2 = 2 * k + 2 * k → Manifold.IsSignature k V.orientation 0 := by
  obtain ⟨β₀, β₁, h⟩ := exists_isProductBoundary_of_isGluing (Diffeomorph.refl _ H.carrier ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl _) ⟨1, one_pos, fun _ _ _ => rfl⟩
    (isProduct_cylinderChart Y) (isGluing_glue H (cylinder Y))
    (isGluing_glue (glue H (cylinder Y)) H.reverse)
  obtain ⟨V, e, hd, h0, h1, hs⟩ := h.exists_straightened
  have := isEmpty_cylinder_carrier (empty m)
  have : IsEmpty (emptyBordism (empty m) (empty m)).carrier := inferInstanceAs (IsEmpty Empty)
  have hbd : ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary V.carrier =
      V.targetCollar '' {p | p.1.1 0 = 0} := by
    rw [V.boundary_eq]
    simp [Set.eq_empty_of_isEmpty]
  rw [← Manifold.Orientation.neg_prod] at hd
  let W : Bounding (𝓡∂ (m + 1)) (glue (glue H (cylinder Y)) H.reverse).carrier
      (glue (glue H (cylinder Y)) H.reverse).orientation := {
    carrier := V.carrier
    orientation := V.orientation
    collar := V.targetCollar
    isLocalDiffeomorph_collar := V.isLocalDiffeomorph_targetCollar
    injective_collar := V.injective_targetCollar
    reverses_collar := V.reverses_targetCollar
    boundary_eq := hbd }
  have : LocallyConnectedSpace V.carrier := Bounding.instLocallyConnectedSpaceCarrier W
  refine ⟨W, e, hd, h0, h1, fun q => hs q.1 q.2, fun k hk => ?_⟩
  refine BordismPresentation.SignatureLayer.isSignature_of_homeomorph (M' := V.carrier)
    (Manifold.isSignature_icc_prod (-Manifold.Orientation.icc 0 1) H.orientation (by omega)) rfl e
    (fun q => ?_) dense_univ fun q _ hq => ?_
  · rw [ModelWithCorners.boundary_prod, boundary_eq_range_outEnd, boundary_Icc, hbd]
    constructor
    · rintro ⟨⟨t, x⟩, ht, hx⟩
      obtain rfl : t = halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
      rcases GluedSpace.exists_inl_or_inr x with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rcases GluedSpace.exists_inl_or_inr x with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · exact .inr ⟨.inl (congrArg Prod.fst (e.injective ((h0 x).trans hx)).symm), trivial⟩
        · obtain ⟨q', rfl⟩ := (cylinderDiffeomorph Y).symm.surjective x
          exact .inl ⟨trivial, q'.2, congrArg Prod.snd (e.injective ((hs q'.1 q'.2).trans hx))⟩
      · exact .inr ⟨.inr (congrArg Prod.fst (e.injective ((h1 x).trans hx)).symm), trivial⟩
    · obtain ⟨u, p⟩ := q
      rintro (⟨-, y, rfl⟩ | ⟨rfl | rfl, -⟩)
      · exact ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, (hs u y).symm⟩
      · exact ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, (h0 p).symm⟩
      · exact ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, (h1 p).symm⟩
  · have h' : q.2 ∉ range H.outEnd := by
      rw [← boundary_eq_range_outEnd]
      have hq' : q ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).interior (Icc (0 : ℝ) 1 × H.carrier) := hq
      rw [ModelWithCorners.interior_prod] at hq'
      exact disjoint_left.1 (𝓡∂ (m + 1)).disjoint_interior_boundary hq'.2
    exact ⟨(hd q (.inr h')).1.mdifferentiableAt (by simp), (hd q (.inr h')).2⟩

end Supplements

end
