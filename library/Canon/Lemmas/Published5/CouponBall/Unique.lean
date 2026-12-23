/-
Two balls with the same coupon are diffeomorphic decorated cobordisms.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.CGP.SpaceModel
import Canon.Lemmas.Published5.CouponBall.Loops

/-!
# Uniqueness of the ball with one coupon

Two decorated cobordisms from the empty surface to a standard sphere whose manifolds are the ball,
with the same coupon with straight legs, are diffeomorphic: the diffeomorphism commutes with the
maps to space, and the class is determined by its restriction to the sphere.

## Main results

* `Published5.CouponModel.cohomologyClass_eq`: the class of such a ball is the only one that
  restricts to the class of the sphere.
* `Published5.CouponModel.isDiffeomorphic`: the two decorated cobordisms are diffeomorphic.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set CGP
  CGP.DecoratedSurface CGP.DecoratedCobordism

noncomputable section

namespace Published5.CouponModel

variable {r : ℕ} [NeZero r] {U : List (WeightModuleB r × Bool)}
  {d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1}
  {h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0}
  {M M' : DecoratedCobordism (DecoratedSurface.empty r) (standardSphere U d hd h0)}
  {ι : M.toBordismB.carrier → ℝ × ℝ × ℝ} {ι' : M'.toBordismB.carrier → ℝ × ℝ × ℝ}
  {f : Arrow (WeightModuleB r)}

omit [NeZero r] in
/-- A map to space that is radial near the outgoing end is the identity of the sphere there. -/
theorem apply_outEnd {W : BordismB (DecoratedSurface.empty r).surface
    (standardSphere U d hd h0).surface} {ι : W.carrier → ℝ × ℝ × ℝ}
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (W.outCollar (u, x)) = spherePoint 0 (1 - u.1 0) x)
    (x : (ClosedOrientedManifold.sphere 2).carrier) : ι (W.outEnd x) = spherePoint 0 1 x := by
  obtain ⟨ε, hε, hcol⟩ := hcol
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  have h := hcol (Manifold.halfLineMk 0) (by rw [h0]; exact hε) x
  rwa [h0, sub_zero] at h

/-- A class of the complement of the coupon and its legs that restricts to the class of the standard
sphere is the class of the ball. -/
theorem cohomologyClass_eq
    (hι : IsSpaceModel M.toBordismB ι {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1})
    (hout : ∀ x, ι (M.toBordismB.outEnd x) = spherePoint 0 1 x)
    (hfig : M.graph.figure.image ι = spaceFigure U f)
    (c : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.basePoints 1)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      M.toBordismB.outEnd (standardSphere U d hd h0).cohomologyClass c) :
    M.cohomologyClass = c := by
  obtain ⟨j, hm, hj, h⟩ := M.restrict_out
  obtain ⟨j', hm', hj', h'⟩ := hc
  obtain rfl : j = j' := ContinuousMap.ext fun x => Subtype.ext ((hj x).trans (hj' x).symm)
  have hsupp := mem_support_iff hι.2.1 hout hfig
  refine sub_eq_zero.1 (eq_zero_of_map_eq_zero
    (κ := fun w : ↥(M.graph.support)ᶜ => ι w) (n := U.length)
    ((hι.1.continuous.isClosedEmbedding hι.2.1).isEmbedding.comp .subtypeVal) (fun p => ?_)
    (P := MarkedPoint.pt '' (standardSphere U d hd h0).marks) ?_ j
    (fun x => (congrArg ι (hj x)).trans (hout x.1)) hm _ ?_ ?_)
  · have hball : p ∈ range ι ↔ radius p ≤ 1 := by
      rw [hι.2.2.1]
      exact Real.sqrt_le_one.symm
    rw [← hball]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨mem_range_self w.1, fun h => w.2 ((hsupp w).2 h)⟩
    · rintro ⟨⟨w, rfl⟩, hw⟩
      exact ⟨⟨w, fun h => hw ((hsupp w).1 h)⟩, rfl⟩
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  · exact (map_sub _ _ _).trans (sub_eq_zero.2 (h.trans h'.symm))
  · have key : ∀ y ∈ M.graph.basePoints,
        (y : M.toBordismB.carrier) = M.toBordismB.outEnd bottomPole := by
      rintro y (⟨x, -, -⟩ | ⟨x, ⟨i, hi⟩, hx⟩)
      · exact isEmptyElim x
      · rw [← hx, ← hi]
        rfl
    exact fun y hy y' hy' => Subtype.ext ((key y hy).trans (key y' hy').symm)

/-- **Uniqueness of the ball with one coupon.** -/
theorem isDiffeomorphic
    (hι : IsSpaceModel M.toBordismB ι {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1})
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (1 - u.1 0) x)
    (hfig : M.graph.figure.image ι = spaceFigure U f)
    (hι' : IsSpaceModel M'.toBordismB ι' {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1})
    (hcol' : ∃ ε : ℝ, 0 < ε ∧ ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι' (M'.toBordismB.outCollar (u, x)) = spherePoint 0 (1 - u.1 0) x)
    (hfig' : M'.graph.figure.image ι' = spaceFigure U f) (hw : M.weight = M'.weight) :
    M.IsDiffeomorphic M' := by
  have hout := apply_outEnd hcol
  have hout' := apply_outEnd hcol'
  obtain ⟨ε, hε, hcol⟩ := hcol
  obtain ⟨ε', hε', hcol'⟩ := hcol'
  obtain ⟨ψ, hψ, hψι⟩ := exists_isBordismEquiv_of_isSpaceModel hι hι' (lt_min hε hε')
    (fun p _ => isEmptyElim p.2)
    (fun p hp => (hcol p.1 (hp.trans_le (min_le_left _ _)) p.2).trans
      (hcol' p.1 (hp.trans_le (min_le_right _ _)) p.2).symm)
  have hsame : (M.graph.figure.map ψ).IsSame M'.graph.figure :=
    .of_eq (ManifoldFigure.map_eq_of_image_eq hι' (ψ.mdifferentiable (by simp)) hψι
      (hfig.trans hfig'.symm))
  have hsupp := mem_support_iff hι.2.1 hout hfig
  have hsupp' := mem_support_iff hι'.2.1 hout' hfig'
  let Q : C(↥(M.graph.support)ᶜ, ↥(M'.graph.support)ᶜ) :=
    ⟨fun q => ⟨ψ q, fun hq => q.2 ((hsupp _).2 (hψι q ▸ (hsupp' _).1 hq))⟩,
      (ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hQ : MapsTo Q M.graph.basePoints M'.graph.basePoints := by
    rintro q (⟨y, hy, hyq⟩ | ⟨y, hy, hyq⟩)
    · exact isEmptyElim y
    · exact Or.inr ⟨y, hy, (hψ.apply_outEnd y).symm.trans (congrArg ψ hyq)⟩
  refine ⟨ψ, hψ, hsame, ⟨Q, hQ, fun _ => rfl, ?_⟩, hw⟩
  refine (cohomologyClass_eq hι hout hfig _ ?_).symm
  obtain ⟨j, hm, hj, -⟩ := M.restrict_out
  obtain ⟨j', hm', hj', h'⟩ := M'.restrict_out
  refine ⟨j, hm, hj, ?_⟩
  have hQj : Q.comp j = j' := ContinuousMap.ext fun x => Subtype.ext <| by
    change ψ (j x) = j' x
    rw [hj, hj', hψ.apply_outEnd]
  rw [relativeCohomology.map_map ℤ _ 1 Q j hQ hm _ (hQ.comp hm), ← h']
  exact congrFun (congrArg DFunLike.coe (relativeCohomology.map_congr ℤ _ 1 _ _ hQj)) _

end Published5.CouponModel
