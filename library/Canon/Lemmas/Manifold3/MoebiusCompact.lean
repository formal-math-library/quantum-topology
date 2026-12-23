/-
The compact Möbius band of the closed solid torus is a proper submanifold.
-/
import Canon.Lemmas.Manifold3.DiameterAnnulus

/-!
# The compact Möbius band

The closed solid torus is `D² × S¹`, with `D²` the closed unit disc of `ℂ`.  Its Möbius band
`Manifold3.moebiusBandIn (Metric.closedBall 0 1)` is made of the points `(r u, u²)`, `r` real and
`u` on the circle; it is compact, its core is `{0} × S¹`, and it meets the boundary torus in one
circle.

Over the part of the circle where a branch `σ` of the square root is defined, the rotation
`(z, w) ↦ (i z / σ w, w)` of the solid torus carries the Möbius band onto the annulus
`{re z = 0}`, whose charts are known.  So the band is a proper submanifold.

## Main statements

* `TopManifold.HasFlatChartAt.of_openPartialHomeomorph`,
  `TopManifold.HasBoundaryChartAt.of_openPartialHomeomorph`: submanifold charts pull back along
  a partial homeomorphism of the ambient spaces that matches the subsets.
* `Manifold3.isProperSubmanifold_moebiusBandIn_closedBall`: the compact Möbius band is a proper
  submanifold of dimension `2` of the closed solid torus.
* `Manifold3.boundary_moebiusBandIn_closedBall`: its boundary, as a surface of its own, is its
  part on the boundary torus.
* `Manifold3.not_isTwoSided_moebiusBandIn_closedBall`: it is not two-sided.
-/

open Topology Set Metric

namespace TopManifold

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A submanifold chart of type (α) pulls back along a partial homeomorphism of the ambient
spaces that matches the two subsets on its domain. -/
theorem HasFlatChartAt.of_openPartialHomeomorph {n k : ℕ} {S : Set M} {S' : Set M'} {x : M}
    (e : OpenPartialHomeomorph M M') (hx : x ∈ e.source)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ e y ∈ S') (h : HasFlatChartAt n k S' (e x)) :
    HasFlatChartAt n k S x := by
  obtain ⟨Φ, hxs, hΦ⟩ := h
  refine ⟨e.trans Φ, ⟨hx, hxs⟩, image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
  have hy' : y ∈ e.source ∧ e y ∈ Φ.source := hy
  change y ∈ S ↔ Φ (e y) ∈ coordPlane n k
  rw [hS y hy'.1, mem_iff_of_image_source_inter_eq Φ hΦ hy'.2]

/-- A submanifold chart of type (β) pulls back along a partial homeomorphism of the ambient
spaces that matches the two subsets on its domain. -/
theorem HasBoundaryChartAt.of_openPartialHomeomorph {n k : ℕ} [NeZero n] {S : Set M}
    {S' : Set M'} {x : M} (e : OpenPartialHomeomorph M M') (hx : x ∈ e.source)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ e y ∈ S') (h : HasBoundaryChartAt n k S' (e x)) :
    HasBoundaryChartAt n k S x := by
  obtain ⟨hk, Φ, hxs, hx0, hΦ⟩ := h
  refine ⟨hk, e.trans Φ, ⟨hx, hxs⟩, hx0,
    image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
  have hy' : y ∈ e.source ∧ e y ∈ Φ.source := hy
  change y ∈ S ↔ Φ (e y) ∈ {y : EuclideanHalfSpace n | y.1 ∈ coordPlane n k}
  rw [hS y hy'.1, mem_iff_of_image_source_inter_eq Φ hΦ hy'.2]

end TopManifold

namespace Manifold3

/-- The Möbius band of a solid torus `D × Circle`, spelled out: the points `(r u, u²)`. -/
theorem moebiusBandIn_eq (D : Set ℂ) :
    moebiusBandIn D =
      {p : D × Circle | ∃ (r : ℝ) (u : Circle), (p.1 : ℂ) = r * u ∧ p.2 = u ^ 2} :=
  Set.ext fun _ => mem_moebiusBand_iff

/-- Multiplying by `i` and dividing by a point of the circle preserves the norm. -/
theorem norm_I_mul_div_moebiusRoot (s w : Circle) (z : ℂ) :
    ‖Complex.I * z / (moebiusRoot s w : ℂ)‖ = ‖z‖ := by
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Circle.norm_coe, div_one]

/-- Multiplying by `-i` and by a point of the circle preserves the norm. -/
theorem norm_neg_I_mul_moebiusRoot (s w : Circle) (z : ℂ) :
    ‖-Complex.I * z * (moebiusRoot s w : ℂ)‖ = ‖z‖ := by
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Circle.norm_coe, mul_one]

/-- The rotation `(z, w) ↦ (i z / σ w, w)` of the closed solid torus, where `σ` is the branch of
the square root near `s`, defined where the circle coordinate is not antipodal to `s²`.  It
carries the Möbius band onto the annulus `{re z = 0}`. -/
noncomputable def moebiusUntwist (s : Circle) :
    OpenPartialHomeomorph (closedBall (0 : ℂ) 1 × Circle) (closedBall (0 : ℂ) 1 × Circle) where
  toFun p := (⟨Complex.I * (p.1 : ℂ) / (moebiusRoot s p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_I_mul_div_moebiusRoot]
    exact mem_closedBall_zero_iff.1 p.1.2⟩, p.2)
  invFun q := (⟨-Complex.I * (q.1 : ℂ) * (moebiusRoot s q.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_neg_I_mul_moebiusRoot]
    exact mem_closedBall_zero_iff.1 q.1.2⟩, q.2)
  source := {p | p.2 / s ^ 2 ≠ -1}
  target := {p | p.2 / s ^ 2 ≠ -1}
  map_source' := fun p hp => hp
  map_target' := fun q hq => hq
  left_inv' := by
    intro p _
    have hne : (moebiusRoot s p.2 : ℂ) ≠ 0 := Circle.coe_ne_zero _
    refine Prod.ext (Subtype.ext ?_) rfl
    change -Complex.I * (Complex.I * (p.1 : ℂ) / (moebiusRoot s p.2 : ℂ)) *
      (moebiusRoot s p.2 : ℂ) = (p.1 : ℂ)
    field_simp
    rw [Complex.I_sq]
    ring
  right_inv' := by
    intro q _
    have hne : (moebiusRoot s q.2 : ℂ) ≠ 0 := Circle.coe_ne_zero _
    refine Prod.ext (Subtype.ext ?_) rfl
    change Complex.I * (-Complex.I * (q.1 : ℂ) * (moebiusRoot s q.2 : ℂ)) /
      (moebiusRoot s q.2 : ℂ) = (q.1 : ℂ)
    field_simp
    rw [Complex.I_sq]
    ring
  open_source := by
    have hc : Continuous fun p : closedBall (0 : ℂ) 1 × Circle => p.2 / s ^ 2 :=
      continuous_snd.div_const _
    exact isClosed_singleton.isOpen_compl.preimage hc
  open_target := by
    have hc : Continuous fun p : closedBall (0 : ℂ) 1 × Circle => p.2 / s ^ 2 :=
      continuous_snd.div_const _
    exact isClosed_singleton.isOpen_compl.preimage hc
  continuousOn_toFun := by
    have hang : ContinuousOn (fun p : closedBall (0 : ℂ) 1 × Circle => moebiusAngle s p.2)
        {p | p.2 / s ^ 2 ≠ -1} :=
      (continuousOn_moebiusAngle s).comp continuous_snd.continuousOn fun p hp => hp
    have hroot : ContinuousOn (fun p : closedBall (0 : ℂ) 1 × Circle => (moebiusRoot s p.2 : ℂ))
        {p | p.2 / s ^ 2 ≠ -1} := by
      refine continuous_subtype_val.comp_continuousOn ?_
      exact continuousOn_const.mul (Circle.exp.continuous.comp_continuousOn (hang.div_const 2))
    have hval : Continuous fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    refine ContinuousOn.prodMk (IsInducing.subtypeVal.continuousOn_iff.2 ?_)
      continuous_snd.continuousOn
    exact (continuousOn_const.mul hval.continuousOn).div hroot fun p _ => Circle.coe_ne_zero _
  continuousOn_invFun := by
    have hang : ContinuousOn (fun p : closedBall (0 : ℂ) 1 × Circle => moebiusAngle s p.2)
        {p | p.2 / s ^ 2 ≠ -1} :=
      (continuousOn_moebiusAngle s).comp continuous_snd.continuousOn fun p hp => hp
    have hroot : ContinuousOn (fun p : closedBall (0 : ℂ) 1 × Circle => (moebiusRoot s p.2 : ℂ))
        {p | p.2 / s ^ 2 ≠ -1} := by
      refine continuous_subtype_val.comp_continuousOn ?_
      exact continuousOn_const.mul (Circle.exp.continuous.comp_continuousOn (hang.div_const 2))
    have hval : Continuous fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    refine ContinuousOn.prodMk (IsInducing.subtypeVal.continuousOn_iff.2 ?_)
      continuous_snd.continuousOn
    exact (continuousOn_const.mul hval.continuousOn).mul hroot

theorem moebiusUntwist_source (s : Circle) :
    (moebiusUntwist s).source = {p | p.2 / s ^ 2 ≠ -1} := rfl

theorem moebiusUntwist_apply_fst (s : Circle) (p : closedBall (0 : ℂ) 1 × Circle) :
    ((moebiusUntwist s p).1 : ℂ) = Complex.I * (p.1 : ℂ) / (moebiusRoot s p.2 : ℂ) := rfl

theorem moebiusUntwist_apply_snd (s : Circle) (p : closedBall (0 : ℂ) 1 × Circle) :
    (moebiusUntwist s p).2 = p.2 := rfl

/-- The rotation `moebiusUntwist` preserves the distance to the core of the solid torus. -/
theorem norm_moebiusUntwist (s : Circle) (p : closedBall (0 : ℂ) 1 × Circle) :
    ‖((moebiusUntwist s p).1 : ℂ)‖ = ‖(p.1 : ℂ)‖ := by
  rw [moebiusUntwist_apply_fst, norm_I_mul_div_moebiusRoot]

/-- A point of the closed solid torus lies on the Möbius band exactly when the rotation
`moebiusUntwist` takes it to the annulus `{re z = 0}`. -/
theorem mem_moebiusBandIn_iff_moebiusUntwist (s : Circle) (p : closedBall (0 : ℂ) 1 × Circle) :
    p ∈ moebiusBandIn (closedBall (0 : ℂ) 1) ↔
      moebiusUntwist s p ∈ BoundaryArcs.diameterAnnulus := by
  change ((p.1 : ℂ), p.2) ∈ moebiusBand ↔ ((moebiusUntwist s p).1 : ℂ).re = 0
  rw [mem_moebiusBand_iff_moebiusChart s, moebiusChart_apply_two, moebiusUntwist_apply_fst,
    mul_div_assoc, Complex.I_mul_re, neg_eq_zero]

/-- The circle coordinate `s²` is not antipodal to itself. -/
theorem div_sq_ne_neg_one_of_sq_eq {s w : Circle} (hs : s ^ 2 = w) : w / s ^ 2 ≠ -1 := by
  rw [hs, div_self']
  intro h1
  have : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h1
  norm_num at this

/-- The compact Möbius band is a closed subset of the closed solid torus. -/
theorem isClosed_moebiusBandIn (D : Set ℂ) : IsClosed (moebiusBandIn D) :=
  isClosed_moebiusBand.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The compact Möbius band is a proper `2`-dimensional submanifold of the closed solid torus
`D² × S¹`: it is closed, locally flat off the boundary torus, and along its boundary circle it has
submanifold charts into the closed half-space. -/
theorem isProperSubmanifold_moebiusBandIn_closedBall :
    TopManifold.IsProperSubmanifold 3 2 (moebiusBandIn (closedBall (0 : ℂ) 1)) := by
  refine ⟨by norm_num, isClosed_moebiusBandIn _, fun p hp => ?_⟩
  obtain ⟨s, hs⟩ := exists_circle_sq_eq p.2
  have hsrc : p ∈ (moebiusUntwist s).source := div_sq_ne_neg_one_of_sq_eq hs
  have hiff : ∀ y ∈ (moebiusUntwist s).source, y ∈ moebiusBandIn (closedBall (0 : ℂ) 1) ↔
      moebiusUntwist s y ∈ BoundaryArcs.diameterAnnulus :=
    fun y _ => mem_moebiusBandIn_iff_moebiusUntwist s y
  rcases BoundaryArcs.isProperSubmanifold_diameterAnnulus.2.2 _ ((hiff p hsrc).1 hp) with h | h
  · exact Or.inl (h.of_openPartialHomeomorph (moebiusUntwist s) hsrc hiff)
  · exact Or.inr (h.of_openPartialHomeomorph (moebiusUntwist s) hsrc hiff)

/-- The boundary of the compact Möbius band, as a surface of its own, is made of its points on
the boundary torus of the solid torus. -/
theorem boundary_moebiusBandIn_closedBall :
    TopManifold.boundary 2 (moebiusBandIn (closedBall (0 : ℂ) 1)) =
      {x : moebiusBandIn (closedBall (0 : ℂ) 1) |
        ‖((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1} := by
  rw [isProperSubmanifold_moebiusBandIn_closedBall.boundary_subtype,
    TopManifold.boundary_solidTorus]
  rfl

/-- The compact Möbius band is not two-sided in the closed solid torus. -/
theorem not_isTwoSided_moebiusBandIn_closedBall :
    ¬ IsTwoSided (moebiusBandIn (closedBall (0 : ℂ) 1)) :=
  moebiusBandIn_not_twoSided (by simp) _

end Manifold3
