/-
The boundary slope of the cabling annulus of the trefoil as an essential surface.
-/
import Canon.Lemmas.Slope.EssentialBoundarySlope
import Canon.Lemmas.Slope.TrefoilAnnulus

/-!
# The cabling annulus of the trefoil has boundary slope `6`

An annulus with a product neighbourhood in a 3-manifold is not isotopic into the boundary with
its boundary circles fixed if an arc across it cannot be pushed into the boundary
(`Manifold3.not_isIsotopicIntoBoundaryRelBoundary_range_annulus`).  The cabling annulus of the
trefoil `T(2, 3)`, the part of the Clifford torus in the exterior of the zero-framed tube, is
such an annulus; it is connected, two-sided and injective on fundamental groups, and its
boundary circles have slope `6`.  So `6` is its boundary slope as an essential surface with
boundary (`Knot.TorusKnotTube.isBoundarySlopeOf_cliffordAnnulus_two_three_iff`).
-/

open scoped Manifold ContDiff
open Set Metric Topology unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- **An annulus whose spanning arc cannot be pushed into the boundary is not parallel to the
boundary.**  Let `c` be an open embedding of `(S¹ × [0, 1]) × ℝ` into `M`.  If for one point `z₀`
of the circle the spanning arc `s ↦ c ((z₀, s), 0)` is not homotopic, with fixed end points, to a
path in the boundary of `M`, then the zero level `c (S¹ × [0, 1] × {0})` is not isotopic into the
boundary of `M` with its boundary fixed: such an isotopy would push the arc into the boundary. -/
theorem not_isIsotopicIntoBoundaryRelBoundary_range_annulus {c : (Circle × I) × ℝ → M}
    (hc : IsOpenEmbedding c) (z₀ : Circle)
    (H : ∀ β : Path (c ((z₀, 0), 0)) (c ((z₀, 1), 0)),
      range β ⊆ TopManifold.boundary 3 M → ¬ (annulusArc hc.continuous z₀).Homotopic β) :
    ¬ IsIsotopicIntoBoundaryRelBoundary (range fun y : Circle × I => c (y, 0)) := by
  intro h
  have hf : IsEmbedding fun y : Circle × I => c (y, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  -- the spanning arc as a path of the annulus, between two boundary points of the annulus
  let α : Path (hf.toHomeomorph (z₀, 0)) (hf.toHomeomorph (z₀, 1)) :=
    { toFun := fun s => hf.toHomeomorph (z₀, s)
      continuous_toFun := hf.toHomeomorph.continuous.comp (by fun_prop)
      source' := rfl
      target' := rfl }
  have hS : ∀ a : Circle × I, hf.toHomeomorph a ∈
      TopManifold.boundary 2 ↥(range fun y : Circle × I => c (y, 0)) ↔ a.2 = 0 ∨ a.2 = 1 := by
    intro a
    rw [← mem_preimage, TopManifold.preimage_boundary,
      TopManifold.boundary_circle_prod_unitInterval]
    rfl
  obtain ⟨β, hβ, hαβ⟩ := h.exists_homotopic α ((hS _).2 (Or.inl rfl)) ((hS _).2 (Or.inr rfl))
  exact H β hβ hαβ

end Manifold3

namespace Knot.TorusKnotTube

/-- **The boundary slope of the cabling annulus of the trefoil is `6`.**  The part of the
Clifford torus in the exterior of the zero-framed tube of the trefoil `T(2, 3)` is an essential
surface with boundary: a connected, two-sided annulus that is injective on fundamental groups
and is not parallel to the boundary.  Its boundary circles turn six times around the meridian
while they go once along the longitude, so its boundary slope is `6`, and no other point of
`ℚ ∪ {∞}`. -/
theorem isBoundarySlopeOf_cliffordAnnulus_two_three_iff (h : Int.gcd 2 3 = 1)
    (s : OnePoint ℚ) :
    (tube 2 3 h (-(2 * 3))).IsBoundarySlopeOf (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' cliffordTorus) s ↔ s = ((6 : ℚ) : OnePoint ℚ) := by
  have hslope : (tube 2 3 h (-(2 * 3))).HasBoundarySlope (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' cliffordTorus) 6 1 :=
    ((isSlopeSurface_cliffordAnnulus_two_three_iff h 6 1).2 (Or.inl ⟨rfl, rfl⟩)).hasBoundarySlope
  rw [Tube.isBoundarySlopeOf_iff_of_hasBoundarySlope hslope]
  have h6 : Slope.ofPair 6 1 = ((6 : ℚ) : OnePoint ℚ) := by simp [Slope.ofPair]
  rw [h6]
  refine ⟨fun hs => hs.2.2.2.2, fun hs => ?_⟩
  obtain ⟨c, hc, hval, hrange⟩ := exists_cliffordCollar h
  obtain ⟨ρ, g, hρ⟩ := exists_windingMap_annulus h (-(2 * 3))
  rw [← hrange]
  have hj : IsEmbedding fun y : Circle × I => c (y, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  refine ⟨isConnected_range hj.continuous, Manifold3.isTwoSided_range_of_isOpenEmbedding_real hc,
    Manifold3.isPi1Injective_range_of_circle_map hj ρ (n := 6) (by norm_num) g (fun z u => ?_),
    Manifold3.not_isIsotopicIntoBoundaryRelBoundary_range_annulus hc 1 (fun β hβ => ?_), hs⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact hρ _ t u (hval t u)
  · refine not_homotopic_of_forall_mem_boundaryTorus h _ β (fun s => ?_) (fun s => ?_)
    · have := hval 0 s
      rw [Circle.exp_zero] at this
      exact this
    · have h2 := hβ (mem_range_self s)
      rw [(tube 2 3 h (-(2 * 3))).boundary_exterior_knot] at h2
      exact h2

/-- The boundary slope of the cabling annulus of the trefoil is `6`. -/
theorem isBoundarySlopeOf_cliffordAnnulus_two_three (h : Int.gcd 2 3 = 1) :
    (tube 2 3 h (-(2 * 3))).IsBoundarySlopeOf (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' cliffordTorus) ((6 : ℚ) : OnePoint ℚ) :=
  (isBoundarySlopeOf_cliffordAnnulus_two_three_iff h _).2 rfl

end Knot.TorusKnotTube
