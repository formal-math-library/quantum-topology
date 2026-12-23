import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.QuadChart
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeRegion
import Canon.Other.Proofs.Lemmas.Manifold.IdealPolygon
import Canon.Other.Proofs.Lemmas.Topology.ConvexBoundaryOrientation
import Canon.Other.Proofs.Lemmas.Topology.PolygonBoundary
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Turns and arcs of the square of two faces

An orientation preserving map of the closed square, boundary to boundary and exactly the corners
to corners, turns the sides round. Arcs across the square of two adjacent faces with the same
ends give an isotopy of the surface supported in the region of the common edge.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Canon

/-- The centre of the square is in its interior. -/
lemma interior_quadSquare_nonempty : (interior quadSquare).Nonempty := by
  refine ⟨(2⁻¹ : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1), ?_⟩
  rw [interior_quadSquare]
  simp [openQuadSquare]
  norm_num

/-- The corners lie on the boundary of the square. -/
lemma squareVertex_mem_frontier (k : Fin 4) : squareVertex k ∈ frontier quadSquare :=
  frontier_quadSquare ▸ mem_iUnion.2 ⟨k, left_mem_segment ℝ _ _⟩

/-- An orientation preserving map of the closed square, boundary to boundary and exactly the
corners to corners, turns the sides round. -/
theorem exists_rotation_square {ψ : EuclideanPlane → EuclideanPlane}
    (hψ : ContinuousOn ψ quadSquare) (hi : InjOn ψ quadSquare)
    (hψi : MapsTo ψ openQuadSquare openQuadSquare)
    (hψf : MapsTo ψ (frontier quadSquare) (frontier quadSquare))
    (hψv : ∀ z ∈ frontier quadSquare, ψ z ∈ range squareVertex ↔ z ∈ range squareVertex)
    {c : EuclideanPlane} (hc : c ∈ openQuadSquare) (ho : IsOrientationPreservingAt ψ c) :
    ∃ d : Fin 4, ∀ k, ψ (squareVertex k) = squareVertex (k + d) ∧
      MapsTo ψ (openSegment ℝ (squareVertex k) (squareVertex (k + 1)))
        (openSegment ℝ (squareVertex (k + d)) (squareVertex (k + d + 1))) := by
  obtain ⟨ν, hν, hνk⟩ := exists_corner_map injective_squareVertex
    isCompact_quadSquare.isClosed frontier_quadSquare squareVertex_notMem_side
    (fun k l h => disjoint_squareSide h) hψ hi hψf hψv
  have hrot : (∀ k, ν k = k + ν 0) ∨ ∀ k, ν k = ν 0 - k := by
    have key : ∀ x y z : Fin 4, x ≠ z → (y = x + 1 ∨ x = y + 1) → (z = y + 1 ∨ y = z + 1) →
        z - y = y - x := by decide
    have s₁ := key (ν 0) (ν 1) (ν 2) (fun e => absurd (hν e) (by decide)) (hνk 0).2.1 (hνk 1).2.1
    have s₂ := key (ν 1) (ν 2) (ν 3) (fun e => absurd (hν e) (by decide)) (hνk 1).2.1 (hνk 2).2.1
    have h₁ : ν 2 = ν 1 + (ν 1 - ν 0) := by rw [← s₁]; abel
    have h₂ : ν 3 = ν 2 + (ν 1 - ν 0) := by rw [← s₁, ← s₂]; abel
    have arith : ∀ x : Fin 4, x + 1 = 1 + x ∧ x + 1 + (x + 1 - x) = 2 + x ∧
        2 + x + (x + 1 - x) = 3 + x ∧ x - 1 + (x - 1 - x) = x - 2 ∧
        x - 2 + (x - 1 - x) = x - 3 := by decide
    rcases (show (ν 1 = 1 + ν 0 ∧ ν 2 = 2 + ν 0 ∧ ν 3 = 3 + ν 0) ∨
        (ν 1 = ν 0 - 1 ∧ ν 2 = ν 0 - 2 ∧ ν 3 = ν 0 - 3) by
      obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := arith (ν 0)
      rcases (hνk 0).2.1 with e | e <;> simp only [zero_add] at e
      · rw [e, i₂] at h₁
        rw [e, h₁, i₃] at h₂
        exact .inl ⟨e.trans i₁, h₁, h₂⟩
      · have e' : ν 1 = ν 0 - 1 := by rw [e]; abel
        rw [e', i₄] at h₁
        rw [e', h₁, i₅] at h₂
        exact .inr ⟨e', h₁, h₂⟩) with
      ⟨a, b, c⟩ | ⟨a, b, c⟩
    · refine .inl fun k => ?_
      fin_cases k
      exacts [(zero_add _).symm, a, b, c]
    · refine .inr fun k => ?_
      fin_cases k
      exacts [(sub_zero _).symm, a, b, c]
  rcases hrot with hrot | hrot
  · refine ⟨ν 0, fun k => ⟨(hνk k).1.trans (congrArg squareVertex (hrot k)), ?_⟩⟩
    have h := (hνk k).2.2.2
    rwa [hrot k, hrot (k + 1), add_right_comm] at h
  exfalso
  set a := squareVertex (ν 0)
  set A := planeFrameMap (squareVertex (ν 1) - a) (squareVertex (ν 3) - a)
  have hdet : A.det = -1 := by
    rw [det_planeFrameMap]
    simp only [a, hrot 1, hrot 3]
    generalize ν 0 = x
    fin_cases x <;> simp [squareVertex]
  let A' : EuclideanPlane ≃L[ℝ] EuclideanPlane :=
    A.toContinuousLinearEquivOfDetNeZero (by rw [hdet]; norm_num)
  have hA' : ∀ z, A' z + a =
      a + (z 0 • (squareVertex (ν 1) - a) + z 1 • (squareVertex (ν 3) - a)) := fun z => by
    rw [add_comm]; rfl
  have hAv : ∀ k, A' (squareVertex k) + a = squareVertex (ν k) := fun k => by
    rw [hA', hrot k]
    simp only [a, hrot 1, hrot 3]
    generalize ν 0 = x
    fin_cases x <;> fin_cases k <;> (refine euclideanPlane_ext ?_ ?_) <;> simp [squareVertex]
  have hseg : ∀ z ∈ frontier quadSquare, segment ℝ (ψ z) (A' z + a) ⊆ frontier quadSquare := by
    intro z hz
    rw [frontier_quadSquare] at hz
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    have hAz : A' z + a ∈ segment ℝ (squareVertex (ν k)) (squareVertex (ν (k + 1))) := by
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hk
      refine ⟨s, t, hs, ht, hst, ?_⟩
      rw [← hAv k, ← hAv (k + 1), map_add, map_smul, map_smul, smul_add, smul_add,
        add_add_add_comm, ← add_smul, hst, one_smul]
    refine ((convex_segment _ _).segment_subset ((hνk k).2.2.1 hk) hAz).trans ?_
    rw [frontier_quadSquare]
    rcases (hνk k).2.1 with h | h
    · rw [h]
      exact subset_iUnion (fun j => segment ℝ (squareVertex j) (squareVertex (j + 1))) (ν k)
    · rw [h, segment_symm]
      exact subset_iUnion (fun j => segment ℝ (squareVertex j) (squareVertex (j + 1))) (ν (k + 1))
  have hAc : A' c + a ∈ openQuadSquare := by
    rw [hA']
    obtain ⟨c₀, c₁, c₂, c₃⟩ := hc
    simp only [a, hrot 1, hrot 3]
    generalize ν 0 = x
    fin_cases x <;> simp [squareVertex, openQuadSquare] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have := det_pos_of_segment convex_quadSquare isCompact_quadSquare
    (interior_quadSquare ▸ hc) hψ hi A' a (interior_quadSquare ▸ hψi hc)
    (interior_quadSquare ▸ hAc) hseg ho
  have h' : (A' : EuclideanPlane →L[ℝ] EuclideanPlane) = A := rfl
  rw [h', hdet] at this
  linarith

/-- A homeomorphism of the plane onto the complex plane carries the square onto the unit disc. -/
theorem exists_homeomorph_square_disc :
    ∃ e : EuclideanPlane ≃ₜ ℂ, e '' openQuadSquare = Metric.ball 0 1 ∧
      e '' quadSquare = Metric.closedBall 0 1 ∧ e '' frontier quadSquare = Metric.sphere 0 1 := by
  obtain ⟨h, hi, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_quadSquare interior_quadSquare_nonempty isCompact_quadSquare.isBounded
  rw [interior_quadSquare] at hi
  rw [isCompact_quadSquare.isClosed.closure_eq] at hcl
  set L : EuclideanPlane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  refine ⟨h.trans L.toHomeomorph, ?_, ?_, ?_⟩
  all_goals rw [show (⇑(h.trans L.toHomeomorph)) = L ∘ h from rfl, image_comp]
  · rw [hi, L.image_ball, map_zero]
  · rw [hcl, L.image_closedBall, map_zero]
  · rw [hfr, L.image_sphere, map_zero]

namespace IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S} {f₁ f₂ : Fin T.numFaces} {n₁ n₂ : Fin 3}
  {H : EuclideanPlane → S.carrier}

/-- The open square covers the region of the common edge. -/
lemma IsQuadChart.image_eq_edgeRegion (hH : T.IsQuadChart f₁ n₁ f₂ n₂ H)
    (h : T.side f₂ n₂ = T.side f₁ n₁) (hne : f₁ ≠ f₂) :
    H '' openQuadSquare = T.edgeRegion (T.side f₁ n₁) := by
  rw [hH.image_interior, edgeRegion_eq_of_sides rfl h fun e => hne (congrArg Prod.fst e)]

/-- The sides of the square of two faces are not their common edge. -/
lemma quadSide_ne (h : T.side f₂ n₂ = T.side f₁ n₁) (hne : f₁ ≠ f₂) (k : Fin 4) :
    T.quadSide f₁ n₁ f₂ n₂ k ≠ T.side f₁ n₁ := by
  fin_cases k
  exacts [(T.side_add_ne h hne (by decide)).1, (T.side_add_ne h hne (by decide)).2,
    (T.side_add_ne h hne (by decide)).2, (T.side_add_ne h hne (by decide)).1]

/-- Arcs across the square with the same ends give an isotopy of the surface, supported in the
region of the common edge, that carries the image of the first onto that of the second. -/
theorem IsQuadChart.exists_isotopy (hH : T.IsQuadChart f₁ n₁ f₂ n₂ H)
    (h : T.side f₂ n₂ = T.side f₁ n₁) (hne : f₁ ≠ f₂) {u v : ℝ → EuclideanPlane}
    (huc : ContinuousOn u (Icc 0 1)) (hui : InjOn u (Icc 0 1))
    (hum : MapsTo u (Ioo 0 1) openQuadSquare) (hu₀ : u 0 ∈ frontier quadSquare)
    (hu₁ : u 1 ∈ frontier quadSquare) (hvc : ContinuousOn v (Icc 0 1))
    (hvi : InjOn v (Icc 0 1)) (hvm : MapsTo v (Ioo 0 1) openQuadSquare) (h₀ : u 0 = v 0)
    (h₁ : u 1 = v 1) :
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      (∀ x ∉ T.edgeRegion (T.side f₁ n₁), φ x = x) ∧
      φ '' (H ∘ u '' Ioo 0 1) = H ∘ v '' Ioo 0 1 := by
  obtain ⟨e, heo, hec, hef⟩ := exists_homeomorph_square_disc
  have hsub : openQuadSquare ⊆ quadSquare := interior_quadSquare ▸ interior_subset
  have hO : IsOpen openQuadSquare := interior_quadSquare ▸ isOpen_interior
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, e.symm z ∈ openQuadSquare := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := heo.symm.subset hz
    rwa [e.symm_apply_apply]
  have hcball : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, e.symm z ∈ quadSquare := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hec.symm.subset hz
    rwa [e.symm_apply_apply]
  have hse : e.symm '' Metric.ball 0 1 = openQuadSquare := by
    rw [← heo]; exact e.symm_image_image _
  let χ : PolygonChart S :=
    { toFun := H ∘ e.symm
      continuousOn := hH.continuousOn.comp e.symm.continuous.continuousOn hcball
      injOn := hH.injOn.comp e.symm.injective.injOn hball
      isOpen_image := by
        rw [image_comp, hse]
        exact isOpen_image_of_plane_injOn hO (hH.continuousOn.mono hsub) hH.injOn
      sphere_notMem := fun z hz hm => by
        rw [image_comp, hse] at hm
        obtain ⟨w, hw, hwe⟩ := hm
        obtain ⟨x, hx, rfl⟩ := hef.symm.subset hz
        have hxw : e.symm (e x) = w := hH.eq_of_apply_eq w hw _
          (hcball _ (Metric.sphere_subset_closedBall hz)) hwe.symm
        rw [e.symm_apply_apply] at hxw
        rw [isCompact_quadSquare.isClosed.frontier_eq, interior_quadSquare] at hx
        exact hx.2 (hxw ▸ hw)
      marked_notMem := fun p hp hm => by
        rw [image_comp, hse] at hm
        obtain ⟨w, hw, rfl⟩ := hm
        obtain ⟨k, rfl⟩ := (hH.mem_marked_iff w (hsub hw)).1 hp
        have := squareVertex_mem_frontier k
        rw [isCompact_quadSquare.isClosed.frontier_eq, interior_quadSquare] at this
        exact this.2 hw
      finite_corners := ((finite_range squareVertex).image e).subset fun z ⟨hz, hm⟩ =>
        ⟨e.symm z, (hH.mem_marked_iff _ (hcball z (Metric.sphere_subset_closedBall hz))).1 hm,
          e.apply_symm_apply z⟩ }
  have harc : ∀ w : ℝ → EuclideanPlane, ContinuousOn w (Icc 0 1) → InjOn w (Icc 0 1) →
      MapsTo w (Ioo 0 1) openQuadSquare → w 0 ∈ frontier quadSquare → w 1 ∈ frontier quadSquare →
      IsDiscArc (e ∘ w) := fun w hc hi hm a b =>
    ⟨e.continuous.comp_continuousOn hc, e.injective.comp_injOn hi,
      mem_sphere_zero_iff_norm.1 (hef ▸ mem_image_of_mem e a),
      mem_sphere_zero_iff_norm.1 (hef ▸ mem_image_of_mem e b),
      fun s hs => heo ▸ mem_image_of_mem e (hm hs)⟩
  obtain ⟨φ, hφ, hfix, hmove⟩ := χ.exists_isotopy (harc u huc hui hum hu₀ hu₁)
    (harc v hvc hvi hvm (h₀ ▸ hu₀) (h₁ ▸ hu₁)) (congrArg e h₀) (congrArg e h₁)
  have hreg : χ.region = T.edgeRegion (T.side f₁ n₁) := by
    rw [← hH.image_eq_edgeRegion h hne, ← hse]
    exact image_comp H e.symm _
  refine ⟨φ, hφ, hreg ▸ hfix, ?_⟩
  rw [image_image]
  refine image_congr fun s hs => ?_
  have := hmove s (Ioo_subset_Icc_self hs)
  simpa [χ] using this

end IdealTriangulation

end Canon

end
