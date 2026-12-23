import Canon.Other.Proofs.Lemmas.Manifold.EuclideanPlane
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeStar
import Canon.Other.Proofs.Lemmas.Topology.ConvexBoundaryOrientation
import Canon.Other.Proofs.Lemmas.Topology.PolygonBoundary

/-!
# Orientation preserving maps of the standard triangle

A map of the closed standard triangle that takes the boundary to the boundary, exactly the corners
to corners, and preserves orientation inside, rotates the sides.
-/

noncomputable section

open Set Module

namespace Canon

/-- The linear map of the plane with given values on the two coordinate vectors. -/
def planeFrameMap (a b : EuclideanPlane) : EuclideanPlane →L[ℝ] EuclideanPlane :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight a + (EuclideanSpace.proj (1 : Fin 2)).smulRight b

/-- The value of the linear map with given columns. -/
lemma planeFrameMap_apply (a b z : EuclideanPlane) : planeFrameMap a b z = z 0 • a + z 1 • b := rfl

/-- The determinant of the linear map with given columns. -/
lemma det_planeFrameMap (a b : EuclideanPlane) :
    (planeFrameMap a b).det = a 0 * b 1 - a 1 * b 0 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeFrameMap, EuclideanSpace.basisFun_apply]
  ring

/-- The standard triangle is convex. -/
lemma convex_stdTriangle : Convex ℝ stdTriangle := by
  rintro z ⟨a₀, a₁, a₂⟩ w ⟨b₀, b₁, b₂⟩ s t hs ht hst
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> nlinarith

/-- The coordinates along the sides of the standard triangle. -/
lemma stdTriangleSide_coord {k : Fin 3} {z : EuclideanPlane} (hz : z ∈ stdTriangleSide k) :
    k = 0 ∧ 0 < z 0 ∧ z 0 < 1 ∧ z 1 = 0 ∨ k = 1 ∧ 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 = 1 ∨
      k = 2 ∧ z 0 = 0 ∧ 0 < z 1 ∧ z 1 < 1 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  fin_cases k <;> simp [stdTriangleVertex, hs, ht] <;> linarith

/-- The corners are in the triangle. -/
lemma stdTriangleVertex_mem (k : Fin 3) : stdTriangleVertex k ∈ stdTriangle := by
  fin_cases k <;> simp [stdTriangleVertex, stdTriangle]

/-- The three corners are different points. -/
lemma injective_stdTriangleVertex : Function.Injective stdTriangleVertex := by
  intro k l h
  have h₀ := congrArg (fun z : EuclideanPlane => z 0) h
  have h₁ := congrArg (fun z : EuclideanPlane => z 1) h
  fin_cases k <;> fin_cases l <;> first | rfl | (simp [stdTriangleVertex] at h₀ h₁)

/-- No corner lies on an open side. -/
lemma stdTriangleVertex_notMem_side (k l : Fin 3) :
    stdTriangleVertex l ∉ stdTriangleSide k := fun h => by
  rcases stdTriangleSide_coord h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
    fin_cases l <;> simp [stdTriangleVertex] at h

/-- Different open sides are disjoint. -/
lemma disjoint_stdTriangleSide {k l : Fin 3} (h : k ≠ l) :
    Disjoint (stdTriangleSide k) (stdTriangleSide l) := disjoint_left.2 fun z hk hl => by
  rcases stdTriangleSide_coord hk with ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ <;>
    rcases stdTriangleSide_coord hl with ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩ <;>
    first | exact h rfl | linarith [a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2]

/-- The interior of the standard triangle is the open triangle. -/
lemma interior_stdTriangle : interior stdTriangle = stdTriangleInterior := by
  have h : ∀ l : EuclideanPlane →L[ℝ] ℝ, ∀ w, l w ≠ 0 →
      interior {z | 0 ≤ l z} = {z | 0 < l z} := fun l w hw => by
    have ho : IsOpenMap l := l.isOpenMap fun r => ⟨(r / l w) • w, by simp [hw]⟩
    rw [show {z | 0 ≤ l z} = l ⁻¹' Ici 0 from rfl,
      ← ho.preimage_interior_eq_interior_preimage l.continuous, interior_Ici]
    rfl
  have h₂ : interior {z : EuclideanPlane | z 0 + z 1 ≤ 1} = {z | z 0 + z 1 < 1} := by
    let l : EuclideanPlane →L[ℝ] ℝ :=
      EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)
    have ho : IsOpenMap l := l.isOpenMap fun r => ⟨EuclideanSpace.single 0 r, by simp [l]⟩
    rw [show {z : EuclideanPlane | z 0 + z 1 ≤ 1} = l ⁻¹' Iic 1 from rfl,
      ← ho.preimage_interior_eq_interior_preimage l.continuous, interior_Iic]
    rfl
  rw [show stdTriangle = {z : EuclideanPlane | 0 ≤ z 0} ∩ ({z | 0 ≤ z 1} ∩ {z | z 0 + z 1 ≤ 1}) from
      rfl,
    interior_inter, interior_inter, h₂,
    show interior {z : EuclideanPlane | 0 ≤ z 0} = {z | 0 < z 0} from
      h (EuclideanSpace.proj 0) (EuclideanSpace.single 0 1) (by simp),
    show interior {z : EuclideanPlane | 0 ≤ z 1} = {z | 0 < z 1} from
      h (EuclideanSpace.proj 1) (EuclideanSpace.single 1 1) (by simp)]
  rfl

/-- The boundary of the standard triangle consists of its three closed sides. -/
lemma frontier_stdTriangle :
    frontier stdTriangle = ⋃ k, segment ℝ (stdTriangleVertex k) (stdTriangleVertex (k + 1)) := by
  rw [isCompact_stdTriangle.isClosed.frontier_eq, interior_stdTriangle]
  ext z
  simp only [mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨hz, hi⟩
    rcases mem_stdTriangle_cases hz with h | ⟨k, hk⟩ | ⟨k, rfl⟩
    exacts [absurd h hi, ⟨k, openSegment_subset_segment ℝ _ _ hk⟩, ⟨k, left_mem_segment ℝ _ _⟩]
  · rintro ⟨k, hk⟩
    rw [← insert_endpoints_openSegment] at hk
    rcases hk with rfl | rfl | hk
    · exact ⟨stdTriangleVertex_mem k, fun h => by fin_cases k <;>
        simp [stdTriangleVertex, stdTriangleInterior] at h⟩
    · exact ⟨stdTriangleVertex_mem _, fun h => by fin_cases k <;>
        simp [stdTriangleVertex, stdTriangleInterior] at h⟩
    · refine ⟨stdTriangleSide_subset k hk, fun ⟨i₀, i₁, i₂⟩ => ?_⟩
      rcases stdTriangleSide_coord hk with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [h.1, h.2.2]

/-- An orientation preserving map of the closed triangle, boundary to boundary and exactly the
corners to corners, turns the sides round. -/
theorem exists_rotation_of_isOrientationPreservingAt {ψ : EuclideanPlane → EuclideanPlane}
    (hψ : ContinuousOn ψ stdTriangle) (hi : InjOn ψ stdTriangle)
    (hψi : MapsTo ψ stdTriangleInterior stdTriangleInterior)
    (hψf : MapsTo ψ (frontier stdTriangle) (frontier stdTriangle))
    (hψv : ∀ z ∈ frontier stdTriangle,
      ψ z ∈ range stdTriangleVertex ↔ z ∈ range stdTriangleVertex)
    {c : EuclideanPlane} (hc : c ∈ stdTriangleInterior) (ho : IsOrientationPreservingAt ψ c) :
    ∃ d : Fin 3, ∀ k, MapsTo ψ (stdTriangleSide k) (stdTriangleSide (k + d)) := by
  obtain ⟨ν, hν, hνk⟩ := exists_corner_map injective_stdTriangleVertex
    isCompact_stdTriangle.isClosed frontier_stdTriangle stdTriangleVertex_notMem_side
    (fun k l h => disjoint_stdTriangleSide h) hψ hi hψf hψv
  set v := stdTriangleVertex
  set a := v (ν 0)
  set A := planeFrameMap (v (ν 1) - a) (v (ν 2) - a)
  have hrot : (ν 1 = ν 0 + 1 ∧ ν 2 = ν 0 + 2) ∨ (ν 1 = ν 0 + 2 ∧ ν 2 = ν 0 + 1) := by
    have key : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
        (y = x + 1 ∧ z = x + 2) ∨ (y = x + 2 ∧ z = x + 1) := by decide
    exact key _ _ _ (fun e => absurd (hν e) (by decide)) (fun e => absurd (hν e) (by decide))
      fun e => absurd (hν e) (by decide)
  rcases hrot with ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩
  · refine ⟨ν 0, fun k => ?_⟩
    have hk : ν k = k + ν 0 ∧ ν (k + 1) = k + ν 0 + 1 := by
      revert r₁ r₂
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by revert k; decide) with rfl | rfl | rfl
      all_goals
        simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
          show (2 : Fin 3) + 1 = 0 from rfl]
        generalize ν 0 = x
        generalize ν 1 = y
        generalize ν 2 = z
        revert x y z
        decide
    have h := (hνk k).2.2.2
    rwa [hk.1, hk.2] at h
  · exfalso
    have hdet : A.det = -1 := by
      rw [det_planeFrameMap]
      simp only [a, v, r₁, r₂]
      generalize ν 0 = x
      fin_cases x <;> simp [stdTriangleVertex]
    let A' : EuclideanPlane ≃L[ℝ] EuclideanPlane :=
      A.toContinuousLinearEquivOfDetNeZero (by rw [hdet]; norm_num)
    have hA' : ∀ z, A' z + a = a + (z 0 • (v (ν 1) - a) + z 1 • (v (ν 2) - a)) := fun z => by
      rw [add_comm]; rfl
    have hAv : ∀ k, A' (v k) + a = v (ν k) := fun k => by
      rw [hA']; fin_cases k <;> simp [v, stdTriangleVertex, a]
    have hseg : ∀ z ∈ frontier stdTriangle,
        segment ℝ (ψ z) (A' z + a) ⊆ frontier stdTriangle := by
      intro z hz
      rw [frontier_stdTriangle] at hz
      obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      have hAz : A' z + a ∈ segment ℝ (v (ν k)) (v (ν (k + 1))) := by
        obtain ⟨s, t, hs, ht, hst, rfl⟩ := hk
        refine ⟨s, t, hs, ht, hst, ?_⟩
        rw [← hAv k, ← hAv (k + 1), map_add, map_smul, map_smul, smul_add, smul_add,
          add_add_add_comm, ← add_smul, hst, one_smul]
      refine ((convex_segment _ _).segment_subset ((hνk k).2.2.1 hk) hAz).trans ?_
      rw [frontier_stdTriangle]
      rcases (hνk k).2.1 with h | h
      · rw [h]; exact subset_iUnion (fun j => segment ℝ (v j) (v (j + 1))) (ν k)
      · rw [h, segment_symm]; exact subset_iUnion (fun j => segment ℝ (v j) (v (j + 1))) (ν (k + 1))
    have hAc : A' c + a ∈ stdTriangleInterior := by
      rw [hA']
      obtain ⟨c₀, c₁, c₂⟩ := hc
      simp only [a, v, r₁, r₂]
      generalize ν 0 = x
      fin_cases x <;> simp [stdTriangleVertex, stdTriangleInterior] <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    have := det_pos_of_segment convex_stdTriangle isCompact_stdTriangle
      (interior_stdTriangle ▸ hc) hψ hi A' a (interior_stdTriangle ▸ hψi hc)
      (interior_stdTriangle ▸ hAc) hseg ho
    have h' : (A' : EuclideanPlane →L[ℝ] EuclideanPlane) = A := rfl
    rw [h', hdet] at this
    linarith

end Canon

end
