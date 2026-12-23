/-
Ideal triangulations that differ by a homotopy which carries faces to faces.
-/
import Canon.Lemmas.Surface.IdealRealization.SideVertex
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Surface.IdealTriangulation.Moves

/-!
# Homotopies that carry the faces of one ideal triangulation to the faces of another

Two ideal triangulations `T`, `T'` of a surface are isotopic face by face
(`Surface.IdealTriangulation.IsFaceIsotopic`, in
`Canon.Lemmas.QuantumTrace.Components.FaceChain`) when some homeomorphism `h` of the surface,
isotopic to the identity, carries every face `f` of `T` onto the face `τ f` of `T'`, the side
`k` going into the side `k + r f`.  The comparison of the quantum traces of `T` and `T'` on a
surface with boundary enlarges the surface by triangles glued to boundary edges and glues sides
of the new triangles to each other; what it keeps along the way is weaker and easier to extend:
a homotopy from the identity whose stages keep the boundary edges and whose last stage follows
the faces.  This file has that notion, and the fact that a homeomorphism of the ideal triangle
which rotates the sides maps every side onto a side.

## Main definitions

* `Surface.IdealTriangulation.IsFaceHomotopic T T' τ r`: a homotopy from the identity, keeping
  the boundary edges, ends at a map which carries the face `f` of `T` into the face `τ f` of
  `T'`, the side `k` into the side `k + r f`.

## Main statements

* `Surface.FaceIsotopy.coord_eq_zero_iff_of_side_add`: a homeomorphism of the ideal triangle
  which maps the side `x k = 0` into the side `y (k + r) = 0`, for every `k`, maps no other point
  into that side.
-/

open Set Filter Topology

namespace Surface

namespace FaceIsotopy

/-- The side `x k = 0` of the ideal triangle is connected. -/
theorem isPreconnected_setOf_coord_eq_zero (k : Fin 3) :
    IsPreconnected {x : idealTriangle | (x : Fin 3 → ℝ) k = 0} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  apply Convex.isPreconnected
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  have hx' : (x : Fin 3 → ℝ) k = 0 := hx
  have hy' : (y : Fin 3 → ℝ) k = 0 := hy
  refine ⟨⟨_, convex_idealTriangle x.2 y.2 ha hb hab⟩, ?_, rfl⟩
  change a * (x : Fin 3 → ℝ) k + b * (y : Fin 3 → ℝ) k = 0
  rw [hx', hy', mul_zero, mul_zero, add_zero]

/-- **A homeomorphism of the ideal triangle that rotates the sides maps nothing else into a
side.**  If `ψ` maps the points with `x k = 0` to points with `y (k + r) = 0`, for every `k`,
then a point whose image has `y (k + r) = 0` has `x k = 0`: every side is mapped onto a side. -/
theorem coord_eq_zero_iff_of_side_add (ψ : idealTriangle ≃ₜ idealTriangle) (r : Fin 3)
    (hside : ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
      ((ψ x : idealTriangle) : Fin 3 → ℝ) (k + r) = 0) (k : Fin 3) (x : idealTriangle) :
    (x : Fin 3 → ℝ) k = 0 ↔ ((ψ x : idealTriangle) : Fin 3 → ℝ) (k + r) = 0 := by
  refine ⟨hside k x, fun hx => ?_⟩
  -- the coordinates of the image
  set y : idealTriangle := ψ x with hy
  have hysum := idealTriangle_sum y.2 (k + r)
  have hy1 := idealTriangle_lt_one y.2 (k + r + 1)
  have hy2 := idealTriangle_lt_one y.2 (k + r + 2)
  have hy1' := idealTriangle_nonneg y.2 (k + r + 1)
  -- the coordinate `k + r + 1` of the image, along the side `k`
  let Z : Set idealTriangle := {z | (z : Fin 3 → ℝ) k = 0}
  let c : idealTriangle → ℝ := fun z => ((ψ z : idealTriangle) : Fin 3 → ℝ) (k + r + 1)
  have hc : Continuous c :=
    (continuous_apply (k + r + 1)).comp (continuous_subtype_val.comp ψ.continuous)
  have hZ : IsPreconnected (c '' Z) :=
    (isPreconnected_setOf_coord_eq_zero k).image c hc.continuousOn
  -- the ends of the side go to the ends of the image side
  have hend : ∀ j : Fin 3, j ≠ k → ∀ a < (1 : ℝ), ∃ z ∈ Z,
      a < ((ψ z : idealTriangle) : Fin 3 → ℝ) (j + r) := by
    intro j hjk a ha
    have ht := tendsto_coord_of_side_add ψ r hside j
    have hev := ht.eventually (lt_mem_nhds ha)
    obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.1 hev
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨z, hzk, hzj⟩ := exists_coord_eq_zero hjk (t := min (δ / 2) (1 / 2))
      (lt_min (half_pos hδ) (by norm_num)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    refine ⟨z, hzk, hVsub (hδV ?_)⟩
    have h1 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
    have h2 : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    change dist ((z : Fin 3 → ℝ) j) 1 < δ
    rw [hzj, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hk1 : k + 1 ≠ k := by fin_cases k <;> decide
  have hk2 : k + 2 ≠ k := by fin_cases k <;> decide
  -- a value above and a value below the coordinate of `y`
  obtain ⟨z₁, hz₁, hz₁'⟩ := hend (k + 1) hk1 _ hy1
  obtain ⟨z₂, hz₂, hz₂'⟩ := hend (k + 2) hk2 _ hy2
  have e1 : k + 1 + r = k + r + 1 := by abel
  have e2 : k + 2 + r = k + r + 2 := by abel
  rw [e1] at hz₁'
  rw [e2] at hz₂'
  have hsum₂ := idealTriangle_sum (ψ z₂).2 (k + r)
  have hz₂0 : ((ψ z₂ : idealTriangle) : Fin 3 → ℝ) (k + r) = 0 := hside k z₂ hz₂
  have hlow : c z₂ < (y : Fin 3 → ℝ) (k + r + 1) := by
    change ((ψ z₂ : idealTriangle) : Fin 3 → ℝ) (k + r + 1) < _
    linarith
  have hmem : (y : Fin 3 → ℝ) (k + r + 1) ∈ c '' Z :=
    hZ.Icc_subset (mem_image_of_mem c hz₂) (mem_image_of_mem c hz₁) ⟨hlow.le, hz₁'.le⟩
  obtain ⟨z, hz, hzc⟩ := hmem
  -- the point of the side with that coordinate has the image `y`
  have hzy : ψ z = y := by
    apply Subtype.ext
    have hz0 : ((ψ z : idealTriangle) : Fin 3 → ℝ) (k + r) = 0 := hside k z hz
    have hsumz := idealTriangle_sum (ψ z).2 (k + r)
    have hzc' : ((ψ z : idealTriangle) : Fin 3 → ℝ) (k + r + 1) =
        (y : Fin 3 → ℝ) (k + r + 1) := hzc
    funext i
    have hi : i = k + r ∨ i = k + r + 1 ∨ i = k + r + 2 := by
      generalize k + r = l
      fin_cases i <;> fin_cases l <;> simp
    rcases hi with rfl | rfl | rfl
    · rw [hz0, hx]
    · exact hzc'
    · linarith
  have hzx : z = x := ψ.injective hzy
  rw [← hzx]
  exact hz

end FaceIsotopy

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F F' E E' : Type*}

/-- The ideal triangulations `T` and `T'` of a surface are *face-homotopic*, for the map `τ` of
their faces and the rotations `r`: some homotopy `H` of the surface starts at the identity, all
its stages map every boundary edge of `T` into itself, and its last stage carries every face `f`
of `T` into the face `τ f` of `T'` through a continuous map `ψ` of the ideal triangle,
`H (1, T.faceMap f x) = T'.faceMap (τ f) (ψ x)`, which maps the side `x k = 0` into the side
`y (k + r f) = 0`.  The stages need not be homeomorphisms. -/
def IsFaceHomotopic (T : IdealTriangulation S F E) (T' : IdealTriangulation S F' E')
    (τ : F → F') (r : F → Fin 3) : Prop :=
  ∃ H : C(unitInterval × S, S), (∀ x, H (0, x) = x) ∧
    (∀ (t : unitInterval) (e : E), T.IsBoundaryEdge e →
      MapsTo (fun x => H (t, x)) (T.edgeSet e) (T.edgeSet e)) ∧
    ∀ f, ∃ ψ : idealTriangle → idealTriangle, Continuous ψ ∧
      (∀ x, H (1, T.faceMap f x) = T'.faceMap (τ f) (ψ x)) ∧
      ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
        ((ψ x : idealTriangle) : Fin 3 → ℝ) (k + r f) = 0

end IdealTriangulation

end Surface
