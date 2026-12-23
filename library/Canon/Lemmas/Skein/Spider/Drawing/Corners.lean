/-
The corners of the faces of a planar web.
-/
import Canon.Lemmas.Skein.Spider.CornerWeight
import Canon.Lemmas.Skein.Spider.Drawing.View

/-!
# The corners of the faces of a planar web

The legs of a vertex of a web drawn in the lower half plane go up from it. Between two neighbouring
legs there is a corner: the corner number `r` lies between the legs number `r - 1` and `r`, and the
corner number `0` lies below the vertex, between the last leg and the first one.

Given angles for the corners of the vertices, the total angle of a face is the sum over its corners.

## Main definitions

* `Skein.PlanarWebSignature.HasCorner`: the corners of a set at a drawn vertex.
* `Skein.PlanarWebSignature.totalAngle`: the total angle of a set.

## Main results

* `Skein.PlanarWebSignature.totalAngle_face`: the total angle of a face in terms of the gaps between
  the strands.
-/

open Filter Topology

namespace Skein.PlanarWebSignature

open WebDrawing

/-- The set `F` has the corner number `r` at a vertex with `n` legs drawn at `z`: on the way from
`z` between the legs number `r - 1` and `r` one is first in `F`. For `r = 0` this way begins on the
left of all legs. -/
def HasCorner (F : Set ℂ) (z : ℂ) (n r : ℕ) : Prop :=
  ∀ᶠ x : ℝ in 𝓝[>] 0, z + x * (legDirection n r - 1 / 2) ∈ F

/-- A face has a corner when the gap above it lies in the face. -/
theorem hasCorner_face_iff {W : Numbers} {p : ℂ} {j r : ℕ} (hj : j < W.length) (hl : W.lower j = 0)
    (hr : r ≤ W.upper j) : HasCorner (W.face p) (W.point j) (W.upper j) r ↔
      W.colour (W.face p) (j + 1) (W.left j + r) = true := by
  have hw := W.width_succ j hj
  have e (x : ℝ) : W.point j + x * (legDirection (W.upper j) r - 1 / 2) =
      AffineMap.lineMap (W.point j) (W.gap (j + 1) (W.left j + r)) x := by
    refine Complex.ext ?_ ?_
    · simp [AffineMap.lineMap_apply_module, legDirection, Numbers.gap, Numbers.point,
        Numbers.place_left, hl]
      ring
    · simp [AffineMap.lineMap_apply_module, legDirection, Numbers.gap, Numbers.point,
        Numbers.height_succ]
      ring
  have h₀ : (W.point j).im ≤ 0 := by
    have h : W.height (j + 1) ≤ W.height W.length := Numbers.height_le_height.2 hj
    rw [Numbers.height_succ, Numbers.height_length] at h
    exact (by linarith : W.height j + 1 ≤ 0)
  have h₁ : W.point j ∈ W.region (j + 1) (W.left j + r) :=
    (Numbers.point_mem_region_succ_iff hj (by omega)).2 ⟨by omega, by omega⟩
  have h₂ : IsPreconnected (AffineMap.lineMap (W.point j) (W.gap (j + 1) (W.left j + r)) ''
      Set.Ioc (0 : ℝ) 1) :=
    isPreconnected_Ioc.image _ (ContinuousAffineMap.lineMap (R := ℝ) _ _).continuous.continuousOn
  have key {x y : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1)
      (h : AffineMap.lineMap (W.point j) (W.gap (j + 1) (W.left j + r)) x ∈ W.face p) :
      AffineMap.lineMap (W.point j) (W.gap (j + 1) (W.left j + r)) y ∈ W.face p := by
    rw [Numbers.face_eq h]
    refine h₂.subset_connectedComponentIn ⟨x, hx, rfl⟩ ?_ ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact Numbers.lineMap_gap_mem hj h₀ h₁ hz
  have hd : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT one_pos
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := Set.right_mem_Ioc.2 one_pos
  rw [Numbers.colour_eq_true_iff, min_eq_left (by omega), HasCorner]
  simp only [e]
  constructor
  · intro h
    obtain ⟨x, hx, hx'⟩ := (h.and hd).exists
    simpa using key hx' h1 hx
  · intro h
    filter_upwards [hd] with x hx
    exact key h1 hx (by simpa using h)

variable {S : PlanarWebSignature}

open Classical in
/-- The sum of the angles `w` over the corners that a set has at the vertices of a drawn web. -/
noncomputable def totalAngle (w : S.Vertex → ℕ → ℕ) (d : List S.Layer) (F : Set ℂ) : ℕ :=
  ∑ᶠ T ∈ labels d, ∑ r ∈ Finset.range (S.legs T.2).length,
    if HasCorner F T.1 (S.legs T.2).length r then w T.2 r else 0

/-- The total angle of a face in terms of the gaps between the strands. -/
theorem totalAngle_face (w : S.Vertex → ℕ → ℕ) {t : List S.Colour} (d : S.Web [] t) (p : ℂ) :
    totalAngle w d.1 ((numbers d).face p) =
      ∑ j : Fin (slicesOf d.1).length, (slicesOf d.1)[j].2.corners w (slicesOf d.1)[j].1
        ((numbers d).colour ((numbers d).face p) (j + 1)) := by
  have e : labels d.1 = ⋃ j : Fin (slicesOf d.1).length,
      {T | (slicesOf d.1)[j].2 = .vertex T.2 ∧ T.1 = (numbers d).point j} := by
    ext T
    simp only [mem_labels_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, x, hx, hv, hT⟩
      have hj : j < (slicesOf d.1).length :=
        lt_of_lt_of_eq (List.getElem?_eq_some_iff.1 hx).1 (List.length_map ..).symm
      obtain ⟨y, hy, e⟩ := getElem_slicesOf ⟨j, hj⟩
      obtain rfl : x = y := Option.some_injective _ (hx.symm.trans hy)
      exact ⟨⟨j, hj⟩, by rw [e, hv], hT⟩
    · rintro ⟨j, hv, hT⟩
      obtain ⟨x, hx, e⟩ := getElem_slicesOf j
      rw [e] at hv
      exact ⟨j, x, hx, hv, hT⟩
  have hs (j : Fin (slicesOf d.1).length) : ({T | (slicesOf d.1)[j].2 = .vertex T.2 ∧
      T.1 = (numbers d).point j} : Set (ℂ × S.Vertex)).Subsingleton := by
    rintro T ⟨h₁, h₂⟩ T' ⟨h₃, h₄⟩
    exact Prod.ext (h₂.trans h₄.symm) (Piece.vertex.inj (h₁.symm.trans h₃))
  rw [totalAngle, e, finsum_mem_iUnion ?_ fun j => (hs j).finite, finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨x, hx, e⟩ := getElem_slicesOf j
    have hj : (j : ℕ) < (numbers d).length := (List.getElem?_eq_some_iff.1 hx).1
    have hu : (numbers d).upper j = x.2.1.cod.length := by simp [numbers, hx]
    have hl : (numbers d).lower j = x.2.1.dom.length := by simp [numbers, hx]
    have hi : (numbers d).left j = x.1.length := by simp [numbers, hx]
    rw [e]
    obtain ⟨a, k, b⟩ := x
    cases k with
    | vertex v =>
      have e' : {T : ℂ × S.Vertex | (Piece.vertex v : S.Piece) = .vertex T.2 ∧
          T.1 = (numbers d).point j} = {((numbers d).point j, v)} := by
        ext T
        simp [Prod.ext_iff, eq_comm, and_comm]
      rw [e', finsum_mem_singleton]
      refine Finset.sum_congr rfl fun r hr => ?_
      have h := hasCorner_face_iff (W := numbers d) (p := p) (r := r) hj (by rw [hl]; rfl)
        (by rw [hu]; exact (Finset.mem_range.1 hr).le)
      rw [hi, hu] at h
      classical exact if_congr h rfl rfl
    | cup => simp [Piece.corners]
    | cap => simp [Piece.corners]
  · refine fun i j hij => Set.disjoint_left.2 fun T h₁ h₂ => hij ?_
    have h := congrArg Complex.im (h₁.2.symm.trans h₂.2)
    simp only [Numbers.point, add_left_inj] at h
    exact Fin.ext (le_antisymm (Numbers.height_le_height.1 h.le) (Numbers.height_le_height.1 h.ge))

end Skein.PlanarWebSignature
