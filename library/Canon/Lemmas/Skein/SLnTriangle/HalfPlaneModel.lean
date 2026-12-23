/-
A half-plane model of a face of a surface made of disjoint smooth triangles.
-/
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Lemmas.Skein.TangleSummand
import Canon.Lemmas.Surface.IdealTriangulation.DisjointFaces
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Canon.Lemmas.WRT.SurgeryTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A half-plane model of a triangle

The triangle minus its vertices is mapped into the closed half-plane by sending it first to the
half-strip `[0, ∞) × [0, π]`, by the two quotients `x₀ / (x₁ + x₂)` and `x₂ / (x₁ + x₂)` of the
barycentric coordinates, and then by the hyperbolic cosine of the complex coordinate of the
strip, normalised so that the vertices `0, 1, 2` go to infinity, to `(0, 0)` and to `(0, -1)`.
The map is smooth up to the sides, injective, orientation preserving, and sends exactly the
sides to the boundary line.

For a smooth ideal triangulation in which no two sides are glued, a face is an open and closed
part of the surface, hence a summand of it, and the map above makes it a part of the half-plane.

## Main definitions and statements

* `Surface.TriangleHalfPlane.planeModel`: the map, in the coordinates of the plane triangle.
* `Surface.TriangleHalfPlane.eq_of_planeModel_eq`, `Surface.TriangleHalfPlane.jacobian_pos`,
  `Surface.TriangleHalfPlane.planeModel_zero_eq_zero_iff`: it is injective, has positive
  Jacobian determinant, and sends exactly the sides to the boundary line.
* `Surface.IdealTriangulation.IsSmooth.exists_halfPlaneModel`: a face as a summand of the
  surface, mapped into the half-plane with the three sides on the three intervals of the
  boundary line.
-/

open scoped Manifold ContDiff Topology
open Set Module Real

noncomputable section

namespace Surface.TriangleHalfPlane

/-- The coordinate along the half-strip of a point `(s, t)` of the plane triangle, which is `0`
on the side opposite to the vertex `0` and tends to infinity at that vertex. -/
def stripHeight (z : EuclideanSpace ℝ (Fin 2)) : ℝ := π * ((z 0 + z 1)⁻¹ - 1)

/-- The coordinate across the half-strip of a point `(s, t)` of the plane triangle, which is `0`
on the side from the vertex `0` to the vertex `1` and `π` on the side from `2` to `0`. -/
def stripWidth (z : EuclideanSpace ℝ (Fin 2)) : ℝ := π * (z 1 * (z 0 + z 1)⁻¹)

/-- The map from the plane triangle minus its vertices into the closed half-plane. -/
def planeModel (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[sinh (stripHeight z) * sin (stripWidth z) / 2,
    (cosh (stripHeight z) * cos (stripWidth z) - 1) / 2]

/-- The distance of the image from the boundary line. -/
theorem planeModel_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    planeModel z 0 = sinh (stripHeight z) * sin (stripWidth z) / 2 := rfl

/-- The position of the image along the boundary line. -/
theorem planeModel_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    planeModel z 1 = (cosh (stripHeight z) * cos (stripWidth z) - 1) / 2 := rfl

variable {z w : EuclideanSpace ℝ (Fin 2)}

/-- The coordinates of a point of the plane triangle minus its vertices are non-negative, less
than one, of positive sum at most one. -/
theorem coord_bounds (hz : planeToTriangle z ∈ idealTriangle) :
    0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 < z 0 + z 1 ∧ z 0 + z 1 ≤ 1 ∧ z 0 < 1 ∧ z 1 < 1 := by
  have n0 := idealTriangle_nonneg hz 0
  have n1 := idealTriangle_nonneg hz 1
  have n2 := idealTriangle_nonneg hz 2
  have l0 := idealTriangle_lt_one hz 0
  have l1 := idealTriangle_lt_one hz 1
  have l2 := idealTriangle_lt_one hz 2
  simp only [planeToTriangle_apply_zero, planeToTriangle_apply_one, planeToTriangle_apply_two]
    at n0 n1 n2 l0 l1 l2
  exact ⟨n1, n2, by linarith, by linarith, l1, l2⟩

/-- The height in the half-strip is non-negative. -/
theorem stripHeight_nonneg (hz : planeToTriangle z ∈ idealTriangle) : 0 ≤ stripHeight z := by
  obtain ⟨-, -, hu, hu1, -, -⟩ := coord_bounds hz
  exact mul_nonneg pi_pos.le (sub_nonneg.2 ((one_le_inv₀ hu).2 hu1))

/-- The height in the half-strip vanishes exactly on the side opposite to the vertex `0`. -/
theorem stripHeight_eq_zero_iff : stripHeight z = 0 ↔ z 0 + z 1 = 1 := by
  simp [stripHeight, pi_ne_zero, sub_eq_zero]

/-- The width coordinate lies between `0` and `π`. -/
theorem stripWidth_mem (hz : planeToTriangle z ∈ idealTriangle) :
    stripWidth z ∈ Icc 0 π := by
  obtain ⟨h0, h1, hu, -, -, -⟩ := coord_bounds hz
  refine ⟨mul_nonneg pi_pos.le (mul_nonneg h1 (inv_nonneg.2 hu.le)),
    mul_le_of_le_one_right pi_pos.le ?_⟩
  rw [← div_eq_mul_inv, div_le_one hu]
  linarith

/-- The sine of the width coordinate vanishes exactly on the two sides through the vertex
`0`. -/
theorem sin_stripWidth_eq_zero_iff (hz : planeToTriangle z ∈ idealTriangle) :
    sin (stripWidth z) = 0 ↔ z 0 = 0 ∨ z 1 = 0 := by
  obtain ⟨-, -, hu, -, -, -⟩ := coord_bounds hz
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hw := stripWidth_mem hz
    refine (sin_pos_of_pos_of_lt_pi (hw.1.lt_of_ne ?_) (hw.2.lt_of_ne ?_)).ne' h
    · intro e
      simp [stripWidth, pi_ne_zero, hu.ne', hne.2] at e
    · intro e
      apply hne.1
      simp only [stripWidth, mul_eq_left₀ pi_ne_zero, ← div_eq_mul_inv, div_eq_one_iff_eq hu.ne']
        at e
      linarith
  · rintro (h | h)
    · have h1 : z 1 ≠ 0 := fun e => by simp [h, e] at hu
      simp [stripWidth, h, mul_inv_cancel₀ h1]
    · simp [stripWidth, h]

/-- The map sends the triangle into the closed half-plane. -/
theorem planeModel_zero_nonneg (hz : planeToTriangle z ∈ idealTriangle) :
    0 ≤ planeModel z 0 := by
  rw [planeModel_apply_zero]
  exact div_nonneg (mul_nonneg (sinh_nonneg_iff.2 (stripHeight_nonneg hz))
    (sin_nonneg_of_mem_Icc (stripWidth_mem hz))) zero_le_two

/-- The map sends exactly the three sides to the boundary line. -/
theorem planeModel_zero_eq_zero_iff (hz : planeToTriangle z ∈ idealTriangle) :
    planeModel z 0 = 0 ↔ ∃ k : Fin 3, planeToTriangle z (k + 2) = 0 := by
  rw [planeModel_apply_zero]
  simp only [div_eq_zero_iff, two_ne_zero, or_false, mul_eq_zero, sinh_eq_zero,
    stripHeight_eq_zero_iff, sin_stripWidth_eq_zero_iff hz]
  constructor
  · rintro (h | h | h)
    · exact ⟨1, show planeToTriangle z 0 = 0 by rw [planeToTriangle_apply_zero]; linarith⟩
    · exact ⟨2, h⟩
    · exact ⟨0, h⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inr (Or.inr hk)
    · refine Or.inl ?_
      have hk' : 1 - z 0 - z 1 = 0 := hk
      linarith
    · exact Or.inr (Or.inl hk)

/-- The map is injective on the triangle. -/
theorem eq_of_planeModel_eq (hz : planeToTriangle z ∈ idealTriangle)
    (hw : planeToTriangle w ∈ idealTriangle) (h : planeModel z = planeModel w) : z = w := by
  have hp : sinh (stripHeight z) * sin (stripWidth z) =
      sinh (stripHeight w) * sin (stripWidth w) := by
    have e := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp only [planeModel_apply_zero] at e
    linarith
  have hq : cosh (stripHeight z) * cos (stripWidth z) =
      cosh (stripHeight w) * cos (stripWidth w) := by
    have e := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [planeModel_apply_one] at e
    linarith
  set C := cosh (stripHeight z)
  set C' := cosh (stripHeight w)
  set c := cos (stripWidth z)
  set c' := cos (stripWidth w)
  have key : ∀ a b : ℝ, cosh a ^ 2 + cos b ^ 2 =
      (sinh a * sin b) ^ 2 + (cosh a * cos b) ^ 2 + 1 := by
    intro a b
    rw [mul_pow, mul_pow, sin_sq, sinh_sq]
    ring
  have hsum : C ^ 2 + c ^ 2 = C' ^ 2 + c' ^ 2 := by rw [key, key, hp, hq]
  have e1 : C - c = C' - c' := by
    refine (sq_eq_sq₀ ?_ ?_).1 (by linear_combination hsum - 2 * hq)
    · exact sub_nonneg.2 ((cos_le_one _).trans (one_le_cosh _))
    · exact sub_nonneg.2 ((cos_le_one _).trans (one_le_cosh _))
  have e2 : C + c = C' + c' := by
    refine (sq_eq_sq₀ ?_ ?_).1 (by linear_combination hsum + 2 * hq)
    · linarith [one_le_cosh (stripHeight z), neg_one_le_cos (stripWidth z)]
    · linarith [one_le_cosh (stripHeight w), neg_one_le_cos (stripWidth w)]
  have hA : stripHeight z = stripHeight w :=
    cosh_strictMonoOn.injOn (stripHeight_nonneg hz) (stripHeight_nonneg hw)
      (show C = C' by linarith)
  have hB : stripWidth z = stripWidth w :=
    injOn_cos (stripWidth_mem hz) (stripWidth_mem hw) (show c = c' by linarith)
  have hu : z 0 + z 1 = w 0 + w 1 := by
    simpa [stripHeight, pi_ne_zero] using hA
  have ht : z 1 = w 1 := by
    simp only [stripWidth, hu, mul_eq_mul_left_iff, pi_ne_zero, or_false] at hB
    exact mul_right_cancel₀ (inv_ne_zero (coord_bounds hw).2.2.1.ne') hB
  ext i
  fin_cases i
  · change z 0 = w 0
    linarith
  · exact ht

/-- The image of the side from the vertex `2` to the vertex `0` lies below `-1`. -/
theorem planeModel_one_lt_neg_one (hz : planeToTriangle z ∈ idealTriangle) (h : z 0 = 0) :
    planeModel z 1 < -1 := by
  obtain ⟨-, -, hu, -, -, h1⟩ := coord_bounds hz
  have hw : stripWidth z = π := by
    rw [h, zero_add] at hu
    simp [stripWidth, h, mul_inv_cancel₀ hu.ne']
  have hh : stripHeight z ≠ 0 := fun e => by
    rw [stripHeight_eq_zero_iff, h, zero_add] at e
    linarith
  rw [planeModel_apply_one, hw, cos_pi]
  linarith [one_lt_cosh.2 hh]

/-- The image of the side from the vertex `1` to the vertex `2` lies between `-1` and `0`. -/
theorem planeModel_one_mem_Ioo (hz : planeToTriangle z ∈ idealTriangle) (h : z 0 + z 1 = 1) :
    planeModel z 1 ∈ Ioo (-1) 0 := by
  obtain ⟨-, -, -, -, h0, h1⟩ := coord_bounds hz
  have hh : stripHeight z = 0 := stripHeight_eq_zero_iff.2 h
  have hw : stripWidth z = π * z 1 := by simp [stripWidth, h]
  have hp : 0 < π * z 1 := mul_pos pi_pos (by linarith)
  have hlt : π * z 1 < π := mul_lt_of_lt_one_right pi_pos h1
  have c1 : cos (π * z 1) < 1 := cos_zero ▸
    cos_lt_cos_of_nonneg_of_le_pi le_rfl hlt.le hp
  have c2 : -1 < cos (π * z 1) := cos_pi ▸ cos_lt_cos_of_nonneg_of_le_pi hp.le le_rfl hlt
  rw [planeModel_apply_one, hh, hw, cosh_zero, one_mul]
  constructor <;> linarith

/-- The image of the side from the vertex `0` to the vertex `1` lies above `0`. -/
theorem planeModel_one_pos (hz : planeToTriangle z ∈ idealTriangle) (h : z 1 = 0) :
    0 < planeModel z 1 := by
  obtain ⟨-, -, -, -, h0, -⟩ := coord_bounds hz
  have hh : stripHeight z ≠ 0 := fun e => by
    rw [stripHeight_eq_zero_iff, h, add_zero] at e
    linarith
  have hw : stripWidth z = 0 := by simp [stripWidth, h]
  rw [planeModel_apply_one, hw, cos_zero]
  linarith [one_lt_cosh.2 hh]

/-- The map is smooth at every point where the two quotients are defined. -/
theorem contDiffAt_planeModel (hz : z 0 + z 1 ≠ 0) : ContDiffAt ℝ ∞ planeModel z := by
  have hA : ContDiffAt ℝ ∞ stripHeight z := by
    unfold stripHeight
    fun_prop (disch := exact hz)
  have hB : ContDiffAt ℝ ∞ stripWidth z := by
    unfold stripWidth
    fun_prop (disch := exact hz)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact ((hA.sinh.mul hB.sin).div_const 2)
  · exact (((hA.cosh.mul hB.cos).sub contDiffAt_const).div_const 2)

/-- The Jacobian determinant of the map is positive on the triangle, its sides included. -/
theorem jacobian_pos (hz : planeToTriangle z ∈ idealTriangle) :
    0 < fderiv ℝ planeModel z (EuclideanSpace.single 0 1) 0 *
        fderiv ℝ planeModel z (EuclideanSpace.single 1 1) 1 -
      fderiv ℝ planeModel z (EuclideanSpace.single 1 1) 0 *
        fderiv ℝ planeModel z (EuclideanSpace.single 0 1) 1 := by
  obtain ⟨h0, h1, hu, -, h0', h1'⟩ := coord_bounds hz
  have hD := ((contDiffAt_planeModel hu.ne').differentiableAt (by simp)).hasFDerivAt
  have c0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 => ℝ) 2 z 0
  have c1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 => ℝ) 2 z 1
  have hI := (hasDerivAt_inv hu.ne').comp_hasFDerivAt z (c0.add c1)
  have hA : HasFDerivAt stripHeight _ z := (hI.sub_const 1).const_mul π
  have hB : HasFDerivAt stripWidth _ z := (c1.mul hI).const_mul π
  have d0 := ((EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).hasFDerivAt.comp z hD).unique
    ((hA.sinh.mul hB.sin).mul_const (2⁻¹ : ℝ))
  have d1 := ((EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).hasFDerivAt.comp z hD).unique
    (((hA.cosh.mul hB.cos).sub_const 1).mul_const (2⁻¹ : ℝ))
  have d00 := congrArg (fun L => L (EuclideanSpace.single 0 1)) d0
  have d01 := congrArg (fun L => L (EuclideanSpace.single 1 1)) d0
  have d10 := congrArg (fun L => L (EuclideanSpace.single 0 1)) d1
  have d11 := congrArg (fun L => L (EuclideanSpace.single 1 1)) d1
  simp at d00 d01 d10 d11
  rw [d00, d01, d10, d11]
  have key : (0 : ℝ) < sinh (stripHeight z) ^ 2 + sin (stripWidth z) ^ 2 := by
    by_cases hh : stripHeight z = 0
    · have hs : sin (stripWidth z) ≠ 0 := fun e => by
        have hu1 := stripHeight_eq_zero_iff.1 hh
        rcases (sin_stripWidth_eq_zero_iff hz).1 e with e | e <;> linarith
      positivity
    · have := sinh_eq_zero.not.2 hh
      positivity
  have goal : 0 < π ^ 2 * (sinh (stripHeight z) ^ 2 + sin (stripWidth z) ^ 2) /
      (4 * (z 0 + z 1) ^ 3) := by positivity
  refine goal.trans_eq ?_
  have hs := sin_sq_add_cos_sq (stripWidth z)
  have hc := cosh_sq_sub_sinh_sq (stripHeight z)
  field_simp
  linear_combination (z 0 + z 1) *
    (-(4 * sin (stripWidth z) ^ 2) * hc - 4 * sinh (stripHeight z) ^ 2 * hs)

end Surface.TriangleHalfPlane

namespace Surface.IdealTriangulation

open TriangleHalfPlane

variable {F E D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D F E}

/-- **The half-plane model of a face.**  In a surface with a smooth ideal triangulation in
which no two sides are glued, a face is a summand of the surface, and it maps into the closed
half-plane by a smooth injective orientation-preserving map which sends exactly the boundary
points to the boundary line, the sides `2, 1, 0` below `-1`, between `-1` and `0`, and above
`0`.  Every boundary point of the face lies on one of these three sides. -/
theorem IsSmooth.exists_halfPlaneModel (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) :
    ∃ (U : TopologicalSpace.Opens D) (r : D → U) (ι : U → EuclideanHalfSpace 2),
      (U : Set D) = τ.faceSet f ∧
      Skein.IsSummand (o.restrictOpens U) o Subtype.val r ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ι ∧ Function.Injective ι ∧
      (o.restrictOpens U).Preserves Skein.halfPlaneOrientation ι ∧
      (∀ x, ι x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x ∈ (𝓡∂ 2).boundary U) ∧
      (∀ x : U, (x : D) ∈ τ.edgeSet (τ.side f 2) → (ι x).val 1 < -1) ∧
      (∀ x : U, (x : D) ∈ τ.edgeSet (τ.side f 1) → (ι x).val 1 ∈ Ioo (-1) 0) ∧
      (∀ x : U, (x : D) ∈ τ.edgeSet (τ.side f 0) → 0 < (ι x).val 1) ∧
      ∀ x ∈ (𝓡∂ 2).boundary U, ∃ k : Fin 3, (x : D) ∈ τ.edgeSet (τ.side f k) := by
  let U : TopologicalSpace.Opens D := ⟨τ.faceSet f, isOpen_faceSet_of_injective hside f⟩
  have hclo := isClosed_faceSet_of_injective hside f
  obtain ⟨h, hh, hhv⟩ := hτ.exists_contMDiffAt_planeInverse hside f
  obtain ⟨hrank, hfaces⟩ := hτ
  obtain ⟨g, hg, hgs, hgb⟩ := hfaces f
  let J : D → EuclideanSpace ℝ (Fin 2) := planeModel ∘ h
  let κ : D → EuclideanHalfSpace 2 := fun s => Skein.halfPlanePt (J s 0) (J s 1)
  have hκ : ∀ s ∈ τ.faceSet f, (κ s).val = J s := by
    intro s hs
    obtain ⟨hp, -⟩ := hhv s hs
    ext i
    fin_cases i
    · exact max_eq_left (planeModel_zero_nonneg hp)
    · rfl
  have hJ : ∀ s ∈ τ.faceSet f, ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ J s := fun s hs =>
    (contDiffAt_planeModel (coord_bounds (hhv s hs).1).2.2.1.ne').contMDiffAt.comp s (hh s hs)
  have hev : ∀ s ∈ τ.faceSet f, (fun y => (κ y).val) =ᶠ[𝓝 s] J := fun s hs =>
    Filter.eventually_of_mem (U.isOpen.mem_nhds hs) fun y hy => hκ y hy
  have hκs : ∀ s ∈ τ.faceSet f, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ κ s := by
    intro s hs
    have h1 := (hJ s hs).congr_of_eventuallyEq (hev s hs)
    rw [contMDiffAt_iff_target]
    refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1.continuousAt, ?_⟩
    exact h1
  -- the retraction sends the other faces to one point of the face
  classical
  let c : U := ⟨τ.faceMap f IdealRealization.centre, mem_range_self _⟩
  let r : D → U := fun s => if hs : s ∈ τ.faceSet f then ⟨s, hs⟩ else c
  have hr : ∀ x : U, r x = x := fun x => dif_pos x.2
  have hrs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ r := by
    rw [Manifold.contMDiff_opens_iff]
    intro s
    by_cases hs : s ∈ τ.faceSet f
    · exact contMDiffAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem
        (U.isOpen.mem_nhds hs) fun y hy => congrArg Subtype.val (hr ⟨y, hy⟩))
    · exact (contMDiffAt_const (c := (c : D))).congr_of_eventuallyEq (Filter.eventually_of_mem
        (hclo.isOpen_compl.mem_nhds hs) fun y hy => congrArg Subtype.val (dif_neg hy))
  have hbd : ∀ x : U, (x : D) ∈ (𝓡∂ 2).boundary D ↔ x ∈ (𝓡∂ 2).boundary U := by
    intro x
    have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) hE,
      Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) hE]
    exact not_congr (isPlanarAt_subtype_iff U.isOpen)
  have hsidePt : ∀ (x : U) (k : Fin 3), (x : D) ∈ τ.edgeSet (τ.side f k) ↔
      planeToTriangle (h x) (k + 2) = 0 := by
    intro x k
    obtain ⟨hp, hx⟩ := hhv x x.2
    constructor
    · rintro ⟨g', k', y, hs, hy, hgy⟩
      obtain ⟨rfl, rfl⟩ := (faceMap_eq_faceMap_iff_of_injective hside).1 (hgy.trans hx.symm)
      obtain rfl : k' = k := congrArg Prod.snd (hside (a₁ := (g', k')) (a₂ := (g', k)) hs)
      exact hy
    · intro hk
      rw [← hx]
      exact τ.faceMap_mem_edgeSet hk
  have hbdry : ∀ x : U, x ∈ (𝓡∂ 2).boundary U ↔ ∃ k, planeToTriangle (h x) (k + 2) = 0 := by
    intro x
    rw [← hbd, τ.boundary_eq_iUnion_edgeSet]
    simp only [← hsidePt x, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e, -, g', k, y, rfl, hy, hgy⟩
      obtain ⟨hp, hx⟩ := hhv x x.2
      obtain ⟨rfl, rfl⟩ := (faceMap_eq_faceMap_iff_of_injective hside).1 (hgy.trans hx.symm)
      exact ⟨k, g', k, _, rfl, hy, hgy⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, isBoundaryEdge_of_injective hside _, hk⟩
  refine ⟨U, r, fun x => κ x, rfl, ⟨contMDiff_subtype_val, hrs, hr, ?_,
    o.restrictOpens_preserves U, fun x hx => (hbd x).2 hx⟩,
    fun x => (hκs x x.2).comp x contMDiff_subtype_val.contMDiffAt, ?_, ?_, ?_, ?_, ?_, ?_,
    fun x hx => ((hbdry x).1 hx).imp fun k hk => (hsidePt x k).2 hk⟩
  · rw [Subtype.range_coe]
    exact ⟨hclo, U.isOpen⟩
  · intro x y hxy
    obtain ⟨hpx, hx⟩ := hhv x x.2
    obtain ⟨hpy, hy⟩ := hhv y y.2
    have e : J x = J y := by rw [← hκ x x.2, ← hκ y y.2]; exact congrArg Subtype.val hxy
    have e' := eq_of_planeModel_eq hpx hpy e
    exact Subtype.ext (by rw [← hx, ← hy]; congr 2; rw [e'])
  · intro x
    refine Manifold.Orientation.PreservesAt.comp ?_ (o.restrictOpens_preserves U x)
      ((hκs x x.2).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    obtain ⟨hp, hx⟩ := hhv x x.2
    have hgp : g (h x) = x := (hg _ hp).trans hx
    obtain ⟨b, hb, hbo⟩ := hgb (h x) hp
    set P := planeToTriangle ⁻¹' idealTriangle with hP
    have hgU : g (h x) ∈ τ.faceSet f := by rw [hgp]; exact x.2
    suffices hpres : o.PreservesAt Skein.halfPlaneOrientation κ (g (h x)) by rwa [hgp] at hpres
    refine Manifold.Orientation.preservesAt_of_basis_det_pos hrank finrank_euclideanSpace_fin b
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hbo.symm
      (Basis.orientation_reindex _ _).symm ?_
    have hJg : ∀ q ∈ P, (J ∘ g) q = planeModel q := fun q hq => by
      have hq' : g q = τ.faceMap f ⟨planeToTriangle q, hq⟩ := hg q hq
      obtain ⟨hp', hs'⟩ := hhv (g q) (hq' ▸ mem_range_self _)
      have := congrArg Subtype.val
        ((faceMap_eq_faceMap_iff_of_injective hside).1 (hs'.trans hq')).2
      exact congrArg planeModel
        (by simpa [triangleToPlane_planeToTriangle] using congrArg triangleToPlane this)
    have hu : UniqueMDiffWithinAt (𝓡 2) P (h x) :=
      (uniqueDiffOn_planeTriangle (h x) hp).uniqueMDiffWithinAt
    have hd : ∀ i, (mfderiv (𝓡∂ 2) (𝓡∂ 2) κ (g (h x)) (b i) : EuclideanSpace ℝ (Fin 2)) =
        fderiv ℝ planeModel (h x) (EuclideanSpace.single i 1) := by
      intro i
      have e1 : mfderiv (𝓡∂ 2) (𝓡 2) J (g (h x)) =
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) κ (g (h x))) :=
        (hev _ hgU).mfderiv_eq.symm.trans (((𝓡∂ 2).hasMFDerivAt.comp _
          ((hκs _ hgU).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv)
      have e2 := mfderiv_comp_mfderivWithin (h x) ((hJ _ hgU).mdifferentiableAt (by simp))
        ((hgs _ hp).mdifferentiableWithinAt (by simp)) hu
      rw [mfderivWithin_congr hJg (hJg _ hp), mfderivWithin_eq_fderivWithin,
        ((contDiffAt_planeModel (coord_bounds hp).2.2.1.ne').differentiableAt
          (by simp)).fderivWithin (uniqueDiffOn_planeTriangle (h x) hp)] at e2
      rw [hb i, e2, e1]
      rfl
    have hdet : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => fderiv ℝ planeModel (h x) (EuclideanSpace.single i 1)) := by
      rw [Basis.det_apply, Matrix.det_fin_two]
      simpa [Basis.toMatrix_apply] using jacobian_pos hp
    exact hdet.trans_eq (congrArg _ (funext fun i => (hd i).symm))
  · intro x
    rw [Manifold.mem_boundary_euclideanHalfSpace_iff, hκ x x.2, hbdry x]
    exact planeModel_zero_eq_zero_iff (hhv x x.2).1
  · intro x hx
    rw [hκ x x.2]
    exact planeModel_one_lt_neg_one (hhv x x.2).1 ((hsidePt x 2).1 hx)
  · intro x hx
    rw [hκ x x.2]
    refine planeModel_one_mem_Ioo (hhv x x.2).1 ?_
    have e : 1 - h x 0 - h x 1 = 0 := (hsidePt x 1).1 hx
    linarith
  · intro x hx
    rw [hκ x x.2]
    exact planeModel_one_pos (hhv x x.2).1 ((hsidePt x 0).1 hx)

end Surface.IdealTriangulation
