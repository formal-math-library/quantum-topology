/-
A smooth ideal square is the strip without two points of its right edge.
-/
import Canon.Lemmas.Surface.FlatComparison.SplitSquare
import Canon.Lemmas.Surface.ModelTriangle
import Canon.Lemmas.Surface.TriangleDiffeomorph
import Canon.Lemmas.Skein.BigonTriangleTriangulation
import Canon.Lemmas.Skein.NotchedStrip.Basic
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.QuantumTrace.ModelTriangle

/-!
# The ideal square as a strip without two points

The strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge is a smooth ideal triangle
(`Skein.BigonTriangle.triangulation`): its side `0` is the lower right edge.  The midpoint of
this side is the point `(1, 7/30)`, and the strip without the two points `(1, 7/30)` and
`(1, 1/2)` is the triangle without the midpoint of a side, which is an ideal square
(`Surface.splitTriangulation`).  Every smooth ideal square is diffeomorphic to it
(`Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_splitDomain`).  The resulting
diffeomorphism carries the four sides of the square, in their counterclockwise order starting
after the diagonal in the first face, to the left edge of the strip and to the three intervals
`y < 7/30`, `7/30 < y < 1/2` and `1/2 < y` of its right edge.

## Main definitions and statements

* `Skein.NotchedStrip.squareNotches`: the closed set `{7/30, 1/2}` of removed heights.
* `Skein.NotchedStrip.exists_diffeomorph_splitDomain`: a smooth ideal triangle without the
  midpoint of its side `0` is diffeomorphic to the strip without the two points.
* `Skein.NotchedStrip.exists_diffeomorph_of_isSquareTable`: a smooth ideal square is
  diffeomorphic to the strip without the two points, sides to edges.
* `Skein.NotchedStrip.exists_markedEmbedding_pair_of_square`: the same as a pair of inverse
  embeddings of marked surfaces, for a smooth ideal triangulation with two faces.
-/

open scoped Manifold ContDiff
open Set Surface Module

noncomputable section

namespace Skein

namespace BigonTriangle

/-! ### The sides of the triangle in the coordinates of the strip -/

/-- A point of the triangle whose image lies on the left edge of the strip lies on the side
`2`. -/
theorem apply_one_eq_zero_of_faceX_eq_zero {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (h : faceX x = 0) : x 1 = 0 := by
  have h0 := idealTriangle_nonneg hx 0
  have h1 := idealTriangle_nonneg hx 1
  have h2 := idealTriangle_nonneg hx 2
  have hs := sum_eq_one hx
  have hD := one_sub_faceSq_sq_pos hx
  have e1 : 4 * x 0 * x 2 / (1 - faceSq x ^ 2) = 1 := by
    rw [faceX] at h
    linarith
  rw [div_eq_one_iff_eq hD.ne'] at e1
  have key : 1 - faceSq x ^ 2 - 4 * x 0 * x 2 =
      (1 - (x 0 + x 2) ^ 2) * (1 + (x 2 - x 0) ^ 2) := by
    unfold faceSq
    ring
  have h3 : (1 - (x 0 + x 2) ^ 2) * (1 + (x 2 - x 0) ^ 2) = 0 := by
    rw [← key]
    linarith
  have h4 : 1 - (x 0 + x 2) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h3 with h5 | h5
    · exact h5
    · nlinarith [sq_nonneg (x 2 - x 0)]
  nlinarith

/-- The coordinates `0` and `2` of a point of the triangle whose image lies on the right edge
of the strip have the product zero. -/
theorem mul_eq_zero_of_faceX_eq_one {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (h : faceX x = 1) : x 0 * x 2 = 0 := by
  have hD := one_sub_faceSq_sq_pos hx
  have e1 : 4 * x 0 * x 2 / (1 - faceSq x ^ 2) = 0 := by
    rw [faceX] at h
    linarith
  rw [div_eq_zero_iff] at e1
  have e2 := e1.resolve_right hD.ne'
  linarith

/-- A point of the triangle whose image lies on the right edge of the strip below the height
`1/2` lies on the side `0`. -/
theorem apply_two_eq_zero_of_faceY_lt {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (h1 : faceX x = 1) (h : faceY x < 1 / 2) : x 2 = 0 := by
  have h2 := idealTriangle_nonneg hx 2
  have hD := one_sub_faceSq_sq_pos hx
  have e1 : faceSq x / (1 - faceSq x ^ 2) < 0 := by
    rw [faceY] at h
    linarith
  have e2 : faceSq x < 0 := by
    by_contra hn
    exact absurd e1 (not_lt.2 (div_nonneg (not_lt.1 hn) hD.le))
  rcases mul_eq_zero.1 (mul_eq_zero_of_faceX_eq_one hx h1) with e | e
  · rw [faceSq, e] at e2
    nlinarith
  · exact e

/-- A point of the triangle whose image lies on the right edge of the strip above the height
`1/2` lies on the side `1`. -/
theorem apply_zero_eq_zero_of_lt_faceY {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (h1 : faceX x = 1) (h : 1 / 2 < faceY x) : x 0 = 0 := by
  have h0 := idealTriangle_nonneg hx 0
  have hD := one_sub_faceSq_sq_pos hx
  have e1 : 0 < faceSq x / (1 - faceSq x ^ 2) := by
    rw [faceY] at h
    linarith
  have e2 : 0 < faceSq x := by
    by_contra hn
    exact absurd e1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hD.le))
  rcases mul_eq_zero.1 (mul_eq_zero_of_faceX_eq_one hx h1) with e | e
  · exact e
  · rw [faceSq, e] at e2
    nlinarith

/-- The height of the image of a point of the side `0` of the triangle, in terms of its
coordinate `0`. -/
theorem faceY_of_apply_two_eq_zero {x : Fin 3 → ℝ} (h2 : x 2 = 0) :
    faceY x = 1 / 2 - x 0 ^ 2 / (1 - x 0 ^ 4) := by
  rw [faceY, faceSq, h2]
  have e : (0 ^ 2 - x 0 ^ 2 : ℝ) = -x 0 ^ 2 := by ring
  have e' : (1 - (-x 0 ^ 2) ^ 2 : ℝ) = 1 - x 0 ^ 4 := by ring
  rw [e, e', neg_div]
  ring

/-- For `0 ≤ t < 1` the number `1 - t ^ 4` is positive. -/
theorem one_sub_pow_four_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : 0 < 1 - t ^ 4 := by
  have h2 : t ^ 2 < 1 := by nlinarith
  have e4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [e4]
  nlinarith [sq_nonneg t]

/-- A point of the side `0` of the triangle whose image lies below the height `7/30` lies in the
first half of this side. -/
theorem apply_one_lt_apply_zero_of_faceY_lt {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (h2 : x 2 = 0) (h : faceY x < 7 / 30) : x 1 < x 0 := by
  have h0 := idealTriangle_nonneg hx 0
  have h0' := idealTriangle_lt_one hx 0
  have hs := sum_eq_one hx
  rw [faceY_of_apply_two_eq_zero h2] at h
  have hD := one_sub_pow_four_pos h0 h0'
  have e1 : 4 / 15 < x 0 ^ 2 / (1 - x 0 ^ 4) := by linarith
  rw [lt_div_iff₀ hD] at e1
  by_contra hn
  have h3 : x 0 ≤ 1 / 2 := by linarith
  have ht : x 0 ^ 2 ≤ 1 / 4 := by nlinarith
  have e4 : x 0 ^ 4 = (x 0 ^ 2) ^ 2 := by ring
  rw [e4] at e1
  nlinarith [mul_nonneg (sub_nonneg.2 ht) (by positivity : (0 : ℝ) ≤ x 0 ^ 2 + 4)]

/-- A point of the side `0` of the triangle whose image lies above the height `7/30` lies in the
second half of this side. -/
theorem apply_zero_lt_apply_one_of_lt_faceY {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (h2 : x 2 = 0) (h : 7 / 30 < faceY x) : x 0 < x 1 := by
  have h0 := idealTriangle_nonneg hx 0
  have h0' := idealTriangle_lt_one hx 0
  have hs := sum_eq_one hx
  rw [faceY_of_apply_two_eq_zero h2] at h
  have hD := one_sub_pow_four_pos h0 h0'
  have e1 : x 0 ^ 2 / (1 - x 0 ^ 4) < 4 / 15 := by linarith
  rw [div_lt_iff₀ hD] at e1
  by_contra hn
  have h3 : 1 / 2 ≤ x 0 := by linarith
  have ht : 1 / 4 ≤ x 0 ^ 2 := by nlinarith
  have e4 : x 0 ^ 4 = (x 0 ^ 2) ^ 2 := by ring
  rw [e4] at e1
  nlinarith [mul_nonneg (sub_nonneg.2 ht) (by positivity : (0 : ℝ) ≤ x 0 ^ 2 + 4)]

/-- The image of the midpoint of the side `0` of the triangle is the point `(1, 7/30)` of the
strip. -/
theorem faceX_splitPoint : faceX splitPoint = 1 := by
  have e0 : splitPoint 0 = 1 / 2 := rfl
  have e2 : splitPoint 2 = 0 := rfl
  rw [faceX, faceSq, e0, e2]
  norm_num

/-- The image of the midpoint of the side `0` of the triangle is the point `(1, 7/30)` of the
strip. -/
theorem faceY_splitPoint : faceY splitPoint = 7 / 30 := by
  have e0 : splitPoint 0 = 1 / 2 := rfl
  have e2 : splitPoint 2 = 0 := rfl
  rw [faceY, faceSq, e0, e2]
  norm_num

end BigonTriangle

namespace NotchedStrip

/-! ### The triangle without the midpoint of a side and the strip without two points -/

/-- The two removed heights `7/30` and `1/2` of the right edge of the strip, for which the strip
without the corresponding points is an ideal square. -/
def squareNotches : TopologicalSpace.Closeds ℝ :=
  ⟨{7 / 30, 1 / 2}, (Set.toFinite _).isClosed⟩

/-- The removed heights are `7/30` and `1/2`. -/
theorem mem_squareNotches_iff (y : ℝ) : y ∈ squareNotches ↔ y = 7 / 30 ∨ y = 1 / 2 :=
  Iff.rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]

/-- **A smooth ideal triangle without the midpoint of a side is the strip without two points.**
Let `e` be the parametrisation of a surface `D` by the face of a smooth ideal triangulation with
one face.  Then `D` without the image of the midpoint of the side `0` is diffeomorphic, by an
orientation-preserving diffeomorphism, to the strip without the points `(1, 7/30)` and
`(1, 1/2)` of its right edge; the diffeomorphism sends the point of `D` with given barycentric
coordinates to the image of these coordinates under `Skein.BigonTriangle.toFace`. -/
theorem exists_diffeomorph_splitDomain {oD : Manifold.Orientation I D}
    {τ : IdealTriangulation D Unit (Fin 3)} (hτ : τ.IsSmooth I oD) (e : idealTriangle ≃ₜ D)
    (he : ∀ x, e x = τ.faceMap () x) :
    ∃ Φ : splitDomain e ≃ₘ^∞⟮I, (𝓡∂ 1).prod 𝓘(ℝ, ℝ)⟯ surface squareNotches,
      (oD.restrictOpens (splitDomain e)).Preserves (orientation squareNotches) Φ ∧
      ∀ u : splitDomain e, ((Φ u : surface squareNotches) : Icc (0 : ℝ) 1 × ℝ) =
        (BigonTriangle.toFace (e.symm (u : D)) : Icc (0 : ℝ) 1 × ℝ) := by
  obtain ⟨χ, χ', h1, h2, hχ, hχ', ho, -, hc, -⟩ :=
    hτ.exists_inverse_pair BigonTriangle.isSmooth_triangulation ()
      (IdealTriangulation.side_unit_injective τ) ()
      (IdealTriangulation.side_unit_injective BigonTriangle.triangulation)
  have hχu : ∀ d : D, χ d = BigonTriangle.toFace (e.symm d) := fun d => by
    have h3 := hc (e.symm d)
    rw [← he, e.apply_symm_apply] at h3
    exact h3
  let m : idealTriangle := ⟨splitPoint, splitPoint_mem_idealTriangle⟩
  have hm : (BigonTriangle.toFace m : Icc (0 : ℝ) 1 × ℝ) =
      (⟨1, right_mem_Icc.2 zero_le_one⟩, 7 / 30) :=
    Prod.ext (Subtype.ext BigonTriangle.faceX_splitPoint) BigonTriangle.faceY_splitPoint
  have F1 : ∀ u : splitDomain e,
      ((χ (u : D) : BigonTriangle.surface) : Icc (0 : ℝ) 1 × ℝ) ∈ surface squareNotches := by
    intro u
    rw [mem_surface_iff]
    intro hx hy
    rcases (mem_squareNotches_iff _).1 hy with hy | hy
    · have e1 : χ (u : D) = BigonTriangle.toFace m :=
        Subtype.ext (hm ▸ Prod.ext (Subtype.ext hx) hy)
      rw [hχu] at e1
      have e2 : e.symm (u : D) = m := BigonTriangle.triangleHomeomorph.injective e1
      exact u.2 (congrArg Subtype.val e2)
    · exact (BigonTriangle.mem_surface_iff _).1 (χ (u : D)).2 hx hy
  have F2 : ∀ z : surface squareNotches, (z : Icc (0 : ℝ) 1 × ℝ) ∈ BigonTriangle.surface :=
    fun z => (BigonTriangle.mem_surface_iff _).2 fun hx hy =>
      (mem_surface_iff _).1 z.2 hx ((mem_squareNotches_iff _).2 (Or.inr hy))
  have F3 : ∀ z : surface squareNotches,
      χ' (BigonTriangle.toSurface (z : Icc (0 : ℝ) 1 × ℝ)) ∈ splitDomain e := by
    intro z
    rw [mem_splitDomain_iff]
    intro hn
    have e1 : e.symm (χ' (BigonTriangle.toSurface (z : Icc (0 : ℝ) 1 × ℝ))) = m :=
      Subtype.ext hn
    have e2 : BigonTriangle.toSurface (z : Icc (0 : ℝ) 1 × ℝ) = BigonTriangle.toFace m := by
      rw [← h2 (BigonTriangle.toSurface (z : Icc (0 : ℝ) 1 × ℝ)), hχu, e1]
    have e3 : (z : Icc (0 : ℝ) 1 × ℝ) = (⟨1, right_mem_Icc.2 zero_le_one⟩, 7 / 30) := by
      rw [← BigonTriangle.coe_toSurface (F2 z), e2, hm]
    have hx : (((z : Icc (0 : ℝ) 1 × ℝ).1 : Icc (0 : ℝ) 1) : ℝ) = 1 := by rw [e3]
    have hy : (z : Icc (0 : ℝ) 1 × ℝ).2 = 7 / 30 := by rw [e3]
    exact (mem_surface_iff _).1 z.2 hx ((mem_squareNotches_iff _).2 (Or.inl hy))
  let j : splitDomain e → surface squareNotches := fun u =>
    toSurface squareNotches ((χ (u : D) : BigonTriangle.surface) : Icc (0 : ℝ) 1 × ℝ)
  let k : surface squareNotches → splitDomain e := fun z =>
    ⟨χ' (BigonTriangle.toSurface (z : Icc (0 : ℝ) 1 × ℝ)), F3 z⟩
  have hj : ∀ u, ((j u : surface squareNotches) : Icc (0 : ℝ) 1 × ℝ) =
      ((χ (u : D) : BigonTriangle.surface) : Icc (0 : ℝ) 1 × ℝ) := fun u => coe_toSurface (F1 u)
  have hkj : ∀ u, k (j u) = u := by
    intro u
    apply Subtype.ext
    show χ' (BigonTriangle.toSurface ((j u : surface squareNotches) : Icc (0 : ℝ) 1 × ℝ)) =
      (u : D)
    have h3 : BigonTriangle.toSurface
        ((χ (u : D) : BigonTriangle.surface) : Icc (0 : ℝ) 1 × ℝ) = χ (u : D) :=
      Subtype.ext (BigonTriangle.coe_toSurface (χ (u : D)).2)
    rw [hj, h3, h1]
  have hjk : ∀ z, j (k z) = z := by
    intro z
    apply Subtype.ext
    rw [hj]
    show ((χ (χ' (BigonTriangle.toSurface (z : Icc (0 : ℝ) 1 × ℝ))) : BigonTriangle.surface) :
      Icc (0 : ℝ) 1 × ℝ) = z
    rw [h2, BigonTriangle.coe_toSurface (F2 z)]
  have hχs : ContMDiff I ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun d : D => ((χ d : BigonTriangle.surface) : Icc (0 : ℝ) 1 × ℝ)) :=
    contMDiff_subtype_val.comp hχ
  have hjs : ContMDiff I ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ j :=
    contMDiff_toSurface_comp (hχs.comp contMDiff_subtype_val) F1
  have hks : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) I ∞ k := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    have h3 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : surface squareNotches =>
          BigonTriangle.toSurface (z : Icc (0 : ℝ) 1 × ℝ)) :=
      contMDiffOn_univ.1 (BigonTriangle.contMDiffOn_toSurface_comp
        contMDiff_subtype_val.contMDiffOn fun z _ => F2 z)
    exact hχ'.comp h3
  refine ⟨⟨⟨j, k, hkj, hjk⟩, hjs, hks⟩, ?_, fun u => ?_⟩
  · refine Manifold.Orientation.preserves_restrictOpens_of_comp
      (j := fun d : D => ((χ d : BigonTriangle.surface) : Icc (0 : ℝ) 1 × ℝ)) hj
      (fun v => (hjs v).mdifferentiableAt (by simp))
      (fun x _ => (hχs x).mdifferentiableAt (by simp)) fun x _ => ?_
    exact Manifold.Orientation.PreservesAt.comp
      (Bigon.orientation.restrictOpens_preserves BigonTriangle.surface (χ x)) (ho x)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hχ x).mdifferentiableAt (by simp))
  · exact (hj u).trans (congrArg Subtype.val (hχu (u : D)))

/-! ### A smooth ideal square and the strip without two points -/

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]
  [IsManifold (𝓡∂ 2) ∞ Q] {o : Manifold.Orientation (𝓡∂ 2) Q} {F E : Type*}
  {lam : IdealTriangulation Q F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **A smooth ideal square is the strip without two points of its right edge.**  Let `lam` be
a smooth ideal triangulation of an oriented surface with exactly two faces, glued along the side
`k₁` of `f₁` and the side `k₂` of `f₂` only.  Then there is an orientation-preserving
diffeomorphism from the surface onto the strip `[0, 1] × ℝ` without the points `(1, 7/30)` and
`(1, 1/2)`, whose inverse sends the left edge of the strip to the edge of the side `k₁ + 1` of
`f₁`, and the three parts `y < 7/30`, `7/30 < y < 1/2` and `1/2 < y` of the right edge to the
edges of the side `k₁ + 2` of `f₁`, of the side `k₂ + 1` of `f₂` and of the side `k₂ + 2` of
`f₂`: the four sides of the square in their counterclockwise order. -/
theorem exists_diffeomorph_of_isSquareTable (h : lam.IsSmooth (𝓡∂ 2) o)
    (hsq : IsSquareTable lam.side f₁ k₁ f₂ k₂) :
    ∃ Φ : Q ≃ₘ^∞⟮𝓡∂ 2, (𝓡∂ 1).prod 𝓘(ℝ, ℝ)⟯ surface squareNotches,
      o.Preserves (orientation squareNotches) Φ ∧
      (∀ z : surface squareNotches, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 →
        Φ.symm z ∈ lam.edgeSet (lam.side f₁ (k₁ + 1))) ∧
      (∀ z : surface squareNotches, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
        (z : Icc (0 : ℝ) 1 × ℝ).2 < 7 / 30 → Φ.symm z ∈ lam.edgeSet (lam.side f₁ (k₁ + 2))) ∧
      (∀ z : surface squareNotches, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
        7 / 30 < (z : Icc (0 : ℝ) 1 × ℝ).2 → (z : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2 →
        Φ.symm z ∈ lam.edgeSet (lam.side f₂ (k₂ + 1))) ∧
      ∀ z : surface squareNotches, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
        1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2 → Φ.symm z ∈ lam.edgeSet (lam.side f₂ (k₂ + 2)) := by
  let τ := Surface.ModelTriangle.triangulation.{0}
  let e : idealTriangle ≃ₜ Surface.ModelTriangle.{0} :=
    (IdealTriangulation.isHomeomorph_faceMap_unit τ).homeomorph (τ.faceMap ())
  obtain ⟨hdim, hpos⟩ := Surface.ModelTriangle.isSmooth_triangulation.{0}
  obtain ⟨Φ₁, hΦ₁, hside⟩ := h.exists_diffeomorph_splitDomain hsq e (hdim := hdim) (hpos ())
  obtain ⟨Φ₂, hΦ₂, hcoord⟩ :=
    exists_diffeomorph_splitDomain Surface.ModelTriangle.isSmooth_triangulation.{0} e
      fun _ => rfl
  have hedge : ∀ (a : E) (u : splitDomain e), u ∈ (splitTriangulation e hsq).edgeSet a →
      Φ₁.symm u ∈ lam.edgeSet a := by
    rintro a u ⟨f, k, x, hfa, hx, rfl⟩
    refine ⟨f, k, x, hfa, hx, ?_⟩
    rw [← hside f (k + 2) x hx, Φ₁.symm_apply_apply]
  have hw : ∀ z : surface squareNotches,
      (BigonTriangle.toFace (e.symm ((Φ₂.symm z : splitDomain e) : Surface.ModelTriangle.{0})) :
        Icc (0 : ℝ) 1 × ℝ) = z := fun z => by
    rw [← hcoord, Φ₂.apply_symm_apply]
  have hX : ∀ z : surface squareNotches,
      BigonTriangle.faceX
        (e.symm ((Φ₂.symm z : splitDomain e) : Surface.ModelTriangle.{0}) : Fin 3 → ℝ) =
        ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := fun z =>
    congrArg (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) (hw z)
  have hY : ∀ z : surface squareNotches,
      BigonTriangle.faceY
        (e.symm ((Φ₂.symm z : splitDomain e) : Surface.ModelTriangle.{0}) : Fin 3 → ℝ) =
        (z : Icc (0 : ℝ) 1 × ℝ).2 := fun z =>
    congrArg (fun p : Icc (0 : ℝ) 1 × ℝ => p.2) (hw z)
  have hmem : ∀ z : surface squareNotches,
      (e.symm ((Φ₂.symm z : splitDomain e) : Surface.ModelTriangle.{0}) : Fin 3 → ℝ) ∈
        idealTriangle := fun z => (e.symm _).2
  refine ⟨Φ₁.trans Φ₂, hΦ₁.diffeomorph_trans hΦ₂, fun z hz => ?_, fun z hz hy => ?_,
    fun z hz hy hy' => ?_, fun z hz hy => ?_⟩
  · refine hedge _ _ (mem_edgeSet_splitTriangulation_left_add_one e hsq ?_)
    exact BigonTriangle.apply_one_eq_zero_of_faceX_eq_zero (hmem z) ((hX z).trans hz)
  · have h2 := BigonTriangle.apply_two_eq_zero_of_faceY_lt (hmem z) ((hX z).trans hz)
      (lt_of_eq_of_lt (hY z) (by linarith))
    refine hedge _ _ (mem_edgeSet_splitTriangulation_left_add_two e hsq h2 ?_)
    exact BigonTriangle.apply_one_lt_apply_zero_of_faceY_lt (hmem z) h2 (lt_of_eq_of_lt (hY z) hy)
  · have h2 := BigonTriangle.apply_two_eq_zero_of_faceY_lt (hmem z) ((hX z).trans hz)
      (lt_of_eq_of_lt (hY z) hy')
    refine hedge _ _ (mem_edgeSet_splitTriangulation_right_add_one e hsq h2 ?_)
    exact BigonTriangle.apply_zero_lt_apply_one_of_lt_faceY (hmem z) h2
      (lt_of_lt_of_eq hy (hY z).symm)
  · refine hedge _ _ (mem_edgeSet_splitTriangulation_right_add_two e hsq ?_)
    exact BigonTriangle.apply_zero_eq_zero_of_lt_faceY (hmem z) ((hX z).trans hz)
      (lt_of_lt_of_eq hy (hY z).symm)

/-- **A smooth ideal square and the strip without two points, as marked surfaces.**  Let `lam`
be a smooth ideal triangulation of an oriented surface with exactly two faces `f₁ ≠ f₂`, whose
only two sides on one edge are the side `k₁` of `f₁` and the side `k₂` of `f₂`.  Then there are
two maps between the surface and the strip without the points `(1, 7/30)` and `(1, 1/2)`,
inverse to each other, which are embeddings of marked surfaces for the boundaries; the map from
the strip sends the left edge to the edge of the side `k₁ + 1` of `f₁` and the three parts
`y < 7/30`, `7/30 < y < 1/2` and `1/2 < y` of the right edge to the edges of the side `k₁ + 2`
of `f₁`, of the side `k₂ + 1` of `f₂` and of the side `k₂ + 2` of `f₂`. -/
theorem exists_markedEmbedding_pair_of_square (h : lam.IsSmooth (𝓡∂ 2) o) (hne : f₁ ≠ f₂)
    (hF : ∀ f, f = f₁ ∨ f = f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hb : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 →
      p = q ∨ (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) :
    ∃ (j : Q → surface squareNotches) (k : surface squareNotches → Q),
      (∀ x, k (j x) = x) ∧ (∀ z, j (k z) = z) ∧
      IsMarkedEmbedding o (orientation squareNotches) ((𝓡∂ 2).boundary Q)
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface squareNotches)) j ∧
      IsMarkedEmbedding (orientation squareNotches) o
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface squareNotches)) ((𝓡∂ 2).boundary Q) k ∧
      (∀ z : surface squareNotches, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 →
        k z ∈ lam.edgeSet (lam.side f₁ (k₁ + 1))) ∧
      (∀ z : surface squareNotches, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
        (z : Icc (0 : ℝ) 1 × ℝ).2 < 7 / 30 → k z ∈ lam.edgeSet (lam.side f₁ (k₁ + 2))) ∧
      (∀ z : surface squareNotches, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
        7 / 30 < (z : Icc (0 : ℝ) 1 × ℝ).2 → (z : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2 →
        k z ∈ lam.edgeSet (lam.side f₂ (k₂ + 1))) ∧
      ∀ z : surface squareNotches, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
        1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2 → k z ∈ lam.edgeSet (lam.side f₂ (k₂ + 2)) := by
  obtain ⟨Φ, hΦ, ha, hb', hc, hd'⟩ :=
    exists_diffeomorph_of_isSquareTable h ⟨hne, hF, hd, hb, lam.side_surjective⟩
  exact ⟨Φ, Φ.symm, Φ.symm_apply_apply, Φ.apply_symm_apply,
    .of_inverse Φ.symm_apply_apply Φ.apply_symm_apply Φ.contMDiff Φ.symm.contMDiff hΦ
      hΦ.diffeomorph_symm,
    .of_inverse Φ.apply_symm_apply Φ.symm_apply_apply Φ.symm.contMDiff Φ.contMDiff
      hΦ.diffeomorph_symm hΦ, ha, hb', hc, hd'⟩

end NotchedStrip

end Skein
