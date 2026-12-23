/-
The straight diagonal exchange of a glued space of ideal triangles is smooth.
-/
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Surface.IdealTriangulation.Smooth

/-!
# The diagonal exchange of the glued space is smooth

Let `side : F → Fin 3 → E` be a labelling in which no edge is a side three times, and let two
different triangles `f₁`, `f₂` be glued along the side `k₁` of `f₁` and the side `k₂` of `f₂`.
The glued space `Surface.IdealRealization side` is a smooth oriented surface, and in its chart
around the common edge the two triangles form a parallelogram: the chart continues the adapted
coordinates of one triangle across the edge by the half-turn about the middle of the edge.  The
two triangles of the straight diagonal exchange
(`Surface.IdealTriangulation.diagonalExchange`) are therefore laid affinely on this
parallelogram, although each of them is cut by the old diagonal into two halves which lie in the
two old triangles; and near the four outer sides of the square an exchanged triangle is an
affine image of an old one.  So the exchanged triangulation of the glued space is smooth, for
the orientation given by the charts.

## Main results

* `Surface.IdealRealization.exists_isPosAffine_of_eventually_mk`,
  `Surface.IdealRealization.contMDiffWithinAt_of_isPosAffine`,
  `Surface.IdealRealization.exists_basis_mfderivWithin_of_isPosAffine`: a map from the plane
  to the glued space which is locally affine with positive determinant in the coordinates
  adapted to a side of a triangle is smooth, immersed and positively oriented.
* `Surface.DiagonalExchange.exists_isPosAffine_planeFace`: near every point of the plane
  triangle, an exchanged face read in a suitable chart is affine with positive determinant.
* `Surface.IdealTriangulation.isSmooth_diagonalExchange_ofSide`: the straight diagonal exchange
  of the tautological triangulation of a glued space is smooth.
-/

open Topology Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A map into the glued space which, near a point `p₀` of a set `s` and within `s`, takes its
values in one triangle `g`, at points whose coordinates adapted to a side `l` are an affine
function of positive determinant of the variable, is near `p₀`, read in a suitable chart of the
atlas, an affine map with linear part of positive determinant. -/
theorem exists_isPosAffine_of_eventually_mk (hs : SideLeTwo side)
    {G : EuclideanSpace ℝ (Fin 2) → IdealRealization side} {s : Set (EuclideanSpace ℝ (Fin 2))}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ s) (g : F) (l : Fin 3)
    {Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hΨ : IsPosAffine Ψ)
    (hG : ∀ᶠ p in 𝓝[s] p₀, ∃ y : idealTriangle,
      G p = mk side g y ∧ sideCoord l (y : Fin 3 → ℝ) = Ψ p) :
    ∃ c ∈ atlasSet hs, G p₀ ∈ c.source ∧ ∃ Φ, IsPosAffine Φ ∧
      ∀ᶠ p in 𝓝[s] p₀, (c (G p)).1 = Φ p := by
  obtain ⟨y₀, hy₀, hl₀⟩ := hG.self_of_nhdsWithin hp₀
  have hcont : ∀ i : Fin 3, Continuous fun p => sidePoint l (Ψ p) i := fun i =>
    (continuous_apply i).comp ((continuous_sidePoint l).comp (hΨ.contDiff 0).continuous)
  have hpt : ∀ {p : EuclideanSpace ℝ (Fin 2)} {y : idealTriangle},
      sideCoord l (y : Fin 3 → ℝ) = Ψ p → sidePoint l (Ψ p) = (y : Fin 3 → ℝ) := by
    intro p y h
    rw [← h, sidePoint_sideCoord l (idealTriangle_sum y.2 l)]
  by_cases hpos : ∀ i, 0 < (y₀ : Fin 3 → ℝ) i
  · refine ⟨faceChart hs g, Or.inl ⟨g, rfl⟩, ?_,
      fun p => sideCoord 0 (sidePoint l (Ψ p)), (isPosAffine_sideCoord_sidePoint 0 l).comp hΨ, ?_⟩
    · rw [hy₀]
      exact ⟨y₀, rfl, hpos⟩
    · have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < sidePoint l (Ψ p) i} := by
        have : {p : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < sidePoint l (Ψ p) i}
            = ⋂ i : Fin 3, {p | 0 < sidePoint l (Ψ p) i} := by
          ext p
          simp
        rw [this]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hcont i)
      have hmem : p₀ ∈ {p : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < sidePoint l (Ψ p) i} := by
        intro i
        rw [hpt hl₀]
        exact hpos i
      filter_upwards [hG, eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hmem)]
        with p hp hp'
      obtain ⟨y, hy, hl⟩ := hp
      have hpos' : ∀ i, 0 < (y : Fin 3 → ℝ) i := by
        intro i
        rw [← hpt hl]
        exact hp' i
      rw [hy, faceChart_coe hs g hpos', hpt hl]
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have hi0 : (y₀ : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg y₀.2 i)
    obtain ⟨j, hj⟩ := exists_side_of_eq_zero hi0
    have hnear : NearSide (y₀ : Fin 3 → ℝ) j := nearSide_of_side y₀.2 hj
    refine ⟨edgeChart hs g j, Or.inr ⟨g, j, rfl⟩, ?_,
      fun p => sideCoord j (sidePoint l (Ψ p)) + edgeShift side g j,
      ((isPosAffine_sideCoord_sidePoint j l).comp hΨ).add_const _, ?_⟩
    · rw [hy₀]
      exact ⟨g, y₀, j, rfl, hnear, rfl⟩
    · have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | NearSide (sidePoint l (Ψ p)) j} :=
        (isOpen_lt (hcont _) (hcont _)).inter (isOpen_lt (hcont _) (hcont _))
      have hmem : p₀ ∈ {p : EuclideanSpace ℝ (Fin 2) | NearSide (sidePoint l (Ψ p)) j} := by
        change NearSide (sidePoint l (Ψ p₀)) j
        rw [hpt hl₀]
        exact hnear
      filter_upwards [hG, eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hmem)]
        with p hp hp'
      obtain ⟨y, hy, hl⟩ := hp
      have hnear' : NearSide (y : Fin 3 → ℝ) j := by
        rw [← hpt hl]
        exact hp'
      rw [hy, edgeChart_coe hs g j ⟨g, y, j, rfl, hnear', rfl⟩, edgeChartMap_mk,
        edgeChartFun_self hnear', hpt hl]

/-- A map into the glued space which is, near a point and read in a chart of the atlas, an affine
map with linear part of positive determinant is so in the preferred chart at the image of the
point. -/
theorem exists_isPosAffine_chartAt [hs : Fact (SideLeTwo side)]
    {G : EuclideanSpace ℝ (Fin 2) → IdealRealization side} {s : Set (EuclideanSpace ℝ (Fin 2))}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousWithinAt G s p₀)
    (h : ∃ c ∈ atlasSet hs.out, G p₀ ∈ c.source ∧ ∃ Φ, IsPosAffine Φ ∧
      ∀ᶠ p in 𝓝[s] p₀, (c (G p)).1 = Φ p) :
    ∃ Φ, IsPosAffine Φ ∧
      ∀ᶠ p in 𝓝[s] p₀, (chartAt (EuclideanHalfSpace 2) (G p₀) (G p)).1 = Φ p := by
  obtain ⟨c, hc, hz, Φ, hΦ, hev⟩ := h
  obtain ⟨φ, hφ, hev'⟩ := exists_isPosAffine_chart hs.out hc (chartAt_mem_atlasSet _) hz
    (mem_chart_source _ _)
  refine ⟨fun p => φ (Φ p), hφ.comp hΦ, ?_⟩
  filter_upwards [hcont.eventually hev', hev] with p h1 h2
  rw [h1, h2]

/-- A map from the plane to the glued space which is, near a point of a set and within that set,
an affine map with linear part of positive determinant in the preferred chart at the image of
the point, is smooth within the set at that point. -/
theorem contMDiffWithinAt_of_isPosAffine [Fact (SideLeTwo side)]
    {G : EuclideanSpace ℝ (Fin 2) → IdealRealization side} {s : Set (EuclideanSpace ℝ (Fin 2))}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ s) (hcont : ContinuousWithinAt G s p₀)
    (h : ∃ Φ, IsPosAffine Φ ∧
      ∀ᶠ p in 𝓝[s] p₀, (chartAt (EuclideanHalfSpace 2) (G p₀) (G p)).1 = Φ p) :
    ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ G s p₀ := by
  obtain ⟨Φ, hΦ, hev⟩ := h
  rw [contMDiffWithinAt_iff_target]
  refine ⟨hcont, ?_⟩
  rw [contMDiffWithinAt_iff_contDiffWithinAt]
  exact (hΦ.contDiff ∞).contDiffWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp₀)

/-- The differential of a map from the plane to the glued space which is, near a point of a set
with unique derivatives and within that set, an affine map with linear part of positive
determinant in the preferred chart at the image of the point, sends the standard basis of the
plane to a basis of the tangent space which defines the standard orientation of the plane. -/
theorem exists_basis_mfderivWithin_of_isPosAffine [Fact (SideLeTwo side)]
    {G : EuclideanSpace ℝ (Fin 2) → IdealRealization side} {s : Set (EuclideanSpace ℝ (Fin 2))}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ s) (hs : UniqueDiffWithinAt ℝ s p₀)
    (hcont : ContinuousWithinAt G s p₀)
    (h : ∃ Φ, IsPosAffine Φ ∧
      ∀ᶠ p in 𝓝[s] p₀, (chartAt (EuclideanHalfSpace 2) (G p₀) (G p)).1 = Φ p) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (G p₀)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G s p₀
        (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
        = planeOrientation := by
  obtain ⟨Φ, hΦ, hev⟩ := h
  obtain ⟨L, hL, hd⟩ := hΦ.hasFDerivAt
  have hmf : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G s p₀ L := by
    refine ⟨hcont, ?_⟩
    simp only [writtenInExtChartAt, mfld_simps]
    exact (hd p₀).hasFDerivWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp₀)
  have hmd := hmf.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs)
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.equivOfDetNeZero
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL.ne'
  let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map A
  have h1 : ∀ i, b i = L (EuclideanSpace.single i 1) := by
    intro i
    rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  have hb : b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      = ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).map A := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp [b]
  have h2 : (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
      = planeOrientation := by
    rw [hb, Module.Basis.orientation_map]
    exact (_root_.Orientation.map_eq_iff_det_pos planeOrientation A (by simp)).2 hL
  exact ⟨b, fun i => (h1 i).trans (DFunLike.congr_fun hmd.symm _), h2⟩

end IdealRealization

namespace DiagonalExchange

/-! ### The two halves in adapted coordinates

In the coordinates `Surface.sideCoord` adapted to the old diagonal on the side of the exchanged
triangle and to the side `l` of the old triangle, the two halves `pieceA` and `pieceB` of an
exchanged triangle are the affine maps `coordA` and `coordB`, of determinant one; the half-turn
`Surface.edgeFlip`, by which the chart around the old diagonal is continued from one old triangle
to the other, exchanges them. -/

/-- The first half `pieceA` of an exchanged triangle, read in the coordinates adapted to the
sides: `(u₀, u₁) ↦ (u₀ - 2 u₁ - 1, u₀ - u₁ - 1)`. -/
def coordA (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[u 0 - 2 * u 1 - 1, u 0 - u 1 - 1]

/-- The second half `pieceB` of an exchanged triangle, read in the coordinates adapted to the
sides: `(u₀, u₁) ↦ (1 - u₀ + 2 u₁, - u₀ + u₁)`. -/
def coordB (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 - u 0 + 2 * u 1, -u 0 + u 1]

/-- The first half in adapted coordinates is affine with linear part of determinant one. -/
theorem isPosAffine_coordA : IsPosAffine coordA := by
  refine ⟨!![1, -2; 1, -1], !₂[-1, -1], by simp [Matrix.det_fin_two_of], fun u => ?_⟩
  ext i
  fin_cases i
  · simp [coordA, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    ring
  · simp [coordA, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    ring

/-- The second half in adapted coordinates is affine with linear part of determinant one. -/
theorem isPosAffine_coordB : IsPosAffine coordB := by
  refine ⟨!![-1, 2; -1, 1], !₂[1, 0], by simp [Matrix.det_fin_two_of], fun u => ?_⟩
  ext i
  fin_cases i
  · simp [coordB, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    ring
  · simp [coordB, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- The half-turn about the middle of the old diagonal carries the second half to the first:
in the chart around the old diagonal the two halves of an exchanged triangle are one affine
map. -/
theorem edgeFlip_coordB (u : EuclideanSpace ℝ (Fin 2)) : edgeFlip (coordB u) = coordA u := by
  ext i
  fin_cases i
  · simp [coordA, coordB]
    ring
  · simp [coordA, coordB]
    ring

/-- The adapted coordinates of the first half of a point with `a ≤ b`. -/
theorem sideCoord_pieceA (k l : Fin 3) {x : idealTriangle}
    (h : (x : Fin 3 → ℝ) k ≤ (x : Fin 3 → ℝ) (k + 1)) :
    sideCoord l (pieceA k l x : Fin 3 → ℝ) = coordA (sideCoord k (x : Fin 3 → ℝ)) := by
  obtain ⟨-, a2, a3⟩ := pieceA_coords k l h
  have hs := idealTriangle_sum x.2 k
  ext i
  fin_cases i
  · simp [coordA, a3]
    linarith
  · simp [coordA, a2]
    linarith

/-- The adapted coordinates of the second half of a point with `b ≤ a`. -/
theorem sideCoord_pieceB (k l : Fin 3) {x : idealTriangle}
    (h : (x : Fin 3 → ℝ) (k + 1) ≤ (x : Fin 3 → ℝ) k) :
    sideCoord l (pieceB k l x : Fin 3 → ℝ) = coordB (sideCoord k (x : Fin 3 → ℝ)) := by
  obtain ⟨-, b2, b3⟩ := pieceB_coords k l h
  have hs := idealTriangle_sum x.2 k
  ext i
  fin_cases i
  · simp [coordB, b3]
    linarith
  · simp [coordB, b2]

/-! ### The exchanged faces read in the plane -/

variable {F E : Type*} [DecidableEq F] {side : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

omit [DecidableEq F] in
/-- The two points of the two old triangles which represent a point of the median of an exchanged
triangle are the same point of the glued space. -/
theorem mk_pieceA_eq_mk_pieceB (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) k₁ = (x : Fin 3 → ℝ) (k₁ + 1)) :
    IdealRealization.mk side f₁ (pieceA k₁ k₁ x) =
      IdealRealization.mk side f₂ (pieceB k₁ k₂ x) := by
  obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₁ (le_of_eq hx)
  obtain ⟨b1, b2, b3⟩ := pieceB_coords k₁ k₂ (le_of_eq hx.symm)
  exact mk_diag_eq hf hd (by rw [a3, hx, sub_self]) (by rw [b3, hx, sub_self])
    (by rw [b1, a2, hx]) (by rw [b2, a1, hx])

/-- The positions of the exchanged triangles do not depend on which of the two triangles of the
square is called the first. -/
theorem face_symm (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (f : F) (x : idealTriangle) :
    face side f₂ k₂ f₁ k₁ f x = face side f₁ k₁ f₂ k₂ f x := by
  by_cases h₁ : f = f₁
  · subst h₁
    rw [face_snd hf.symm, face_fst]
    by_cases hle : (x : Fin 3 → ℝ) k₁ ≤ (x : Fin 3 → ℝ) (k₁ + 1)
    · rw [if_pos hle]
      by_cases hle' : (x : Fin 3 → ℝ) (k₁ + 1) ≤ (x : Fin 3 → ℝ) k₁
      · rw [if_pos hle']
        exact (mk_pieceA_eq_mk_pieceB hf hd (le_antisymm hle hle')).symm
      · rw [if_neg hle']
    · rw [if_neg hle, if_pos (le_of_not_ge hle)]
  · by_cases h₂ : f = f₂
    · subst h₂
      rw [face_fst, face_snd hf]
      by_cases hle : (x : Fin 3 → ℝ) k₂ ≤ (x : Fin 3 → ℝ) (k₂ + 1)
      · rw [if_pos hle]
        by_cases hle' : (x : Fin 3 → ℝ) (k₂ + 1) ≤ (x : Fin 3 → ℝ) k₂
        · rw [if_pos hle']
          exact mk_pieceA_eq_mk_pieceB hf.symm hd.symm (le_antisymm hle hle')
        · rw [if_neg hle']
      · rw [if_neg hle, if_pos (le_of_not_ge hle)]
    · rw [face_of_ne h₂ h₁, face_of_ne h₁ h₂]

open Classical in
/-- The face `f` of the exchanged triangles in the glued space of `side`, read in the plane
through `Surface.planeToTriangle`; the centre of the triangle `f` at the points of the plane
outside the plane triangle. -/
def planeFace (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) (f : F)
    (p : EuclideanSpace ℝ (Fin 2)) : IdealRealization side :=
  if hp : planeToTriangle p ∈ idealTriangle then face side f₁ k₁ f₂ k₂ f ⟨planeToTriangle p, hp⟩
  else IdealRealization.mk side f IdealRealization.centre

/-- The exchanged face read in the plane, at a point of the plane triangle minus its vertices. -/
theorem planeFace_of_mem (f : F) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    planeFace side f₁ k₁ f₂ k₂ f p = face side f₁ k₁ f₂ k₂ f ⟨planeToTriangle p, hp⟩ := by
  unfold planeFace
  rw [dif_pos hp]

/-- The exchanged faces read in the plane do not depend on which of the two triangles of the
square is called the first. -/
theorem planeFace_symm (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (f : F) :
    planeFace side f₂ k₂ f₁ k₁ f = planeFace side f₁ k₁ f₂ k₂ f := by
  funext p
  by_cases hp : planeToTriangle p ∈ idealTriangle
  · rw [planeFace_of_mem f hp, planeFace_of_mem f hp, face_symm hf hd]
  · unfold planeFace
    rw [dif_neg hp, dif_neg hp]

/-- The exchanged face read in the plane is continuous on the plane triangle minus its
vertices. -/
theorem continuousOn_planeFace (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (f : F) :
    ContinuousOn (planeFace side f₁ k₁ f₂ k₂ f) (planeToTriangle ⁻¹' idealTriangle) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (planeToTriangle ⁻¹' idealTriangle).domRestrict (planeFace side f₁ k₁ f₂ k₂ f) =
      fun p => face side f₁ k₁ f₂ k₂ f ⟨planeToTriangle p.1, p.2⟩ := by
    funext p
    exact planeFace_of_mem f p.2
  rw [this]
  exact (continuous_face hf hd f).comp
    ((continuous_planeToTriangle.comp continuous_subtype_val).subtype_mk _)

/-- Near every point of the plane triangle, the first exchanged face read in a suitable chart of
the atlas is an affine map with linear part of positive determinant: in the chart around the old
diagonal at the points of the median, where the two old faces form a parallelogram, and in a
chart of one of the two old faces elsewhere. -/
theorem exists_isPosAffine_planeFace_fst (hs : SideLeTwo side) (hf : f₁ ≠ f₂)
    (hd : side f₁ k₁ = side f₂ k₂) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : planeToTriangle p₀ ∈ idealTriangle) :
    ∃ c ∈ IdealRealization.atlasSet hs, planeFace side f₁ k₁ f₂ k₂ f₁ p₀ ∈ c.source ∧
      ∃ Φ, IsPosAffine Φ ∧ ∀ᶠ p in 𝓝[planeToTriangle ⁻¹' idealTriangle] p₀,
        (c (planeFace side f₁ k₁ f₂ k₂ f₁ p)).1 = Φ p := by
  have hc : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 2) => planeToTriangle p i :=
    fun i => (continuous_apply i).comp continuous_planeToTriangle
  rcases lt_trichotomy (planeToTriangle p₀ k₁) (planeToTriangle p₀ (k₁ + 1)) with hlt | heq | hgt
  · -- the image lies in the old first face
    refine IdealRealization.exists_isPosAffine_of_eventually_mk hs hp₀ f₁ k₁
      (isPosAffine_coordA.comp (isPosAffine_sideCoord_planeToTriangle' k₁)) ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt (hc k₁) (hc (k₁ + 1))).mem_nhds hlt), self_mem_nhdsWithin] with p hp hpD
    have hle : ((⟨planeToTriangle p, hpD⟩ : idealTriangle) : Fin 3 → ℝ) k₁ ≤
        ((⟨planeToTriangle p, hpD⟩ : idealTriangle) : Fin 3 → ℝ) (k₁ + 1) := le_of_lt hp
    refine ⟨pieceA k₁ k₁ ⟨planeToTriangle p, hpD⟩, ?_, sideCoord_pieceA k₁ k₁ hle⟩
    rw [planeFace_of_mem f₁ hpD, face_fst, if_pos hle]
  · -- the image lies on the old diagonal
    have hs₀ := idealTriangle_sum hp₀ k₁
    have hc1 := idealTriangle_lt_one hp₀ (k₁ + 2)
    have ha₀ : 0 < planeToTriangle p₀ k₁ := by linarith
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) |
        planeToTriangle p (k₁ + 1) - planeToTriangle p k₁ < planeToTriangle p k₁ ∧
        planeToTriangle p k₁ - planeToTriangle p (k₁ + 1) < planeToTriangle p (k₁ + 1)} :=
      (isOpen_lt ((hc _).sub (hc _)) (hc _)).inter (isOpen_lt ((hc _).sub (hc _)) (hc _))
    have hmem : p₀ ∈ {p : EuclideanSpace ℝ (Fin 2) |
        planeToTriangle p (k₁ + 1) - planeToTriangle p k₁ < planeToTriangle p k₁ ∧
        planeToTriangle p k₁ - planeToTriangle p (k₁ + 1) < planeToTriangle p (k₁ + 1)} := by
      constructor <;> linarith
    refine ⟨IdealRealization.edgeChart hs f₁ k₁, Or.inr ⟨f₁, k₁, rfl⟩, ?_,
      fun p => coordA (sideCoord k₁ (planeToTriangle p)) + IdealRealization.edgeShift side f₁ k₁,
      (isPosAffine_coordA.comp (isPosAffine_sideCoord_planeToTriangle' k₁)).add_const _, ?_⟩
    · have hle : ((⟨planeToTriangle p₀, hp₀⟩ : idealTriangle) : Fin 3 → ℝ) k₁ ≤
          ((⟨planeToTriangle p₀, hp₀⟩ : idealTriangle) : Fin 3 → ℝ) (k₁ + 1) := le_of_eq heq
      obtain ⟨-, -, a3⟩ := pieceA_coords k₁ k₁ hle
      rw [planeFace_of_mem f₁ hp₀, face_fst, if_pos hle]
      exact ⟨f₁, _, k₁, rfl, nearSide_of_side (pieceA k₁ k₁ _).2
        (by rw [a3]; exact sub_eq_zero.2 heq.symm), rfl⟩
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hmem),
        self_mem_nhdsWithin] with p hp hpD
      obtain ⟨h1, h2⟩ := hp
      have hc0 := idealTriangle_nonneg hpD (k₁ + 2)
      rw [planeFace_of_mem f₁ hpD, face_fst]
      by_cases hle : ((⟨planeToTriangle p, hpD⟩ : idealTriangle) : Fin 3 → ℝ) k₁ ≤
          ((⟨planeToTriangle p, hpD⟩ : idealTriangle) : Fin 3 → ℝ) (k₁ + 1)
      · obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₁ hle
        have hnear : NearSide (pieceA k₁ k₁ ⟨planeToTriangle p, hpD⟩ : Fin 3 → ℝ) k₁ :=
          ⟨by rw [a3, a1]; linarith, by rw [a3, a2]; exact h1⟩
        rw [if_pos hle, IdealRealization.edgeChart_coe hs f₁ k₁ ⟨f₁, _, k₁, rfl, hnear, rfl⟩,
          IdealRealization.edgeChartMap_mk, IdealRealization.edgeChartFun_self hnear,
          sideCoord_pieceA k₁ k₁ hle]
      · have hle' := le_of_not_ge hle
        obtain ⟨b1, b2, b3⟩ := pieceB_coords k₁ k₂ hle'
        have hnear : NearSide (pieceB k₁ k₂ ⟨planeToTriangle p, hpD⟩ : Fin 3 → ℝ) k₂ :=
          ⟨by rw [b3, b1]; exact h2, by rw [b3, b2]; linarith⟩
        have hne : ((f₂, k₂) : F × Fin 3) ≠ (f₁, k₁) := fun h => hf (congrArg Prod.fst h).symm
        rw [if_neg hle,
          IdealRealization.edgeChart_coe hs f₁ k₁ ⟨f₂, _, k₂, rfl, hnear, hd.symm⟩,
          IdealRealization.edgeChartMap_mk,
          IdealRealization.edgeChartFun_of_nearSide hnear hd.symm, if_neg hne,
          sideCoord_pieceB k₁ k₂ hle', edgeFlip_coordB]
  · -- the image lies in the old second face
    refine IdealRealization.exists_isPosAffine_of_eventually_mk hs hp₀ f₂ k₂
      (isPosAffine_coordB.comp (isPosAffine_sideCoord_planeToTriangle' k₁)) ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt (hc (k₁ + 1)) (hc k₁)).mem_nhds hgt), self_mem_nhdsWithin] with p hp hpD
    have hle : ((⟨planeToTriangle p, hpD⟩ : idealTriangle) : Fin 3 → ℝ) (k₁ + 1) ≤
        ((⟨planeToTriangle p, hpD⟩ : idealTriangle) : Fin 3 → ℝ) k₁ := le_of_lt hp
    have hnle : ¬ ((⟨planeToTriangle p, hpD⟩ : idealTriangle) : Fin 3 → ℝ) k₁ ≤
        ((⟨planeToTriangle p, hpD⟩ : idealTriangle) : Fin 3 → ℝ) (k₁ + 1) := not_le.2 hp
    refine ⟨pieceB k₁ k₂ ⟨planeToTriangle p, hpD⟩, ?_, sideCoord_pieceB k₁ k₂ hle⟩
    rw [planeFace_of_mem f₁ hpD, face_fst, if_neg hnle]

/-- Near every point of the plane triangle, an exchanged face read in a suitable chart of the
atlas is an affine map with linear part of positive determinant. -/
theorem exists_isPosAffine_planeFace (hs : SideLeTwo side) (hf : f₁ ≠ f₂)
    (hd : side f₁ k₁ = side f₂ k₂) (f : F) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : planeToTriangle p₀ ∈ idealTriangle) :
    ∃ c ∈ IdealRealization.atlasSet hs, planeFace side f₁ k₁ f₂ k₂ f p₀ ∈ c.source ∧
      ∃ Φ, IsPosAffine Φ ∧ ∀ᶠ p in 𝓝[planeToTriangle ⁻¹' idealTriangle] p₀,
        (c (planeFace side f₁ k₁ f₂ k₂ f p)).1 = Φ p := by
  by_cases h₁ : f = f₁
  · subst h₁
    exact exists_isPosAffine_planeFace_fst hs hf hd hp₀
  · by_cases h₂ : f = f₂
    · subst h₂
      rw [← planeFace_symm hf hd]
      exact exists_isPosAffine_planeFace_fst hs hf.symm hd.symm hp₀
    · refine IdealRealization.exists_isPosAffine_of_eventually_mk hs hp₀ f 0
        isPosAffine_sideCoord_planeToTriangle ?_
      filter_upwards [self_mem_nhdsWithin] with p hpD
      exact ⟨⟨planeToTriangle p, hpD⟩, by rw [planeFace_of_mem f hpD, face_of_ne h₁ h₂], rfl⟩

end DiagonalExchange

namespace IdealTriangulation

variable {F E : Type*} [Finite F] [DecidableEq F] {side : F → Fin 3 → E} {f₁ f₂ : F}
  {k₁ k₂ : Fin 3}

/-- **The straight diagonal exchange of a glued space of ideal triangles is smooth.**  For a
labelling in which no edge is a side three times and two different triangles glued along an
edge, the diagonal exchange of the triangulation of the glued space by its own triangles, with
the new diagonal made of the two medians, is a smooth triangulation for the orientation given
by the charts: the two old triangles form a parallelogram in the chart around the old diagonal,
on which the two new triangles are laid affinely. -/
theorem isSmooth_diagonalExchange_ofSide (hsurj : ∀ e : E, ∃ f k, side f k = e)
    [hs : Fact (SideLeTwo side)] (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) :
    ((ofSide side hsurj hs.out).diagonalExchange hf hd).IsSmooth (𝓡∂ 2)
      (IdealRealization.orientation (side := side)) := by
  refine ⟨finrank_euclideanSpace_fin, fun f =>
    ⟨DiagonalExchange.planeFace side f₁ k₁ f₂ k₂ f,
      fun p hp => DiagonalExchange.planeFace_of_mem f hp, fun p₀ hp₀ => ?_, fun p₀ hp₀ => ?_⟩⟩
  · exact IdealRealization.contMDiffWithinAt_of_isPosAffine hp₀
      (DiagonalExchange.continuousOn_planeFace hf hd f p₀ hp₀)
      (IdealRealization.exists_isPosAffine_chartAt
        (DiagonalExchange.continuousOn_planeFace hf hd f p₀ hp₀)
        (DiagonalExchange.exists_isPosAffine_planeFace hs.out hf hd f hp₀))
  · exact IdealRealization.exists_basis_mfderivWithin_of_isPosAffine hp₀
      (uniqueDiffOn_planeTriangle p₀ hp₀)
      (DiagonalExchange.continuousOn_planeFace hf hd f p₀ hp₀)
      (IdealRealization.exists_isPosAffine_chartAt
        (DiagonalExchange.continuousOn_planeFace hf hd f p₀ hp₀)
        (DiagonalExchange.exists_isPosAffine_planeFace hs.out hf hd f hp₀))

end IdealTriangulation

end Surface
