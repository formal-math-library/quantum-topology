/-
Tests for normal and almost normal surfaces in glued tetrahedra.
-/
import Canon.NormalSurface.Gluing
import Canon.Lemmas.NormalSurface.GluingPieces
import Canon.Lemmas.NormalSurface.Gluing.CoordinateVectors
import Canon.Lemmas.NormalSurface.Gluing.LinkCoordinates
import Canon.Lemmas.NormalSurface.Gluing.PieceSurfaces
import Canon.Lemmas.NormalSurface.Gluing.SphereCriterion
import Canon.Lemmas.NormalSurface.Gluing.SphereSearch
import Canon.Lemmas.NormalSurface.Gluing.WeightPieces
import Canon.Lemmas.NormalSurfaces.Decide.Decoder
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere
import Canon.Lemmas.NormalSurfaces.Tube.Parallel
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots
import Canon.Models.DoubledTetrahedronLink
import Mathlib.Tactic

/-!
# Tests: normal and almost normal surfaces

* Triangles and squares are normal discs and meet an edge once exactly when they separate its
  ends; they miss the vertices; the empty set, a vertex, the whole tetrahedron, an octagon and a
  tubed piece are no normal discs.
* An octagon meets two opposite edges twice and the other four once, and is connected; a tubed
  piece has a hole in each disc and a tube between them.
* In the doubled tetrahedron the link of a corner is a normal 2-sphere of weight 3; the double of
  a square is a normal 2-sphere of weight 4 around an edge and links no vertex; two octagons are
  not almost normal, two tubed triangles at different corners are, without being almost normal in
  the octagon-only sense.
* In a folded tetrahedron one octagon gives an almost normal surface, and the link of a vertex at
  which two corners lie is two triangles that do not meet; two that meet link no vertex.
* A vertex link is a normal surface.  Piece coordinates are unique, compatible and solve the
  matching equations; normal surfaces are those with vanishing octagon coordinates and correspond
  to the vectors of `TuraevViro.GluedTetrahedra.NormalSurface`.
* Pieces do not meet: the axis of a tube pierces a disc, a triangle is not counted twice, two
  squares that cross are no normal pieces, an octagon crossed by a square is not almost normal.
* Two parallel links with a tube are almost normal and have a tube between parallel discs; a tube
  between triangles at two corners is none.  In a one-vertex gluing of one tetrahedron an octagon
  and two triangles are an almost normal sphere.
* The list of numbers gives the partner and the images of the labels of each face, and determines
  the gluing.
* The weight is infinite on the whole space, finite on normal surfaces of finitely many
  tetrahedra, additive, and unchanged by normal isotopy; such surfaces are closed.
* A projective stretch moves a vertex link by a normal isotopy; links of two corners are not
  normally isotopic.
-/

namespace TetrahedralGluing.GluingSanity

open Set Metric NormalSurface
open Canon.Models.DoubledTetrahedron NormalSurfaces

noncomputable section

/-! ### Pieces in one tetrahedron -/

/-- The square with equal sums of the first two and of the last two coordinates. -/
def middleSquare : Set (stdSimplex ℝ (Fin 4)) := {x | affineValue ![-1, -1, 1, 1] x = 0}

theorem isDiscSeparating_middleSquare : IsDiscSeparating {0, 1} middleSquare := by
  refine ⟨Homeomorph.refl _, ![-1, -1, 1, 1], isFacePreserving_refl, ?_, ?_,
    by simp [middleSquare]⟩
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · intro i hi; fin_cases i <;> simp at hi ⊢

theorem isNormalDisc_middleSquare : IsNormalDisc middleSquare :=
  isDiscSeparating_middleSquare.isNormalDisc ⟨0, by simp⟩ (by decide)

theorem isNormalDisc_triangle : IsNormalDisc (cornerTriangle 2 3) :=
  isNormalDisc_cornerTriangle 2 (by norm_num)

theorem triangle_meets_three_edges :
    (cornerTriangle 2 3 ∩ edgeOf 2 0).Nonempty ∧ (cornerTriangle 2 3 ∩ edgeOf 2 1).Nonempty ∧
      (cornerTriangle 2 3 ∩ edgeOf 2 3).Nonempty ∧
      ¬ (cornerTriangle 2 3 ∩ edgeOf 0 1).Nonempty := by
  have h := isDiscSeparating_cornerTriangle 2 (show (1 : ℝ) < 3 by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h.inter_edgeOf_nonempty_iff (by decide)] <;> decide

theorem square_meets_four_edges :
    (middleSquare ∩ edgeOf 0 2).Nonempty ∧ (middleSquare ∩ edgeOf 0 3).Nonempty ∧
      (middleSquare ∩ edgeOf 1 2).Nonempty ∧ (middleSquare ∩ edgeOf 1 3).Nonempty ∧
      ¬ (middleSquare ∩ edgeOf 0 1).Nonempty ∧ ¬ (middleSquare ∩ edgeOf 2 3).Nonempty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [isDiscSeparating_middleSquare.inter_edgeOf_nonempty_iff (by decide)] <;> decide

theorem not_isNormalDisc_empty : ¬ IsNormalDisc ∅ := fun h => h.nonempty.ne_empty rfl

theorem not_isNormalDisc_cornerPoint (a : Fin 4) : ¬ IsNormalDisc {cornerPoint a} :=
  fun h => h.cornerPoint_notMem a rfl

theorem not_isNormalDisc_univ : ¬ IsNormalDisc univ :=
  fun h => h.cornerPoint_notMem 0 trivial

theorem normalDisc_edge_once {D : Set (stdSimplex ℝ (Fin 4))} (h : IsNormalDisc D) {a b : Fin 4}
    (hab : a ≠ b) : (D ∩ edgeOf a b).Subsingleton :=
  h.inter_edgeOf_subsingleton hab

theorem isOctagon_model (π : Equiv.Perm (Fin 4)) : IsOctagon {x | octagonValue π x = 0} :=
  ⟨π, Homeomorph.refl _, isFacePreserving_refl, by simp⟩

theorem not_isNormalDisc_octagon {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D) :
    ¬ IsNormalDisc D := fun hD =>
  h.not_isNormalPieces ⟨{D}, finite_singleton _, pairwiseDisjoint_singleton _ _,
    fun _ hE => hE ▸ hD, sUnion_singleton D⟩

theorem octagon_edges {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D) :
    ∃ π : Equiv.Perm (Fin 4), ¬ (D ∩ edgeOf (π 0) (π 1)).Subsingleton ∧
      ¬ (D ∩ edgeOf (π 2) (π 3)).Subsingleton ∧ (∃! x, x ∈ D ∩ edgeOf (π 0) (π 2)) ∧
        (∃! x, x ∈ D ∩ edgeOf (π 0) (π 3)) ∧ (∃! x, x ∈ D ∩ edgeOf (π 1) (π 2)) ∧
          ∃! x, x ∈ D ∩ edgeOf (π 1) (π 3) := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π, hπ.two_le_edge.1, hπ.two_le_edge.2, hπ.once_edge (Or.inl rfl) (Or.inl rfl),
    hπ.once_edge (Or.inl rfl) (Or.inr rfl), hπ.once_edge (Or.inr rfl) (Or.inl rfl),
    hπ.once_edge (Or.inr rfl) (Or.inr rfl)⟩

theorem octagon_misses_vertices {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D) (a : Fin 4) :
    cornerPoint a ∉ D := h.cornerPoint_notMem a

theorem octagon_connected {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D) :
    IsPreconnected D := h.isPreconnected

/-- The form of the triangle at the corner `1` that is negative at the corner `0`. -/
def upperForm : Fin 4 → ℝ := fun i => -cornerForm 1 (3 / 2) i

theorem affineValue_upperForm (x : stdSimplex ℝ (Fin 4)) :
    affineValue upperForm x = 3 / 2 * (x : Fin 4 → ℝ) 1 - 1 := by
  have h : affineValue upperForm x = -affineValue (cornerForm 1 (3 / 2)) x := by
    simp [affineValue, upperForm, Finset.sum_neg_distrib]
  rw [h, affineValue_cornerForm]
  ring

/-- Triangles at the corners `0` and `1`, tubed along the edge `01`. -/
def tubedTriangles : Set (stdSimplex ℝ (Fin 4)) :=
  tubedModel 1 (cornerForm 0 (3 / 2)) upperForm (1 / 30)

theorem isTubeData_tubedTriangles :
    IsTubeData 1 (cornerForm 0 (3 / 2)) upperForm (1 / 30) := by
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, fun x h h' => ?_, by norm_num, by norm_num,
    fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · fin_cases i <;> simp [upperForm, cornerForm, Function.update] <;> norm_num
  · simp [cornerForm]; norm_num
  · simp [cornerForm, Function.update]
  · simp [upperForm, cornerForm, Function.update]
  · simp [upperForm, cornerForm, Function.update]; norm_num
  · rw [affineValue_cornerForm] at h
    rw [affineValue_upperForm] at h'
    have hs := coord_sum x
    rw [Fin.sum_univ_four] at hs
    linarith [coord_nonneg x 2, coord_nonneg x 3]
  · simp only [tubeRadiusSq, Equiv.Perm.coe_one, id] at hx h
    have hs := coord_sum x
    rw [Fin.sum_univ_four] at hs
    have h2 : (x : Fin 4 → ℝ) 2 ≤ 1 / 10 := by
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 3 - 2 * (1 / 30))]
    have h3 : (x : Fin 4 → ℝ) 3 ≤ 1 / 10 := by
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 2 - 2 * (1 / 30))]
    simp only [affineValue_cornerForm, affineValue_upperForm]
    constructor <;> linarith
  · simp only [tubeRadiusSq, Equiv.Perm.coe_one, id] at hx h
    have hs := coord_sum x
    rw [Fin.sum_univ_four] at hs
    have h2 : (x : Fin 4 → ℝ) 2 ≤ 1 / 10 := by
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 3 - 2 * (1 / 30))]
    have h3 : (x : Fin 4 → ℝ) 3 ≤ 1 / 10 := by
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 2 - 2 * (1 / 30))]
    simp only [affineValue_cornerForm, affineValue_upperForm]
    constructor <;> linarith

theorem isTubedPiece_tubedTriangles : IsTubedPiece tubedTriangles :=
  ⟨Homeomorph.refl _, 1, _, _, _, isFacePreserving_refl, isTubeData_tubedTriangles,
    by simp [tubedTriangles]⟩

/-- When the two discs of a tubed piece are not parallel, some edge meets the piece in one point. -/
theorem tubedPiece_edge_once : ∀ {A : Set (stdSimplex ℝ (Fin 4))}, IsTubedPiece A →
    ¬ IsParallelTubedPiece A → ∃ a b : Fin 4, a ≠ b ∧
      (A ∩ {x | ∀ i, i ≠ a → i ≠ b → (x : Fin 4 → ℝ) i = 0}).Nonempty ∧
      (A ∩ {x | ∀ i, i ≠ a → i ≠ b → (x : Fin 4 → ℝ) i = 0}).Subsingleton :=
  fun h hne => h.exists_edge_once hne

/-- The two triangles at different corners are not parallel. -/
theorem not_isParallelTubedPiece_tubedTriangles : ¬ IsParallelTubedPiece tubedTriangles := by
  intro h
  obtain ⟨a, b, hab, hne, hsub⟩ := exists_edge_once_of_ne_type (φ := Homeomorph.refl _)
    isFacePreserving_refl isTubeData_tubedTriangles (i := 2)
    (by simp [upperForm, cornerForm, Function.update])
  have e : Homeomorph.refl _ '' tubedModel 1 (cornerForm 0 (3 / 2)) upperForm (1 / 30) =
      tubedTriangles := by simp [tubedTriangles]
  rw [e] at hne hsub
  exact IsParallelTubedPiece.not_edge_once h hab hne hsub

/-- Two parallel triangles at the corner `0`, tubed along the edge `01`. -/
def parallelTubed : Set (stdSimplex ℝ (Fin 4)) :=
  tubedModel 1 (cornerForm 0 2) (cornerForm 0 (4 / 3)) (1 / 30)

theorem isTubeData_parallelTubed :
    IsTubeData 1 (cornerForm 0 2) (cornerForm 0 (4 / 3)) (1 / 30) := by
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, fun x h h' => ?_, by norm_num, by norm_num,
    fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · fin_cases i <;> simp [cornerForm, Function.update] <;> norm_num
  · simp [cornerForm]
  · simp [cornerForm, Function.update]
  · simp [cornerForm]; norm_num
  · simp [cornerForm, Function.update]
  · rw [affineValue_cornerForm] at h h'
    linarith
  · simp only [Equiv.Perm.coe_one, id] at h
    simp only [affineValue_cornerForm, h]
    norm_num
  · simp only [tubeRadiusSq, Equiv.Perm.coe_one, id] at hx h
    have hs := coord_sum x
    rw [Fin.sum_univ_four] at hs
    have h2 : (x : Fin 4 → ℝ) 2 ≤ 1 / 10 := by
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 3 - 2 * (1 / 30))]
    have h3 : (x : Fin 4 → ℝ) 3 ≤ 1 / 10 := by
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 2 - 2 * (1 / 30))]
    simp only [affineValue_cornerForm]
    constructor <;> linarith

/-- Two parallel discs with a tube are a tubed piece, of the parallel kind. -/
theorem isParallelTubedPiece_parallelTubed :
    IsTubedPiece parallelTubed ∧ IsParallelTubedPiece parallelTubed :=
  ⟨⟨Homeomorph.refl _, 1, _, _, _, isFacePreserving_refl, isTubeData_parallelTubed,
      by simp [parallelTubed]⟩,
    ⟨Homeomorph.refl _, 1, _, _, _, isFacePreserving_refl, isTubeData_parallelTubed,
      fun i => by fin_cases i <;> simp [cornerForm, Function.update] <;> norm_num,
      by simp [parallelTubed]⟩⟩

/-- There are tubed pieces with parallel discs. -/
theorem exists_isParallelTubedPiece :
    ∃ A : Set (stdSimplex ℝ (Fin 4)), IsParallelTubedPiece A :=
  ⟨_, isParallelTubedPiece_parallelTubed.2⟩

/-- Parallel discs with a tube meet no edge in a single point. -/
theorem parallelTubed_edge_once_never : ∀ {A : Set (stdSimplex ℝ (Fin 4))},
    IsParallelTubedPiece A → ∀ a b : Fin 4, a ≠ b →
      (A ∩ {x | ∀ i, i ≠ a → i ≠ b → (x : Fin 4 → ℝ) i = 0}).Nonempty →
      ¬ (A ∩ {x | ∀ i, i ≠ a → i ≠ b → (x : Fin 4 → ℝ) i = 0}).Subsingleton :=
  fun h _ _ hab hne => IsParallelTubedPiece.not_edge_once h hab hne

/-- An affine function takes its given values at the corners. -/
theorem affineValue_corner (c : Fin 4 → ℝ) (a : Fin 4) :
    affineValue c ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ = c a :=
  affineValue_cornerPoint c a

/-- A disc that separates a corner from the other three is nonempty. -/
theorem discSeparating_singleton_nonempty :
    ∀ D : Set (stdSimplex ℝ (Fin 4)), IsDiscSeparating {0} D → D.Nonempty := fun _ h =>
  (h.isNormalDisc (Finset.singleton_nonempty 0)
    (fun e => by simpa using congrArg Finset.card e)).nonempty

/-- The barycentre lies on every model octagon. -/
theorem octagonValue_centre : ∀ x : stdSimplex ℝ (Fin 4),
    (∀ i, (x : Fin 4 → ℝ) i = 1 / 4) → octagonValue 1 x = 0 := fun x h => by
  simp only [octagonValue, h]
  norm_num

/-- The saddle of the model octagon is negative at the ends of its second doubled edge. -/
theorem octagonValue_corner :
    octagonValue 1 ⟨Pi.single 2 1, single_mem_stdSimplex ℝ 2⟩ = -1 := by
  have h : ∀ i, ((⟨Pi.single 2 1, single_mem_stdSimplex ℝ 2⟩ : stdSimplex ℝ (Fin 4)) :
      Fin 4 → ℝ) i = (Pi.single 2 1 : Fin 4 → ℝ) i := fun _ => rfl
  simp [octagonValue, h, Pi.single_apply]

/-- Beside the axis of a tube by its radius lies a point of the tube. -/
theorem tubeRadiusSq_beside : ∀ (r : ℝ) (x : stdSimplex ℝ (Fin 4)),
    (x : Fin 4 → ℝ) 2 = r → (x : Fin 4 → ℝ) 3 = 2 * r → tubeRadiusSq 1 r x = r ^ 2 :=
  fun r x h2 h3 => by simp [tubeRadiusSq, h2, h3]; ring

/-- Both discs of a tube cross the edge beside which it runs. -/
theorem tubeData_crosses : ∀ (π : Equiv.Perm (Fin 4)) (c d : Fin 4 → ℝ) (r : ℝ),
    IsTubeData π c d r → c (π 0) * c (π 1) < 0 ∧ d (π 0) * d (π 1) < 0 :=
  fun _ _ _ _ h => ⟨mul_neg_of_neg_of_pos h.2.1 h.2.2.1,
    mul_neg_of_neg_of_pos h.2.2.2.1 h.2.2.2.2.1⟩

/-- The tube between the two discs stays off the faces at the ends of its edge. -/
theorem tubeData_interior : ∀ (π : Equiv.Perm (Fin 4)) (c d : Fin 4 → ℝ) (r : ℝ)
    (x : stdSimplex ℝ (Fin 4)), IsTubeData π c d r → tubeRadiusSq π r x = r ^ 2 →
      affineValue c x * affineValue d x ≤ 0 →
        (x : Fin 4 → ℝ) (π 0) ≠ 0 ∧ (x : Fin 4 → ℝ) (π 1) ≠ 0 := by
  intro π c d r x h hx hcd
  obtain ⟨-, -, -, -, -, -, -, -, hend⟩ := h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := (hend x hx.le).1 e
    nlinarith [mul_pos this.1 this.2]
  · have := (hend x hx.le).2 e
    nlinarith [mul_pos_of_neg_of_neg this.1 this.2]

/-- The piece has no point inside its tube: the holes are cut out. -/
theorem tubedModel_hole : ∀ (π : Equiv.Perm (Fin 4)) (c d : Fin 4 → ℝ) (r : ℝ)
    (x : stdSimplex ℝ (Fin 4)), tubeRadiusSq π r x < r ^ 2 → x ∉ tubedModel π c d r := by
  rintro π c d r x h (⟨-, h'⟩ | ⟨h', -⟩)
  · exact absurd h' h.not_ge
  · exact h.ne h'

/-- The point with the coordinates `x₀`, `x₁`, `x₂` and the rest at the corner `3`. -/
def pointOf (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c ≤ 1) :
    stdSimplex ℝ (Fin 4) :=
  ⟨![a, b, c, 1 - a - b - c], fun i => by fin_cases i <;> simp <;> linarith,
    by simp [Fin.sum_univ_four]⟩

theorem pointOf_apply (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c ≤ 1)
    (i : Fin 4) :
    (pointOf a b c ha hb hc h : Fin 4 → ℝ) i = ![a, b, c, 1 - a - b - c] i := rfl

/-- The tubed piece leaves out the middle of the hole in the lower triangle. -/
theorem tubedTriangles_hole :
    pointOf (2 / 3) (1 / 5) (2 / 30) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ∉ tubedTriangles := by
  rintro (⟨-, h⟩ | ⟨h, -⟩) <;>
    simp [tubeRadiusSq, pointOf_apply] at h <;> norm_num at h

/-- The tubed piece has points of the tube between the two triangles. -/
theorem tubedTriangles_tube :
    pointOf (1 / 2) (2 / 5) (1 / 30) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ∈ tubedTriangles := by
  refine Or.inr ⟨?_, ?_⟩
  · simp [tubeRadiusSq, pointOf_apply]; norm_num
  · simp only [affineValue_cornerForm, affineValue_upperForm, pointOf_apply]; norm_num

theorem not_isNormalDisc_tubedPiece {A : Set (stdSimplex ℝ (Fin 4))} (h : IsTubedPiece A) :
    ¬ IsNormalDisc A := fun hA => by
  obtain ⟨a, b, hab, hne⟩ := h.exists_edge_twice
  exact hne (hA.inter_edgeOf_subsingleton hab)

theorem tubedPiece_misses_vertices {A : Set (stdSimplex ℝ (Fin 4))} (h : IsTubedPiece A)
    (a : Fin 4) : cornerPoint a ∉ A := h.cornerPoint_notMem a

/-- The tube makes a tubed piece connected, as an annulus is; two discs alone are not. -/
theorem tubedPiece_connected : ∀ {A : Set (stdSimplex ℝ (Fin 4))}, IsTubedPiece A →
    IsPreconnected A :=
  fun h => IsTubedPiece.isPreconnected h

/-! ### Normal surfaces and vertex links -/

theorem isNormalSurface_link : doubleGluing.IsNormalSurface (doubleLink 0 2) :=
  isNormalSurface_doubleLink 0 (by norm_num)

theorem link_sphere : Nonempty (doubleLink 0 2 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  nonempty_doubleLink_homeomorph_sphere

theorem isNormalSurface_empty {τ : Type*} (g : TetrahedralGluing τ) : g.IsNormalSurface ∅ :=
  fun _ => ⟨∅, finite_empty, pairwiseDisjoint_empty, fun _ h => h.elim, by
    simp [tetrahedronPart]⟩

theorem isNormalSurface_square : doubleGluing.IsNormalSurface (doubleSet middleSquare) := fun _ =>
  ⟨{middleSquare}, finite_singleton _, pairwiseDisjoint_singleton _ _,
    fun _ hD => hD ▸ isNormalDisc_middleSquare, by simp [tetrahedronPart_doubleSet]⟩

theorem not_isNormalSurface_univ : ¬ doubleGluing.IsNormalSurface univ := fun h => by
  obtain ⟨F, -, -, hnd, hU⟩ := h 0
  have : cornerPoint 0 ∈ ⋃₀ F := by rw [hU]; trivial
  obtain ⟨D, hD, hx⟩ := this
  exact (hnd D hD).cornerPoint_notMem 0 hx

theorem not_isNormalSurface_octagons :
    ¬ doubleGluing.IsNormalSurface (doubleSet {x | octagonValue 1 x = 0}) := fun h =>
  (isOctagon_model 1).not_isNormalPieces (h 0)

theorem isVertexLink_link :
    doubleGluing.IsVertexLink (doubleGluing.vertex 0 0) (doubleLink 0 2) :=
  isVertexLink_doubleLink 0 (by norm_num)

/-- A link meets the edge between two corners exactly when one of them is the linked vertex. -/
theorem vertexLink_inter_edge {v : doubleGluing.space} {S : Set doubleGluing.space}
    (h : doubleGluing.IsVertexLink v S) :
    ∃ c, v = doubleGluing.vertex 0 c ∧ ∀ a b : Fin 4, a ≠ b →
      ((doubleGluing.tetrahedronPart 0 S ∩ edgeOf a b).Nonempty ↔ c = a ∨ c = b) := by
  obtain ⟨⟨t, c, rfl⟩, hS⟩ := h
  rw [vertex_double_eq t c] at hS ⊢
  refine ⟨c, rfl, fun a b hab => ?_⟩
  obtain ⟨D, hD, hD0, -, hU⟩ := hS 0
  have hdisc := hD c rfl
  have hempty : ∀ i, i ≠ c → D i = ∅ := fun i hi =>
    hD0 i fun e => hi (vertex_zero_injective e)
  have hUc : doubleGluing.tetrahedronPart 0 S = D c := by
    rw [hU]
    refine Subset.antisymm (iUnion_subset fun i => ?_) (subset_iUnion D c)
    by_cases hi : i = c
    · rw [hi]
    · simp [hempty i hi]
  rw [hUc, hdisc.inter_edgeOf_nonempty_iff hab]
  simp only [Finset.mem_singleton]
  constructor
  · intro h
    by_cases ha : a = c
    · exact Or.inl ha.symm
    · exact Or.inr (by by_contra hb; exact ha (h.2 (Ne.symm hb)))
  · rintro (rfl | rfl)
    · exact iff_of_true rfl hab.symm
    · exact iff_of_false hab (not_not.2 rfl)

/-- The double of a square is normal and links no vertex. -/
theorem not_isVertexLink_square (v : doubleGluing.space) :
    ¬ doubleGluing.IsVertexLink v (doubleSet middleSquare) := fun h => by
  obtain ⟨c, -, hc⟩ := vertexLink_inter_edge h
  have h02 := (hc 0 2 (by decide)).1 square_meets_four_edges.1
  have h13 := (hc 1 3 (by decide)).1 square_meets_four_edges.2.2.2.1
  rcases h02 with rfl | rfl <;> simp at h13

theorem not_isVertexLink_other_corner :
    ¬ doubleGluing.IsVertexLink (doubleGluing.vertex 0 1) (doubleLink 0 2) := fun h => by
  obtain ⟨c, hc, he⟩ := vertexLink_inter_edge h
  obtain rfl := vertex_zero_injective hc
  have := (he 0 2 (by decide)).1
    (((isDiscSeparating_cornerTriangle 0 (show (1 : ℝ) < 2 by norm_num)).inter_edgeOf_nonempty_iff
      (by decide)).2 (by decide))
  simp at this

theorem not_isVertexLink_empty (v : doubleGluing.space) : ¬ doubleGluing.IsVertexLink v ∅ :=
  fun h => by
    obtain ⟨c, -, hc⟩ := vertexLink_inter_edge h
    obtain ⟨b, hb⟩ : ∃ b : Fin 4, c ≠ b := ⟨c + 1, (fun e : ∀ d : Fin 4, d ≠ d + 1 => e c) (by decide)⟩
    obtain ⟨x, hx, -⟩ := (hc c b hb).2 (Or.inl rfl)
    exact hx

/-- Two parallel copies of the link of a corner are normal and are no vertex link. -/
theorem not_isVertexLink_two_copies (v : doubleGluing.space) :
    ¬ doubleGluing.IsVertexLink v (doubleSet (cornerTriangle 0 2 ∪ cornerTriangle 0 (4 / 3))) := by
  intro h
  obtain ⟨c, rfl, hc⟩ := vertexLink_inter_edge h
  obtain ⟨x, hx, hxe⟩ := ((isDiscSeparating_cornerTriangle 0
    (show (1 : ℝ) < 2 by norm_num)).inter_edgeOf_nonempty_iff (show (0 : Fin 4) ≠ 1 by decide)).2
    (by decide)
  obtain ⟨y, hy, hye⟩ := ((isDiscSeparating_cornerTriangle 0
    (show (1 : ℝ) < 4 / 3 by norm_num)).inter_edgeOf_nonempty_iff
      (show (0 : Fin 4) ≠ 1 by decide)).2 (by decide)
  obtain ⟨-, hS⟩ := h
  obtain ⟨D, hD, hD0, -, hU⟩ := hS 0
  rw [tetrahedronPart_doubleSet] at hU
  have hsub : ∀ z ∈ cornerTriangle 0 2 ∪ cornerTriangle 0 (4 / 3), z ∈ D c := fun z hz => by
    rw [hU] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    by_contra hne
    have hic : i ≠ c := fun e => hne (e ▸ hi)
    rw [hD0 i fun e => hic (vertex_zero_injective e)] at hi
    exact hi
  have hxy := ((hD c rfl).isNormalDisc (Finset.singleton_nonempty c)
    (fun e => by simpa using congrArg Finset.card e)).inter_edgeOf_subsingleton
      (show (0 : Fin 4) ≠ 1 by decide) ⟨hsub x (Or.inl hx), hxe⟩ ⟨hsub y (Or.inr hy), hye⟩
  rw [mem_cornerTriangle] at hx hy
  rw [hxy] at hx
  linarith

/-! ### Almost normal surfaces -/

theorem foldOctagon_almostNormal :
    foldGluing.IsOctagonalAlmostNormalSurface foldOctagon ∧
      foldGluing.IsAlmostNormalSurface foldOctagon := by
  have h : IsNormalPieces (∅ : Set (stdSimplex ℝ (Fin 4))) :=
    ⟨∅, finite_empty, pairwiseDisjoint_empty, fun _ h => h.elim, sUnion_empty⟩
  refine ⟨⟨0, _, ∅, isOctagon_model 1, h, disjoint_empty _, by
    rw [tetrahedronPart_foldOctagon, union_empty], fun t ht => absurd (Subsingleton.elim t 0) ht⟩,
    ⟨0, _, ∅, Or.inl (isOctagon_model 1), h, disjoint_empty _, by
    rw [tetrahedronPart_foldOctagon, union_empty],
    fun t ht => absurd (Subsingleton.elim t 0) ht⟩⟩

theorem not_isNormalSurface_foldOctagon : ¬ foldGluing.IsNormalSurface foldOctagon := fun h =>
  (isOctagon_model 1).not_isNormalPieces (h 0)

/-- Octagons in two tetrahedra do not make an almost normal surface. -/
theorem not_almostNormal_two_octagons :
    ¬ doubleGluing.IsAlmostNormalSurface (doubleSet {x | octagonValue 1 x = 0}) ∧
      ¬ doubleGluing.IsOctagonalAlmostNormalSurface (doubleSet {x | octagonValue 1 x = 0}) := by
  constructor <;> rintro ⟨t, A, B, -, -, -, -, h⟩ <;>
    exact (isOctagon_model 1).not_isNormalPieces (h t.rev (by fin_cases t <;> decide))

theorem not_almostNormal_empty {τ : Type*} (g : TetrahedralGluing τ) :
    ¬ g.IsOctagonalAlmostNormalSurface ∅ := by
  rintro ⟨t, A, B, hA, -, -, h, -⟩
  obtain ⟨x, hx, -⟩ := hA.inter_edgeOf_nonempty (show (0 : Fin 4) ≠ 1 by decide)
  exact (h ▸ (Or.inl hx : x ∈ A ∪ B) : x ∈ g.tetrahedronPart t ∅)

/-- The two parts of the surface made of a tubed piece and two triangles. -/
def tubedPart (t : Fin 2) : Set (stdSimplex ℝ (Fin 4)) :=
  if t = 0 then tubedTriangles else cornerTriangle 0 (3 / 2) ∪ cornerTriangle 1 (3 / 2)

theorem mem_tubedPart_of_zero {x : stdSimplex ℝ (Fin 4)} {a : Fin 4}
    (ha : (x : Fin 4 → ℝ) a = 0) :
    x ∈ tubedTriangles ↔ x ∈ cornerTriangle 0 (3 / 2) ∪ cornerTriangle 1 (3 / 2) := by
  have hs := coord_sum x
  rw [Fin.sum_univ_four] at hs
  have p := coord_nonneg x
  have := p 0; have := p 1; have := p 2; have := p 3
  simp only [mem_union, mem_cornerTriangle]
  constructor
  · rintro (⟨h | h, -⟩ | ⟨h, h'⟩)
    · rw [affineValue_cornerForm] at h; left; linarith
    · rw [affineValue_upperForm] at h; right; linarith
    · exfalso
      simp only [tubeRadiusSq, Equiv.Perm.coe_one, id] at h
      simp only [affineValue_cornerForm, affineValue_upperForm] at h'
      have h2 : 1 / 30 ≤ (x : Fin 4 → ℝ) 2 ∧ (x : Fin 4 → ℝ) 2 ≤ 1 / 10 := by
        constructor <;> nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 3 - 2 * (1 / 30))]
      have h3 : 1 / 30 ≤ (x : Fin 4 → ℝ) 3 ∧ (x : Fin 4 → ℝ) 3 ≤ 1 / 10 := by
        constructor <;> nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 2 - 2 * (1 / 30))]
      fin_cases a <;> simp at ha
      · rw [ha] at h' hs
        nlinarith
      · rw [ha] at h' hs
        nlinarith
      · linarith [h2.1]
      · linarith [h3.1]
  · intro h
    refine Or.inl ⟨?_, ?_⟩
    · rcases h with h | h
      · left; rw [affineValue_cornerForm]; linarith
      · right; rw [affineValue_upperForm]; linarith
    simp only [tubeRadiusSq, Equiv.Perm.coe_one, id]
    fin_cases a <;> simp at ha
    · rcases h with h | h
      · rw [ha] at h; norm_num at h
      · rcases le_total ((x : Fin 4 → ℝ) 2) (1 / 6) with h2 | h2 <;>
          nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 2 - 2 * (1 / 30)),
            sq_nonneg ((x : Fin 4 → ℝ) 3 - 2 * (1 / 30))]
    · rcases h with h | h
      · rcases le_total ((x : Fin 4 → ℝ) 2) (1 / 6) with h2 | h2 <;>
          nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 2 - 2 * (1 / 30)),
            sq_nonneg ((x : Fin 4 → ℝ) 3 - 2 * (1 / 30))]
      · rw [ha] at h; norm_num at h
    · rw [ha]; nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 3 - 2 * (1 / 30))]
    · rw [ha]; nlinarith [sq_nonneg ((x : Fin 4 → ℝ) 2 - 2 * (1 / 30))]

/-- The surface made of a tubed piece in one tetrahedron and two triangles in the other. -/
def tubedSpheres : Set doubleGluing.space :=
  {p | Quot.lift (fun q : Σ _ : Fin 2, stdSimplex ℝ (Fin 4) => q.2 ∈ tubedPart q.1)
    (fun p q h => by
      obtain ⟨t, x⟩ := p
      obtain ⟨t', y⟩ := q
      obtain ⟨a, ha, ht, hc⟩ := h
      have e : y = x := Subtype.ext (funext fun i => by
        have := hc i
        simp only [doubleGluing, Equiv.Perm.coe_one, id] at this
        exact this)
      subst e
      apply propext
      fin_cases t <;> fin_cases t' <;> simp [tubedPart, mem_tubedPart_of_zero ha]) p}

theorem isAlmostNormalSurface_tubedSpheres : doubleGluing.IsAlmostNormalSurface tubedSpheres := by
  refine ⟨0, tubedTriangles, ∅, Or.inr isTubedPiece_tubedTriangles,
    ⟨∅, finite_empty, pairwiseDisjoint_empty, fun _ h => h.elim, sUnion_empty⟩, disjoint_empty _,
    by rw [union_empty]; rfl, fun t ht => ⟨{cornerTriangle 0 (3 / 2), cornerTriangle 1 (3 / 2)},
      (finite_singleton _).insert _, ?_, ?_, ?_⟩⟩
  · intro A hA B hB hne
    have : Disjoint (cornerTriangle 0 (3 / 2)) (cornerTriangle 1 (3 / 2)) := by
      refine Set.disjoint_left.2 fun x h h' => ?_
      rw [mem_cornerTriangle] at h h'
      have hs := coord_sum x
      rw [Fin.sum_univ_four] at hs
      linarith [coord_nonneg x 2, coord_nonneg x 3]
    simp only [mem_insert_iff, mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hne
    · exact this
    · exact this.symm
    · exact absurd rfl hne
  · rintro D (rfl | rfl)
    · exact isNormalDisc_cornerTriangle 0 (by norm_num)
    · exact isNormalDisc_cornerTriangle 1 (by norm_num)
  · obtain rfl : t = 1 := by fin_cases t <;> simp at ht ⊢
    simp only [sUnion_insert, sUnion_singleton]
    rfl

/-- A tubed surface is not almost normal in the octagon-only sense. -/
theorem not_octagonal_tubedSpheres :
    ¬ doubleGluing.IsOctagonalAlmostNormalSurface tubedSpheres := by
  rintro ⟨t, A, B, hA, -, -, h, -⟩
  obtain ⟨x, hx, hxe⟩ := hA.inter_edgeOf_nonempty (show (2 : Fin 4) ≠ 3 by decide)
  have h0 : (x : Fin 4 → ℝ) 0 = 0 := hxe 0 (by decide) (by decide)
  have hmem : x ∈ tubedPart t :=
    show x ∈ doubleGluing.tetrahedronPart t tubedSpheres from h ▸ Or.inl hx
  have h1 : (x : Fin 4 → ℝ) 1 = 0 := hxe 1 (by decide) (by decide)
  have hB : x ∈ cornerTriangle 0 (3 / 2) ∪ cornerTriangle 1 (3 / 2) := by
    fin_cases t
    · exact (mem_tubedPart_of_zero h0).1 hmem
    · exact hmem
  rcases hB with hB | hB <;> rw [mem_cornerTriangle] at hB <;> simp [h0, h1] at hB

/-! ### Tubes between parallel discs -/

/-- The two parts of the surface made of parallel triangles, tubed in one tetrahedron only. -/
def parallelPart (t : Fin 2) : Set (stdSimplex ℝ (Fin 4)) :=
  if t = 0 then parallelTubed else cornerTriangle 0 2 ∪ cornerTriangle 0 (4 / 3)

/-- Two parallel links of a corner of the doubled tetrahedron with a tube between them. -/
def parallelSpheres : Set doubleGluing.space :=
  {p | Quot.lift (fun q : Σ _ : Fin 2, stdSimplex ℝ (Fin 4) => q.2 ∈ parallelPart q.1)
    (fun p q h => by
      obtain ⟨t, x⟩ := p
      obtain ⟨t', y⟩ := q
      obtain ⟨a, ha, ht, hc⟩ := h
      have e : y = x := Subtype.ext (funext fun i => by
        have := hc i
        simp only [doubleGluing, Equiv.Perm.coe_one, id] at this
        exact this)
      subst e
      have key : y ∈ parallelTubed ↔ y ∈ cornerTriangle 0 2 ∪ cornerTriangle 0 (4 / 3) := by
        have e := Set.ext_iff.1 (tubedModel_inter_simplexBoundary isTubeData_parallelTubed) y
        have hb : y ∈ simplexBoundary := ⟨a, ha⟩
        simp only [mem_inter_iff, hb, and_true] at e
        exact e
      apply propext
      fin_cases t <;> fin_cases t' <;> simp [parallelPart, key]) p}

/-- Parallel links with a tube are almost normal, and their tube is between parallel discs. -/
theorem parallelSpheres_almostNormal :
    doubleGluing.IsAlmostNormalSurface parallelSpheres ∧
      doubleGluing.HasParallelTube parallelSpheres ∧
        ¬ doubleGluing.IsOctagonalAlmostNormalSurface parallelSpheres := by
  have h0 : IsNormalPieces (∅ : Set (stdSimplex ℝ (Fin 4))) :=
    ⟨∅, finite_empty, pairwiseDisjoint_empty, fun _ h => h.elim, sUnion_empty⟩
  have hpart : doubleGluing.tetrahedronPart 0 parallelSpheres = parallelTubed ∪ ∅ := by
    rw [union_empty]; rfl
  have hone : ∀ t : Fin 2, t ≠ 0 →
      IsNormalPieces (doubleGluing.tetrahedronPart t parallelSpheres) := by
    intro t ht
    obtain rfl : t = 1 := by fin_cases t <;> simp at ht ⊢
    refine ⟨{cornerTriangle 0 2, cornerTriangle 0 (4 / 3)}, (finite_singleton _).insert _,
      ?_, ?_, ?_⟩
    · have hd : Disjoint (cornerTriangle 0 2) (cornerTriangle 0 (4 / 3)) :=
        Set.disjoint_left.2 fun x h h' => by
          rw [mem_cornerTriangle] at h h'
          linarith
      exact (pairwiseDisjoint_singleton _ _).insert fun D hD _ => by
        rw [mem_singleton_iff.1 hD]; exact hd
    · rintro D (rfl | rfl) <;> exact isNormalDisc_cornerTriangle 0 (by norm_num)
    · rw [sUnion_insert, sUnion_singleton]; rfl
  have hp := isParallelTubedPiece_parallelTubed
  have htube : doubleGluing.HasParallelTube parallelSpheres :=
    ⟨0, _, hp.2, subset_union_left.trans hpart.symm.subset,
      by rw [hpart, union_empty, sdiff_self]; exact isClosed_empty⟩
  exact ⟨⟨0, _, ∅, Or.inr hp.1, h0, disjoint_empty _, hpart, hone⟩, htube,
    fun h => not_hasParallelTube_of_isOctagonalAlmostNormalSurface h htube⟩

/-- A tube between triangles at two corners is no tube between parallel discs. -/
theorem not_hasParallelTube_tubedSpheres : ¬ doubleGluing.HasParallelTube tubedSpheres := by
  obtain ⟨a, b, hab, hne, hsub⟩ := exists_edge_once_of_ne_type (φ := Homeomorph.refl _)
    isFacePreserving_refl isTubeData_tubedTriangles (i := 2)
    (by simp [upperForm, cornerForm, Function.update])
  have e : Homeomorph.refl _ '' tubedModel 1 (cornerForm 0 (3 / 2)) upperForm (1 / 30) =
      tubedTriangles := by simp [tubedTriangles]
  rw [e] at hne hsub
  have h0 : IsNormalPieces (∅ : Set (stdSimplex ℝ (Fin 4))) :=
    ⟨∅, finite_empty, pairwiseDisjoint_empty, fun _ h => h.elim, sUnion_empty⟩
  refine not_hasParallelTube_of_edge_once (t₀ := 0) (Or.inr isTubedPiece_tubedTriangles)
    ⟨a, b, hab, hne, hsub⟩ h0 (disjoint_empty _) (by rw [union_empty]; rfl) fun t ht => ?_
  obtain ⟨t₀, A, B, hA, hB, hAB, hU, hrest⟩ := isAlmostNormalSurface_tubedSpheres
  by_cases h : t₀ = 0
  · exact hrest t (h ▸ ht)
  · exfalso
    refine not_subset_of_isNormalPieces (hrest 0 (Ne.symm h))
      (IsTubedPiece.isPreconnected isTubedPiece_tubedTriangles) (show (0 : Fin 4) ≠ 1 by decide)
      (fun hs => ?_) (show tubedTriangles ⊆ doubleGluing.tetrahedronPart 0 tubedSpheres from
        Subset.rfl)
    have hmem : ∀ s : ℝ, (hs₀ : 0 ≤ s) → (hs₁ : s ≤ 1) → s = 1 / 3 ∨ s = 2 / 3 →
        edgePoint 0 1 s hs₀ hs₁ ∈ tubedTriangles ∩ edgeOf 0 1 := by
      intro s hs₀ hs₁ hs'
      refine ⟨Or.inl ⟨?_, ?_⟩, edgePoint_mem _ _ _ _ _⟩
      · simp only [affineValue_cornerForm, affineValue_upperForm, edgePoint_apply]
        rcases hs' with rfl | rfl <;> norm_num
      · simp [tubeRadiusSq, edgePoint_apply]
        norm_num
    have := congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ) 0)
      (hs (hmem (1 / 3) (by norm_num) (by norm_num) (Or.inl rfl))
        (hmem (2 / 3) (by norm_num) (by norm_num) (Or.inr rfl)))
    simp [edgePoint_apply] at this
    norm_num at this

/-- A normal surface has no tube between parallel discs. -/
theorem not_hasParallelTube_normalSurface : ∀ (g : TetrahedralGluing (Fin 2)) (S : Set g.space),
    g.IsNormalSurface S → ¬ g.HasParallelTube S := by
  rintro g S h ⟨t, A, hA, hU, -⟩
  obtain ⟨a, b, hab, hne⟩ := (IsParallelTubedPiece.isTubedPiece hA).exists_edge_twice
  exact not_subset_of_isNormalPieces (h t)
    (IsTubedPiece.isPreconnected (IsParallelTubedPiece.isTubedPiece hA)) hab hne hU

/-- A tube between parallel discs shows on the edges: none is met in a single point by the piece. -/
theorem hasParallelTube_piece : ∀ (g : TetrahedralGluing (Fin 2)) (S : Set g.space),
    g.HasParallelTube S → ∃ (t : Fin 2) (A : Set (stdSimplex ℝ (Fin 4))),
      IsTubedPiece A ∧ A ⊆ g.tetrahedronPart t S ∧ ∀ a b : Fin 4, a ≠ b →
        (A ∩ edgeOf a b).Nonempty → ¬ (A ∩ edgeOf a b).Subsingleton := by
  rintro g S ⟨t, A, hA, hU, -⟩
  exact ⟨t, A, IsParallelTubedPiece.isTubedPiece hA, hU,
    fun a b hab hne => IsParallelTubedPiece.not_edge_once hA hab hne⟩

/-- An almost normal surface of finitely many tetrahedra is closed in the glued space, and in each
tetrahedron so is its trace. -/
theorem isClosed_almostNormalSurface {τ : Type*} [Finite τ] (g : TetrahedralGluing τ)
    {S : Set g.space} (h : g.IsAlmostNormalSurface S) : IsClosed S := by
  obtain ⟨t₀, A, B, hA, hB, -, hU, hrest⟩ := h
  refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sigma_iff.2 fun t => ?_)
  change IsClosed (g.tetrahedronPart t S)
  by_cases ht : t = t₀
  · subst ht
    rw [hU]
    exact (hA.elim IsOctagon.isClosed IsTubedPiece.isClosed).union (IsNormalPieces.isClosed hB)
  · exact IsNormalPieces.isClosed (hrest t ht)

/-! ### A gluing of one tetrahedron -/

/-- The relabelling that carries the face 0 to the face 3. -/
def turnPerm : Equiv.Perm (Fin 4) :=
  ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩

/-- One tetrahedron with the faces 1 and 2 glued to each other, and the faces 0 and 3. -/
def oneGluing : TetrahedralGluing (Fin 1) where
  partner f := (0, ![3, 2, 1, 0] f.2)
  vertexMap f := ![turnPerm, Equiv.swap 1 2, Equiv.swap 1 2, turnPerm⁻¹] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- An octagon and two triangles. -/
def oneCoordinates : Fin 1 × Fin 10 → ℕ := fun p => ![1, 0, 0, 1, 0, 0, 0, 0, 0, 1] p.2

/-- A representative of each class of oriented edges of the one tetrahedron. -/
def oneRep (i j : Fin 4) : Fin 4 × Fin 4 :=
  ![![(0, 0), (0, 1), (0, 1), (0, 3)], ![(1, 0), (0, 0), (0, 1), (0, 1)],
    ![(1, 0), (1, 0), (0, 0), (0, 1)], ![(3, 0), (1, 0), (1, 0), (0, 0)]] i j

/-- No edge of the one tetrahedron is glued to itself reversed. -/
theorem hasNoReversedEdge_oneGluing : oneGluing.HasNoReversedEdge := by
  have hcompat : ∀ a i j : Fin 4, a ≠ i → a ≠ j →
      oneRep (oneGluing.vertexMap (0, a) i) (oneGluing.vertexMap (0, a) j) = oneRep i j := by
    decide
  intro t i j hij h
  have e := congrArg (Quot.lift (fun x : Fin 1 × Fin 4 × Fin 4 => oneRep x.2.1 x.2.2)
    fun x y hxy => by
      obtain ⟨s, k, l⟩ := x
      obtain ⟨a, hk, hl, rfl⟩ := hxy
      obtain rfl : s = 0 := Subsingleton.elim s 0
      exact (hcompat a k l hk hl).symm) h
  exact (by decide : ∀ i j : Fin 4, i ≠ j → oneRep i j ≠ oneRep j i) i j hij e

/-- The octagon shares an arc with each of the two triangles. -/
theorem isConnectedCoordinates_oneGluing : oneGluing.IsConnectedCoordinates oneCoordinates := by
  have h90 : oneGluing.PiecesAdjacent oneCoordinates (0, 9, 0) (0, 0, 0) :=
    ⟨0, 1, 0, by unfold IsPieceArc; decide⟩
  have h09 : oneGluing.PiecesAdjacent oneCoordinates (0, 0, 0) (0, 9, 0) :=
    ⟨3, 0, 0, by unfold IsPieceArc; decide⟩
  have h93 : oneGluing.PiecesAdjacent oneCoordinates (0, 9, 0) (0, 3, 0) :=
    ⟨3, 2, 0, by unfold IsPieceArc; decide⟩
  have h39 : oneGluing.PiecesAdjacent oneCoordinates (0, 3, 0) (0, 9, 0) :=
    ⟨0, 3, 0, by unfold IsPieceArc; decide⟩
  have hkinds : ∀ (k : Fin 10) (m : ℕ), m < oneCoordinates (0, k) →
      (k = 0 ∨ k = 3 ∨ k = 9) ∧ m = 0 := by
    have h : ∀ k : Fin 10, oneCoordinates (0, k) ≤ 1 ∧
        (0 < oneCoordinates (0, k) → k = 0 ∨ k = 3 ∨ k = 9) := by decide
    intro k m hm
    exact ⟨(h k).2 (by omega), by have := (h k).1; omega⟩
  refine ⟨⟨(0, 9), by decide⟩, ?_⟩
  rintro ⟨t, k, m⟩ ⟨t', k', m'⟩ hp hq
  obtain rfl : t = 0 := Subsingleton.elim t 0
  obtain rfl : t' = 0 := Subsingleton.elim t' 0
  obtain ⟨hk, rfl⟩ := hkinds k m hp
  obtain ⟨hk', rfl⟩ := hkinds k' m' hq
  rcases hk with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl
  exacts [.refl, (Relation.ReflTransGen.single h09).tail h93, .single h09,
    (Relation.ReflTransGen.single h39).tail h90, .refl, .single h39,
    .single h90, .single h93, .refl]

/-- In this one-vertex triangulation an octagon and two triangles make up an almost normal
2-sphere: three pieces, seven arcs and six points on the edges. -/
theorem exists_almostNormal_sphere_oneGluing :
    (∀ a, oneGluing.vertex 0 a = oneGluing.vertex 0 0) ∧
    ∃ S : Set oneGluing.space, oneGluing.IsAlmostNormalSurface S ∧
      oneGluing.IsOctagonalAlmostNormalSurface S ∧ ¬ oneGluing.HasParallelTube S ∧
      oneGluing.HasPieceCoordinates S oneCoordinates ∧
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨?_, ?_⟩
  · have glue : ∀ b i : Fin 4, b ≠ i →
        oneGluing.vertex 0 i = oneGluing.vertex 0 (oneGluing.vertexMap (0, b) i) := fun b i hb =>
      ((oneGluing.vertex_eq_vertex_iff ((oneGluing.partner (0, b)).1,
        oneGluing.vertexMap (0, b) i) (0, i)).2 (oneGluing.endPair_map hb hb)).symm
    intro a
    fin_cases a
    · rfl
    · exact (glue 3 0 (by decide)).symm
    · exact (glue 3 1 (by decide)).symm.trans (glue 3 0 (by decide)).symm
    · exact (glue 3 2 (by decide)).symm.trans ((glue 3 1 (by decide)).symm.trans
        (glue 3 0 (by decide)).symm)
  · have hx : ∀ f b, arcSum oneCoordinates f b =
        arcSum oneCoordinates (oneGluing.partner f) (oneGluing.vertexMap f b) := by
      unfold arcSum
      decide
    have hoct : ∀ t, ∑ o : Fin 3, oneCoordinates (t, o.natAdd 7) ≤ 1 := by decide
    have hc : IsCompatible oneCoordinates := by
      unfold IsCompatible IsMiddleType
      decide
    obtain ⟨S, hS⟩ := exists_hasPieceCoordinates_of_solves oneGluing hx hc hoct
    have hoct1 : octagonCount oneCoordinates = 1 := by decide
    have hO := hS.isOctagonalAlmostNormalSurface hoct1
    refine ⟨S, ?_, hO, not_hasParallelTube_of_isOctagonalAlmostNormalSurface hO, hS,
      (hS.nonempty_homeomorph_sphere_iff hasNoReversedEdge_oneGluing hoct).2
        ⟨isConnectedCoordinates_oneGluing, ?_⟩⟩
    · obtain ⟨t, A, B, hA, h⟩ := hO
      exact ⟨t, A, B, Or.inl hA, h⟩
    · refine (oneGluing.isEulerTwoList_iff ((oneGluing.solvesAll_matchingEquations_iff _).2 hx)).1 ?_
      decide

/-! ### Weight and coordinates -/

theorem surfaceWeight_empty {τ : Type*} (g : TetrahedralGluing τ) : g.surfaceWeight ∅ = 0 := by
  simp [surfaceWeight]

/-- The three points of the link on the edges. -/
def linkPoint (b : Fin 4) : doubleGluing.space :=
  Quot.mk _ ⟨0, edgePoint 0 b (1 / 2) (by norm_num) (by norm_num)⟩

theorem surfaceWeight_link : doubleGluing.surfaceWeight (doubleLink 0 2) = 3 := by
  have hset : doubleLink 0 2 ∩ ⋃ (t : Fin 2) (F : Finset (Fin 4)) (_ : F.card = 2),
      doubleGluing.simplexSet t F = {linkPoint 1, linkPoint 2, linkPoint 3} := by
    apply Subset.antisymm
    · rintro p ⟨hp, hp'⟩
      simp only [mem_iUnion] at hp'
      obtain ⟨t, F, hF, x, hx, rfl⟩ := hp'
      rw [mem_doubleLink_mk] at hp
      rw [mem_cornerTriangle] at hp
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hF
      have hxe : x ∈ edgeOf u v := fun i hu hv => hx i (by simp [hu, hv])
      have h0 : (x : Fin 4 → ℝ) 0 = 1 / 2 := by linarith
      obtain ⟨b, hb, hxb⟩ : ∃ b : Fin 4, b ≠ 0 ∧ x ∈ edgeOf 0 b := by
        by_cases hu : u = 0
        · subst hu; exact ⟨v, huv.symm, hxe⟩
        by_cases hv : v = 0
        · subst hv
          exact ⟨u, hu, fun i h0 hu' => hxe i hu' h0⟩
        have := hxe 0 (Ne.symm hu) (Ne.symm hv)
        linarith
      have he : x = edgePoint 0 b (1 / 2) (by norm_num) (by norm_num) := by
        rw [eq_edgePoint_of_mem hb.symm hxb]
        simp only [h0]
      obtain ⟨a, ha⟩ : ∃ a : Fin 4, a ≠ 0 ∧ a ≠ b :=
        (show ∀ d : Fin 4, ∃ a : Fin 4, a ≠ 0 ∧ a ≠ d by decide) b
      have : (Quot.mk doubleGluing.Glued ⟨t, x⟩ : doubleGluing.space) = linkPoint b := by
        rw [mk_eq_of_zero (hxb a ha.1 ha.2) t 0, he]; rfl
      fin_cases b
      · exact absurd rfl hb
      all_goals simp [this]
    · intro p hp
      obtain ⟨b, hb, rfl⟩ : ∃ b : Fin 4, b ≠ 0 ∧ p = linkPoint b := by
        simp only [mem_insert_iff, mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩]
      refine ⟨?_, mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨{0, b}, mem_iUnion.2
        ⟨Finset.card_pair hb.symm, _, ?_, rfl⟩⟩⟩⟩
      · rw [linkPoint, mem_doubleLink_mk, mem_cornerTriangle, edgePoint_apply_left hb.symm]
        norm_num
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact edgePoint_mem 0 b _ _ _ i hi.1 hi.2
  have hne : ∀ b c : Fin 4, b ≠ c → b ≠ 0 → linkPoint b ≠ linkPoint c := by
    intro b c hbc hb0 e
    have := congrArg (fun p => (doubleCoord p : Fin 4 → ℝ) b) e
    simp [linkPoint, doubleCoord, edgePoint_apply, hb0, hbc] at this
    norm_num at this
  rw [surfaceWeight, hset, encard_insert_of_notMem, encard_pair (hne 2 3 (by decide) (by decide))]
  · rfl
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hne 1 2 (by decide) (by decide), hne 1 3 (by decide) (by decide)⟩

theorem hasPieceCoordinates_link :
    doubleGluing.HasPieceCoordinates (doubleLink 0 2) fun p => if p.2 = 0 then 1 else 0 := by
  intro t
  refine ⟨fun _ => cornerTriangle 0 2, ?_, ?_, ?_⟩
  · rintro ⟨k, j⟩
    by_cases hk : k = 0
    · subst hk; exact isDiscSeparating_cornerTriangle 0 (by norm_num)
    · exact absurd j.2 (by simp [hk])
  · rintro ⟨k, j⟩ ⟨k', j'⟩ hne
    by_cases hk : k = 0
    · by_cases hk' : k' = 0
      · subst hk hk'
        exact absurd (by congr 1; exact Subsingleton.elim (α := Fin 1) j j') hne
      · exact absurd j'.2 (by simp [hk'])
    · exact absurd j.2 (by simp [hk])
  · rw [doubleLink, tetrahedronPart_doubleSet]
    exact Subset.antisymm (fun x hx => mem_iUnion.2 ⟨⟨0, ⟨0, by simp⟩⟩, hx⟩)
      (iUnion_subset fun _ => subset_rfl)

theorem hasPieceCoordinates_foldOctagon :
    foldGluing.HasPieceCoordinates foldOctagon fun p => if p.2 = 7 then 1 else 0 := by
  intro t
  refine ⟨fun _ => {x | octagonValue 1 x = 0}, ?_, ?_, ?_⟩
  · rintro ⟨k, j⟩
    by_cases hk : k = 7
    · subst hk; exact ⟨Homeomorph.refl _, isFacePreserving_refl, by simp⟩
    · exact absurd j.2 (by simp [hk])
  · rintro ⟨k, j⟩ ⟨k', j'⟩ hne
    by_cases hk : k = 7
    · by_cases hk' : k' = 7
      · subst hk hk'
        exact absurd (by congr 1; exact Subsingleton.elim (α := Fin 1) j j') hne
      · exact absurd j'.2 (by simp [hk'])
    · exact absurd j.2 (by simp [hk])
  · rw [tetrahedronPart_foldOctagon]
    exact Subset.antisymm (fun x hx => mem_iUnion.2 ⟨⟨7, ⟨0, by simp⟩⟩, hx⟩)
      (iUnion_subset fun _ => subset_rfl)

theorem coordinates_zero_iff_empty {τ : Type*} (g : TetrahedralGluing τ) (S : Set g.space) :
    g.HasPieceCoordinates S (fun _ => 0) ↔ ∀ t, g.tetrahedronPart t S = ∅ := by
  constructor
  · intro h t
    obtain ⟨D, -, -, hU⟩ := h t
    rw [hU]
    exact iUnion_eq_empty.2 fun p => p.2.elim0
  · intro h t
    exact ⟨fun p => p.2.elim0, fun p => p.2.elim0, fun p => p.2.elim0,
      (h t).trans (iUnion_eq_empty.2 fun p => p.2.elim0).symm⟩

/-- Normal surfaces are the sets with coordinates whose octagon entries vanish, so that seven
numbers per tetrahedron are left, and these are determined by the surface. -/
theorem isNormalSurface_iff_seven_coordinates {n : ℕ} (g : TetrahedralGluing (Fin n))
    (S : Set g.space) :
    g.IsNormalSurface S ↔
      ∃! x : Fin n × Fin 10 → ℕ, g.HasPieceCoordinates S x ∧
        ∀ (t : Fin n) (k : Fin 10), 7 ≤ (k : ℕ) → x (t, k) = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx, ho⟩ := exists_hasPieceCoordinates_of_isNormalSurface h
    refine ⟨x, ⟨hx, fun t k hk => ?_⟩, fun y hy => HasPieceCoordinates.unique g hy.1 hx⟩
    have h0 := Finset.sum_eq_zero_iff.1 ho t (Finset.mem_univ t)
    fin_cases k <;> simp_all
  · rintro ⟨x, ⟨hx, h0⟩, -⟩ t
    obtain ⟨D, hD, hdisj, hU⟩ := hx t
    refine ⟨range D, finite_range D, ?_, ?_, by rw [hU, sUnion_range]⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
      exact hdisj fun e => hne (congrArg D e)
    · rintro _ ⟨⟨k, i⟩, rfl⟩
      have hk : (k : ℕ) < 7 := by
        by_contra hge
        have := i.isLt
        have := h0 t k (by omega)
        omega
      exact isNormalDisc_of_isPieceOfType hk (hD ⟨k, i⟩)

/-- The six square and triangle types, and the edges met twice by the three octagon types. -/
theorem pieceOfType_edges {D : Set (stdSimplex ℝ (Fin 4))} :
    (IsPieceOfType 1 D → (D ∩ edgeOf 1 2).Nonempty ∧ ¬ (D ∩ edgeOf 0 2).Nonempty) ∧
      (IsPieceOfType 3 D → (D ∩ edgeOf 1 3).Nonempty ∧ ¬ (D ∩ edgeOf 0 2).Nonempty) ∧
      (IsPieceOfType 4 D → ¬ (D ∩ edgeOf 0 1).Nonempty) ∧
      (IsPieceOfType 5 D → ¬ (D ∩ edgeOf 0 2).Nonempty) ∧
      (IsPieceOfType 6 D → ¬ (D ∩ edgeOf 0 3).Nonempty) ∧
      (IsPieceOfType 7 D → ¬ (D ∩ edgeOf 0 1).Subsingleton) ∧
      (IsPieceOfType 8 D → ¬ (D ∩ edgeOf 0 2).Subsingleton) ∧
      (IsPieceOfType 9 D → ¬ (D ∩ edgeOf 0 3).Subsingleton) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_⟩
  · have h : IsDiscSeparating {1} D := h
    rw [h.inter_edgeOf_nonempty_iff (by decide), h.inter_edgeOf_nonempty_iff (by decide)]; decide
  · have h : IsDiscSeparating {3} D := h
    rw [h.inter_edgeOf_nonempty_iff (by decide), h.inter_edgeOf_nonempty_iff (by decide)]; decide
  · have h : IsDiscSeparating {0, 1} D := h
    rw [h.inter_edgeOf_nonempty_iff (by decide)]; decide
  · have h : IsDiscSeparating {0, 2} D := h
    rw [h.inter_edgeOf_nonempty_iff (by decide)]; decide
  · have h : IsDiscSeparating {0, 3} D := h
    rw [h.inter_edgeOf_nonempty_iff (by decide)]; decide
  · exact (show IsOctagonOfType 1 D from h).two_le_edge.1
  · exact (show IsOctagonOfType (Equiv.swap 1 2) D from h).two_le_edge.1
  · exact (show IsOctagonOfType (Equiv.swap 1 3) D from h).two_le_edge.1

/-- The second octagon type meets the edge `02` twice. -/
theorem pieceOfType_eight_edge : ∀ D : Set (stdSimplex ℝ (Fin 4)), IsPieceOfType 8 D →
    ¬ (D ∩ {x | ∀ i : Fin 4, i ≠ 0 → i ≠ 2 → (x : Fin 4 → ℝ) i = 0}).Subsingleton :=
  fun _ h => pieceOfType_edges.2.2.2.2.2.2.1 h

open scoped Classical in
/-- A point inside a face is off the 1-skeleton, in every gluing. -/
theorem surfaceWeight_face_point : ∀ (g : TetrahedralGluing (Fin 2))
    (x : stdSimplex ℝ (Fin 4)), (∀ i, i ≠ 3 → (x : Fin 4 → ℝ) i = 1 / 3) →
      g.surfaceWeight {Quot.mk g.Glued ⟨0, x⟩} = 0 := by
  intro g x hx
  let N : g.space → ℕ := Quot.lift
    (fun p => (Finset.univ.filter fun i => (p.2 : Fin 4 → ℝ) i = 0).card) fun p q h => by
      obtain ⟨a, -, -, hc⟩ := h
      refine Finset.card_equiv (g.vertexMap (p.1, a)) fun i => ?_
      simp [hc i]
  rw [surfaceWeight, encard_eq_zero, eq_empty_iff_forall_notMem]
  rintro p ⟨hp, hp'⟩
  rw [mem_singleton_iff] at hp
  subst hp
  simp only [mem_iUnion] at hp'
  obtain ⟨t, F, hF, y, hy, hxy⟩ := hp'
  have e : (Finset.univ.filter fun i => (y : Fin 4 → ℝ) i = 0).card =
      (Finset.univ.filter fun i => (x : Fin 4 → ℝ) i = 0).card := congrArg N hxy
  have h1 : (Finset.univ.filter fun i => (x : Fin 4 → ℝ) i = 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have key : ∀ k, (x : Fin 4 → ℝ) k = 0 → k = 3 := fun k hk => by
      by_contra hk3
      rw [hx k hk3] at hk
      norm_num at hk
    rw [key i hi, key j hj]
  have h2 : Fᶜ ⊆ Finset.univ.filter fun i => (y : Fin 4 → ℝ) i = 0 := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hy i (Finset.mem_compl.1 hi)
  have := Finset.card_le_card h2
  rw [Finset.card_compl, Fintype.card_fin, hF] at this
  omega

/-- The link of the corner `0` does not have the coordinates of the link of the corner `1`. -/
theorem not_hasPieceCoordinates_link :
    ¬ doubleGluing.HasPieceCoordinates (doubleLink 0 2) fun p => if p.2 = 1 then 1 else 0 := by
  intro h
  obtain ⟨D, hD, -, hU⟩ := h 0
  rw [doubleLink, tetrahedronPart_doubleSet] at hU
  obtain ⟨x, hx, hxe⟩ := ((isDiscSeparating_cornerTriangle 0
    (show (1 : ℝ) < 2 by norm_num)).inter_edgeOf_nonempty_iff (show (0 : Fin 4) ≠ 2 by decide)).2
    (by decide)
  rw [hU] at hx
  obtain ⟨⟨k, j⟩, hj⟩ := mem_iUnion.1 hx
  by_cases hk : k = 1
  · subst hk
    exact (pieceOfType_edges.1 (hD ⟨1, j⟩)).2 ⟨x, hj, hxe⟩
  · exact absurd j.2 (by simp [hk])

/-! ### Pieces that meet -/

/-- The axis of a tube pierces its first disc, so the hole in that disc is not empty. -/
theorem tubeData_axis : ∀ (π : Equiv.Perm (Fin 4)) (c d : Fin 4 → ℝ) (r : ℝ),
    IsTubeData π c d r → ∃ x, tubeRadiusSq π r x = 0 ∧ affineValue c x = 0 := by
  rintro π c d r ⟨-, -, -, -, -, -, hr, hr6, hend⟩
  have hsum : ∀ a b : ℝ, ∑ i, ![a, b, 2 * r, 2 * r] (π.symm i) = a + b + 4 * r := fun a b => by
    rw [Equiv.sum_comp π.symm fun k => ![a, b, 2 * r, 2 * r] k, Fin.sum_univ_four]
    simp
    ring
  let P : (s : ℝ) → 0 ≤ s → s ≤ 1 → stdSimplex ℝ (Fin 4) := fun s h₀ h₁ =>
    ⟨fun i => ![(1 - s) * (1 - 4 * r), s * (1 - 4 * r), 2 * r, 2 * r] (π.symm i), fun i =>
      (show ∀ k, 0 ≤ ![(1 - s) * (1 - 4 * r), s * (1 - 4 * r), 2 * r, 2 * r] k from fun k => by
        fin_cases k <;> simp <;> nlinarith) (π.symm i), by rw [hsum]; ring⟩
  have hPv : ∀ s h₀ h₁ i, (P s h₀ h₁ : Fin 4 → ℝ) i =
      ![(1 - s) * (1 - 4 * r), s * (1 - 4 * r), 2 * r, 2 * r] (π.symm i) := fun _ _ _ _ => rfl
  have hP : ∀ s h₀ h₁, tubeRadiusSq π r (P s h₀ h₁) = 0 := fun s h₀ h₁ => by
    simp [tubeRadiusSq, hPv]
  have hv : ∀ s h₀ h₁, affineValue c (P s h₀ h₁) =
      (1 - s) * affineValue c (P 0 le_rfl zero_le_one) +
        s * affineValue c (P 1 zero_le_one le_rfl) := fun s h₀ h₁ => by
    simp only [affineValue, Finset.mul_sum, ← Finset.sum_add_distrib, hPv]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize π.symm i = k
    fin_cases k <;> simp <;> ring
  have hneg : affineValue c (P 0 le_rfl zero_le_one) < 0 :=
    ((hend (P 0 le_rfl zero_le_one) ((hP 0 le_rfl zero_le_one).le.trans (sq_nonneg r))).2 (by simp [hPv])).1
  have hpos : 0 < affineValue c (P 1 zero_le_one le_rfl) :=
    ((hend (P 1 zero_le_one le_rfl) ((hP 1 zero_le_one le_rfl).le.trans (sq_nonneg r))).1 (by simp [hPv])).1
  set u := affineValue c (P 0 le_rfl zero_le_one)
  set v := affineValue c (P 1 zero_le_one le_rfl)
  have hvu : 0 < v - u := by linarith
  refine ⟨_, hP (-u / (v - u)) (div_nonneg (by linarith) hvu.le)
    ((div_le_one hvu).2 (by linarith)), ?_⟩
  refine (hv _ (div_nonneg (by linarith) hvu.le) ((div_le_one hvu).2 (by linarith))).trans ?_
  field_simp
  ring

/-- A surface with one triangle in a tetrahedron, such as the link, does not count it twice. -/
theorem not_hasPieceCoordinates_link_twice : ∀ (g : TetrahedralGluing (Fin 2)) (S : Set g.space),
    (∀ t, g.tetrahedronPart t S = {x : stdSimplex ℝ (Fin 4) | 2 * (x : Fin 4 → ℝ) 0 = 1}) →
      ¬ g.HasPieceCoordinates S fun p => if p.2 = 0 then 2 else 0 := by
  intro g S hS h
  obtain ⟨D, hD, hdis, hU⟩ := h 0
  rw [hS, show {x : stdSimplex ℝ (Fin 4) | 2 * (x : Fin 4 → ℝ) 0 = 1} = cornerTriangle 0 2 from
    Set.ext fun x => mem_cornerTriangle.symm] at hU
  have hne : ∀ j, (D ⟨0, j⟩ ∩ edgeOf 0 1).Nonempty := fun j =>
    ((show IsDiscSeparating {0} (D ⟨0, j⟩) from hD ⟨0, j⟩).inter_edgeOf_nonempty_iff
      (show (0 : Fin 4) ≠ 1 by decide)).2 (by decide)
  obtain ⟨x, hx, hxe⟩ := hne ⟨0, by simp⟩
  obtain ⟨y, hy, hye⟩ := hne ⟨1, by simp⟩
  have hxy : x = y := (isNormalDisc_cornerTriangle 0 one_lt_two).inter_edgeOf_subsingleton
    (show (0 : Fin 4) ≠ 1 by decide) ⟨hU ▸ mem_iUnion.2 ⟨_, hx⟩, hxe⟩
    ⟨hU ▸ mem_iUnion.2 ⟨_, hy⟩, hye⟩
  exact Set.disjoint_left.1 (hdis fun e => by simp at e) hx (hxy ▸ hy)

/-- The square that separates the corners `0`, `2` from `1`, `3` in the middle. -/
def crossSquare : Set (stdSimplex ℝ (Fin 4)) := {x | affineValue ![-1, 1, -1, 1] x = 0}

theorem isDiscSeparating_crossSquare : IsDiscSeparating {0, 2} crossSquare :=
  ⟨Homeomorph.refl _, ![-1, 1, -1, 1], isFacePreserving_refl, fun i hi => by
    fin_cases i <;> simp_all, fun i hi => by fin_cases i <;> simp_all, by simp [crossSquare]⟩

/-- Every disc of a set of normal pieces separates some vertices from the others. -/
theorem exists_isDiscSeparating {D : Set (stdSimplex ℝ (Fin 4))} (h : IsNormalDisc D) :
    ∃ P : Finset (Fin 4), P.Nonempty ∧ P ≠ Finset.univ ∧ IsDiscSeparating P D := by
  classical
  obtain ⟨φ, c, hφ, hc, ⟨i, hi⟩, ⟨j, hj⟩, rfl⟩ := h
  refine ⟨Finset.univ.filter fun k => c k < 0, ⟨i, by simp [hi]⟩, fun e => ?_, φ, c, hφ,
    fun k hk => by simpa using hk, fun k hk => ?_, rfl⟩
  · have := Finset.mem_univ j
    rw [← e] at this
    simp at this
    linarith
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    exact lt_of_le_of_ne hk (hc k).symm

/-- Two squares that cross are no union of disjoint normal discs. -/
theorem not_isNormalPieces_crossing_squares : ¬ IsNormalPieces
    ({x | affineValue ![-1, -1, 1, 1] x = 0} ∪ {x | affineValue ![-1, 1, -1, 1] x = 0}) := by
  change ¬ IsNormalPieces (middleSquare ∪ crossSquare)
  rintro ⟨F, -, hdis, hnd, hU⟩
  have hm := isDiscSeparating_middleSquare
  have hk := isDiscSeparating_crossSquare
  -- each edge carries one point of the union
  have hone : ∀ a b : Fin 4, a ≠ b → ((middleSquare ∪ crossSquare) ∩ edgeOf a b).Subsingleton := by
    intro a b hab
    rintro x ⟨hx, hxe⟩ y ⟨hy, hye⟩
    have hhalf : ∀ z, z ∈ middleSquare ∪ crossSquare → z ∈ edgeOf a b →
        (z : Fin 4 → ℝ) a = 1 / 2 := by
      intro z hz hze
      simp only [middleSquare, crossSquare, mem_union, mem_ofPred_eq] at hz
      rw [eq_edgePoint_of_mem hab hze, affineValue_edgePoint, affineValue_edgePoint] at hz
      rcases hz with hz | hz <;> fin_cases a <;> fin_cases b <;> simp at hab hz ⊢ <;> linarith
    rw [eq_edgePoint_of_mem hab hxe, eq_edgePoint_of_mem hab hye]
    simp only [hhalf x hx hxe, hhalf y hy hye]
  -- hence no two discs have an edge in common, and any two types have one
  have hsame : ∀ D ∈ F, ∀ E ∈ F, D = E := by
    intro D hD E hE
    by_contra hne
    obtain ⟨P, hP, hP', hPD⟩ := exists_isDiscSeparating (hnd D hD)
    obtain ⟨Q, hQ, hQ', hQE⟩ := exists_isDiscSeparating (hnd E hE)
    obtain ⟨a, b, hab, h1, h2⟩ : ∃ a b : Fin 4, a ≠ b ∧ (a ∈ P ↔ b ∉ P) ∧ (a ∈ Q ↔ b ∉ Q) := by
      revert hP hP' hQ hQ'
      clear hPD hQE
      revert P Q
      decide
    obtain ⟨x, hx, hxe⟩ := (hPD.inter_edgeOf_nonempty_iff hab).2 h1
    obtain ⟨y, hy, hye⟩ := (hQE.inter_edgeOf_nonempty_iff hab).2 h2
    have hxy : x = y := hone a b hab ⟨hU ▸ mem_sUnion_of_mem hx hD, hxe⟩
      ⟨hU ▸ mem_sUnion_of_mem hy hE, hye⟩
    exact Set.disjoint_left.1 (hdis hD hE hne) hx (hxy ▸ hy)
  obtain ⟨p, hp, -⟩ := (hm.inter_edgeOf_nonempty_iff (show (0 : Fin 4) ≠ 2 by decide)).2 (by decide)
  obtain ⟨D, hD, -⟩ := (hU ▸ Or.inl hp : p ∈ ⋃₀ F)
  obtain ⟨P, hP, hP', hPD⟩ := exists_isDiscSeparating (hnd D hD)
  obtain ⟨a, b, hab, hno, hyes⟩ : ∃ a b : Fin 4, a ≠ b ∧ ¬(a ∈ P ↔ b ∉ P) ∧
      ((a ∈ ({0, 1} : Finset (Fin 4)) ↔ b ∉ ({0, 1} : Finset (Fin 4))) ∨
        (a ∈ ({0, 2} : Finset (Fin 4)) ↔ b ∉ ({0, 2} : Finset (Fin 4)))) := by
    clear hPD hP hP'
    revert P
    decide
  obtain ⟨x, hx, hxe⟩ : ((middleSquare ∪ crossSquare) ∩ edgeOf a b).Nonempty :=
    hyes.elim (fun h => ((hm.inter_edgeOf_nonempty_iff hab).2 h).mono
        (inter_subset_inter_left _ subset_union_left))
      (fun h => ((hk.inter_edgeOf_nonempty_iff hab).2 h).mono
        (inter_subset_inter_left _ subset_union_right))
  obtain ⟨E, hE, hxE⟩ := (hU ▸ hx : x ∈ ⋃₀ F)
  exact hno ((hPD.inter_edgeOf_nonempty_iff hab).1 ⟨x, hsame E hE D hD ▸ hxE, hxe⟩)

/-- An octagon has at most two points on an edge. -/
theorem octagon_edge_le_two {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D) {a b : Fin 4}
    (hab : a ≠ b) {x y z : stdSimplex ℝ (Fin 4)} (hx : x ∈ D ∩ edgeOf a b)
    (hy : y ∈ D ∩ edgeOf a b) (hz : z ∈ D ∩ edgeOf a b) : x = y ∨ y = z ∨ x = z := by
  obtain ⟨π, φ, hφ, rfl⟩ := h
  rw [hφ.image_inter_edgeOf] at hx hy hz
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨z, hz, rfl⟩ := hz
  simp only [φ.injective.eq_iff]
  obtain ⟨A, B, C, hC, hq⟩ : ∃ A B C : ℝ, C ≠ 0 ∧ ∀ s h₀ h₁,
      octagonValue π (edgePoint a b s h₀ h₁) = A * (s * s) + B * s + C := by
    let u : Fin 4 → ℝ := fun k => (Pi.single a 1 : Fin 4 → ℝ) (π k)
    let v : Fin 4 → ℝ := fun k => (Pi.single b 1 : Fin 4 → ℝ) (π k)
    let w : Fin 4 → ℝ := fun k => u k - v k
    refine ⟨w 0 ^ 2 + w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2 - 3 * (w 0 * w 1 - w 2 * w 3),
      2 * (v 0 * w 0 + v 1 * w 1 - v 2 * w 2 - v 3 * w 3) -
        3 * (v 0 * w 1 + v 1 * w 0 - v 2 * w 3 - v 3 * w 2),
      v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 - 3 * (v 0 * v 1 - v 2 * v 3), ?_, fun s h₀ h₁ => ?_⟩
    · obtain ⟨k, rfl⟩ := π.surjective b
      fin_cases k <;> simp [v, π.injective.eq_iff]
    · simp only [octagonValue, edgePoint_apply, u, v, w]
      ring
  have hroot : ∀ w, w ∈ {p | octagonValue π p = 0} ∩ edgeOf a b →
      A * ((w : Fin 4 → ℝ) a * (w : Fin 4 → ℝ) a) + B * (w : Fin 4 → ℝ) a + C = 0 := by
    rintro w ⟨hw, hwe⟩
    rw [mem_ofPred_eq, eq_edgePoint_of_mem hab hwe, hq] at hw
    exact hw
  have heq : ∀ w w', w ∈ edgeOf a b → w' ∈ edgeOf a b →
      (w : Fin 4 → ℝ) a = (w' : Fin 4 → ℝ) a → w = w' := fun w w' hw hw' e => by
    rw [eq_edgePoint_of_mem hab hw, eq_edgePoint_of_mem hab hw']
    simp only [e]
  by_contra hne
  push Not at hne
  obtain ⟨hxy, hyz, hxz⟩ := hne
  have e1 := hroot x hx
  have e2 := hroot y hy
  have e3 := hroot z hz
  set p := (x : Fin 4 → ℝ) a
  set q := (y : Fin 4 → ℝ) a
  set r := (z : Fin 4 → ℝ) a
  have npq : p - q ≠ 0 := sub_ne_zero.2 fun e => hxy (heq x y hx.2 hy.2 e)
  have nqr : q - r ≠ 0 := sub_ne_zero.2 fun e => hyz (heq y z hy.2 hz.2 e)
  have npr : p - r ≠ 0 := sub_ne_zero.2 fun e => hxz (heq x z hx.2 hz.2 e)
  have f1 : (p - q) * (A * (p + q) + B) = 0 := by linear_combination e1 - e2
  have f2 : (q - r) * (A * (q + r) + B) = 0 := by linear_combination e2 - e3
  have g1 := (mul_eq_zero.1 f1).resolve_left npq
  have g2 := (mul_eq_zero.1 f2).resolve_left nqr
  have hA : A = 0 := by
    have : A * (p - r) = 0 := by linear_combination g1 - g2
    exact (mul_eq_zero.1 this).resolve_right npr
  subst hA
  exact hC (by linear_combination e1 - p * g1)

/-- On every edge a tubed piece has just the points of its two discs, which are of different
types. -/
theorem tubedPiece_edge {A : Set (stdSimplex ℝ (Fin 4))} (h : IsTubedPiece A) :
    ∃ (φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)) (c d : Fin 4 → ℝ) (i₀ : Fin 4),
      IsFacePreserving φ ∧ (∀ i, c i ≠ 0 ∧ d i ≠ 0) ∧ c i₀ < 0 ∧ d i₀ < 0 ∧ (∃ j, 0 < c j ∧ 0 < d j) ∧
      (¬ IsParallelTubedPiece A → ∃ i, ¬(0 < c i ↔ 0 < d i)) ∧
      ∀ a b : Fin 4, a ≠ b →
        A ∩ edgeOf a b = φ '' (({x | affineValue c x = 0} ∪ {x | affineValue d x = 0}) ∩
          edgeOf a b) := by
  obtain ⟨φ, π, c, d, r, hφ, hdata, rfl⟩ := h
  have hne : ¬ IsParallelTubedPiece (φ '' tubedModel π c d r) → ∃ i, ¬(0 < c i ↔ 0 < d i) :=
    fun hp => not_forall.1 fun e => hp ⟨φ, π, c, d, r, hφ, hdata, e, rfl⟩
  obtain ⟨hcd, hc0, hc1, hd0, hd1, -, hr, hr6, -⟩ := hdata
  refine ⟨φ, c, d, π 0, hφ, hcd, hc0, hd0, ⟨π 1, hc1, hd1⟩, hne, fun a b hab => ?_⟩
  have hρ : ∀ x ∈ edgeOf a b, r ^ 2 < tubeRadiusSq π r x := fun x hx => by
    have h2 := coord_nonneg x (π 2)
    have h3 := coord_nonneg x (π 3)
    by_cases hk : (x : Fin 4 → ℝ) (π 2) = 0 ∨ (x : Fin 4 → ℝ) (π 3) = 0
    · rw [tubeRadiusSq]
      rcases hk with e | e <;> rw [e]
      · nlinarith [sq_nonneg ((x : Fin 4 → ℝ) (π 3) - 2 * r)]
      · nlinarith [sq_nonneg ((x : Fin 4 → ℝ) (π 2) - 2 * r)]
    · push Not at hk
      have hmem : ∀ k : Fin 4, k ≠ 2 → k ≠ 3 → (x : Fin 4 → ℝ) (π k) = 0 := by
        intro k hk2 hk3
        refine hx _ (fun e => ?_) fun e => ?_
        · obtain ⟨b', rfl⟩ := π.surjective b
          have ha : (π 2 = a ∨ π 2 = π b') ∧ (π 3 = a ∨ π 3 = π b') :=
            ⟨by_contra fun hc => hk.1 (hx _ (fun e => hc (.inl e)) fun e => hc (.inr e)),
              by_contra fun hc => hk.2 (hx _ (fun e => hc (.inl e)) fun e => hc (.inr e))⟩
          rw [← e] at ha
          simp only [π.injective.eq_iff] at ha
          omega
        · obtain ⟨a', rfl⟩ := π.surjective a
          have ha : (π 2 = π a' ∨ π 2 = b) ∧ (π 3 = π a' ∨ π 3 = b) :=
            ⟨by_contra fun hc => hk.1 (hx _ (fun e => hc (.inl e)) fun e => hc (.inr e)),
              by_contra fun hc => hk.2 (hx _ (fun e => hc (.inl e)) fun e => hc (.inr e))⟩
          rw [← e] at ha
          simp only [π.injective.eq_iff] at ha
          omega
      have hs : ∑ k, (x : Fin 4 → ℝ) (π k) = 1 :=
        (Equiv.sum_comp π fun i => (x : Fin 4 → ℝ) i).trans (coord_sum x)
      rw [Fin.sum_univ_four, hmem 0 (by decide) (by decide), hmem 1 (by decide) (by decide)] at hs
      rw [tubeRadiusSq]
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) (π 2) - (x : Fin 4 → ℝ) (π 3))]
  rw [hφ.image_inter_edgeOf]
  refine congrArg _ (Set.ext fun x => ?_)
  constructor
  · rintro ⟨⟨h0 | h0, -⟩ | ⟨h0, -⟩, he⟩
    · exact ⟨Or.inl h0, he⟩
    · exact ⟨Or.inr h0, he⟩
    · exact absurd h0 (hρ x he).ne'
  · rintro ⟨h0, he⟩
    exact ⟨Or.inl ⟨h0, (hρ x he).le⟩, he⟩

/-- Signs that change only across the cut `p` or on the edges `01` and `23` are fixed up to an
overall change. -/
theorem signs_of_cut {p0 p1 p2 p3 : Bool} {u : Fin 4 → Bool} (hp : p0 ≠ p1)
    (h : ∀ a b : Fin 4, a < b → ¬(a = 0 ∧ b = 1) → ¬(a = 2 ∧ b = 3) →
      ![p0, p1, p2, p3] a ≠ ![p0, p1, p2, p3] b → u a = u b)
    (hne : ∃ a b, u a ≠ u b) (a : Fin 4) :
    u a = u 0 ↔ ![true, false, p0 != p2, p0 != p3] a = true := by
  have key : ∀ p0 p1 p2 p3 u0 u1 u2 u3 : Bool, p0 ≠ p1 → (p0 ≠ p2 → u0 = u2) →
      (p0 ≠ p3 → u0 = u3) → (p1 ≠ p2 → u1 = u2) → (p1 ≠ p3 → u1 = u3) →
      ¬(u1 = u0 ∧ u2 = u0 ∧ u3 = u0) →
      u1 ≠ u0 ∧ (u2 = u0 ↔ (p0 != p2) = true) ∧ (u3 = u0 ↔ (p0 != p3) = true) := by
    intro p0 p1 p2 p3 u0 u1 u2 u3
    cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> simp +contextual
  obtain ⟨k1, k2, k3⟩ := key _ _ _ _ (u 0) (u 1) (u 2) (u 3) hp
    (fun e => h 0 2 (by decide) (by decide) (by decide) e)
    (fun e => h 0 3 (by decide) (by decide) (by decide) e)
    (fun e => h 1 2 (by decide) (by decide) (by decide) e)
    (fun e => h 1 3 (by decide) (by decide) (by decide) e) (fun e => by
      obtain ⟨a, b, hab⟩ := hne
      have hall : ∀ a, u a = u 0 := fun a => by
        fin_cases a
        exacts [rfl, e.1, e.2.1, e.2.2]
      exact hab ((hall a).trans (hall b).symm))
  fin_cases a <;> simp_all

/-- An octagon and a square that crosses it make no almost normal surface: the pieces are
disjoint. -/
theorem not_almostNormal_crossedOctagon : ∀ (g : TetrahedralGluing (Fin 1)) (S : Set g.space),
    g.tetrahedronPart 0 S =
        {x | octagonValue 1 x = 0} ∪ {x | affineValue ![-1, 1, -1, 1] x = 0} →
      ¬ g.IsAlmostNormalSurface S := by
  rintro g S hS ⟨t, A, B, hA, ⟨F, -, -, hnd, hB⟩, hAB, hU, -⟩
  rw [Subsingleton.elim t 0, hS] at hU
  change {x | octagonValue 1 x = 0} ∪ crossSquare = A ∪ B at hU
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  set s := (3 + Real.sqrt 5) / 2
  -- the three points on the edge between the corners `0` and `1`
  obtain ⟨x, hx, hxe, hxO⟩ : ∃ x, x ∈ crossSquare ∧ x ∈ edgeOf 0 1 ∧ octagonValue 1 x ≠ 0 := by
    refine ⟨edgePoint 0 1 (1 / 2) (by norm_num) (by norm_num), ?_, edgePoint_mem _ _ _ _ _, ?_⟩
    · simp [crossSquare, affineValue_edgePoint]
      norm_num
    · simp [octagonValue, edgePoint_apply, Pi.single_apply, Fin.ext_iff]
      norm_num
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    not_subsingleton_iff.1 (show IsOctagonOfType 1 {x | octagonValue 1 x = 0} from
      ⟨Homeomorph.refl _, isFacePreserving_refl, by simp⟩).two_le_edge.1
  have hxy : x ≠ y := fun e => hxO (e ▸ hy.1)
  have hxz : x ≠ z := fun e => hxO (e ▸ hz.1)
  have hxm : x ∈ A ∪ B := hU ▸ Or.inr hx
  have hym : y ∈ A ∪ B := hU ▸ Or.inl hy.1
  have hzm : z ∈ A ∪ B := hU ▸ Or.inl hz.1
  -- the special piece has at most two of them
  obtain ⟨p, hp, hpe⟩ : ∃ p ∈ B, p ∈ edgeOf 0 1 := by
    by_contra hno
    push Not at hno
    have hxA : x ∈ A := hxm.resolve_right fun h => hno x h hxe
    have hyA : y ∈ A := hym.resolve_right fun h => hno y h hy.2
    have hzA : z ∈ A := hzm.resolve_right fun h => hno z h hz.2
    rcases hA with hA | hA
    · rcases octagon_edge_le_two hA h01 ⟨hxA, hxe⟩ ⟨hyA, hy.2⟩ ⟨hzA, hz.2⟩ with e | e | e
      exacts [hxy e, hyz e, hxz e]
    · obtain ⟨φ, c, d, i₀, -, hcd, -, -, -, -, hedge⟩ := tubedPiece_edge hA
      have hc := zero_inter_edgeOf_subsingleton (fun i => (hcd i).1) h01
      have hd := zero_inter_edgeOf_subsingleton (fun i => (hcd i).2) h01
      have hin : ∀ w ∈ A, w ∈ edgeOf 0 1 → w ∈ φ '' ({v | affineValue c v = 0} ∩ edgeOf 0 1) ∪
          φ '' ({v | affineValue d v = 0} ∩ edgeOf 0 1) := fun w hw hwe => by
        rw [← image_union, ← union_inter_distrib_right, ← hedge 0 1 h01]
        exact ⟨hw, hwe⟩
      rcases hin x hxA hxe with a | a <;> rcases hin y hyA hy.2 with b | b <;>
        rcases hin z hzA hz.2 with c' | c' <;>
        first
          | exact hxy (hc.image φ a b) | exact hxy (hd.image φ a b)
          | exact hxz (hc.image φ a c') | exact hxz (hd.image φ a c')
          | exact hyz (hc.image φ b c') | exact hyz (hd.image φ b c')
  obtain ⟨E, hE, hpE⟩ := (hB ▸ hp : p ∈ ⋃₀ F)
  obtain ⟨P, -, -, hPE⟩ := exists_isDiscSeparating (hnd E hE)
  have hP01 : (0 : Fin 4) ∈ P ↔ (1 : Fin 4) ∉ P :=
    (hPE.inter_edgeOf_nonempty_iff h01).1 ⟨p, hpE, hpe⟩
  have hhalf : ∀ a b : Fin 4, a < b → ¬(a = 0 ∧ b = 1) → ¬(a = 2 ∧ b = 3) →
      ∀ v, v ∈ A ∪ B → v ∈ edgeOf a b → (v : Fin 4 → ℝ) a = 1 / 2 := by
    intro a b hlt h1 h2 v hv hve
    rw [← hU] at hv
    simp only [crossSquare, mem_union, mem_ofPred_eq] at hv
    rw [eq_edgePoint_of_mem hlt.ne hve, affineValue_edgePoint] at hv
    simp only [octagonValue, edgePoint_apply, Equiv.Perm.coe_one, id] at hv
    rcases hv with hv | hv <;> fin_cases a <;> fin_cases b <;>
      simp at hlt h1 h2 hv ⊢ <;> nlinarith
  -- on four edges the union has one point, which is then on the disc only
  have hmiss : ∀ a b : Fin 4, a < b → ¬(a = 0 ∧ b = 1) → ¬(a = 2 ∧ b = 3) →
      (a ∈ P ↔ b ∉ P) → ¬ (A ∩ edgeOf a b).Nonempty := by
    intro a b hlt h1 h2 hsep
    rintro ⟨u, huA, hue⟩
    obtain ⟨w, hwE, hwe⟩ := (hPE.inter_edgeOf_nonempty_iff hlt.ne).2 hsep
    have hwB : w ∈ B := hB ▸ mem_sUnion_of_mem hwE hE
    have huw : u = w := by
      rw [eq_edgePoint_of_mem hlt.ne hue, eq_edgePoint_of_mem hlt.ne hwe]
      simp only [hhalf a b hlt h1 h2 u (Or.inl huA) hue, hhalf a b hlt h1 h2 w (Or.inr hwB) hwe]
    exact Set.disjoint_left.1 hAB huA (huw ▸ hwB)
  rcases hA with hA | hA
  · obtain ⟨a, b, h⟩ : ∃ a b : Fin 4, a < b ∧ ¬(a = 0 ∧ b = 1) ∧ ¬(a = 2 ∧ b = 3) ∧
        (a ∈ P ↔ b ∉ P) := by
      clear hPE hmiss
      revert P
      decide
    exact hmiss a b h.1 h.2.1 h.2.2.1 h.2.2.2 (hA.inter_edgeOf_nonempty h.1.ne)
  · obtain ⟨φ, c, d, i₀, -, hcd, hc₀, hd₀, ⟨j, hcj, hdj⟩, hi', hedge⟩ := tubedPiece_edge hA
    by_cases hpar : IsParallelTubedPiece A
    · -- parallel discs would need two points on one of those edges
      obtain ⟨a, b, hlt, h1, h2, hs⟩ : ∃ a b : Fin 4, a < b ∧ ¬(a = 0 ∧ b = 1) ∧
          ¬(a = 2 ∧ b = 3) ∧ decide (0 < c a) ≠ decide (0 < c b) := by
        have key : ∀ (k l : Fin 4) (u : Fin 4 → Bool), u k ≠ u l → ∃ a b : Fin 4, a < b ∧
            ¬(a = 0 ∧ b = 1) ∧ ¬(a = 2 ∧ b = 3) ∧ u a ≠ u b := by
          decide
        exact key i₀ j (fun k => decide (0 < c k)) (by simp [hc₀.not_gt, hcj])
      have hcab : c a * c b < 0 := by
        rcases lt_or_gt_of_ne (hcd a).1 with ha | ha <;> rcases lt_or_gt_of_ne (hcd b).1 with hb | hb <;>
          simp [ha, ha.not_gt, hb, hb.not_gt] at hs ⊢ <;> nlinarith
      obtain ⟨u, hu, hue⟩ :=
        (zero_inter_edgeOf_nonempty_iff (fun k => (hcd k).1) hlt.ne).2 hcab
      have hne : (A ∩ edgeOf a b).Nonempty := by
        rw [hedge a b hlt.ne, image_nonempty]
        exact ⟨u, Or.inl hu, hue⟩
      refine IsParallelTubedPiece.not_edge_once hpar hlt.ne hne fun v hv w hw => ?_
      rw [eq_edgePoint_of_mem hlt.ne hv.2, eq_edgePoint_of_mem hlt.ne hw.2]
      simp only [hhalf a b hlt h1 h2 v (Or.inl hv.1) hv.2,
        hhalf a b hlt h1 h2 w (Or.inl hw.1) hw.2]
    obtain ⟨i, hi⟩ := hi' hpar
    have hkeep : ∀ a b : Fin 4, a < b → ¬(a = 0 ∧ b = 1) → ¬(a = 2 ∧ b = 3) → (a ∈ P ↔ b ∉ P) →
        decide (0 < c a) = decide (0 < c b) ∧ decide (0 < d a) = decide (0 < d b) := by
      intro a b hlt h1 h2 hsep
      have hno := hmiss a b hlt h1 h2 hsep
      rw [hedge a b hlt.ne, image_nonempty, union_inter_distrib_right, union_nonempty,
        zero_inter_edgeOf_nonempty_iff (fun j => (hcd j).1) hlt.ne,
        zero_inter_edgeOf_nonempty_iff (fun j => (hcd j).2) hlt.ne] at hno
      push Not at hno
      simp only [decide_eq_decide]
      constructor <;> constructor <;> intro h
      · exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hno.1 h) (hcd b).1.symm
      · exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hno.1 h) (hcd a).1.symm
      · exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hno.2 h) (hcd b).2.symm
      · exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hno.2 h) (hcd a).2.symm
    have hP : decide ((0 : Fin 4) ∈ P) ≠ decide ((1 : Fin 4) ∈ P) := by simp [hP01]
    have hsep : ∀ a b : Fin 4,
        ![decide ((0 : Fin 4) ∈ P), decide (1 ∈ P), decide (2 ∈ P), decide (3 ∈ P)] a ≠
          ![decide ((0 : Fin 4) ∈ P), decide (1 ∈ P), decide (2 ∈ P), decide (3 ∈ P)] b →
        (a ∈ P ↔ b ∉ P) := by
      have hvec : ∀ k : Fin 4, ![decide ((0 : Fin 4) ∈ P), decide (1 ∈ P), decide (2 ∈ P),
          decide (3 ∈ P)] k = decide (k ∈ P) := fun k => by fin_cases k <;> rfl
      intro a b h
      rw [hvec, hvec, ne_eq, decide_eq_decide] at h
      tauto
    have hu := signs_of_cut (p2 := decide (2 ∈ P)) (p3 := decide (3 ∈ P)) (u := fun k => decide (0 < c k)) hP
      (fun a b hlt h1 h2 hne => (hkeep a b hlt h1 h2 (hsep a b hne)).1)
      ⟨i₀, j, by simp [hc₀.not_gt, hcj]⟩
    have hv := signs_of_cut (p2 := decide (2 ∈ P)) (p3 := decide (3 ∈ P)) (u := fun k => decide (0 < d k)) hP
      (fun a b hlt h1 h2 hne => (hkeep a b hlt h1 h2 (hsep a b hne)).2)
      ⟨i₀, j, by simp [hd₀.not_gt, hdj]⟩
    have hb : ∀ x x0 y y0 : Bool, (x = x0 ↔ y = y0) → x0 = y0 → x = y := by decide
    have hb' : ∀ x x0 y y0 : Bool, (x = x0 ↔ y = y0) → x = y → x0 = y0 := by decide
    refine hi (decide_eq_decide.1 (hb _ _ _ _ ((hu i).trans (hv i).symm)
      (hb' _ _ _ _ ((hu i₀).trans (hv i₀).symm) ?_)))
    simp [hc₀.not_gt, hd₀.not_gt]

/-! ### Normal isotopy -/

theorem isNormallyIsotopic_refl {τ : Type*} (g : TetrahedralGluing τ) (S : Set g.space) :
    g.IsNormallyIsotopic S S :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, fun _ => rfl, by simp, fun _ _ _ => by simp⟩

theorem isNormallyIsotopic_stretch :
    doubleGluing.IsNormallyIsotopic (doubleLink 0 2) (doubleLink 0 (4 / 3)) := by
  let k : unitInterval → {k : ℝ // 0 < k} := fun s => ⟨1 - 2 / 3 * s.1, by linarith [s.2.2]⟩
  have hk : Continuous k := Continuous.subtype_mk (by fun_prop) _
  refine ⟨fun s => doubleStretchHomeo (k s), continuous_doubleStretch hk, fun p => ?_, ?_,
    fun s t F => doubleStretch_image_simplexSet (k s) t F⟩
  · obtain ⟨⟨t, x⟩⟩ := p
    refine congrArg (fun y => Quot.mk doubleGluing.Glued ⟨t, y⟩) (Subtype.ext (funext fun i => ?_))
    change (stretch (k 0) x : Fin 4 → ℝ) i = _
    have h1 : (k 0).1 = 1 := by simp [k]
    simp [stretch_apply, h1]
    rfl
  · have hk1 : (k 1).1 = 1 / 3 := by simp [k]; norm_num
    have key : ∀ x : stdSimplex ℝ (Fin 4),
        stretch (k 1) x ∈ cornerTriangle 0 (4 / 3) ↔ x ∈ cornerTriangle 0 2 := fun x => by
      have := (stretch_pos (k 1).2 x).ne'
      rw [mem_cornerTriangle, mem_cornerTriangle, stretch_apply, if_pos rfl]
      rw [hk1] at this ⊢
      have h3 : 0 < (x : Fin 4 → ℝ) 0 + 1 / 3 * (1 - (x : Fin 4 → ℝ) 0) := by
        have := stretch_pos (k := 1 / 3) (by norm_num) x
        exact this
      rw [mul_div_assoc', div_eq_iff h3.ne']
      constructor <;> intro h <;> linarith
    ext p
    constructor
    · rintro ⟨⟨⟨t, x⟩⟩, hx, rfl⟩
      exact (key x).2 hx
    · intro hp
      obtain ⟨q, rfl⟩ := (doubleStretchHomeo (k 1)).surjective p
      obtain ⟨⟨t, x⟩⟩ := q
      exact ⟨_, (key x).1 hp, rfl⟩

/-- A normal isotopy keeps the edges that a surface meets. -/
theorem isotopic_meets_simplex {τ : Type*} {g : TetrahedralGluing τ} {S S' : Set g.space}
    (h : g.IsNormallyIsotopic S S') (t : τ) (F : Finset (Fin 4)) :
    (S ∩ g.simplexSet t F).Nonempty ↔ (S' ∩ g.simplexSet t F).Nonempty := by
  obtain ⟨H, -, -, rfl, hF⟩ := h
  conv_rhs => rw [← hF 1 t F, ← image_inter (H 1).injective, image_nonempty]

theorem not_isNormallyIsotopic_other_corner :
    ¬ doubleGluing.IsNormallyIsotopic (doubleLink 0 2) (doubleLink 1 2) := fun h => by
  have h2 := (isotopic_meets_simplex h 0 {0, 2}).1
    ⟨linkPoint 2, by rw [linkPoint, mem_doubleLink_mk, mem_cornerTriangle,
        edgePoint_apply_left (show (0 : Fin 4) ≠ 2 by decide)]; norm_num,
      _, fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact edgePoint_mem 0 2 _ _ _ i hi.1 hi.2, rfl⟩
  obtain ⟨_, hp, x, hx, rfl⟩ := h2
  rw [mem_doubleLink_mk, mem_cornerTriangle] at hp
  have := hx 1 (by decide)
  rw [this] at hp
  norm_num at hp

theorem not_isNormallyIsotopic_empty :
    ¬ doubleGluing.IsNormallyIsotopic (doubleLink 0 2) ∅ := fun h => by
  obtain ⟨H, -, -, hH, -⟩ := h
  have hmem : linkPoint 2 ∈ doubleLink 0 2 := by
    rw [linkPoint, mem_doubleLink_mk, mem_cornerTriangle,
      edgePoint_apply_left (show (0 : Fin 4) ≠ 2 by decide)]
    norm_num
  exact (hH ▸ mem_image_of_mem (H 1) hmem : H 1 (linkPoint 2) ∈ (∅ : Set doubleGluing.space))

/-- Nothing but the empty set is normally isotopic to the empty set. -/
theorem isotopic_to_empty : ∀ (g : TetrahedralGluing (Fin 2)) (S : Set g.space),
    g.IsNormallyIsotopic ∅ S → S = ∅ := fun g S h => by
  obtain ⟨H, -, -, hH, -⟩ := h
  rw [← hH, image_empty]

/-! ### Weight, and surfaces of finitely many tetrahedra -/

/-- The whole space has infinite weight, in every gluing: an edge has infinitely many points. -/
theorem surfaceWeight_univ : ∀ g : TetrahedralGluing (Fin 2), g.surfaceWeight univ = ⊤ := by
  intro g
  by_contra hne
  have hle := g.encard_inter_edgeOf_le_surfaceWeight univ 0 (show (0 : Fin 4) ≠ 1 by decide)
  obtain ⟨w, hw⟩ := ENat.ne_top_iff_exists.1 hne
  have hfin : (g.tetrahedronPart 0 univ ∩ edgeOf (0 : Fin 4) 1).Finite :=
    finite_of_encard_le_coe (k := 24 * w) (by rw [← hw] at hle; exact_mod_cast hle)
  have : Infinite (Icc (0 : ℝ) 1) := (Icc_infinite zero_lt_one).to_subtype
  refine (infinite_range_of_injective (f := fun s : Icc (0 : ℝ) 1 =>
    edgePoint (0 : Fin 4) 1 s.1 s.2.1 s.2.2) fun s s' h => Subtype.ext ?_) (hfin.subset ?_)
  · have h' := congrArg (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) 0) h
    simpa [edgePoint_apply] using h'
  · rintro _ ⟨s, rfl⟩
    exact ⟨trivial, edgePoint_mem 0 1 _ _ _⟩

/-- A normal surface of finitely many tetrahedra has finite weight. -/
theorem surfaceWeight_ne_top {τ : Type*} [Finite τ] (g : TetrahedralGluing τ) {S : Set g.space}
    (h : g.IsNormalSurface S) : g.surfaceWeight S ≠ ⊤ := by
  rw [surfaceWeight, encard_ne_top_iff, inter_iUnion]
  refine finite_iUnion fun t => ?_
  rw [inter_iUnion₂]
  refine finite_iUnion fun F => finite_iUnion fun hF => ?_
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hF
  obtain ⟨D, hfin, -, hD, hU⟩ := h t
  refine ((hfin.biUnion fun d hd => ((hD d hd).inter_edgeOf_subsingleton hab).finite).image
    fun x => Quot.mk g.Glued ⟨t, x⟩).subset ?_
  rintro _ ⟨hp, x, hx, rfl⟩
  obtain ⟨d, hd, hxd⟩ := hU.symm.subset hp
  exact ⟨x, mem_iUnion₂.2 ⟨d, hd, hxd, fun i ha hb => hx i (by simp [ha, hb])⟩, rfl⟩

/-- Weights of surfaces that do not meet add up. -/
theorem surfaceWeight_union {τ : Type*} (g : TetrahedralGluing τ) {S S' : Set g.space}
    (h : Disjoint S S') :
    g.surfaceWeight (S ∪ S') = g.surfaceWeight S + g.surfaceWeight S' := by
  rw [surfaceWeight, union_inter_distrib_right,
    encard_union_eq (h.mono inter_subset_left inter_subset_left)]
  rfl

/-- Normally isotopic sets have the same weight. -/
theorem surfaceWeight_isotopic {τ : Type*} {g : TetrahedralGluing τ} {S S' : Set g.space}
    (h : g.IsNormallyIsotopic S S') : g.surfaceWeight S' = g.surfaceWeight S := by
  obtain ⟨H, -, -, hH, hF⟩ := h
  have hU : H 1 '' ⋃ (t : τ) (F : Finset (Fin 4)) (_ : F.card = 2), g.simplexSet t F =
      ⋃ (t : τ) (F : Finset (Fin 4)) (_ : F.card = 2), g.simplexSet t F := by
    simp only [image_iUnion, hF]
  rw [surfaceWeight, surfaceWeight, ← hH]
  conv_lhs => rw [← hU]
  rw [← image_inter (H 1).injective, (H 1).injective.encard_image]

/-- A normal surface of finitely many tetrahedra is closed in the glued space. -/
theorem isClosed_normalSurface {τ : Type*} [Finite τ] (g : TetrahedralGluing τ)
    {S : Set g.space} (h : g.IsNormalSurface S) : IsClosed S := by
  refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sigma_iff.2 fun t => ?_)
  obtain ⟨F, hfin, -, hD, hU⟩ := h t
  change IsClosed (g.tetrahedronPart t S)
  rw [← hU, sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion fun D hd => (hD D hd).isClosed

/-- Two parallel links of a corner have weight six. -/
theorem surfaceWeight_two_links :
    doubleGluing.surfaceWeight (doubleLink 0 2 ∪ doubleLink 0 (4 / 3)) = 6 := by
  have h : Disjoint (doubleLink 0 2) (doubleLink 0 (4 / 3)) := disjoint_left.2 fun p hp hp' => by
    obtain ⟨⟨t, x⟩⟩ := p
    rw [mem_doubleLink_mk, mem_cornerTriangle] at hp hp'
    linarith
  rw [surfaceWeight_union _ h, surfaceWeight_isotopic isNormallyIsotopic_stretch,
    surfaceWeight_link]
  rfl

/-- The point in the middle of an edge of the doubled tetrahedron. -/
def midPoint (a b : Fin 4) : doubleGluing.space :=
  Quot.mk _ ⟨0, edgePoint a b (1 / 2) (by norm_num) (by norm_num)⟩

/-- The middle of an edge does not depend on the order of its ends. -/
theorem midPoint_comm (a b : Fin 4) : midPoint a b = midPoint b a := by
  unfold midPoint
  congr 2
  refine Subtype.ext (funext fun i => ?_)
  simp [edgePoint]
  ring

/-- The coordinates of the middle of an edge are one half at its ends and zero elsewhere. -/
theorem doubleCoord_midPoint {a b : Fin 4} (hab : a ≠ b) (i : Fin 4) :
    (doubleCoord (midPoint a b) : Fin 4 → ℝ) i = if i = a ∨ i = b then 1 / 2 else 0 := by
  show (edgePoint a b (1 / 2) (by norm_num) (by norm_num) : Fin 4 → ℝ) i = _
  rw [edgePoint_apply]
  rcases eq_or_ne i a with rfl | ha
  · simp [hab]
  rcases eq_or_ne i b with rfl | hb
  · norm_num [ha]
  · simp [ha, hb]

/-- The doubled middle square, which links the edge `01`, has weight four. -/
theorem surfaceWeight_square : doubleGluing.surfaceWeight (doubleSet middleSquare) = 4 := by
  have hset : doubleSet middleSquare ∩ ⋃ (t : Fin 2) (F : Finset (Fin 4)) (_ : F.card = 2),
      doubleGluing.simplexSet t F = {midPoint 0 2, midPoint 0 3, midPoint 1 2, midPoint 1 3} := by
    apply Subset.antisymm
    · rintro p ⟨hp, hp'⟩
      simp only [mem_iUnion] at hp'
      obtain ⟨t, F, hF, x, hx, rfl⟩ := hp'
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hF
      have hxe : x ∈ edgeOf a b := fun i ha hb => hx i (by simp [ha, hb])
      have hm : affineValue ![-1, -1, 1, 1] x = 0 := hp
      obtain ⟨c, hca, hcb⟩ := (show ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b by decide) a b
      show (Quot.mk doubleGluing.Glued ⟨t, x⟩ : doubleGluing.space) ∈ _
      rw [mk_eq_of_zero (hxe c hca hcb) t 0]
      have he := eq_edgePoint_of_mem hab hxe
      rw [he, affineValue_edgePoint] at hm
      have hhalf : (x : Fin 4 → ℝ) a = 1 / 2 ∧
          (![-1, -1, 1, 1] a : ℝ) + ![-1, -1, 1, 1] b = 0 := by
        revert hm hab
        fin_cases a <;> fin_cases b <;> simp <;> intros <;> linarith
      have hx' : x = edgePoint a b (1 / 2) (by norm_num) (by norm_num) := by
        rw [he]; congr 1; exact hhalf.1
      rw [hx']
      show midPoint a b ∈ _
      have h2 := hhalf.2
      fin_cases a <;> fin_cases b <;> first
        | (norm_num at h2; done)
        | simp [midPoint_comm 2 0, midPoint_comm 3 0, midPoint_comm 2 1, midPoint_comm 3 1]
    · intro p hp
      obtain ⟨a, b, hab, hm, rfl⟩ : ∃ a b : Fin 4, a ≠ b ∧
          (![-1, -1, 1, 1] a : ℝ) + ![-1, -1, 1, 1] b = 0 ∧ p = midPoint a b := by
        simp only [mem_insert_iff, mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          exact ⟨_, _, by decide, by simp, rfl⟩
      refine ⟨?_, mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨{a, b}, mem_iUnion.2
        ⟨Finset.card_pair hab, _, ?_, rfl⟩⟩⟩⟩
      · show affineValue ![-1, -1, 1, 1]
          (edgePoint a b (1 / 2) (by norm_num) (by norm_num)) = 0
        rw [affineValue_edgePoint]
        linarith
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact edgePoint_mem a b _ _ _ i hi.1 hi.2
  have hne : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → ¬((c = a ∨ c = b) ∧ (d = a ∨ d = b)) →
      midPoint a b ≠ midPoint c d := by
    intro a b c d hab hcd h e
    have key := fun i => congrArg (fun p => (doubleCoord p : Fin 4 → ℝ) i) e
    simp only [doubleCoord_midPoint hab, doubleCoord_midPoint hcd] at key
    rcases not_and_or.1 h with h | h
    · have := key c; simp [h] at this
    · have := key d; simp [h] at this
  rw [surfaceWeight, hset, encard_insert_of_notMem, encard_insert_of_notMem, encard_pair]
  · rfl
  · exact hne _ _ _ _ (by decide) (by decide) (by decide)
  all_goals
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
  · exact ⟨hne _ _ _ _ (by decide) (by decide) (by decide),
      hne _ _ _ _ (by decide) (by decide) (by decide)⟩
  · exact ⟨hne _ _ _ _ (by decide) (by decide) (by decide),
      hne _ _ _ _ (by decide) (by decide) (by decide),
      hne _ _ _ _ (by decide) (by decide) (by decide)⟩

/-- No edge of the doubled tetrahedron is glued to itself reversed. -/
theorem hasNoReversedEdge_double : doubleGluing.HasNoReversedEdge := fun t i j hij h =>
  hij (Prod.mk.inj (congrArg (Quot.lift (fun x : Fin 2 × Fin 4 × Fin 4 => x.2)
    fun x y hxy => by obtain ⟨a, -, -, rfl⟩ := hxy; rfl) h)).1

/-- The doubled middle square is a normal 2-sphere around the edge `01`. -/
theorem square_sphere :
    Nonempty (doubleSet middleSquare ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let x : Fin 2 × Fin 10 → ℕ := fun p => if p.2 = 4 then 1 else 0
  have hx : doubleGluing.HasPieceCoordinates (doubleSet middleSquare) x := fun t => by
    refine ⟨fun _ => middleSquare, ?_, ?_, ?_⟩
    · rintro ⟨k, j⟩
      by_cases hk : k = 4
      · subst hk; exact isDiscSeparating_middleSquare
      · exact absurd j.2 (by simp [x, hk])
    · rintro ⟨k, j⟩ ⟨l, i⟩ hne
      have hj := j.2; have hi := i.2
      simp only [x] at hj hi
      rcases eq_or_ne k 4 with rfl | hk
      · rcases eq_or_ne l 4 with rfl | hl
        · simp at hj hi
          exact absurd (by congr 1; exact Fin.ext (by omega)) hne
        · simp [hl] at hi
      · simp [hk] at hj
    · ext y
      simp only [mem_iUnion]
      exact ⟨fun hy => ⟨⟨4, ⟨0, by simp [x]⟩⟩, hy⟩, fun ⟨_, hy⟩ => hy⟩
  refine (hx.nonempty_homeomorph_sphere_iff hasNoReversedEdge_double
    (by decide)).2 ⟨⟨⟨(0, 4), by simp [x]⟩, fun p q hp hq => ?_⟩, ?_⟩
  · have key : ∀ r : Fin 2 × Fin 10 × ℕ, r.2.2 < x (r.1, r.2.1) → r = (r.1, 4, 0) := fun r hr => by
      obtain ⟨t, k, i⟩ := r
      simp only [x] at hr
      split_ifs at hr with h <;> simp_all
    rw [key p hp, key q hq]
    by_cases h : p.1 = q.1
    · rw [h]
    · refine .single ⟨0, 1, 0, by decide, ⟨by simp [x], (by decide : arcNumber 4 0 1 = 1), ?_⟩, ?_,
        ⟨by simp [x], ?_, ?_⟩⟩
      · simp [pieceLayer, x]
      · show q.1 = p.1.rev
        revert h; generalize p.1 = a; generalize q.1 = b; revert a b; decide
      · show arcNumber 4 0 1 = 1
        decide
      · simp [pieceLayer, x, doubleGluing]
  · have hw := hx.surfaceWeight_eq_coordinateWeight hasNoReversedEdge_double
      (w := 4) surfaceWeight_square.symm
    rw [HasEulerCharacteristic, ← hw]
    decide

/-! ### Surfaces miss the vertices, in every gluing -/

/-- A corner is no point of a normal disc. -/
theorem normalDisc_misses_corners : ∀ (D : Set (stdSimplex ℝ (Fin 4))) (a : Fin 4),
    IsNormalDisc D → (⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ : stdSimplex ℝ (Fin 4)) ∉ D :=
  fun _ a h => h.cornerPoint_notMem a

theorem normalPieces_misses_corners {A : Set (stdSimplex ℝ (Fin 4))} (h : IsNormalPieces A)
    (a : Fin 4) : cornerPoint a ∉ A := by
  obtain ⟨F, -, -, hnd, rfl⟩ := h
  rintro ⟨D, hD, hx⟩
  exact (hnd D hD).cornerPoint_notMem a hx

theorem normalSurface_misses_vertices : ∀ (g : TetrahedralGluing (Fin 2)) (S : Set g.space),
    g.IsNormalSurface S → ∀ t a, g.vertex t a ∉ S :=
  fun _ _ h t a => normalPieces_misses_corners (h t) a

theorem almostNormalSurface_misses_vertices : ∀ (g : TetrahedralGluing (Fin 2)) (S : Set g.space),
    g.IsAlmostNormalSurface S → ∀ t a, g.vertex t a ∉ S := by
  rintro g S ⟨t₀, A, B, hA, hB, -, hU, hrest⟩ t a
  by_cases ht : t = t₀
  · subst ht
    intro hmem
    rcases (hU ▸ hmem : cornerPoint a ∈ A ∪ B) with h | h
    · rcases hA with hA | hA <;> exact hA.cornerPoint_notMem a h
    · exact normalPieces_misses_corners hB a h
  · exact normalPieces_misses_corners (hrest t ht) a

theorem octagonalSurface_misses_vertices : ∀ (g : TetrahedralGluing (Fin 2)) (S : Set g.space),
    g.IsOctagonalAlmostNormalSurface S → ∀ t a, g.vertex t a ∉ S :=
  fun g S ⟨t₀, A, B, hA, h⟩ =>
    almostNormalSurface_misses_vertices g S ⟨t₀, A, B, Or.inl hA, h⟩

/-- A vertex link stays off the edges whose ends are at other vertices. -/
theorem vertexLink_avoids_far_edge : ∀ (g : TetrahedralGluing (Fin 2)) (v : g.space)
    (S : Set g.space) (t : Fin 2) (a b : Fin 4), g.IsVertexLink v S → a ≠ b →
      g.vertex t a ≠ v → g.vertex t b ≠ v →
        ¬ (g.tetrahedronPart t S ∩
          {x | ∀ i : Fin 4, i ≠ a → i ≠ b → (x : Fin 4 → ℝ) i = 0}).Nonempty := by
  rintro g v S t a b ⟨-, hS⟩ hab ha hb ⟨x, hx, hxe⟩
  obtain ⟨D, hD, hD0, -, hU⟩ := hS t
  rw [hU] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  by_cases hiv : g.vertex t i = v
  · have := ((hD i hiv).inter_edgeOf_nonempty_iff hab).1 ⟨x, hi, hxe⟩
    simp only [Finset.mem_singleton] at this
    have hai : a ≠ i := fun e => ha (e ▸ hiv)
    have hbi : b ≠ i := fun e => hb (e ▸ hiv)
    exact hai (this.2 hbi)
  · rw [hD0 i hiv] at hi
    exact hi

/-! ### The list of numbers -/

theorem numberList_zero : ∀ g : TetrahedralGluing (Fin 0), g.numberList = [0] := fun _ => rfl


theorem natListCode_numberList {n : ℕ} (g : TetrahedralGluing (Fin n)) :
    Complexity.natListCode g.numberList = g.toPartialGluing.code := rfl

theorem numberList_double :
    doubleGluing.numberList = [2, 1, 1, 0, 0, 1, 2, 3, 1, 1, 1, 0, 1, 2, 3, 1, 1, 2, 0, 1, 2, 3,
      1, 1, 3, 0, 1, 2, 3, 1, 0, 0, 0, 1, 2, 3, 1, 0, 1, 0, 1, 2, 3, 1, 0, 2, 0, 1, 2, 3,
      1, 0, 3, 0, 1, 2, 3] := rfl

/-- The entries run tetrahedron by tetrahedron: the eighth number after the count begins the
entry of the second face of the first tetrahedron, whatever the number of tetrahedra. -/
theorem numberList_second_face : ∀ g : TetrahedralGluing (Fin 2),
    (g.numberList.drop 8).take 3 = [1, (g.partner (0, 1)).1.val, (g.partner (0, 1)).2.val] :=
  fun g => by
    simp [TetrahedralGluing.numberList, TetrahedralGluing.toPartialGluing, PartialGluing.faceEntry,
      List.finRange_succ]

/-- One tetrahedron whose faces opposite the corners 0 and 1, and those opposite 2 and 3, are glued
by the cyclic permutation `a ↦ a + 1` of the labels and its inverse. -/
def cyclicGluing : TetrahedralGluing (Fin 1) where
  partner f := (0, ![1, 0, 3, 2] f.2)
  vertexMap f := ![finRotate 4, (finRotate 4)⁻¹, finRotate 4, (finRotate 4)⁻¹] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The entry of a face names the partner face, not the face, and carries the labels of the face
to those of the partner: where the bijection is no involution the two directions differ. -/
theorem numberList_cyclic :
    cyclicGluing.numberList = [1, 1, 0, 1, 1, 2, 3, 0, 1, 0, 0, 3, 0, 1, 2, 1, 0, 3, 1, 2, 3, 0,
      1, 0, 2, 3, 0, 1, 2] := by decide

/-- The list of the gluing of one tetrahedron: for each face its partner and the images of the four
labels, which are not their own inverses. -/
theorem numberList_oneGluing : oneGluing.numberList =
    [1, 1, 0, 3, 3, 0, 1, 2, 1, 0, 2, 0, 2, 1, 3, 1, 0, 1, 0, 2, 1, 3, 1, 0, 0, 1, 2, 3, 0] := rfl

/-- The seven numbers of the face opposite the corner `a` of the tetrahedron `t` are a one, the
partner and the images of the corners in order. -/
theorem numberList_face : ∀ (n : ℕ) (g : TetrahedralGluing (Fin n)) (t : Fin n) (a b : Fin 4),
    g.numberList.getD (1 + (7 * (4 * t.val + a.val) + 1)) 0 = (g.partner (t, a)).1.val ∧
      g.numberList.getD (1 + (7 * (4 * t.val + a.val) + 2)) 0 = (g.partner (t, a)).2.val ∧
        g.numberList.getD (1 + (7 * (4 * t.val + a.val) + (3 + b.val))) 0 =
          (g.vertexMap (t, a) b).val := by
  intro n g t a b
  rw [g.getD_numberList t a 1 (by norm_num), g.getD_numberList t a 2 (by norm_num),
    g.getD_numberList t a (3 + b) (by omega)]
  refine ⟨rfl, rfl, ?_⟩
  fin_cases b <;> rfl

/-- The list determines the gluing. -/
theorem numberList_injective_test : ∀ (n : ℕ) (g g' : TetrahedralGluing (Fin n)),
    g.numberList = g'.numberList → g = g' :=
  fun _ _ _ h => numberList_injective h

/-! ### Coordinates and vectors -/

/-- A surface has one vector of piece coordinates. -/
theorem hasPieceCoordinates_unique {τ : Type} (g : TetrahedralGluing τ) {S : Set g.space}
    {x y : τ × Fin 10 → ℕ} (hx : g.HasPieceCoordinates S x) (hy : g.HasPieceCoordinates S y) :
    x = y :=
  HasPieceCoordinates.unique g hx hy

/-- Without octagons, squares of two different types do not live in one tetrahedron. -/
theorem hasPieceCoordinates_compatible {τ : Type} (g : TetrahedralGluing τ) {S : Set g.space}
    {x : τ × Fin 10 → ℕ} (hx : g.HasPieceCoordinates S x)
    (ho : ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0) (t : τ) {k l : Fin 10} (hk : 4 ≤ k.val)
    (hl : 4 ≤ l.val) (hkl : k ≠ l) : x (t, k) = 0 ∨ x (t, l) = 0 :=
  HasPieceCoordinates.isCompatible g hx
    (fun t => by simp [fun j : Fin 3 => ho t (j.natAdd 7) (by simp)]) t k l hk hl hkl

/-- Piece coordinates solve the matching equations: on both sides of a glued face equally many
arcs cut off corresponding corners. -/
theorem hasPieceCoordinates_matching {τ : Type} (g : TetrahedralGluing τ) {S : Set g.space}
    {x : τ × Fin 10 → ℕ} (hx : g.HasPieceCoordinates S x) (f : τ × Fin 4) (b : Fin 4) :
    arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b) :=
  g.arcSum_eq_of_hasPieceCoordinates hx f b

/-- Link: in a gluing with the face pairings of glued tetrahedra `T`, the normal surfaces are those
of the vectors `TuraevViro.GluedTetrahedra.NormalSurface`: each vector has a surface, unique up to
normal isotopy, and each surface has one vector. -/
theorem normalSurface_vectors {M : Type*} [TopologicalSpace M]
    (T : TuraevViro.GluedTetrahedra M) :
    ∃ g : TetrahedralGluing T.Tet,
      (∀ f, g.partner (T.side (f, false)) = T.side (f, true) ∧
        g.vertexMap (T.side (f, false)) = T.perm f) ∧
      (∀ N : T.NormalSurface, ∃ S, g.IsNormalSurface S ∧
        g.HasPieceCoordinates S N.pieceCoordinates ∧
        ∀ S', g.HasPieceCoordinates S' N.pieceCoordinates → g.IsNormallyIsotopic S S') ∧
      ∀ S, g.IsNormalSurface S →
        ∃! N : T.NormalSurface, g.HasPieceCoordinates S N.pieceCoordinates := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  exact ⟨g, hg, TuraevViro.GluedTetrahedra.NormalSurface.exists_isNormalSurface hg,
    fun _ hS => TuraevViro.GluedTetrahedra.NormalSurface.existsUnique_hasPieceCoordinates hg hS⟩

/-! ### A vertex at two corners of one tetrahedron -/

/-- A vertex link is a normal surface. -/
theorem vertexLink_isNormalSurface {τ : Type} (g : TetrahedralGluing τ) {v : g.space}
    {S : Set g.space} (h : g.IsVertexLink v S) : g.IsNormalSurface S :=
  IsVertexLink.isNormalSurface g h

/-- The sum of the first two coordinates on the folded tetrahedron. -/
def foldPairSum : foldGluing.space → ℝ :=
  Quot.lift (fun p => (p.2 : Fin 4 → ℝ) 0 + (p.2 : Fin 4 → ℝ) 1) fun p q h => by
    obtain ⟨t, x⟩ := p
    obtain ⟨t', y⟩ := q
    obtain ⟨a, -, -, hc⟩ := h
    have e0 := hc 0
    have e1 := hc 1
    fin_cases a <;> simp [foldGluing, Equiv.swap_apply_def] at e0 e1 <;> simp only [e0, e1] <;> ring

/-- The link of the vertex at the corners `0` and `1` of the folded tetrahedron. -/
def foldLink : Set foldGluing.space :=
  {p | Quot.lift (fun q : Σ _ : Fin 1, stdSimplex ℝ (Fin 4) =>
    q.2 ∈ cornerTriangle 0 (3 / 2) ∪ cornerTriangle 1 (3 / 2)) (fun p q h => by
      obtain ⟨t, x⟩ := p
      obtain ⟨t', y⟩ := q
      obtain ⟨a, -, -, hc⟩ := h
      have e0 := hc 0
      have e1 := hc 1
      apply propext
      simp only [mem_union, mem_cornerTriangle]
      fin_cases a <;> simp [foldGluing, Equiv.swap_apply_def] at e0 e1 <;>
        simp only [e0, e1] <;> tauto) p}

/-- In the folded tetrahedron the corners `0` and `1` are one vertex, and its link is a triangle
at each of them, the two disjoint. -/
theorem isVertexLink_foldLink :
    foldGluing.vertex 0 1 = foldGluing.vertex 0 0 ∧
      foldGluing.IsVertexLink (foldGluing.vertex 0 0) foldLink := by
  have h10 : foldGluing.vertex 0 1 = foldGluing.vertex 0 0 :=
    Quot.sound ⟨0, by simp, rfl, fun c => by
      fin_cases c <;> simp [foldGluing, Equiv.swap_apply_def]⟩
  have hfar : ∀ a : Fin 4, a = 2 ∨ a = 3 → foldGluing.vertex 0 a ≠ foldGluing.vertex 0 0 := by
    intro a ha e
    have := congrArg foldPairSum e
    rcases ha with rfl | rfl <;>
      simp [foldPairSum, TetrahedralGluing.vertex] at this
  refine ⟨h10, ⟨0, 0, rfl⟩, fun t => ?_⟩
  obtain rfl := Subsingleton.elim t 0
  refine ⟨![cornerTriangle 0 (3 / 2), cornerTriangle 1 (3 / 2), ∅, ∅], fun a ha => ?_,
    fun a ha => ?_, ?_, ?_⟩
  · fin_cases a
    · exact isDiscSeparating_cornerTriangle 0 (by norm_num)
    · exact isDiscSeparating_cornerTriangle 1 (by norm_num)
    · exact absurd ha (hfar 2 (Or.inl rfl))
    · exact absurd ha (hfar 3 (Or.inr rfl))
  · fin_cases a
    · exact absurd rfl ha
    · exact absurd h10 ha
    · rfl
    · rfl
  · have hd : Disjoint (cornerTriangle 0 (3 / 2)) (cornerTriangle 1 (3 / 2)) :=
      Set.disjoint_left.2 fun x h h' => by
        rw [mem_cornerTriangle] at h h'
        have hs := coord_sum x
        rw [Fin.sum_univ_four] at hs
        linarith [coord_nonneg x 2, coord_nonneg x 3]
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> first | exact hd | exact hd.symm
  · ext x
    simp [foldLink, tetrahedronPart, Fin.exists_fin_succ]

/-- Two corners of a tetrahedron at the linked vertex give two points on the edge between them:
the triangles of a link do not meet. -/
theorem vertexLink_edge_twice : ∀ (g : TetrahedralGluing (Fin 1)) (v : g.space) (S : Set g.space)
    (a b : Fin 4), g.IsVertexLink v S → a ≠ b → g.vertex 0 a = v → g.vertex 0 b = v →
      ¬ (g.tetrahedronPart 0 S ∩
        {x | ∀ i : Fin 4, i ≠ a → i ≠ b → (x : Fin 4 → ℝ) i = 0}).Subsingleton := by
  rintro g v S a b ⟨-, hS⟩ hab ha hb hsub
  obtain ⟨D, hD, -, hdis, hU⟩ := hS 0
  obtain ⟨x, hx, hxe⟩ := ((hD a ha).inter_edgeOf_nonempty_iff hab).2
    (by simp [Ne.symm hab])
  obtain ⟨y, hy, hye⟩ := ((hD b hb).inter_edgeOf_nonempty_iff hab).2
    (by simp [hab])
  have hxy : x = y := hsub ⟨hU ▸ mem_iUnion.2 ⟨a, hx⟩, hxe⟩ ⟨hU ▸ mem_iUnion.2 ⟨b, hy⟩, hye⟩
  exact Set.disjoint_left.1 (hdis hab) hx (hxy ▸ hy)

end

end TetrahedralGluing.GluingSanity
