import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleSymmetry

/-!
# The square made of two standard triangles

The unit square is cut by the anti-diagonal into the standard triangle and a triangle that an
affine map carries onto the standard one. Turns of the standard triangle and changes of parameter
along its third side, coned from the opposite corner, serve to glue two faces into such a square.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- The closed unit square. -/
def quadSquare : Set EuclideanPlane := {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1}

/-- The open unit square. -/
def openQuadSquare : Set EuclideanPlane := {z | 0 < z 0 ∧ z 0 < 1 ∧ 0 < z 1 ∧ z 1 < 1}

/-- The corners of the unit square, anticlockwise from the origin. -/
def squareVertex : Fin 4 → EuclideanPlane :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1,
    EuclideanSpace.single 1 1]

/-- The turn of the standard triangle that moves each corner `d` places anticlockwise. -/
def triangleTurn (d : Fin 3) (z : EuclideanPlane) : EuclideanPlane :=
  stdTriangleVertex d + planeFrameMap (stdTriangleVertex (1 + d) - stdTriangleVertex d)
    (stdTriangleVertex (2 + d) - stdTriangleVertex d) z

/-- The point reflection of the square, or for `b = true` its mirror in the anti-diagonal; either
carries the upper triangle onto the standard one. -/
def squareFold (b : Bool) (z : EuclideanPlane) : EuclideanPlane :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 -
    if b then planeFrameMap (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) z else z

/-- A change of parameter along the third side, extended to the triangle along the segments from
the origin. -/
def seamCone (θ : ℝ → ℝ) (z : EuclideanPlane) : EuclideanPlane :=
  ((z 0 + z 1) * (1 - θ (z 1 / (z 0 + z 1)))) • EuclideanSpace.single 0 1 +
    ((z 0 + z 1) * θ (z 1 / (z 0 + z 1))) • EuclideanSpace.single 1 1

/-- A point of the plane is given by its two coordinates. -/
lemma euclideanPlane_ext {z w : EuclideanPlane} (h₀ : z 0 = w 0) (h₁ : z 1 = w 1) : z = w := by
  ext i; fin_cases i <;> assumption

/-- The unit square is convex. -/
lemma convex_quadSquare : Convex ℝ quadSquare := by
  rintro z ⟨a₀, a₁, a₂, a₃⟩ w ⟨b₀, b₁, b₂, b₃⟩ s t hs ht hst
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> nlinarith

/-- The unit square is compact. -/
lemma isCompact_quadSquare : IsCompact quadSquare := by
  have h : quadSquare = stdTriangle ∪ squareFold false '' stdTriangle := by
    ext z
    constructor
    · rintro ⟨a₀, a₁, a₂, a₃⟩
      rcases le_total (z 0 + z 1) 1 with h | h
      · exact .inl ⟨a₀, a₂, h⟩
      · exact .inr ⟨squareFold false z, ⟨by simp [squareFold]; linarith,
          by simp [squareFold]; linarith, by simp [squareFold]; linarith⟩, by simp [squareFold]⟩
    · rintro (⟨a₀, a₁, a₂⟩ | ⟨w, ⟨a₀, a₁, a₂⟩, rfl⟩) <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (simp [squareFold]; linarith)
  rw [h]
  exact isCompact_stdTriangle.union (isCompact_stdTriangle.image
    (continuous_const.sub continuous_id))

/-- The interior of the unit square is the open square. -/
lemma interior_quadSquare : interior quadSquare = openQuadSquare := by
  have h : ∀ i : Fin 2, interior {z : EuclideanPlane | 0 ≤ z i ∧ z i ≤ 1} =
      {z | 0 < z i ∧ z i < 1} := fun i => by
    let l : EuclideanPlane →L[ℝ] ℝ := EuclideanSpace.proj i
    have ho : IsOpenMap l := l.isOpenMap fun r => ⟨EuclideanSpace.single i r, by simp [l]⟩
    rw [show {z : EuclideanPlane | 0 ≤ z i ∧ z i ≤ 1} = l ⁻¹' Icc 0 1 from rfl,
      ← ho.preimage_interior_eq_interior_preimage l.continuous, interior_Icc]
    rfl
  rw [show quadSquare = {z | 0 ≤ z 0 ∧ z 0 ≤ 1} ∩ {z | 0 ≤ z 1 ∧ z 1 ≤ 1} from
    Set.ext fun z => ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩⟩,
    interior_inter, h, h]
  exact Set.ext fun z => ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

/-- The coordinates along the sides of the unit square. -/
lemma squareSide_coord {k : Fin 4} {z : EuclideanPlane}
    (hz : z ∈ openSegment ℝ (squareVertex k) (squareVertex (k + 1))) :
    k = 0 ∧ 0 < z 0 ∧ z 0 < 1 ∧ z 1 = 0 ∨ k = 1 ∧ z 0 = 1 ∧ 0 < z 1 ∧ z 1 < 1 ∨
      k = 2 ∧ 0 < z 0 ∧ z 0 < 1 ∧ z 1 = 1 ∨ k = 3 ∧ z 0 = 0 ∧ 0 < z 1 ∧ z 1 < 1 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  fin_cases k <;> simp [squareVertex, hs, ht] <;> (try constructor) <;> linarith

/-- The four corners are different points. -/
lemma injective_squareVertex : Function.Injective squareVertex := by
  intro k l h
  have h₀ := congrArg (fun z : EuclideanPlane => z 0) h
  have h₁ := congrArg (fun z : EuclideanPlane => z 1) h
  fin_cases k <;> fin_cases l <;> first | rfl | (simp [squareVertex] at h₀ h₁)

/-- No corner lies on an open side of the square. -/
lemma squareVertex_notMem_side (k l : Fin 4) :
    squareVertex l ∉ openSegment ℝ (squareVertex k) (squareVertex (k + 1)) := fun h => by
  rcases squareSide_coord h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
    fin_cases l <;> simp [squareVertex] at h

/-- Different open sides of the square are disjoint. -/
lemma disjoint_squareSide {k l : Fin 4} (h : k ≠ l) :
    Disjoint (openSegment ℝ (squareVertex k) (squareVertex (k + 1)))
      (openSegment ℝ (squareVertex l) (squareVertex (l + 1))) := disjoint_left.2 fun z hk hl => by
  rcases squareSide_coord hk with ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ <;>
    rcases squareSide_coord hl with ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩ <;>
    first | exact h rfl | linarith [a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2]

/-- The boundary of the square consists of its four closed sides. -/
lemma frontier_quadSquare :
    frontier quadSquare = ⋃ k, segment ℝ (squareVertex k) (squareVertex (k + 1)) := by
  rw [isCompact_quadSquare.isClosed.frontier_eq, interior_quadSquare]
  ext z
  simp only [Set.mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨⟨a₀, a₁, a₂, a₃⟩, hn⟩
    by_contra! hout
    refine hn ⟨a₀.lt_of_ne fun e => hout 3 ?_, a₁.lt_of_ne fun e => hout 1 ?_,
      a₂.lt_of_ne fun e => hout 0 ?_, a₃.lt_of_ne fun e => hout 2 ?_⟩
    · exact ⟨z 1, 1 - z 1, a₂, by linarith, by ring,
        euclideanPlane_ext (by simp [squareVertex, ← e]) (by simp [squareVertex])⟩
    · exact ⟨1 - z 1, z 1, by linarith, a₂, by ring,
        euclideanPlane_ext (by simp [squareVertex, e]) (by simp [squareVertex])⟩
    · exact ⟨1 - z 0, z 0, by linarith, a₀, by ring,
        euclideanPlane_ext (by simp [squareVertex]) (by simp [squareVertex, ← e])⟩
    · exact ⟨z 0, 1 - z 0, a₀, by linarith, by ring,
        euclideanPlane_ext (by simp [squareVertex]) (by simp [squareVertex, e])⟩
  · rintro ⟨k, s, t, hs, ht, hst, rfl⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun ⟨b₀, b₁, b₂, b₃⟩ => ?_⟩ <;>
      fin_cases k <;> simp [squareVertex] at * <;> linarith

/-- The first coordinate of a turn. -/
lemma triangleTurn_zero (z : EuclideanPlane) : triangleTurn 0 z = z :=
  euclideanPlane_ext (by simp [triangleTurn, planeFrameMap_apply, stdTriangleVertex])
    (by simp [triangleTurn, planeFrameMap_apply, stdTriangleVertex])

/-- Two turns compose to the turn by their sum. -/
lemma triangleTurn_add (d e : Fin 3) (z : EuclideanPlane) :
    triangleTurn d (triangleTurn e z) = triangleTurn (d + e) z := by
  fin_cases d <;> fin_cases e <;>
    refine euclideanPlane_ext ?_ ?_ <;>
    simp [triangleTurn, planeFrameMap_apply, stdTriangleVertex, Fin.add_def] <;> ring

/-- A turn is continuous. -/
lemma continuous_triangleTurn (d : Fin 3) : Continuous (triangleTurn d) :=
  continuous_const.add (planeFrameMap _ _).continuous

/-- A turn permutes the closed triangle. -/
lemma triangleTurn_mem (d : Fin 3) {z : EuclideanPlane} (hz : z ∈ stdTriangle) :
    triangleTurn d z ∈ stdTriangle := by
  obtain ⟨a₀, a₁, a₂⟩ := hz
  fin_cases d <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [triangleTurn, planeFrameMap_apply, stdTriangleVertex, Fin.add_def] <;> linarith

/-- A turn permutes the open triangle. -/
lemma triangleTurn_mem_interior (d : Fin 3) {z : EuclideanPlane} (hz : z ∈ stdTriangleInterior) :
    triangleTurn d z ∈ stdTriangleInterior := by
  obtain ⟨a₀, a₁, a₂⟩ := hz
  fin_cases d <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [triangleTurn, planeFrameMap_apply, stdTriangleVertex, Fin.add_def] <;> linarith

/-- A turn moves each side path to that of the turned side. -/
lemma triangleTurn_sidePath (d k : Fin 3) (s : ℝ) :
    triangleTurn d (sidePath k s) = sidePath (k + d) s := by
  fin_cases d <;> fin_cases k <;>
    refine euclideanPlane_ext ?_ ?_ <;>
    simp [triangleTurn, planeFrameMap_apply, sidePath, stdTriangleVertex, Fin.add_def] <;> ring

/-- A turn carries each open side onto the turned side. -/
lemma triangleTurn_image_side (d k : Fin 3) :
    triangleTurn d '' stdTriangleSide k = stdTriangleSide (k + d) := by
  rw [← sidePath_image, ← sidePath_image, image_image]
  simp only [triangleTurn_sidePath]

/-- A turn preserves orientation. -/
lemma isOrientationPreservingAt_triangleTurn (d : Fin 3) (z : EuclideanPlane) :
    IsOrientationPreservingAt (triangleTurn d) z := by
  have hdet : (planeFrameMap (stdTriangleVertex (1 + d) - stdTriangleVertex d)
      (stdTriangleVertex (2 + d) - stdTriangleVertex d)).det = 1 := by
    rw [det_planeFrameMap]
    fin_cases d <;> simp [stdTriangleVertex, Fin.add_def]
  let L := (planeFrameMap (stdTriangleVertex (1 + d) - stdTriangleVertex d)
    (stdTriangleVertex (2 + d) - stdTriangleVertex d)).toContinuousLinearEquivOfDetNeZero
    (by rw [hdet]; exact one_ne_zero)
  exact (isOrientationPreservingAt_iff_det_pos (L := L)
    (((planeFrameMap _ _).hasFDerivAt).const_add _)
    (Eventually.of_forall fun _ => (continuous_triangleTurn d).continuousAt)).2
    (show 0 < (planeFrameMap _ _).det by rw [hdet]; exact one_pos)

/-- The coordinates of the folds. -/
lemma squareFold_apply (b : Bool) (z : EuclideanPlane) :
    squareFold b z 0 = 1 - z (if b then 1 else 0) ∧
      squareFold b z 1 = 1 - z (if b then 0 else 1) := by
  cases b <;> simp [squareFold, planeFrameMap_apply]

/-- A fold is an involution. -/
lemma squareFold_squareFold (b : Bool) (z : EuclideanPlane) : squareFold b (squareFold b z) = z :=
  by cases b <;> refine euclideanPlane_ext ?_ ?_ <;> simp [squareFold, planeFrameMap_apply]

/-- A fold is continuous. -/
lemma continuous_squareFold (b : Bool) : Continuous (squareFold b) := by
  cases b
  · exact continuous_const.sub continuous_id
  · exact continuous_const.sub (planeFrameMap _ _).continuous

/-- A fold carries the upper triangle of the square into the standard triangle and back. -/
lemma squareFold_mem_iff (b : Bool) (z : EuclideanPlane) :
    squareFold b z ∈ stdTriangle ↔ z 0 ≤ 1 ∧ z 1 ≤ 1 ∧ 1 ≤ z 0 + z 1 := by
  obtain ⟨e₀, e₁⟩ := squareFold_apply b z
  show 0 ≤ _ ∧ 0 ≤ _ ∧ _ ≤ (1 : ℝ) ↔ _
  rw [e₀, e₁]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
    rintro ⟨a, c, d⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A fold carries the open upper triangle of the square into the open triangle and back. -/
lemma squareFold_mem_interior_iff (b : Bool) (z : EuclideanPlane) :
    squareFold b z ∈ stdTriangleInterior ↔ z 0 < 1 ∧ z 1 < 1 ∧ 1 < z 0 + z 1 := by
  obtain ⟨e₀, e₁⟩ := squareFold_apply b z
  show 0 < _ ∧ 0 < _ ∧ _ < (1 : ℝ) ↔ _
  rw [e₀, e₁]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
    rintro ⟨a, c, d⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- On the anti-diagonal the point reflection reverses the parameter and the mirror keeps it. -/
lemma squareFold_sidePath (b : Bool) (s : ℝ) :
    squareFold b (sidePath 1 s) = sidePath 1 (if b then s else 1 - s) := by
  cases b <;> refine euclideanPlane_ext ?_ ?_ <;>
    simp [squareFold, planeFrameMap_apply, sidePath, stdTriangleVertex]

/-- The point reflection preserves orientation and the mirror reverses it. -/
lemma isOrientationPreservingAt_squareFold_iff (b : Bool) (z : EuclideanPlane) :
    IsOrientationPreservingAt (squareFold b) z ↔ b = false := by
  have hid : planeFrameMap (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      ContinuousLinearMap.id ℝ EuclideanPlane :=
    ContinuousLinearMap.ext fun v =>
      euclideanPlane_ext (by simp [planeFrameMap_apply]) (by simp [planeFrameMap_apply])
  set A : EuclideanPlane →L[ℝ] EuclideanPlane := bif b then
    -planeFrameMap (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) else
    -planeFrameMap (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have hA : A.det = bif b then -1 else 1 := by
    have hneg : ∀ a c : EuclideanPlane, -planeFrameMap a c = planeFrameMap (-a) (-c) := fun a c =>
      ContinuousLinearMap.ext fun v => by simp [planeFrameMap_apply, add_comm]
    cases b <;> simp [A, hneg, det_planeFrameMap]
  let L := A.toContinuousLinearEquivOfDetNeZero (by rw [hA]; cases b <;> norm_num)
  have hd : HasFDerivAt (squareFold b) A z := by
    have h := (((planeFrameMap (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)).hasFDerivAt
      (x := z))).const_sub (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 1)
    have h' := (hasFDerivAt_id (𝕜 := ℝ) z).const_sub
      (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 1)
    cases b
    · simp only [A, cond_false, hid]
      exact h'
    · simp only [A, cond_true]
      exact h
  rw [isOrientationPreservingAt_iff_det_pos (L := L) hd
    (Eventually.of_forall fun _ => (continuous_squareFold b).continuousAt)]
  show 0 < A.det ↔ _
  rw [hA]
  cases b <;> simp

section SeamCone

variable {θ : ℝ → ℝ} (hθc : ContinuousOn θ (Icc 0 1)) (hθm : StrictMonoOn θ (Icc 0 1))
  (hθ₀ : θ 0 = 0) (hθ₁ : θ 1 = 1)

/-- The parameter of a point of the triangle along the third side lies in the unit interval. -/
lemma seam_parameter_mem {z : EuclideanPlane} (hz : z ∈ stdTriangle) :
    z 1 / (z 0 + z 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hz.2.1 (by linarith [hz.1, hz.2.1]),
    div_le_one_of_le₀ (by linarith [hz.1]) (by linarith [hz.1, hz.2.1])⟩

/-- The coordinates of the coned change of parameter. -/
lemma seamCone_apply (θ : ℝ → ℝ) (z : EuclideanPlane) :
    seamCone θ z 0 = (z 0 + z 1) * (1 - θ (z 1 / (z 0 + z 1))) ∧
      seamCone θ z 1 = (z 0 + z 1) * θ (z 1 / (z 0 + z 1)) := by
  simp [seamCone]

include hθm hθ₀ hθ₁ in
/-- The new parameter lies in the unit interval. -/
lemma seam_value_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : θ s ∈ Icc (0 : ℝ) 1 :=
  ⟨hθ₀ ▸ hθm.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
    hθ₁ ▸ hθm.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩

include hθm hθ₀ hθ₁ in
/-- The coned change of parameter maps the triangle to itself. -/
lemma seamCone_mem {z : EuclideanPlane} (hz : z ∈ stdTriangle) : seamCone θ z ∈ stdTriangle := by
  obtain ⟨e₀, e₁⟩ := seamCone_apply θ z
  have ht : 0 ≤ z 0 + z 1 := by linarith [hz.1, hz.2.1]
  obtain ⟨c₀, c₁⟩ := seam_value_mem hθm hθ₀ hθ₁ (seam_parameter_mem hz)
  refine ⟨e₀ ▸ mul_nonneg ht (by linarith), e₁ ▸ mul_nonneg ht c₀, ?_⟩
  rw [e₀, e₁]
  nlinarith [hz.2.2]

include hθm hθ₀ hθ₁ in
/-- Exactly the interior points go to interior points. -/
lemma seamCone_mem_interior_iff {z : EuclideanPlane} (hz : z ∈ stdTriangle) :
    seamCone θ z ∈ stdTriangleInterior ↔ z ∈ stdTriangleInterior := by
  obtain ⟨e₀, e₁⟩ := seamCone_apply θ z
  have hs := seam_parameter_mem hz
  have ht : 0 ≤ z 0 + z 1 := by linarith [hz.1, hz.2.1]
  show 0 < _ ∧ 0 < _ ∧ _ < (1 : ℝ) ↔ 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1
  rw [e₀, e₁]
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    simp
    intros
    linarith [hz.1, hz.2.1]
  have hsum : (z 0 + z 1) * (1 - θ (z 1 / (z 0 + z 1))) + (z 0 + z 1) * θ (z 1 / (z 0 + z 1)) =
      z 0 + z 1 := by ring
  rw [hsum, mul_pos_iff_of_pos_left h, mul_pos_iff_of_pos_left h, sub_pos]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · have e := hθm.lt_iff_lt hs (right_mem_Icc.2 zero_le_one)
    rw [hθ₁] at e
    rw [e, div_lt_one h]
    constructor <;> intro <;> linarith
  · have e := hθm.lt_iff_lt (left_mem_Icc.2 zero_le_one) hs
    rw [hθ₀] at e
    rw [e, lt_div_iff₀ h, zero_mul]

include hθm in
/-- The coned change of parameter is injective on the triangle. -/
lemma injOn_seamCone : InjOn (seamCone θ) stdTriangle := by
  intro z hz w hw e
  obtain ⟨a₀, a₁⟩ := seamCone_apply θ z
  obtain ⟨b₀, b₁⟩ := seamCone_apply θ w
  rw [e] at a₀ a₁
  have ht : z 0 + z 1 = w 0 + w 1 := by nlinarith
  rcases (show 0 ≤ z 0 + z 1 by linarith [hz.1, hz.2.1]).eq_or_lt with h | h
  · exact euclideanPlane_ext (by linarith [hz.1, hz.2.1, hw.1, hw.2.1])
      (by linarith [hz.1, hz.2.1, hw.1, hw.2.1])
  · have hv : θ (z 1 / (z 0 + z 1)) = θ (w 1 / (w 0 + w 1)) := by
      rw [ht] at a₁ h ⊢
      exact mul_left_cancel₀ h.ne' (a₁.symm.trans b₁)
    have := hθm.injOn (seam_parameter_mem hz) (seam_parameter_mem hw) hv
    rw [ht] at this
    have h₁ : z 1 = w 1 := by
      rwa [div_left_inj' (by linarith)] at this
    exact euclideanPlane_ext (by linarith) h₁

include hθc hθm hθ₀ hθ₁ in
/-- The coned change of parameter is continuous on the triangle. -/
lemma continuousOn_seamCone : ContinuousOn (seamCone θ) stdTriangle := by
  have key : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ 1) →
      ContinuousOn (fun z : EuclideanPlane => (z 0 + z 1) * g (z 1 / (z 0 + z 1))) stdTriangle := by
    intro g hg hb z hz
    have htc : Continuous fun w : EuclideanPlane => w 0 + w 1 := by fun_prop
    rcases eq_or_ne (z 0 + z 1) 0 with h | h
    · have h0 : Tendsto (fun w : EuclideanPlane => (w 0 + w 1) * g (w 1 / (w 0 + w 1)))
          (𝓝[stdTriangle] z) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun w : EuclideanPlane => |w 0 + w 1|)
          (eventually_nhdsWithin_of_forall fun w hw => ?_) ?_
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hb _ (seam_parameter_mem hw))
        · have := (htc.abs.tendsto z).mono_left (nhdsWithin_le_nhds (s := stdTriangle))
          rwa [h, abs_zero] at this
      show Tendsto _ _ (𝓝 _)
      simpa [h] using h0
    · have hsc : ContinuousWithinAt (fun w : EuclideanPlane => w 1 / (w 0 + w 1)) stdTriangle z :=
        ((PiLp.continuous_apply 2 _ 1).continuousWithinAt).div htc.continuousWithinAt h
      exact htc.continuousWithinAt.mul (ContinuousWithinAt.comp (g := g)
        (f := fun w : EuclideanPlane => w 1 / (w 0 + w 1)) (hg _ (seam_parameter_mem hz)) hsc
        fun w hw => seam_parameter_mem hw)
  have h₁ := key θ hθc fun s hs => abs_le.2 ⟨by linarith [(seam_value_mem hθm hθ₀ hθ₁ hs).1],
    (seam_value_mem hθm hθ₀ hθ₁ hs).2⟩
  have h₀ := key (fun s => 1 - θ s) (continuousOn_const.sub hθc) fun s hs =>
    abs_le.2 ⟨by linarith [(seam_value_mem hθm hθ₀ hθ₁ hs).2],
      by linarith [(seam_value_mem hθm hθ₀ hθ₁ hs).1]⟩
  exact (h₀.smul continuousOn_const).add (h₁.smul continuousOn_const)

include hθc hθ₀ hθ₁ in
/-- The coned change of parameter is onto the triangle. -/
lemma surjOn_seamCone : SurjOn (seamCone θ) stdTriangle stdTriangle := by
  intro w hw
  obtain ⟨s, hs, hsw⟩ : ∃ s ∈ Icc (0 : ℝ) 1, θ s = w 1 / (w 0 + w 1) :=
    intermediate_value_Icc zero_le_one hθc (hθ₀.symm ▸ hθ₁.symm ▸ seam_parameter_mem hw)
  rcases (show 0 ≤ w 0 + w 1 by linarith [hw.1, hw.2.1]).eq_or_lt with h | h
  · refine ⟨w, hw, ?_⟩
    obtain ⟨e₀, e₁⟩ := seamCone_apply θ w
    rw [← h] at e₀ e₁
    simp only [zero_mul] at e₀ e₁
    exact euclideanPlane_ext (by linarith [hw.1, hw.2.1]) (by linarith [hw.1, hw.2.1])
  · set z : EuclideanPlane := ((w 0 + w 1) * (1 - s)) • EuclideanSpace.single 0 1 +
      ((w 0 + w 1) * s) • EuclideanSpace.single 1 1
    have z₀ : z 0 = (w 0 + w 1) * (1 - s) := by simp [z]
    have z₁ : z 1 = (w 0 + w 1) * s := by simp [z]
    have hz : z 0 + z 1 = w 0 + w 1 := by rw [z₀, z₁]; ring
    refine ⟨z, ⟨z₀ ▸ mul_nonneg h.le (by linarith [hs.2]), z₁ ▸ mul_nonneg h.le hs.1,
      hz.le.trans hw.2.2⟩, ?_⟩
    obtain ⟨e₀, e₁⟩ := seamCone_apply θ z
    have harg : z 1 / (z 0 + z 1) = s := by rw [hz, z₁]; field_simp
    rw [harg, hz, hsw] at e₀ e₁
    refine euclideanPlane_ext ?_ ?_
    · rw [e₀]; field_simp; ring
    · rw [e₁]; field_simp

include hθ₀ in
/-- The first side is left fixed. -/
lemma seamCone_of_snd_eq_zero {z : EuclideanPlane} (h : z 1 = 0) : seamCone θ z = z := by
  obtain ⟨e₀, e₁⟩ := seamCone_apply θ z
  rw [h, zero_div, hθ₀] at e₀ e₁
  exact euclideanPlane_ext (by rw [e₀]; ring) (by rw [e₁, h]; ring)

include hθ₁ in
/-- The second side through the origin is left fixed. -/
lemma seamCone_of_fst_eq_zero {z : EuclideanPlane} (h : z 0 = 0) (h' : z 1 ≠ 0) :
    seamCone θ z = z := by
  obtain ⟨e₀, e₁⟩ := seamCone_apply θ z
  rw [h, zero_add, div_self h', hθ₁] at e₀ e₁
  exact euclideanPlane_ext (by rw [e₀, h]; ring) (by rw [e₁]; ring)

/-- On the third side it is the change of parameter. -/
lemma seamCone_sidePath (θ : ℝ → ℝ) (s : ℝ) : seamCone θ (sidePath 1 s) = sidePath 1 (θ s) := by
  obtain ⟨e₀, e₁⟩ := seamCone_apply θ (sidePath 1 s)
  refine euclideanPlane_ext (e₀.trans ?_) (e₁.trans ?_) <;>
    simp [sidePath, stdTriangleVertex]

include hθc hθm hθ₀ hθ₁ in
/-- The coned change of parameter preserves orientation inside the triangle. -/
lemma isOrientationPreservingAt_seamCone {z : EuclideanPlane} (hz : z ∈ stdTriangleInterior) :
    IsOrientationPreservingAt (seamCone θ) z := by
  have hz' : z ∈ interior stdTriangle := interior_stdTriangle.symm ▸ hz
  have h := hasLocalClass_linearSphereClass_of_segment convex_stdTriangle isCompact_stdTriangle hz'
    (continuousOn_seamCone hθc hθm hθ₀ hθ₁) (injOn_seamCone hθm)
    (ContinuousLinearEquiv.refl ℝ EuclideanPlane) 0
    (interior_stdTriangle.symm ▸ (seamCone_mem_interior_iff hθm hθ₀ hθ₁ (interior_subset hz')).2 hz)
    (by simpa using hz') (fun w hw => ?_)
  · exact h.of_homotopic ((linearSphereClass_homotopic_iff _).2 (by simp [ContinuousLinearMap.det]))
  rw [frontier_stdTriangle] at hw ⊢
  obtain ⟨k, hk⟩ := mem_iUnion.1 hw
  refine subset_trans ?_ (subset_iUnion (fun k => segment ℝ (stdTriangleVertex k)
    (stdTriangleVertex (k + 1))) k)
  refine (convex_segment _ _).segment_subset ?_ (by simpa using hk)
  rw [segment_eq_image] at hk
  obtain ⟨s, hs, rfl⟩ := hk
  change seamCone θ (sidePath k s) ∈ _
  fin_cases k
  · rw [seamCone_of_snd_eq_zero hθ₀ (by simp [sidePath, stdTriangleVertex])]
    rw [segment_eq_image]; exact ⟨s, hs, rfl⟩
  · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, seamCone_sidePath]
    rw [segment_eq_image]; exact ⟨_, seam_value_mem hθm hθ₀ hθ₁ hs, rfl⟩
  · rcases eq_or_ne ((sidePath 2 s) 1) 0 with h1 | h1
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, seamCone_of_snd_eq_zero hθ₀ h1]
      rw [segment_eq_image]; exact ⟨s, hs, rfl⟩
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl,
        seamCone_of_fst_eq_zero hθ₁ (by simp [sidePath, stdTriangleVertex, Fin.add_def]) h1]
      rw [segment_eq_image]; exact ⟨s, hs, rfl⟩

end SeamCone

end Canon

end
