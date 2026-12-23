/-
The thickened dual graph of an ideal triangulation is the surface.
-/
import Canon.Lemmas.Surface.FatGraph.TriangulationGraph

/-!
# The thickening of the dual graph of an ideal triangulation

Every ideal triangle is cut into six pieces by the segments from its centre to the midpoints of
its sides and to its vertices.  The half of a strip next to the tail of a dart fills the piece
on the left of the dart, and the other half the piece across the edge.

* `Surface.FatGraph.triangulationHomeomorph`: the homeomorphism.
* `Surface.FatGraph.FaceStrip`: the two maps between the strips and the triangles.
* `Surface.FatGraph.triangulationHomeomorph_mk_left`,
  `Surface.FatGraph.triangulationHomeomorph_mk_right`: its values on the two halves of a strip.
-/

noncomputable section

open unitInterval Topology

namespace Surface

namespace FatGraph

/-- The barycentric coordinates of the point at the parameter `s` between the centre and the
midpoint of the side `k`, moved by the fraction `l` towards the vertex `j`. -/
def triangleCoord (k j : Fin 3) (s l : ℝ) : Fin 3 → ℝ :=
  fun i => (1 - l) * (1 - s) / 3 + (if i = k + 2 then 0 else (1 - l) * s / 2) +
    (if i = j then l else 0)

/-- These points lie in the ideal triangle. -/
theorem triangleCoord_mem (k j : Fin 3) {s l : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hl : l ∈ Set.Ico (0 : ℝ) 1) : triangleCoord k j s l ∈ idealTriangle := by
  obtain ⟨hs₀, hs₁⟩ := hs
  obtain ⟨hl₀, hl₁⟩ := hl
  have ha : 0 ≤ (1 - l) * (1 - s) := mul_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ (1 - l) * s := mul_nonneg (by linarith) hs₀
  have hab : (1 - l) * (1 - s) + (1 - l) * s = 1 - l := by ring
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · simp only [triangleCoord]
    split_ifs <;> linarith
  · simp only [triangleCoord, Fin.sum_univ_three]
    fin_cases k <;> fin_cases j <;> simp <;> linarith
  · simp only [triangleCoord] at hi
    split_ifs at hi <;> linarith

/-- The fraction of the way to the vertex at the height `y` of a strip. -/
def vertexFraction (y : NNReal) : ℝ :=
  (y : ℝ) / (1 + y)

/-- It is less than one. -/
theorem vertexFraction_mem (y : NNReal) : vertexFraction y ∈ Set.Ico (0 : ℝ) 1 := by
  have h : (0 : ℝ) ≤ y := y.2
  refine ⟨div_nonneg h (by linarith), ?_⟩
  rw [vertexFraction, div_lt_one (by linarith)]
  linarith

variable {S E : Type*} [TopologicalSpace S] {F : Type}
variable (T : IdealTriangulation S F E) (hT : ∀ e, ¬ T.IsBoundaryEdge e)

namespace FaceStrip

/-- The point of a triangle given by a half of a strip. -/
def halfPoint (f : F) (k j : Fin 3) (s : ℝ) (y : NNReal) : IdealRealization T.side :=
  IdealRealization.mk T.side f ⟨triangleCoord k j (Set.projIcc 0 1 zero_le_one s : ℝ)
    (vertexFraction y), triangleCoord_mem k j (Set.projIcc 0 1 zero_le_one s).2
      (vertexFraction_mem y)⟩

/-- The point of the realisation given by a point of a strip. -/
def stripPoint (p : (F × Fin 3) × I × NNReal) : IdealRealization T.side :=
  if (p.2.1 : ℝ) ≤ 1 / 2 then halfPoint T p.1.1 p.1.2 (p.1.2 + 1) (2 * p.2.1) p.2.2
  else halfPoint T (T.otherSide hT p.1).1 (T.otherSide hT p.1).2 (T.otherSide hT p.1).2
    (2 * (1 - p.2.1)) p.2.2

/-- At the edge the two halves of a strip meet. -/
theorem halfPoint_one (p : F × Fin 3) (y : NNReal) :
    halfPoint T p.1 p.2 (p.2 + 1) 1 y =
      halfPoint T (T.otherSide hT p).1 (T.otherSide hT p).2 (T.otherSide hT p).2 1 y := by
  refine Quot.sound ⟨p.2, (T.otherSide hT p).2, (T.otherSide_ne hT p).symm,
    (T.side_otherSide hT p).symm, ?_, ?_, ?_, ?_⟩
  all_goals simp [triangleCoord, Set.projIcc_right]

/-- The formula of the second half holds from the middle of the strip on. -/
theorem stripPoint_of_ge (p : F × Fin 3) {t : I} (y : NNReal) (ht : 1 / 2 ≤ (t : ℝ)) :
    stripPoint T hT (p, t, y) = halfPoint T (T.otherSide hT p).1 (T.otherSide hT p).2
      (T.otherSide hT p).2 (2 * (1 - t)) y := by
  rcases ht.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · rw [stripPoint, if_pos h.symm.le]
    dsimp only
    rw [← h, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num]
    exact halfPoint_one T hT p y

/-- At height zero the two halves in a triangle agree. -/
theorem halfPoint_zero (f : F) (k j j' : Fin 3) (s : ℝ) :
    halfPoint T f k j s 0 = halfPoint T f k j' s 0 := by
  refine congrArg (IdealRealization.mk T.side f) (Subtype.ext (funext fun i => ?_))
  simp [triangleCoord, vertexFraction]

/-- Over the centre the side does not matter. -/
theorem halfPoint_centre (f : F) (k k' j : Fin 3) (y : NNReal) :
    halfPoint T f k j 0 y = halfPoint T f k' j 0 y := by
  refine congrArg (IdealRealization.mk T.side f) (Subtype.ext (funext fun i => ?_))
  simp [triangleCoord, Set.projIcc_left]

/-- The points of the strips respect their identifications. -/
theorem stripPoint_glue {p q : (ofTriangulation T hT).Dart × I × NNReal}
    (h : (ofTriangulation T hT).StripGlue p q) : stripPoint T hT p = stripPoint T hT q := by
  cases h with
  | bottom d t =>
    obtain ⟨f, k⟩ := d
    change stripPoint T hT ((f, k), t, 0) = stripPoint T hT (T.otherSide hT (f, k), σ t, 0)
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · rw [stripPoint_of_ge T hT (T.otherSide hT (f, k)) 0
        (by rw [unitInterval.coe_symm_eq]; linarith), T.otherSide_otherSide hT,
        unitInterval.coe_symm_eq, sub_sub_cancel, stripPoint, if_pos ht]
      exact halfPoint_zero T _ _ _ _ _
    · rw [stripPoint_of_ge T hT (f, k) 0 ht, stripPoint,
        if_pos (by rw [unitInterval.coe_symm_eq]; linarith), unitInterval.coe_symm_eq]
      exact halfPoint_zero T _ _ _ _ _
  | side d y =>
    change stripPoint T hT (d, 1, y) =
      stripPoint T hT (((T.otherSide hT d).1, (T.otherSide hT d).2 + 2), 0, y)
    rw [stripPoint_of_ge T hT d y (by norm_num), stripPoint, if_pos (by norm_num)]
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, sub_self, mul_zero]
    rw [show (T.otherSide hT d).2 + 2 + 1 = (T.otherSide hT d).2 by
      rw [add_assoc]; exact add_zero _]
    exact halfPoint_centre T _ _ _ _ _

/-- The points of the strips depend continuously on them. -/
theorem continuous_stripPoint :
    Continuous fun p : (ofTriangulation T hT).Dart × I × NNReal => stripPoint T hT p := by
  have hc : ∀ (f : F) (k j : Fin 3) {X : Type} [TopologicalSpace X] {a : X → ℝ} {b : X → NNReal},
      Continuous a → Continuous b → Continuous fun x => halfPoint T f k j (a x) (b x) := by
    intro f k j X _ a b ha hb
    refine (continuous_quot_mk.comp (continuous_sigmaMk (i := f))).comp ?_
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hv : Continuous fun x => vertexFraction (b x) := by
      unfold vertexFraction
      refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
      have : (0 : ℝ) ≤ b x := (b x).2
      linarith
    have hp : Continuous fun x => ((Set.projIcc 0 1 zero_le_one (a x) : I) : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp ha)
    unfold triangleCoord
    split_ifs <;> fun_prop
  refine continuous_prod_of_discrete_left.2 fun ⟨f, k⟩ => ?_
  dsimp only [stripPoint]
  refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun x hx => ?_
  iterate 2 exact hc _ _ _ (by fun_prop) continuous_snd
  rw [hx, show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num]
  exact halfPoint_one T hT (f, k) x.2

/-- A point of the triangle in the piece on the left of its side `k`. -/
def InLeft (k : Fin 3) (x : idealTriangle) : Prop :=
  x.1 (k + 2) ≤ x.1 k ∧ x.1 k ≤ x.1 (k + 1)

/-- A point of the triangle in the piece on the right of its side `k`. -/
def InRight (k : Fin 3) (x : idealTriangle) : Prop :=
  x.1 (k + 2) ≤ x.1 (k + 1) ∧ x.1 (k + 1) ≤ x.1 k

/-- The strip point of a point on the left of a side. -/
def leftPiece (f : F) (k : Fin 3) (x : idealTriangle) : (ofTriangulation T hT).Thickening :=
  Thickening.mk (G := ofTriangulation T hT) (f, k)
    (Set.projIcc 0 1 zero_le_one ((x.1 k - x.1 (k + 2)) / (1 - (x.1 (k + 1) - x.1 k))))
    (Real.toNNReal ((x.1 (k + 1) - x.1 k) / (1 - (x.1 (k + 1) - x.1 k))))

/-- The strip point of a point on the right of a side. -/
def rightPiece (f : F) (k : Fin 3) (x : idealTriangle) : (ofTriangulation T hT).Thickening :=
  Thickening.mk (G := ofTriangulation T hT) (T.otherSide hT (f, k))
    (σ (Set.projIcc 0 1 zero_le_one ((x.1 (k + 1) - x.1 (k + 2)) / (1 - (x.1 k - x.1 (k + 1))))))
    (Real.toNNReal ((x.1 k - x.1 (k + 1)) / (1 - (x.1 k - x.1 (k + 1)))))

omit hT in
/-- The three coordinates of a point of the ideal triangle. -/
theorem sum_coord (x : idealTriangle) (k : Fin 3) : x.1 k + x.1 (k + 1) + x.1 (k + 2) = 1 := by
  rw [← x.2.1.2, Fin.sum_univ_three]
  fin_cases k <;> simp <;> ring

omit hT in
/-- A coordinate exceeds another by less than one. -/
theorem sub_coord_lt_one (x : idealTriangle) (i j : Fin 3) : x.1 i - x.1 j < 1 := by
  have h₁ : x.1 i ≤ 1 := by
    rw [← x.2.1.2]
    exact Finset.single_le_sum (fun l _ => x.2.1.1 l) (Finset.mem_univ i)
  have h₂ := x.2.1.1 j
  rcases h₁.lt_or_eq with h | h
  · linarith
  · exact absurd h (x.2.2 i)

/-- The corner of the strips at the centre of a triangle. -/
def centre (f : F) : (ofTriangulation T hT).Thickening :=
  Thickening.mk (G := ofTriangulation T hT) (f, 0) 0 0

/-- The end of a strip is the start of the strip of the next side of the triangle. -/
theorem mk_otherSide_one (f : F) (k : Fin 3) (y : NNReal) :
    Thickening.mk (G := ofTriangulation T hT) (T.otherSide hT (f, k)) 1 y =
      Thickening.mk (G := ofTriangulation T hT) (f, k + 2) 0 y := by
  refine (Quot.sound (StripGlue.side (G := ofTriangulation T hT) _ y)).trans ?_
  change Thickening.mk (G := ofTriangulation T hT)
    ((T.otherSide hT (T.otherSide hT (f, k))).1, (T.otherSide hT (T.otherSide hT (f, k))).2 + 2)
    0 y = _
  rw [T.otherSide_otherSide hT]

/-- All the corners of a triangle's strips are one point. -/
theorem mk_zero_eq_centre (f : F) (k : Fin 3) :
    Thickening.mk (G := ofTriangulation T hT) (f, k) 0 0 = centre T hT f := by
  have step : ∀ k : Fin 3, Thickening.mk (G := ofTriangulation T hT) (f, k + 2) 0 0 =
      Thickening.mk (G := ofTriangulation T hT) (f, k) 0 0 := fun k => by
    rw [← mk_otherSide_one]
    refine ((Quot.sound (StripGlue.bottom (G := ofTriangulation T hT) _ _))).trans ?_
    rw [(show (ofTriangulation T hT).τ (T.otherSide hT (f, k)) = (f, k) from
      T.otherSide_otherSide hT _), unitInterval.symm_one]
    rfl
  rcases (show ∀ k : Fin 3, k = 0 ∨ k = 0 + 2 ∨ k = 0 + 2 + 2 by decide) k with rfl | rfl | rfl
  exacts [rfl, step 0, (step _).trans (step 0)]

/-- The centre is on both sides of every side. -/
theorem leftPiece_centre (f : F) (k : Fin 3) (x : idealTriangle)
    (h₁ : x.1 (k + 2) = x.1 k) (h₂ : x.1 (k + 1) = x.1 k) :
    leftPiece T hT f k x = centre T hT f := by
  simp [leftPiece, h₁, h₂, Set.projIcc_left, ← mk_zero_eq_centre T hT f k]

/-- The centre is on both sides of every side. -/
theorem rightPiece_centre (f : F) (k : Fin 3) (x : idealTriangle)
    (h₁ : x.1 (k + 2) = x.1 k) (h₂ : x.1 (k + 1) = x.1 k) :
    rightPiece T hT f k x = centre T hT f := by
  simp only [rightPiece, h₁, h₂, sub_self, zero_div, Set.projIcc_left, Real.toNNReal_zero,
    Set.Icc.mk_zero, unitInterval.symm_zero, mk_otherSide_one]
  exact mk_zero_eq_centre T hT f _

/-- The pieces of one triangle agree where they meet. -/
theorem pieces_agree (f : F) (k k' : Fin 3) (x : idealTriangle) :
    (InLeft k x → InLeft k' x → leftPiece T hT f k x = leftPiece T hT f k' x) ∧
    (InLeft k x → InRight k' x → leftPiece T hT f k x = rightPiece T hT f k' x) ∧
    (InRight k x → InRight k' x → rightPiece T hT f k x = rightPiece T hT f k' x) := by
  have nxt : ∀ j : Fin 3, j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j ∧ j + 2 + 1 = j := by decide
  have same : ∀ (j : Fin 3), InLeft j x → InRight j x →
      leftPiece T hT f j x = rightPiece T hT f j x := by
    rintro j ⟨-, h₁⟩ ⟨-, h₂⟩
    have e : x.1 (j + 1) = x.1 j := le_antisymm h₂ h₁
    simp only [leftPiece, rightPiece, e, sub_self, zero_div, Real.toNNReal_zero]
    exact Quot.sound (StripGlue.bottom (G := ofTriangulation T hT) _ _)
  have key : ∀ j : Fin 3,
      (InLeft j x → InLeft (j + 1) x → leftPiece T hT f j x = leftPiece T hT f (j + 1) x) ∧
      (InLeft j x → InRight (j + 1) x → leftPiece T hT f j x = rightPiece T hT f (j + 1) x) ∧
      (InRight j x → InLeft (j + 1) x → rightPiece T hT f j x = leftPiece T hT f (j + 1) x) ∧
      (InRight j x → InRight (j + 1) x →
        rightPiece T hT f j x = rightPiece T hT f (j + 1) x) := by
    intro j
    simp only [InLeft, InRight, (nxt j).1, (nxt j).2.1]
    refine ⟨fun h h' => ?_, fun h h' => ?_, fun h h' => ?_, fun h h' => ?_⟩
    · rw [leftPiece_centre T hT f j x (by linarith) (by linarith),
        leftPiece_centre T hT f (j + 1) x (by simp only [(nxt j).2.1]; linarith)
          (by simp only [(nxt j).1]; linarith)]
    · have e : x.1 (j + 2) = x.1 j := le_antisymm h.1 h'.1
      simp only [leftPiece, rightPiece, (nxt j).1, (nxt j).2.1, e, sub_self, zero_div,
        Set.projIcc_left, Set.Icc.mk_zero, unitInterval.symm_zero, mk_otherSide_one]
    · rw [rightPiece_centre T hT f j x (by linarith) (by linarith),
        leftPiece_centre T hT f (j + 1) x (by simp only [(nxt j).2.1]; linarith)
          (by simp only [(nxt j).1]; linarith)]
    · rw [rightPiece_centre T hT f j x (by linarith) (by linarith),
        rightPiece_centre T hT f (j + 1) x (by simp only [(nxt j).2.1]; linarith)
          (by simp only [(nxt j).1]; linarith)]
  rcases (show ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ a = b + 1 by decide) k k' with
    rfl | rfl | rfl
  · exact ⟨fun _ _ => rfl, same k', fun _ _ => rfl⟩
  · exact ⟨(key k).1, (key k).2.1, (key k).2.2.2⟩
  · exact ⟨fun h h' => ((key k').1 h' h).symm, fun h h' => ((key k').2.2.1 h' h).symm,
      fun h h' => ((key k').2.2.2 h' h).symm⟩

open Classical in
/-- The strip point of a point of a triangle. -/
def trianglePiece (f : F) (x : idealTriangle) : (ofTriangulation T hT).Thickening :=
  if h : ∃ k, InLeft k x then leftPiece T hT f h.choose x
  else if h' : ∃ k, InRight k x then rightPiece T hT f h'.choose x
  else centre T hT f

/-- On the left of a side. -/
theorem trianglePiece_left {f : F} {k : Fin 3} {x : idealTriangle} (h : InLeft k x) :
    trianglePiece T hT f x = leftPiece T hT f k x := by
  have he : ∃ k, InLeft k x := ⟨k, h⟩
  rw [trianglePiece, dif_pos he]
  exact (pieces_agree T hT f _ _ x).1 he.choose_spec h

/-- On the right of a side. -/
theorem trianglePiece_right {f : F} {k : Fin 3} {x : idealTriangle} (h : InRight k x) :
    trianglePiece T hT f x = rightPiece T hT f k x := by
  rw [trianglePiece]
  split_ifs with he he'
  · exact (pieces_agree T hT f _ _ x).2.1 he.choose_spec h
  · exact (pieces_agree T hT f _ _ x).2.2 he'.choose_spec h
  · exact absurd ⟨k, h⟩ he'

omit hT in
/-- The six pieces cover the triangle. -/
theorem exists_inLeft_or_inRight (x : idealTriangle) : ∃ k, InLeft k x ∨ InRight k x := by
  rcases le_total (x.1 0) (x.1 1) with h₁ | h₁ <;> rcases le_total (x.1 1) (x.1 2) with h₂ | h₂ <;>
    rcases le_total (x.1 0) (x.1 2) with h₃ | h₃
  all_goals first
    | exact ⟨0, .inl ⟨by simp; linarith, by simp; linarith⟩⟩
    | exact ⟨0, .inr ⟨by simp; linarith, by simp; linarith⟩⟩
    | exact ⟨1, .inl ⟨by simp; linarith, by simp; linarith⟩⟩
    | exact ⟨1, .inr ⟨by simp; linarith, by simp; linarith⟩⟩
    | exact ⟨2, .inl ⟨by simp; linarith, by simp; linarith⟩⟩
    | exact ⟨2, .inr ⟨by simp; linarith, by simp; linarith⟩⟩

/-- The strip point depends continuously on the point of the triangle. -/
theorem continuous_trianglePiece (f : F) : Continuous (trianglePiece T hT f) := by
  let R : Fin 3 × Bool → Set idealTriangle := fun i =>
    if i.2 then {x | InLeft i.1 x} else {x | InRight i.1 x}
  have hc : ∀ i : Fin 3, Continuous fun x : idealTriangle => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hne : ∀ (i j : Fin 3) (x : idealTriangle), 1 - (x.1 i - x.1 j) ≠ 0 := fun i j x => by
    have := sub_coord_lt_one x i j
    linarith
  refine (locallyFinite_of_finite R).continuous ?_ (fun i => ?_) fun i => ?_
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    obtain ⟨k, hk | hk⟩ := exists_inLeft_or_inRight x
    exacts [⟨(k, true), hk⟩, ⟨(k, false), hk⟩]
  · obtain ⟨k, _ | _⟩ := i <;>
      exact (isClosed_le (hc _) (hc _)).inter (isClosed_le (hc _) (hc _))
  · obtain ⟨k, _ | _⟩ := i
    · refine (Continuous.continuousOn ?_).congr fun x hx => trianglePiece_right T hT hx
      exact continuous_quot_mk.comp (continuous_const.prodMk ((unitInterval.continuous_symm.comp
        (continuous_projIcc.comp (((hc _).sub (hc _)).div
          (continuous_const.sub ((hc _).sub (hc _))) fun x => hne _ _ x))).prodMk
        (continuous_real_toNNReal.comp (((hc _).sub (hc _)).div
          (continuous_const.sub ((hc _).sub (hc _))) fun x => hne _ _ x))))
    · refine (Continuous.continuousOn ?_).congr fun x hx => trianglePiece_left T hT hx
      exact continuous_quot_mk.comp (continuous_const.prodMk ((continuous_projIcc.comp
        (((hc _).sub (hc _)).div (continuous_const.sub ((hc _).sub (hc _)))
          fun x => hne _ _ x)).prodMk
        (continuous_real_toNNReal.comp (((hc _).sub (hc _)).div
          (continuous_const.sub ((hc _).sub (hc _))) fun x => hne _ _ x))))

/-- Glued points of two triangles have one strip point. -/
theorem trianglePiece_glued {p q : (_ : F) × idealTriangle} (h : SideGlued T.side p q) :
    trianglePiece T hT p.1 p.2 = trianglePiece T hT q.1 q.2 := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  obtain ⟨k, l, hne, hside, hx, hy, hyl, hyl'⟩ := h
  dsimp only at hne hside hx hy hyl hyl' ⊢
  have hother : T.otherSide hT (f, k) = (g, l) :=
    (T.eq_otherSide hT hne.symm hside.symm).symm
  have hsum := sum_coord x k
  have hxk : 0 < x.1 k := by
    have := sub_coord_lt_one x (k + 1) (k + 2)
    linarith
  have hxk' : 0 < x.1 (k + 1) := by
    have := sub_coord_lt_one x k (k + 2)
    linarith
  have half : ∀ a b : ℝ, 0 < a → a + b = 1 → a / (1 - (b - a)) = 1 / 2 := by
    intro a b ha hab
    rw [div_eq_iff (by linarith)]
    linarith
  have hmid : σ (Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ)) =
      Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ) := by
    refine Subtype.ext ?_
    rw [unitInterval.coe_symm_eq, Set.projIcc_of_mem _ (by norm_num)]
    norm_num
  rcases le_total (x.1 k) (x.1 (k + 1)) with hle | hle
  · rw [trianglePiece_left T hT (show InLeft k x from ⟨by linarith, hle⟩),
      trianglePiece_right T hT (show InRight l y from ⟨by linarith, by linarith⟩)]
    simp only [leftPiece, rightPiece, hyl, hyl', hx, hy, sub_zero,
      half (x.1 k) (x.1 (k + 1)) hxk (by linarith), hmid, ← hother, T.otherSide_otherSide hT]
  · rw [trianglePiece_right T hT (show InRight k x from ⟨by linarith, hle⟩),
      trianglePiece_left T hT (show InLeft l y from ⟨by linarith, by linarith⟩)]
    simp only [leftPiece, rightPiece, hyl, hyl', hx, hy, sub_zero,
      half (x.1 (k + 1)) (x.1 k) hxk' (by linarith), hmid, hother]

omit hT in
/-- The values of `triangleCoord` on the left of a side. -/
theorem triangleCoord_left (k : Fin 3) (s l : ℝ) :
    triangleCoord k (k + 1) s l (k + 2) = (1 - l) * (1 - s) / 3 ∧
    triangleCoord k (k + 1) s l k = (1 - l) * (1 - s) / 3 + (1 - l) * s / 2 ∧
    triangleCoord k (k + 1) s l (k + 1) = (1 - l) * (1 - s) / 3 + (1 - l) * s / 2 + l := by
  fin_cases k <;> simp [triangleCoord]

omit hT in
/-- The values of `triangleCoord` on the right of a side. -/
theorem triangleCoord_right (k : Fin 3) (s l : ℝ) :
    triangleCoord k k s l (k + 2) = (1 - l) * (1 - s) / 3 ∧
    triangleCoord k k s l (k + 1) = (1 - l) * (1 - s) / 3 + (1 - l) * s / 2 ∧
    triangleCoord k k s l k = (1 - l) * (1 - s) / 3 + (1 - l) * s / 2 + l := by
  fin_cases k <;> simp [triangleCoord]

/-- The height is recovered from the fraction of the way to the vertex. -/
theorem vertexFraction_div (y : NNReal) :
    vertexFraction y / (1 - vertexFraction y) = (y : ℝ) := by
  have h : (0 : ℝ) ≤ y := y.2
  have h' : (1 + y : ℝ) ≠ 0 := by linarith
  rw [vertexFraction]
  field_simp
  ring

/-- The fraction of the way to the vertex is recovered from the height. -/
theorem vertexFraction_toNNReal {l : ℝ} (hl : l ∈ Set.Ico (0 : ℝ) 1) :
    vertexFraction (Real.toNNReal (l / (1 - l))) = l := by
  obtain ⟨h₀, h₁⟩ := hl
  have h : (1 - l) ≠ 0 := by linarith
  rw [vertexFraction, Real.coe_toNNReal _ (div_nonneg h₀ (by linarith))]
  field_simp
  ring

omit hT in
/-- Inside the parameters of a triangle no clamping happens. -/
theorem halfPoint_eq (f : F) (k j : Fin 3) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (y : NNReal) :
    halfPoint T f k j s y = IdealRealization.mk T.side f
      ⟨triangleCoord k j s (vertexFraction y),
        triangleCoord_mem k j hs (vertexFraction_mem y)⟩ := by
  simp [halfPoint, Set.projIcc_of_mem _ hs]

omit hT in
/-- The parameter of the first half of a strip, doubled, lies in the unit interval. -/
theorem two_mul_mem {t : I} (ht : (t : ℝ) ≤ 1 / 2) : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [t.2.1], by linarith⟩

omit hT in
/-- The distance to the end in the second half of a strip, doubled, lies in the unit interval. -/
theorem two_mul_one_sub_mem {t : I} (ht : 1 / 2 ≤ (t : ℝ)) :
    2 * (1 - (t : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [t.2.2], by linarith⟩

/-- The first half of a strip comes back from its triangle. -/
theorem trianglePiece_triangleCoord_left (f : F) (k : Fin 3) {t : I} (ht : (t : ℝ) ≤ 1 / 2)
    (y : NNReal) :
    trianglePiece T hT f ⟨triangleCoord k (k + 1) (2 * t) (vertexFraction y),
        triangleCoord_mem k (k + 1) (two_mul_mem ht) (vertexFraction_mem y)⟩ =
      Thickening.mk (G := ofTriangulation T hT) (f, k) t y := by
  obtain ⟨h₂, h₀, h₁⟩ := triangleCoord_left k (2 * t) (vertexFraction y)
  have hv₀ := (vertexFraction_mem y).1
  have hv₁ := (vertexFraction_mem y).2
  have hb : 0 ≤ (1 - vertexFraction y) * (2 * t) :=
    mul_nonneg (by linarith) (two_mul_mem ht).1
  rw [trianglePiece_left T hT (k := k)
    ⟨by dsimp only; rw [h₂, h₀]; linarith, by dsimp only; rw [h₀, h₁]; linarith⟩, leftPiece]
  simp only [h₀, h₁, h₂, add_sub_cancel_left, vertexFraction_div, Real.toNNReal_coe]
  congr 1
  rw [show (1 - vertexFraction y) * (2 * (t : ℝ)) / 2 / (1 - vertexFraction y) = t by
    rw [div_eq_iff (by linarith)]; ring, Set.projIcc_val]

/-- The second half of a strip comes back from its triangle. -/
theorem trianglePiece_triangleCoord_right (f : F) (k : Fin 3) {t : I} (ht : 1 / 2 ≤ (t : ℝ))
    (y : NNReal) :
    trianglePiece T hT f ⟨triangleCoord k k (2 * (1 - t)) (vertexFraction y),
        triangleCoord_mem k k (two_mul_one_sub_mem ht) (vertexFraction_mem y)⟩ =
      Thickening.mk (G := ofTriangulation T hT) (T.otherSide hT (f, k)) t y := by
  obtain ⟨h₂, h₁, h₀⟩ := triangleCoord_right k (2 * (1 - t)) (vertexFraction y)
  have hv₀ := (vertexFraction_mem y).1
  have hv₁ := (vertexFraction_mem y).2
  have hb : 0 ≤ (1 - vertexFraction y) * (2 * (1 - t)) :=
    mul_nonneg (by linarith) (two_mul_one_sub_mem ht).1
  rw [trianglePiece_right T hT (k := k)
    ⟨by dsimp only; rw [h₂, h₁]; linarith, by dsimp only; rw [h₀, h₁]; linarith⟩, rightPiece]
  simp only [h₀, h₁, h₂, add_sub_cancel_left, vertexFraction_div, Real.toNNReal_coe]
  congr 1
  rw [show (1 - vertexFraction y) * (2 * (1 - (t : ℝ))) / 2 / (1 - vertexFraction y) = 1 - t by
    rw [div_eq_iff (by linarith)]; ring, ← unitInterval.coe_symm_eq, Set.projIcc_val,
    unitInterval.symm_symm]

/-- A point on the left of a side comes back from its strip. -/
theorem stripPoint_left {f : F} {k : Fin 3} {x : idealTriangle} (h : InLeft k x) :
    Quot.lift (stripPoint T hT) (fun _ _ => stripPoint_glue T hT) (leftPiece T hT f k x) =
      IdealRealization.mk T.side f x := by
  obtain ⟨h₁, h₂⟩ := h
  have hsum := sum_coord x k
  have hlt := sub_coord_lt_one x (k + 1) k
  have h0 := x.2.1.1 (k + 2)
  set l : ℝ := x.1 (k + 1) - x.1 k with hl
  have hl₀ : 0 ≤ l := by linarith
  set a : ℝ := (x.1 k - x.1 (k + 2)) / (1 - l) with ha
  have ha₀ : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have ha₁ : a ≤ 1 / 2 := by rw [ha, div_le_iff₀ (by linarith)]; linarith
  have hal : a * (1 - l) = x.1 k - x.1 (k + 2) := div_mul_cancel₀ _ (by linarith)
  change stripPoint T hT ((f, k), Set.projIcc 0 1 zero_le_one a, Real.toNNReal (l / (1 - l))) = _
  have ht : ((Set.projIcc 0 1 zero_le_one a : I) : ℝ) = a := by
    rw [Set.projIcc_of_mem _ ⟨ha₀, by linarith⟩]
  have ha₂ : ((Set.projIcc 0 1 zero_le_one a : I) : ℝ) ≤ 1 / 2 := by rw [ht]; exact ha₁
  rw [stripPoint, if_pos ha₂]
  dsimp only
  rw [ht, halfPoint_eq T f k (k + 1) ⟨by linarith, by linarith⟩]
  refine congrArg (IdealRealization.mk T.side f) (Subtype.ext (funext fun i => ?_))
  obtain ⟨e₂, e₀, e₁⟩ := triangleCoord_left k (2 * a) l
  have cover : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  dsimp only
  rw [vertexFraction_toNNReal ⟨hl₀, hlt⟩]
  rcases cover k i with rfl | rfl | rfl
  · rw [e₀]; linarith
  · rw [e₁]; linarith
  · rw [e₂]; linarith

/-- A point on the right of a side comes back from its strip. -/
theorem stripPoint_right {f : F} {k : Fin 3} {x : idealTriangle} (h : InRight k x) :
    Quot.lift (stripPoint T hT) (fun _ _ => stripPoint_glue T hT) (rightPiece T hT f k x) =
      IdealRealization.mk T.side f x := by
  obtain ⟨h₁, h₂⟩ := h
  have hsum := sum_coord x k
  have hlt := sub_coord_lt_one x k (k + 1)
  have h0 := x.2.1.1 (k + 2)
  set l : ℝ := x.1 k - x.1 (k + 1) with hl
  have hl₀ : 0 ≤ l := by linarith
  set a : ℝ := (x.1 (k + 1) - x.1 (k + 2)) / (1 - l) with ha
  have ha₀ : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have ha₁ : a ≤ 1 / 2 := by rw [ha, div_le_iff₀ (by linarith)]; linarith
  have hal : a * (1 - l) = x.1 (k + 1) - x.1 (k + 2) := div_mul_cancel₀ _ (by linarith)
  change stripPoint T hT
    (T.otherSide hT (f, k), σ (Set.projIcc 0 1 zero_le_one a), Real.toNNReal (l / (1 - l))) = _
  have ht : ((σ (Set.projIcc 0 1 zero_le_one a) : I) : ℝ) = 1 - a := by
    rw [unitInterval.coe_symm_eq, Set.projIcc_of_mem _ ⟨ha₀, by linarith⟩]
  rw [stripPoint_of_ge T hT _ _ (by rw [ht]; linarith), T.otherSide_otherSide hT, ht,
    sub_sub_cancel, halfPoint_eq T f k k ⟨by linarith, by linarith⟩]
  refine congrArg (IdealRealization.mk T.side f) (Subtype.ext (funext fun i => ?_))
  obtain ⟨e₂, e₁, e₀⟩ := triangleCoord_right k (2 * a) l
  have cover : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  dsimp only
  rw [vertexFraction_toNNReal ⟨hl₀, hlt⟩]
  rcases cover k i with rfl | rfl | rfl
  · rw [e₀]; linarith
  · rw [e₁]; linarith
  · rw [e₂]; linarith

/-- The thickened dual graph is the realisation of the triangulation. -/
def thickeningHomeomorph : (ofTriangulation T hT).Thickening ≃ₜ IdealRealization T.side where
  toFun := Quot.lift (stripPoint T hT) fun _ _ => stripPoint_glue T hT
  invFun := Quot.lift (fun p => trianglePiece T hT p.1 p.2) fun _ _ => trianglePiece_glued T hT
  left_inv := by
    rintro ⟨⟨f, k⟩, t, y⟩
    change Quot.lift (fun p => trianglePiece T hT p.1 p.2) _ (stripPoint T hT ((f, k), t, y)) = _
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · rw [stripPoint, if_pos ht, halfPoint_eq T _ _ _ (two_mul_mem ht)]
      exact trianglePiece_triangleCoord_left T hT f k ht y
    · rw [stripPoint_of_ge T hT _ _ ht, halfPoint_eq T _ _ _ (two_mul_one_sub_mem ht)]
      refine (trianglePiece_triangleCoord_right T hT _ _ ht y).trans ?_
      rw [Prod.mk.eta, T.otherSide_otherSide hT]
      rfl
  right_inv := by
    rintro ⟨f, x⟩
    change Quot.lift (stripPoint T hT) _ (trianglePiece T hT f x) = _
    obtain ⟨k, h | h⟩ := exists_inLeft_or_inRight x
    · rw [trianglePiece_left T hT h]
      exact stripPoint_left T hT h
    · rw [trianglePiece_right T hT h]
      exact stripPoint_right T hT h
  continuous_toFun := continuous_quot_lift _ (continuous_stripPoint T hT)
  continuous_invFun :=
    continuous_quot_lift _ (continuous_sigma fun f => continuous_trianglePiece T hT f)

end FaceStrip

open FaceStrip

/-- The thickened dual graph of an ideal triangulation is the surface. -/
def triangulationHomeomorph : (ofTriangulation T hT).Thickening ≃ₜ S :=
  (thickeningHomeomorph T hT).trans T.toHomeomorph

/-- The first half of the strip of a side lies in the triangle of the side. -/
theorem triangulationHomeomorph_mk_left (f : F) (k : Fin 3) {t : I} (ht : (t : ℝ) ≤ 1 / 2)
    (y : NNReal) :
    triangulationHomeomorph T hT (Thickening.mk (G := ofTriangulation T hT) (f, k) t y) =
      T.faceMap f ⟨triangleCoord k (k + 1) (2 * t) (vertexFraction y),
        triangleCoord_mem k (k + 1) (two_mul_mem ht) (vertexFraction_mem y)⟩ := by
  refine congrArg T.toHomeomorph ?_
  change stripPoint T hT ((f, k), t, y) = _
  rw [stripPoint, if_pos ht, halfPoint_eq T _ _ _ (two_mul_mem ht)]

/-- The second half of the strip of a side lies in the triangle of the second side of its edge. -/
theorem triangulationHomeomorph_mk_right (f : F) (k : Fin 3) {t : I} (ht : 1 / 2 ≤ (t : ℝ))
    (y : NNReal) :
    triangulationHomeomorph T hT
        (Thickening.mk (G := ofTriangulation T hT) (T.otherSide hT (f, k)) t y) =
      T.faceMap f ⟨triangleCoord k k (2 * (1 - t)) (vertexFraction y),
        triangleCoord_mem k k (two_mul_one_sub_mem ht) (vertexFraction_mem y)⟩ := by
  refine congrArg T.toHomeomorph ?_
  change stripPoint T hT (T.otherSide hT (f, k), t, y) = _
  rw [stripPoint_of_ge T hT _ _ ht, halfPoint_eq T _ _ _ (two_mul_one_sub_mem ht)]
  congr 1
  all_goals simp only [T.otherSide_otherSide hT]

end FatGraph

end Surface

end
