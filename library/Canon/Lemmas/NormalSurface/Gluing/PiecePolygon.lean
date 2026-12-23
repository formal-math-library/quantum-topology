/-
The pieces of the ten types as polygons.
-/
import Canon.Lemmas.NormalSurface.Gluing.MatchingEquations
import Canon.Lemmas.NormalSurface.GluingPieces
import Canon.Lemmas.NormalSurface.OctagonCut
import Canon.Lemmas.Surface.PolygonSurface.DiscPolygon

/-!
# Pieces as polygons

A triangle is a polygon with three sides, a square one with four and an octagon one with eight:
an open side is the set of its points in one open face, a corner a point on an edge, and the
inside misses the boundary of the tetrahedron.

* `NormalSurface.IsPolygonPiece`: a piece with such a map from the disc.
* `NormalSurface.exists_piece_polygon`: the pieces of the ten types are polygons.
-/

open Set Metric

namespace NormalSurface

/-- A piece of the tetrahedron with a map from the disc that makes it a polygon whose sides lie
in the faces named by `face`. -/
structure IsPolygonPiece (D : Set (stdSimplex ℝ (Fin 4))) {n : ℕ} [NeZero n]
    (h : ℂ → stdSimplex ℝ (Fin 4)) (face : Fin n → Fin 4) : Prop where
  /-- The map is continuous on the disc. -/
  continuousOn : ContinuousOn h (closedBall 0 1)
  /-- The map is injective on the disc. -/
  injOn : InjOn h (closedBall 0 1)
  /-- The disc is carried onto the piece. -/
  image_eq : h '' closedBall 0 1 = D
  /-- The inside misses the boundary. -/
  interior : ∀ z ∈ ball (0 : ℂ) 1, ∀ i, (h z : Fin 4 → ℝ) i ≠ 0
  /-- An open side lies in one open face. -/
  side : ∀ (l : Fin n), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i,
    (h (Surface.rim n ((l : ℕ) + t)) : Fin 4 → ℝ) i = 0 ↔ i = face l
  /-- A corner lies in the two faces of its sides. -/
  corner : ∀ (l : Fin n) i,
    (h (Surface.rim n ((l : ℕ) + 1)) : Fin 4 → ℝ) i = 0 ↔ i = face l ∨ i = face (l + 1)
  /-- Neighbouring sides lie in different faces. -/
  face_ne : ∀ l, face l ≠ face (l + 1)

/-- A face-preserving map carries polygons to polygons. -/
theorem IsPolygonPiece.image {D : Set (stdSimplex ℝ (Fin 4))} {n : ℕ} [NeZero n]
    {h : ℂ → stdSimplex ℝ (Fin 4)} {face : Fin n → Fin 4} (hP : IsPolygonPiece D h face)
    {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)} (hφ : IsFacePreserving φ) :
    IsPolygonPiece (φ '' D) (φ ∘ h) face where
  continuousOn := φ.continuous.comp_continuousOn hP.continuousOn
  injOn := φ.injective.comp_injOn hP.injOn
  image_eq := by rw [image_comp, hP.image_eq]
  interior z hz i hi := hP.interior z hz i ((hφ _ i).1 hi)
  side l t ht i := (hφ _ i).trans (hP.side l t ht i)
  corner l i := (hφ _ i).trans (hP.corner l i)
  face_ne := hP.face_ne

/-- The vanishing coordinates of a point, read in the order `π`, and a further mark. -/
noncomputable def pointLabel {L : Type*} (π : Equiv.Perm (Fin 4))
    (g : stdSimplex ℝ (Fin 4) → L) (x : stdSimplex ℝ (Fin 4)) : Finset (Fin 4) × L :=
  (Finset.univ.filter fun k => (x : Fin 4 → ℝ) (π k) = 0, g x)

/-- A disc with a cycle of arcs in the boundary of the tetrahedron, told apart by their labels, is
a polygon piece. -/
theorem exists_polygonPiece_of_arcs {D : Set (stdSimplex ℝ (Fin 4))} {L : Type*}
    (π : Equiv.Perm (Fin 4)) (g : stdSimplex ℝ (Fin 4) → L)
    (hD : BallCut.IsBallPair ℂ D simplexBoundary) {n : ℕ} [NeZero n]
    (c : Fin n → ℝ → stdSimplex ℝ (Fin 4)) (hc : ∀ l, ContinuousOn (c l) (Icc 0 1))
    (hi : ∀ l, InjOn (c l) (Ioo 0 1)) (hmem : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, c l t ∈ D)
    (hjoin : ∀ l, c l 1 = c (l + 1) 0) (face : Fin n → Fin 4) (o v₁ : Fin n → L)
    (hside : ∀ l, ∀ t ∈ Ioo (0 : ℝ) 1, pointLabel π g (c l t) = ({face l}, o l))
    (hstart : ∀ l, pointLabel π g (c l 0) = ({face (l - 1), face l}, v₁ l))
    (hface : ∀ l, face l ≠ face (l + 1))
    (hdist : Function.Injective
        (Sum.elim (fun l => (({face (l - 1), face l} : Finset (Fin 4)), v₁ l))
      fun l => (({face l} : Finset (Fin 4)), o l))) :
    ∃ h, IsPolygonPiece D (n := n) h (π ∘ face) := by
  have hzero : ∀ {x : stdSimplex ℝ (Fin 4)} {Z : Finset (Fin 4)} {b : L},
      pointLabel π g x = (Z, b) → ∀ i, (x : Fin 4 → ℝ) i = 0 ↔ π.symm i ∈ Z := by
    intro x Z b hx i
    rw [show Z = (pointLabel π g x).1 by rw [hx]]
    simp [pointLabel]
  have hbd : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, c l t ∈ simplexBoundary := fun l t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact ⟨π (face l), (hzero (hstart l) _).2 (by simp)⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · rw [hjoin]
      exact ⟨π (face (l + 1)), (hzero (hstart _) _).2 (by simp)⟩
    · exact ⟨π (face l), (hzero (hside l t ⟨h0, h1⟩) _).2 (by simp)⟩
  obtain ⟨h, hcont, hinj, himg, hint, harc⟩ := Surface.exists_polygon_of_arcs hD c hc hi
    (fun l t ht => ⟨hmem l t ht, hbd l t ht⟩) hjoin (pointLabel π g) _ _ hstart hside hdist
  refine ⟨h, hcont, hinj, himg, fun z hz i hi => hint z hz ⟨i, hi⟩, fun l t ht i => ?_,
    fun l i => ?_, fun l e => hface l (π.injective e)⟩
  · rw [harc l t (Ioo_subset_Icc_self ht), hzero (hside l t ht), Finset.mem_singleton,
      Equiv.symm_apply_eq]
    rfl
  · rw [harc l 1 (right_mem_Icc.2 zero_le_one), hjoin, hzero (hstart (l + 1)), add_sub_cancel_right,
      Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    rfl

/-- The vanishing coordinates determine the first component of the label. -/
theorem pointLabel_eq {L : Type*} {π : Equiv.Perm (Fin 4)} {g : stdSimplex ℝ (Fin 4) → L}
    {x : stdSimplex ℝ (Fin 4)} {Z : Finset (Fin 4)} {b : L}
    (hZ : ∀ k, (x : Fin 4 → ℝ) (π k) = 0 ↔ k ∈ Z) (hb : g x = b) :
    pointLabel π g x = (Z, b) :=
  Prod.ext (Finset.ext fun k => by simpa [pointLabel] using hZ k) hb

/-- A flat disc whose corners and sides are listed is a polygon piece. -/
theorem exists_flat_polygon {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin 4)) {c : Fin 4 → ℝ}
    (hc : ∀ i, c i ≠ 0) (u v face : Fin n → Fin 4) (hu : ∀ l, c (π (u l)) < 0)
    (hv : ∀ l, 0 < c (π (v l)))
    (hfour : ∀ l i, i ≠ face l ↔ i = u l ∨ i = v l ∨ i = u (l + 1) ∨ i = v (l + 1))
    (htwo : ∀ l i, (i ≠ u l ∧ i ≠ v l) ↔ i = face (l - 1) ∨ i = face l)
    (hface : ∀ l, face l ≠ face (l + 1))
    (hdist : Function.Injective (Sum.elim
      (fun l => (({face (l - 1), face l} : Finset (Fin 4)), ())) fun l => ({face l}, ()))) :
    ∃ h, IsPolygonPiece {x | affineValue c x = 0} (n := n) h (π ∘ face) := by
  have hdisc : BallCut.IsBallPair ℂ {x | affineValue c x = 0} simplexBoundary := by
    have hD : IsNormalDisc {x | affineValue c x = 0} :=
      ⟨Homeomorph.refl _, c, isFacePreserving_refl, hc, ⟨_, hu 0⟩, ⟨_, hv 0⟩, by simp⟩
    obtain ⟨A, B, hcut, -, -⟩ := hD.isGoodCut
    exact hcut.disc
  -- the corners
  let s : Fin n → ℝ := fun l => c (π (v l)) / (c (π (v l)) - c (π (u l)))
  have hd : ∀ l, 0 < c (π (v l)) - c (π (u l)) := fun l => by linarith [hu l, hv l]
  have hs : ∀ l, 0 < s l ∧ s l < 1 := fun l =>
    ⟨div_pos (hv l) (hd l), (div_lt_one (hd l)).2 (by linarith [hu l])⟩
  let C : Fin n → stdSimplex ℝ (Fin 4) := fun l =>
    edgePoint (π (u l)) (π (v l)) (s l) (hs l).1.le (hs l).2.le
  have huv : ∀ l, π (u l) ≠ π (v l) := fun l e => by linarith [hu l, hv l, congrArg c e]
  have hC0 : ∀ l, affineValue c (C l) = 0 := fun l => by
    rw [affineValue_edgePoint]
    have := hd l
    simp only [s]
    field_simp
    ring
  have hCpos : ∀ l k, 0 < (C l : Fin 4 → ℝ) (π k) ↔ k = u l ∨ k = v l := fun l k => by
    by_cases hku : k = u l
    · simp [hku, C, edgePoint_apply_left (huv l), (hs l).1]
    by_cases hkv : k = v l
    · simp [hkv, C, edgePoint_apply_right (huv l), (hs l).2]
    simp [hku, hkv, C, edgePoint_apply, π.injective.ne hku, π.injective.ne hkv]
  have hCzero : ∀ l k, (C l : Fin 4 → ℝ) (π k) = 0 ↔ k = face (l - 1) ∨ k = face l := fun l k => by
    rw [← htwo, ← not_or, ← hCpos, not_lt]
    exact ⟨fun e => e.le, fun e => e.antisymm (coord_nonneg _ _)⟩
  -- the sides
  let arc : Fin n → ℝ → stdSimplex ℝ (Fin 4) := fun l t =>
    ⟨fun i => (1 - (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) * (C l : Fin 4 → ℝ) i +
      (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) * (C (l + 1) : Fin 4 → ℝ) i,
    convex_stdSimplex ℝ (Fin 4) (C l).2 (C (l + 1)).2
      (sub_nonneg.2 (projIcc (0 : ℝ) 1 zero_le_one t).2.2) (projIcc (0 : ℝ) 1 zero_le_one t).2.1
      (sub_add_cancel _ _)⟩
  have harc : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (arc l t : Fin 4 → ℝ) i =
      (1 - t) * (C l : Fin 4 → ℝ) i + t * (C (l + 1) : Fin 4 → ℝ) i := fun l t ht i => by
    show (1 - (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) * _ + _ * _ = _
    rw [projIcc_of_mem _ ht]
  have hend : ∀ l, arc l 0 = C l ∧ arc l 1 = C (l + 1) := fun l =>
    ⟨stdSimplex.ext (funext fun i => by rw [harc l 0 (left_mem_Icc.2 zero_le_one)]; ring),
      stdSimplex.ext (funext fun i => by rw [harc l 1 (right_mem_Icc.2 zero_le_one)]; ring)⟩
  refine exists_polygonPiece_of_arcs π (fun _ => ()) hdisc arc (fun l => ?_) (fun l => ?_)
    (fun l t ht => ?_) (fun l => (hend l).2.trans (hend (l + 1)).1.symm) face _ _
    (fun l t ht => ?_) (fun l => ?_) hface hdist
  · exact (Continuous.subtype_mk (by fun_prop) _).continuousOn
  · intro a ha b hb hab
    have hk : face (l - 1) ≠ face l := by simpa using hface (l - 1)
    have h0 : (C l : Fin 4 → ℝ) (π (face (l - 1))) = 0 := (hCzero l _).2 (Or.inl rfl)
    have h1 : (C (l + 1) : Fin 4 → ℝ) (π (face (l - 1))) ≠ 0 := fun e => by
      have h2 := (hfour l _).1 hk
      have hn := (htwo l _).2 (Or.inl rfl)
      have hp := (hCpos (l + 1) (face (l - 1))).2
        ((h2.resolve_left hn.1).resolve_left hn.2)
      linarith
    have e := congrArg (fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) (π (face (l - 1)))) hab
    simp only [harc l _ (Ioo_subset_Icc_self ha), harc l _ (Ioo_subset_Icc_self hb), h0,
      mul_zero, zero_add] at e
    exact mul_right_cancel₀ h1 e
  · show affineValue c (arc l t) = 0
    have e : affineValue c (arc l t) =
        (1 - t) * affineValue c (C l) + t * affineValue c (C (l + 1)) := by
      simp only [affineValue, harc l t ht, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hC0, hC0, mul_zero, mul_zero, add_zero]
  · refine pointLabel_eq (fun k => ?_) rfl
    rw [harc l t (Ioo_subset_Icc_self ht), Finset.mem_singleton,
      add_eq_zero_iff_of_nonneg (mul_nonneg (by linarith [ht.2]) (coord_nonneg _ _))
        (mul_nonneg ht.1.le (coord_nonneg _ _)),
      mul_eq_zero_iff_left (by linarith [ht.2] : 1 - t ≠ 0),
      mul_eq_zero_iff_left ht.1.ne', hCzero, hCzero, ← htwo, ← htwo]
    have h4 := hfour l k
    tauto
  · exact pointLabel_eq (fun k => by simp [(hend l).1, hCzero]) rfl

/-- The flat triangle at a corner is a polygon with three sides. -/
theorem exists_triangle_polygon (π : Equiv.Perm (Fin 4)) {c : Fin 4 → ℝ} (h0 : c (π 0) < 0)
    (h1 : ∀ k, k ≠ 0 → 0 < c (π k)) :
    ∃ h face, IsPolygonPiece {x | affineValue c x = 0} (n := 3) h face := by
  obtain ⟨h, hh⟩ := exists_flat_polygon (n := 3) π (c := c)
    (fun i => by
      obtain ⟨k, rfl⟩ := π.surjective i
      rcases eq_or_ne k 0 with rfl | hk
      exacts [h0.ne, (h1 k hk).ne'])
    ![0, 0, 0] ![1, 2, 3] ![3, 1, 2] (fun l => by fin_cases l <;> exact h0)
    (fun l => h1 _ (by fin_cases l <;> decide)) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h, _, hh⟩

/-- The flat square is a polygon with four sides. -/
theorem exists_square_polygon (π : Equiv.Perm (Fin 4)) {c : Fin 4 → ℝ}
    (h0 : c (π 0) < 0 ∧ c (π 1) < 0) (h1 : 0 < c (π 2) ∧ 0 < c (π 3)) :
    ∃ h face, IsPolygonPiece {x | affineValue c x = 0} (n := 4) h face := by
  obtain ⟨h, hh⟩ := exists_flat_polygon (n := 4) π (c := c)
    (fun i => by
      obtain ⟨k, rfl⟩ := π.surjective i
      fin_cases k
      exacts [h0.1.ne, h0.2.ne, h1.1.ne', h1.2.ne'])
    ![0, 0, 1, 1] ![2, 3, 3, 2] ![1, 2, 0, 3]
    (fun l => by fin_cases l <;> first | exact h0.1 | exact h0.2)
    (fun l => by fin_cases l <;> first | exact h1.1 | exact h1.2)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨h, _, hh⟩

/-- Unnormalised coordinates of a point of a side of the model octagon, from the small
coordinate `r` and the middle one `s`. -/
def octagonSide (l : Fin 8) (s r : ℝ) : Fin 4 → ℝ :=
  ![![s, 0, 1, r], ![0, s, 1, r], ![r, 1, s, 0], ![r, 1, 0, s],
    ![0, s, r, 1], ![s, 0, r, 1], ![1, r, 0, s], ![1, r, s, 0]] l

/-- The face of a side of the model octagon. -/
def octagonFace : Fin 8 → Fin 4 := ![1, 0, 3, 2, 0, 1, 2, 3]

/-- Whether a side of the model octagon runs towards the edge it meets with its middle
coordinate. -/
def octagonRev : Fin 8 → Bool := ![false, true, false, true, false, true, false, true]

/-- The order within the two pairs of coordinates along a side. -/
def octagonMark : Fin 8 → Bool × Bool :=
  ![(false, false), (true, false), (true, false), (true, true), (true, true), (false, true),
    (false, true), (false, false)]

/-- The order within the two pairs of coordinates at the start of a side. -/
def octagonCornerMark : Fin 8 → Bool × Bool :=
  ![(false, false), (false, false), (true, false), (true, false), (true, true), (false, true),
    (false, true), (false, false)]

/-- The weights are not negative, and not all zero. -/
theorem octagonSide_nonneg {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (l : Fin 8) :
    (∀ k, 0 ≤ octagonSide l s r k) ∧ 0 < ∑ k, octagonSide l s r k := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases l <;> fin_cases k <;> simp [octagonSide, hr, hs]
  · fin_cases l <;> simp [octagonSide, Fin.sum_univ_four] <;> linarith

/-- The sides lie on the saddle. -/
theorem octagonSide_value {s r : ℝ} (h : s ^ 2 = 1 - 3 * r + r ^ 2) (l : Fin 8) :
    octagonSide l s r 0 ^ 2 + octagonSide l s r 1 ^ 2 - octagonSide l s r 2 ^ 2
      - octagonSide l s r 3 ^ 2 - 3 * (octagonSide l s r 0 * octagonSide l s r 1
      - octagonSide l s r 2 * octagonSide l s r 3) = 0 := by
  fin_cases l <;> simp [octagonSide] <;> linarith

/-- Inside a side. -/
theorem octagonSide_inner {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hr1 : r < 1) (l : Fin 8) :
    (∀ k, octagonSide l s r k = 0 ↔ k = octagonFace l) ∧
      (decide (octagonSide l s r 0 < octagonSide l s r 1),
        decide (octagonSide l s r 2 < octagonSide l s r 3)) = octagonMark l := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases l <;> fin_cases k <;> simp [octagonSide, octagonFace, hr.ne', hs.ne']
  · fin_cases l <;> simp [octagonSide, octagonMark, hr1, hs, hs.le, hr1.le]

/-- At the start of a side. -/
theorem octagonSide_start {R : ℝ} (hR : 0 < R) (hR1 : R < 1) (l : Fin 8) :
    (∀ k, octagonSide l (if octagonRev l then 0 else 1) (if octagonRev l then R else 0) k = 0 ↔
      k = octagonFace (l - 1) ∨ k = octagonFace l) ∧
      (decide (octagonSide l (if octagonRev l then 0 else 1) (if octagonRev l then R else 0) 0 <
          octagonSide l (if octagonRev l then 0 else 1) (if octagonRev l then R else 0) 1),
        decide (octagonSide l (if octagonRev l then 0 else 1) (if octagonRev l then R else 0) 2 <
          octagonSide l (if octagonRev l then 0 else 1) (if octagonRev l then R else 0) 3)) =
        octagonCornerMark l := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases l <;> fin_cases k <;> simp [octagonSide, octagonRev, octagonFace, hR.ne']
  · fin_cases l <;> simp [octagonSide, octagonRev, octagonCornerMark, hR1, hR1.le]

/-- A side ends where the next starts. -/
theorem octagonSide_join (R : ℝ) (l : Fin 8) :
    octagonSide l (if octagonRev l then 1 else 0) (if octagonRev l then 0 else R) =
      octagonSide (l + 1) (if octagonRev (l + 1) then 0 else 1)
        (if octagonRev (l + 1) then R else 0) := by
  fin_cases l <;> simp [octagonSide, octagonRev]

/-- The model octagon is a polygon with eight sides. -/
theorem exists_octagon_polygon (π : Equiv.Perm (Fin 4)) :
    ∃ h face, IsPolygonPiece {x | octagonValue π x = 0} (n := 8) h face := by
  have hdisc : BallCut.IsBallPair ℂ {x | octagonValue π x = 0} simplexBoundary := by
    have hD : IsOctagon {x | octagonValue π x = 0} :=
      ⟨π, Homeomorph.refl _, isFacePreserving_refl, by simp⟩
    obtain ⟨A, B, hcut, -, -⟩ := hD.isGoodCut
    exact hcut.disc
  set R : ℝ := (3 - Real.sqrt 5) / 2 with hR
  have hR2 : R ^ 2 - 3 * R + 1 = 0 := by
    rw [hR]
    linear_combination (Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)) / 4
  have hR01 : 0 < R ∧ R < 1 := by
    have h1 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have h2 : 1 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    constructor <;> rw [hR] <;> linarith
  let σ : ℝ → ℝ := fun r => Real.sqrt (max 0 (1 - 3 * r + r ^ 2))
  have hσ0 : σ 0 = 1 := by simp [σ]
  have hσR : σ R = 0 := by
    simp only [σ]
    rw [show 1 - 3 * R + R ^ 2 = 0 by linarith, max_self, Real.sqrt_zero]
  have hσpos : ∀ r, r < R → 0 < σ r := fun r hr => Real.sqrt_pos.2 <| lt_max_of_lt_right <| by
    have : 0 < 3 - r - R := by linarith [hR01.2]
    nlinarith [mul_pos (sub_pos.2 hr) this]
  have hσsq : ∀ r ∈ Icc 0 R, σ r ^ 2 = 1 - 3 * r + r ^ 2 := fun r hr => by
    have : 0 ≤ 1 - 3 * r + r ^ 2 := by nlinarith [hr.1, hr.2, hR01.2]
    simp only [σ]
    rw [max_eq_right this, Real.sq_sqrt this]
  let w : Fin 8 → ℝ → Fin 4 → ℝ := fun l r => octagonSide l (σ r) r
  have hw0 : ∀ l r, 0 ≤ r → ∀ k, 0 ≤ w l r k := fun l r hr =>
    (octagonSide_nonneg (Real.sqrt_nonneg _) hr l).1
  have hw1 : ∀ l r, 0 ≤ r → 0 < ∑ k, w l r k := fun l r hr =>
    (octagonSide_nonneg (Real.sqrt_nonneg _) hr l).2
  have hwsum : ∀ l r, ∑ i, w l r (π.symm i) = ∑ k, w l r k := fun l r => Equiv.sum_comp π.symm _
  let pt : Fin 8 → ℝ → stdSimplex ℝ (Fin 4) := fun l r =>
    ⟨fun i => w l (max 0 r) (π.symm i) / ∑ k, w l (max 0 r) k,
      fun i => div_nonneg (hw0 l _ (le_max_left _ _) _) (hw1 l _ (le_max_left _ _)).le,
      show ∑ i, _ = (1 : ℝ) by
        rw [← Finset.sum_div, hwsum, div_self (hw1 l _ (le_max_left _ _)).ne']⟩
  have hpt : ∀ l r, 0 ≤ r → ∀ k,
      (pt l r : Fin 4 → ℝ) (π k) = w l r k / ∑ j, w l r j := fun l r hr k => by
    show w l (max 0 r) (π.symm (π k)) / _ = _
    rw [max_eq_right hr, π.symm_apply_apply]
  let arc : Fin 8 → ℝ → stdSimplex ℝ (Fin 4) := fun l t =>
    pt l (R * Surface.turnParam (octagonRev l) t)
  let g : stdSimplex ℝ (Fin 4) → Bool × Bool := fun x =>
    (decide ((x : Fin 4 → ℝ) (π 0) < (x : Fin 4 → ℝ) (π 1)),
      decide ((x : Fin 4 → ℝ) (π 2) < (x : Fin 4 → ℝ) (π 3)))
  have hrange : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, R * Surface.turnParam (octagonRev l) t ∈ Icc 0 R :=
    fun l t ht => by
      have h := (Surface.turnParam_mem_Icc (b := octagonRev l)).2 ht
      exact ⟨mul_nonneg hR01.1.le h.1, mul_le_of_le_one_right hR01.1.le h.2⟩
  have hwc : ∀ l k, Continuous fun r => w l r k := fun l k => by
    fin_cases l <;> fin_cases k <;> simp [w, σ, octagonSide] <;> fun_prop
  have hptc : ∀ l, Continuous (pt l) := fun l => by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Continuous.div ?_ ?_ fun r => (hw1 l _ (le_max_left _ _)).ne'
    · exact (hwc l _).comp (continuous_const.max continuous_id)
    · exact continuous_finsetSum _ fun k _ => (hwc l k).comp (continuous_const.max continuous_id)
  have hturn : ∀ b, Continuous (Surface.turnParam b) := fun b => by
    show Continuous fun t : ℝ => if b then 1 - t else t
    cases b <;> simp <;> fun_prop
  have hinj : ∀ l, InjOn (pt l) (Ioo 0 R) := fun l a ha b hb hab => by
    -- the small weight over the large one
    have h : ∀ k, w l a k / (∑ j, w l a j) = w l b k / ∑ j, w l b j := fun k => by
      rw [← hpt l a ha.1.le, ← hpt l b hb.1.le, hab]
    have hA := hw1 l a ha.1.le
    have hB := hw1 l b hb.1.le
    have h' : ∀ k, w l a k * (∑ j, w l b j) = w l b k * ∑ j, w l a j := fun k =>
      (div_eq_div_iff hA.ne' hB.ne').1 (h k)
    have k0 := h' 0
    have k1 := h' 1
    have k2 := h' 2
    have k3 := h' 3
    generalize hSa : ∑ j, w l a j = Sa at k0 k1 k2 k3 hA
    generalize hSb : ∑ j, w l b j = Sb at k0 k1 k2 k3 hB
    fin_cases l <;> simp [w, octagonSide] at k0 k1 k2 k3 <;>
      (obtain rfl : Sa = Sb := by linarith) <;> simp [hA.ne'] at k0 k1 k2 k3 <;> linarith
  refine ⟨_, _, (exists_polygonPiece_of_arcs π g hdisc arc
    (fun l => ((hptc l).comp (continuous_const.mul (hturn _))).continuousOn) (fun l => ?_)
    (fun l t ht => ?_) (fun l => ?_) octagonFace octagonMark octagonCornerMark
    (fun l t ht => ?_) (fun l => ?_) (by decide) (by decide)).choose_spec⟩
  · intro a ha b hb hab
    have hm : ∀ t ∈ Ioo (0 : ℝ) 1, R * Surface.turnParam (octagonRev l) t ∈ Ioo 0 R :=
      fun t ht => by
      have h := (Surface.turnParam_mem_Ioo (b := octagonRev l)).2 ht
      exact ⟨mul_pos hR01.1 h.1, mul_lt_of_lt_one_right hR01.1 h.2⟩
    have e := mul_left_cancel₀ hR01.1.ne' (hinj l (hm a ha) (hm b hb) hab)
    simpa using congrArg (Surface.turnParam (octagonRev l)) e
  · have hr := hrange l t ht
    show octagonValue π (arc l t) = 0
    simp only [arc, octagonValue]
    generalize R * Surface.turnParam (octagonRev l) t = r at hr
    have hp := hw1 l r hr.1
    have hv := octagonSide_value (hσsq r hr) l
    simp only [hpt l r hr.1]
    field_simp
    simp only [w]
    linarith
  · have hm := hrange l 1 (right_mem_Icc.2 zero_le_one)
    have hm' := hrange (l + 1) 0 (left_mem_Icc.2 zero_le_one)
    refine stdSimplex.ext (funext fun i => ?_)
    obtain ⟨k, rfl⟩ := π.surjective i
    simp only [arc, hpt _ _ hm.1, hpt _ _ hm'.1]
    rw [show w l (R * Surface.turnParam (octagonRev l) 1) =
        w (l + 1) (R * Surface.turnParam (octagonRev (l + 1)) 0) by
      simp only [w]
      have h := octagonSide_join R l
      cases e : octagonRev l <;> cases e' : octagonRev (l + 1) <;>
        simpa [Surface.turnParam, e, e', hσ0, hσR] using h]
  · have h := (Surface.turnParam_mem_Ioo (b := octagonRev l)).2 ht
    have hr : R * Surface.turnParam (octagonRev l) t ∈ Ioo 0 R :=
      ⟨mul_pos hR01.1 h.1, mul_lt_of_lt_one_right hR01.1 h.2⟩
    simp only [arc]
    generalize R * Surface.turnParam (octagonRev l) t = r at hr
    obtain ⟨h0, h1⟩ := octagonSide_inner (hσpos r hr.2) hr.1 (hr.2.trans hR01.2) l
    have hp := hw1 l r hr.1.le
    refine pointLabel_eq (fun k => ?_) ?_
    · rw [hpt l r hr.1.le, div_eq_zero_iff, or_iff_left hp.ne', Finset.mem_singleton]
      exact h0 k
    · simp only [g, hpt l r hr.1.le, div_lt_div_iff_of_pos_right hp]
      exact h1
  · have hr : R * Surface.turnParam (octagonRev l) 0 = if octagonRev l then R else 0 := by
      cases octagonRev l <;> simp [Surface.turnParam]
    have hs : σ (if octagonRev l then R else 0) = if octagonRev l then 0 else 1 := by
      cases octagonRev l <;> simp [hσ0, hσR]
    obtain ⟨h0, h1⟩ := octagonSide_start hR01.1 hR01.2 l
    have hnn : (0 : ℝ) ≤ if octagonRev l then R else 0 := by
      cases octagonRev l <;> simp [hR01.1.le]
    have hp := hw1 l _ hnn
    simp only [arc, hr]
    refine pointLabel_eq (fun k => ?_) ?_
    · rw [hpt l _ hnn, div_eq_zero_iff, or_iff_left hp.ne', Finset.mem_insert,
        Finset.mem_singleton]
      simp only [w, hs]
      exact h0 k
    · simp only [g, hpt l _ hnn, div_lt_div_iff_of_pos_right hp]
      simp only [w, hs]
      exact h1

/-- The number of sides of a piece of each type. -/
def pieceSides : Fin 10 → ℕ :=
  ![3, 3, 3, 3, 4, 4, 4, 8, 8, 8]

instance (k : Fin 10) : NeZero (pieceSides k) :=
  ⟨by revert k; decide⟩

/-- **Every piece of the ten types is a polygon.** -/
theorem exists_piece_polygon {k : Fin 10} {D : Set (stdSimplex ℝ (Fin 4))}
    (hD : IsPieceOfType k D) :
    ∃ h face, IsPolygonPiece D (n := pieceSides k) h face := by
  have htri : ∀ a : Fin 4, IsDiscSeparating {a} D →
      ∃ h face, IsPolygonPiece D (n := 3) h face := by
    rintro a ⟨φ, c, hφ, hneg, hpos, rfl⟩
    obtain ⟨h, f, hh⟩ := exists_triangle_polygon (Equiv.swap 0 a) (c := c)
      (by simpa using hneg a (Finset.mem_singleton_self a))
      (fun k hk => hpos _ (by
        rw [Finset.mem_singleton, ← Equiv.swap_apply_left (0 : Fin 4) a]
        exact (Equiv.swap 0 a).injective.ne hk))
    exact ⟨_, f, hh.image hφ⟩
  have hsq : ∀ π : Equiv.Perm (Fin 4), IsDiscSeparating {π 0, π 1} D →
      ∃ h face, IsPolygonPiece D (n := 4) h face := by
    rintro π ⟨φ, c, hφ, hneg, hpos, rfl⟩
    obtain ⟨h, f, hh⟩ := exists_square_polygon π (c := c) ⟨hneg _ (by simp), hneg _ (by simp)⟩
      ⟨hpos _ (by simp [π.injective.eq_iff]), hpos _ (by simp [π.injective.eq_iff])⟩
    exact ⟨_, f, hh.image hφ⟩
  have hoct : ∀ π, IsOctagonOfType π D → ∃ h face, IsPolygonPiece D (n := 8) h face := by
    rintro π ⟨φ, hφ, rfl⟩
    obtain ⟨h, f, hh⟩ := exists_octagon_polygon π
    exact ⟨_, f, hh.image hφ⟩
  fin_cases k
  exacts [htri 0 hD, htri 1 hD, htri 2 hD, htri 3 hD, hsq 1 hD, hsq (Equiv.swap 1 2) hD,
    hsq (Equiv.swap 1 3) hD, hoct _ hD, hoct _ hD, hoct _ hD]

end NormalSurface
