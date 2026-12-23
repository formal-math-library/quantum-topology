/-
The star subdivision of a face of an ideal triangulation at one of its points: labels and fibres.
-/
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.IdealTriangulation.ConeMap

/-!
# The star subdivision of a face at a point

Let `x₀` be a point of the face `f₀` of an ideal triangulation `T`.  Joining `x₀` to the vertices
of `f₀` cuts the face into the cones from `x₀` over its sides: three cones if `x₀` lies inside
the face, two if it lies on a side.  With the other faces of `T` they are the faces of the *star
subdivision* of `f₀` at `x₀`.  Its sides are labelled by the edges of `T`, for the sides which
are sides of faces of `T`, and by the three vertices of `f₀`, for the sides which join `x₀` to a
vertex.  When `x₀` is the only point of the triangles with its image in the surface, the faces
of the star subdivision, as maps into the surface, are glued exactly along the sides with equal
labels: this is the combinatorial half of the fact that the star subdivision is an ideal
triangulation of the surface minus the image of `x₀`.

## Main definitions

* `Surface.StarFace f₀ x₀`, `Surface.StarEdge side f₀ x₀`: the faces and the edges of the star
  subdivision.
* `Surface.starSide side f₀ x₀`: the labelling of its sides.
* `Surface.IdealTriangulation.starFaceMap T f₀ x₀`: its faces, as maps into the surface.

## Main statements

* `Surface.sideLeTwo_starSide`: no edge of the star subdivision is a side three times.
* `Surface.IdealTriangulation.starFaceMap_eq_iff`: two points of the faces of the star
  subdivision have the same image exactly when they are equal or glued.
-/

open Set Topology

namespace Surface

variable {F E : Type*}

/-- The faces of the star subdivision of the face `f₀` at the point `x₀`: the faces other than
`f₀`, and one cone from `x₀` for every vertex at which `x₀` has a positive coordinate. -/
abbrev StarFace (f₀ : F) (x₀ : idealTriangle) : Type _ :=
  {g : F // g ≠ f₀} ⊕ {j : Fin 3 // 0 < (x₀ : Fin 3 → ℝ) j}

/-- The face of which a face of the star subdivision is a part. -/
def starBase (f₀ : F) (x₀ : idealTriangle) : StarFace f₀ x₀ → F
  | Sum.inl g => g.1
  | Sum.inr _ => f₀

/-- The position of a face of the star subdivision in its face: the identity for the faces
other than `f₀`, the cone maps for the cones from `x₀`. -/
def starMap (f₀ : F) (x₀ : idealTriangle) : StarFace f₀ x₀ → idealTriangle → idealTriangle
  | Sum.inl _, y => y
  | Sum.inr j, y => ⟨coneVec x₀ j y, coneVec_mem x₀.2 j.2 y.2⟩

/-- The labels of the sides of the faces of the star subdivision: the old labels on the sides
which are sides of the given faces, and for every vertex `i` of `f₀` a new label on the two
sides which join `x₀` to that vertex. -/
def starLabel (side : F → Fin 3 → E) (f₀ : F) (x₀ : idealTriangle) :
    StarFace f₀ x₀ → Fin 3 → E ⊕ Fin 3
  | Sum.inl g, m => Sum.inl (side g.1 m)
  | Sum.inr j, m =>
    if m = j.1 + 1 then Sum.inl (side f₀ m) else if m = j.1 then Sum.inr (m + 1) else Sum.inr m

variable {side : F → Fin 3 → E} {f₀ : F} {x₀ : idealTriangle}

/-- In a cone, the side opposite to `x₀` keeps its label. -/
theorem starLabel_inr_add_one (side : F → Fin 3 → E) (j : {j : Fin 3 // 0 < (x₀ : Fin 3 → ℝ) j}) :
    starLabel side f₀ x₀ (Sum.inr j) (j.1 + 1) = Sum.inl (side f₀ (j.1 + 1)) :=
  if_pos rfl

/-- In the cone of the vertex `j`, the side `j` joins `x₀` to the vertex `j + 1`. -/
theorem starLabel_inr_self (side : F → Fin 3 → E) (j : {j : Fin 3 // 0 < (x₀ : Fin 3 → ℝ) j}) :
    starLabel side f₀ x₀ (Sum.inr j) j.1 = Sum.inr (j.1 + 1) := by
  have h : ¬ j.1 = j.1 + 1 := by generalize j.1 = a; revert a; decide
  simp [starLabel, h]

/-- In the cone of the vertex `j`, the side `j + 2` joins the vertex `j + 2` to `x₀`. -/
theorem starLabel_inr_add_two (side : F → Fin 3 → E)
    (j : {j : Fin 3 // 0 < (x₀ : Fin 3 → ℝ) j}) :
    starLabel side f₀ x₀ (Sum.inr j) (j.1 + 2) = Sum.inr (j.1 + 2) := by
  have h : ¬ j.1 + 2 = j.1 + 1 := by generalize j.1 = a; revert a; decide
  have h' : ¬ j.1 + 2 = j.1 := by generalize j.1 = a; revert a; decide
  simp [starLabel, h, h']

/-- A side of a face of the star subdivision with an old label is a side of the face it lies
in, with that label, and it is the side opposite to `x₀` if the face is a cone. -/
theorem starLabel_eq_inl_iff {p : StarFace f₀ x₀} {m : Fin 3} {e : E} :
    starLabel side f₀ x₀ p m = Sum.inl e ↔
      side (starBase f₀ x₀ p) m = e ∧ ∀ j, p = Sum.inr j → m = j.1 + 1 := by
  rcases p with g | j
  · simp [starLabel, starBase]
  · constructor
    · intro h
      rcases fin3_cases j.1 m with rfl | rfl | rfl
      · rw [starLabel_inr_self] at h
        exact absurd h (by simp)
      · rw [starLabel_inr_add_one] at h
        exact ⟨Sum.inl.inj h, fun j' hj' => by rw [Sum.inr.inj hj']⟩
      · rw [starLabel_inr_add_two] at h
        exact absurd h (by simp)
    · rintro ⟨h1, h2⟩
      obtain rfl := h2 j rfl
      rw [starLabel_inr_add_one, ← h1]
      rfl

/-- A side of a face of the star subdivision with the new label of the vertex `i` is one of two
sides of cones. -/
theorem starLabel_eq_inr_iff {p : StarFace f₀ x₀} {m i : Fin 3} :
    starLabel side f₀ x₀ p m = Sum.inr i ↔
      ∃ j, p = Sum.inr j ∧ ((j.1 = i + 2 ∧ m = i + 2) ∨ (j.1 = i + 1 ∧ m = i)) := by
  have e1 : ∀ a b : Fin 3, a + 1 = b → a = b + 2 := by decide
  have e2 : ∀ a b : Fin 3, a + 2 = b → a = b + 1 := by decide
  have e3 : ∀ b : Fin 3, b + 2 + 1 = b := by decide
  have e4 : ∀ b : Fin 3, b + 1 + 2 = b := by decide
  rcases p with g | j
  · simp [starLabel]
  · constructor
    · intro h
      refine ⟨j, rfl, ?_⟩
      rcases fin3_cases j.1 m with rfl | rfl | rfl
      · rw [starLabel_inr_self] at h
        have h' := e1 _ _ (Sum.inr.inj h)
        exact Or.inl ⟨h', h'⟩
      · rw [starLabel_inr_add_one] at h
        exact absurd h (by simp)
      · rw [starLabel_inr_add_two] at h
        have h' := Sum.inr.inj h
        exact Or.inr ⟨e2 _ _ h', h'⟩
    · rintro ⟨j', hj', h | h⟩
      · obtain rfl := Sum.inr.inj hj'
        obtain ⟨h1, rfl⟩ := h
        rw [← h1, starLabel_inr_self, h1, e3]
      · obtain rfl := Sum.inr.inj hj'
        obtain ⟨h1, rfl⟩ := h
        have : m = j.1 + 2 := by rw [h1, e4]
        rw [this, starLabel_inr_add_two, ← this]

/-- The edges of the star subdivision: the labels carried by the sides of its faces. -/
abbrev StarEdge (side : F → Fin 3 → E) (f₀ : F) (x₀ : idealTriangle) : Type _ :=
  {e : E ⊕ Fin 3 // ∃ p m, starLabel side f₀ x₀ p m = e}

/-- The labelling of the sides of the faces of the star subdivision by its edges. -/
def starSide (side : F → Fin 3 → E) (f₀ : F) (x₀ : idealTriangle) (p : StarFace f₀ x₀)
    (m : Fin 3) : StarEdge side f₀ x₀ :=
  ⟨starLabel side f₀ x₀ p m, p, m, rfl⟩

/-- Two sides of the star subdivision lie on the same edge exactly when they have the same
label. -/
theorem starSide_eq_iff {p q : StarFace f₀ x₀} {m l : Fin 3} :
    starSide side f₀ x₀ p m = starSide side f₀ x₀ q l ↔
      starLabel side f₀ x₀ p m = starLabel side f₀ x₀ q l :=
  Subtype.ext_iff

/-- Two sides with old labels which are the same side of the same face are equal. -/
theorem eq_of_starBase_eq {X Y : StarFace f₀ x₀ × Fin 3} {e e' : E}
    (hX : starLabel side f₀ x₀ X.1 X.2 = Sum.inl e)
    (hY : starLabel side f₀ x₀ Y.1 Y.2 = Sum.inl e')
    (h : (starBase f₀ x₀ X.1, X.2) = (starBase f₀ x₀ Y.1, Y.2)) : X = Y := by
  obtain ⟨p, m⟩ := X
  obtain ⟨q, l⟩ := Y
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl : m = l := h2
  have hX' := (starLabel_eq_inl_iff.1 hX).2
  have hY' := (starLabel_eq_inl_iff.1 hY).2
  rcases p with g | j <;> rcases q with g' | j'
  · exact Prod.ext (congrArg Sum.inl (Subtype.ext h1)) rfl
  · exact absurd h1 g.2
  · exact absurd h1.symm g'.2
  · have a := hX' j rfl
    have b := hY' j' rfl
    have : j.1 = j'.1 := add_right_cancel (a.symm.trans b)
    exact Prod.ext (congrArg Sum.inr (Subtype.ext this)) rfl

/-- No edge of the star subdivision is a side three times. -/
theorem sideLeTwo_starSide (hs : SideLeTwo side) (f₀ : F) (x₀ : idealTriangle) :
    SideLeTwo (starSide side f₀ x₀) := by
  intro P Q R hPQ hQR
  have hPQ' := starSide_eq_iff.1 hPQ
  have hQR' := starSide_eq_iff.1 hQR
  rcases hlab : starLabel side f₀ x₀ P.1 P.2 with e | i
  · have hQ : starLabel side f₀ x₀ Q.1 Q.2 = Sum.inl e := hPQ'.symm.trans hlab
    have hR : starLabel side f₀ x₀ R.1 R.2 = Sum.inl e := hQR'.symm.trans hQ
    have a := (starLabel_eq_inl_iff.1 hlab).1
    have b := (starLabel_eq_inl_iff.1 hQ).1
    have c := (starLabel_eq_inl_iff.1 hR).1
    rcases hs (starBase f₀ x₀ P.1, P.2) (starBase f₀ x₀ Q.1, Q.2) (starBase f₀ x₀ R.1, R.2)
      (a.trans b.symm) (b.trans c.symm) with h | h | h
    · exact Or.inl (eq_of_starBase_eq hlab hQ h)
    · exact Or.inr (Or.inl (eq_of_starBase_eq hQ hR h))
    · exact Or.inr (Or.inr (eq_of_starBase_eq hlab hR h))
  · have hQ : starLabel side f₀ x₀ Q.1 Q.2 = Sum.inr i := hPQ'.symm.trans hlab
    have hR : starLabel side f₀ x₀ R.1 R.2 = Sum.inr i := hQR'.symm.trans hQ
    obtain ⟨jP, hjP, hP⟩ := starLabel_eq_inr_iff.1 hlab
    obtain ⟨jQ, hjQ, hQ⟩ := starLabel_eq_inr_iff.1 hQ
    obtain ⟨jR, hjR, hR⟩ := starLabel_eq_inr_iff.1 hR
    have key : ∀ {X Y : StarFace f₀ x₀ × Fin 3} {jX jY : {j : Fin 3 // 0 < (x₀ : Fin 3 → ℝ) j}},
        X.1 = Sum.inr jX → Y.1 = Sum.inr jY → jX.1 = jY.1 → X.2 = Y.2 → X = Y := by
      intro X Y jX jY hX hY h1 h2
      exact Prod.ext (hX.trans ((congrArg Sum.inr (Subtype.ext h1)).trans hY.symm)) h2
    rcases hP with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hQ with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Or.inl (key hjP hjQ (a1.trans b1.symm) (a2.trans b2.symm))
    · rcases hR with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · exact Or.inr (Or.inr (key hjP hjR (a1.trans c1.symm) (a2.trans c2.symm)))
      · exact Or.inr (Or.inl (key hjQ hjR (b1.trans c1.symm) (b2.trans c2.symm)))
    · rcases hR with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · exact Or.inr (Or.inl (key hjQ hjR (b1.trans c1.symm) (b2.trans c2.symm)))
      · exact Or.inr (Or.inr (key hjP hjR (a1.trans c1.symm) (a2.trans c2.symm)))
    · exact Or.inl (key hjP hjQ (a1.trans b1.symm) (a2.trans b2.symm))

/-- On a side with an old label, the position of a face of the star subdivision in its face is
the identity. -/
theorem starMap_eq_self {p : StarFace f₀ x₀} {k : Fin 3} {e : E}
    (h : starLabel side f₀ x₀ p k = Sum.inl e) {y : idealTriangle}
    (hy : (y : Fin 3 → ℝ) (k + 2) = 0) : starMap f₀ x₀ p y = y := by
  rcases p with g | j
  · rfl
  · obtain rfl := (starLabel_eq_inl_iff.1 h).2 j rfl
    have e1 : j.1 + 1 + 2 = j.1 := by generalize j.1 = a; revert a; decide
    rw [e1] at hy
    exact Subtype.ext (coneVec_eq_self _ hy)

/-- Two cones from `x₀` over consecutive sides are glued along their common side: points of the
cones of the vertices `j` and `j + 1` with the same image are glued in the star subdivision. -/
theorem sideGlued_starSide_of_coneVec_eq (side : F → Fin 3 → E)
    {j j' : {j : Fin 3 // 0 < (x₀ : Fin 3 → ℝ) j}} (hj : j'.1 = j.1 + 1) {y y' : idealTriangle}
    (hv : coneVec x₀ j y = coneVec x₀ j' y') :
    SideGlued (starSide side f₀ x₀) ⟨Sum.inr j, y⟩ ⟨Sum.inr j', y'⟩ := by
  have e1 : ∀ a : Fin 3, a + 2 + 2 = a + 1 := by decide
  have e2 : ∀ a : Fin 3, a + 1 + 2 = a := by decide
  have e3 : ∀ a : Fin 3, a + 2 + 1 = a := by decide
  have e4 : ∀ a : Fin 3, a + 1 + 1 = a + 2 := by decide
  have e5 : ∀ a : Fin 3, a + 1 ≠ a := by decide
  have hj2 : 0 < (x₀ : Fin 3 → ℝ) (j.1 + 1) := hj ▸ j'.2
  rw [hj] at hv
  obtain ⟨a, b, c, d⟩ := (coneVec_eq_coneVec_add_one_iff j.2 hj2 y.2 y'.2).1 hv
  refine ⟨j.1 + 2, j'.1, fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : j = j' := Sum.inr.inj (Prod.mk.inj h).1
    rw [h1] at hj
    exact e5 _ hj.symm
  · rw [starSide_eq_iff, starLabel_inr_add_two, starLabel_inr_self, hj, e4]
  · change (y : Fin 3 → ℝ) (j.1 + 2 + 2) = 0
    rw [e1]
    exact a
  · change (y' : Fin 3 → ℝ) (j'.1 + 2) = 0
    rw [hj, e2]
    exact b
  · change (y' : Fin 3 → ℝ) j'.1 = (y : Fin 3 → ℝ) (j.1 + 2 + 1)
    rw [hj, e3]
    exact c
  · change (y' : Fin 3 → ℝ) (j'.1 + 1) = (y : Fin 3 → ℝ) (j.1 + 2)
    rw [hj, e4]
    exact d

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The faces of the star subdivision, as maps into the surface: a face of the subdivision is
its position in a face of `T` followed by the characteristic map of that face. -/
def starFaceMap (f₀ : F) (x₀ : idealTriangle) (P : (_ : StarFace f₀ x₀) × idealTriangle) : S :=
  T.faceMap (starBase f₀ x₀ P.1) (starMap f₀ x₀ P.1 P.2)

variable {T}

/-- A point of a face of the star subdivision which lies, in the surface, on a side of a face
of `T` glued to another side, lies on a side of the subdivision with the old label, where the
position of the face is the identity.  Here `x₀` is the only point of the triangles with its
image in the surface. -/
theorem starLabel_of_side_eq
    (hx₀ : ∀ g y, T.faceMap g y = T.faceMap f₀ x₀ → g = f₀ ∧ y = x₀) (p : StarFace f₀ x₀)
    (y : idealTriangle) {k : Fin 3} {f' : F} {l : Fin 3}
    (hne : (starBase f₀ x₀ p, k) ≠ (f', l)) (hs : T.side (starBase f₀ x₀ p) k = T.side f' l)
    (h0 : (starMap f₀ x₀ p y : Fin 3 → ℝ) (k + 2) = 0) :
    starLabel T.side f₀ x₀ p k = Sum.inl (T.side (starBase f₀ x₀ p) k) ∧
      (y : Fin 3 → ℝ) (k + 2) = 0 ∧ starMap f₀ x₀ p y = y := by
  rcases p with g | j
  · exact ⟨rfl, h0, rfl⟩
  · have e1 : ∀ a b : Fin 3, a + 2 = b → a = b + 1 := by decide
    rcases (coneVec_eq_zero_iff x₀.2 j.2 y.2 (k + 2)).1 h0 with ⟨hk, hy⟩ | ⟨-, -, hx⟩
    · obtain rfl := e1 _ _ hk
      refine ⟨starLabel_inr_add_one _ _, ?_, Subtype.ext (coneVec_eq_self _ hy)⟩
      rw [hk]
      exact hy
    · exfalso
      have hside : T.IsSidePoint f₀ k ((x₀ : Fin 3 → ℝ) (k + 1)) (T.faceMap f₀ x₀) :=
        ⟨x₀, hx, rfl, rfl⟩
      obtain ⟨w, hw, -, hwz⟩ := hside.opposite hne hs
      obtain ⟨rfl, rfl⟩ := hx₀ f' w hwz
      exact hne (Prod.ext rfl (side_unique w.2 hx hw))

/-- Two points of cones from `x₀` which are glued, for the labelling of the star subdivision,
along the side joining `x₀` to the vertex `i` have the same image in the surface. -/
theorem starFaceMap_eq_of_inr {P Q : (_ : StarFace f₀ x₀) × idealTriangle} {i : Fin 3}
    {jP jQ : {j : Fin 3 // 0 < (x₀ : Fin 3 → ℝ) j}} (hP : P.1 = Sum.inr jP)
    (hQ : Q.1 = Sum.inr jQ) (hjP : jP.1 = i + 2) (hjQ : jQ.1 = i + 1)
    (hp : (P.2 : Fin 3 → ℝ) (i + 2 + 2) = 0) (hq : (Q.2 : Fin 3 → ℝ) (i + 2) = 0)
    (h1 : (Q.2 : Fin 3 → ℝ) i = (P.2 : Fin 3 → ℝ) (i + 2 + 1))
    (h2 : (Q.2 : Fin 3 → ℝ) (i + 1) = (P.2 : Fin 3 → ℝ) (i + 2)) :
    T.starFaceMap f₀ x₀ P = T.starFaceMap f₀ x₀ Q := by
  have e1 : ∀ a : Fin 3, a + 2 + 2 = a + 1 := by decide
  have e2 : ∀ a : Fin 3, a + 1 + 2 = a := by decide
  have e3 : ∀ a : Fin 3, a + 2 + 1 = a := by decide
  have e4 : ∀ a : Fin 3, a + 1 + 1 = a + 2 := by decide
  obtain ⟨p, y⟩ := P
  obtain ⟨q, y'⟩ := Q
  obtain rfl : p = Sum.inr jP := hP
  obtain rfl : q = Sum.inr jQ := hQ
  refine congrArg (T.faceMap f₀) (Subtype.ext ?_)
  change coneVec x₀ jP.1 y = coneVec x₀ jQ.1 y'
  have hj : jP.1 = jQ.1 + 1 := by rw [hjP, hjQ, e4]
  rw [hj]
  refine ((coneVec_eq_coneVec_add_one_iff jQ.2 (hj ▸ jP.2) y'.2 y.2).2 ⟨?_, ?_, ?_, ?_⟩).symm
  · rw [hjQ, e4]
    exact hq
  · rw [hjQ, ← e1]
    exact hp
  · rw [hjQ, e4]
    exact h2.symm
  · rw [hjQ, e2]
    rw [e3] at h1
    exact h1.symm

/-- **The fibres of the star subdivision.**  Let `x₀` be the only point of the triangles with
its image in the surface.  Two points of the faces of the star subdivision of the face `f₀` at
`x₀` have the same image in the surface exactly when they are equal or glued for the labelling
of the star subdivision. -/
theorem starFaceMap_eq_iff (hx₀ : ∀ g y, T.faceMap g y = T.faceMap f₀ x₀ → g = f₀ ∧ y = x₀)
    (P Q : (_ : StarFace f₀ x₀) × idealTriangle) :
    T.starFaceMap f₀ x₀ P = T.starFaceMap f₀ x₀ Q ↔
      P = Q ∨ SideGlued (starSide T.side f₀ x₀) P Q := by
  have e1 : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
  constructor
  · intro h
    rcases T.faceMap_eq_faceMap_iff.1 h with ⟨h1, h2⟩ | hg
    · obtain ⟨p, y⟩ := P
      obtain ⟨q, y'⟩ := Q
      rcases p with g | j <;> rcases q with g' | j'
      · obtain rfl : g = g' := Subtype.ext h1
        obtain rfl : y = y' := h2
        exact Or.inl rfl
      · exact absurd h1 g.2
      · exact absurd h1.symm g'.2
      · have hv : coneVec x₀ j y = coneVec x₀ j' y' := congrArg Subtype.val h2
        by_cases hjj : j.1 = j'.1
        · obtain rfl : j = j' := Subtype.ext hjj
          obtain rfl : y = y' := Subtype.ext (coneVec_injective j.2 hv)
          exact Or.inl rfl
        · rcases e1 _ _ hjj with hj | hj
          · exact Or.inr (sideGlued_starSide_of_coneVec_eq T.side hj hv)
          · exact Or.inr (sideGlued_starSide_of_coneVec_eq T.side hj hv.symm).symm
    · obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := hg
      obtain ⟨lP, yP, mP⟩ := starLabel_of_side_eq hx₀ P.1 P.2 hne hs hp
      obtain ⟨lQ, yQ, mQ⟩ := starLabel_of_side_eq hx₀ Q.1 Q.2 (Ne.symm hne) hs.symm hq
      refine Or.inr ⟨k, l, fun h => hne ?_, ?_, yP, yQ, ?_, ?_⟩
      · obtain ⟨a, b⟩ := Prod.mk.inj h
        exact Prod.ext (congrArg (starBase f₀ x₀) a) b
      · exact starSide_eq_iff.2 (lP.trans ((congrArg Sum.inl hs).trans lQ.symm))
      · change (starMap f₀ x₀ Q.1 Q.2 : Fin 3 → ℝ) l = (starMap f₀ x₀ P.1 P.2 : Fin 3 → ℝ) (k + 1)
          at h1
        rwa [mP, mQ] at h1
      · change (starMap f₀ x₀ Q.1 Q.2 : Fin 3 → ℝ) (l + 1) = (starMap f₀ x₀ P.1 P.2 : Fin 3 → ℝ) k
          at h2
        rwa [mP, mQ] at h2
  · rintro (rfl | ⟨k, l, hne, hs, hp, hq, h1, h2⟩)
    · rfl
    · have hs' := starSide_eq_iff.1 hs
      rcases hlab : starLabel T.side f₀ x₀ P.1 k with e | i
      · have hQ : starLabel T.side f₀ x₀ Q.1 l = Sum.inl e := hs'.symm.trans hlab
        have a := (starLabel_eq_inl_iff.1 hlab).1
        have b := (starLabel_eq_inl_iff.1 hQ).1
        refine T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, fun h => hne ?_, a.trans b.symm, ?_, ?_,
          ?_, ?_⟩)
        · exact eq_of_starBase_eq (X := (P.1, k)) (Y := (Q.1, l)) hlab hQ h
        · change (starMap f₀ x₀ P.1 P.2 : Fin 3 → ℝ) (k + 2) = 0
          rw [starMap_eq_self hlab hp]
          exact hp
        · change (starMap f₀ x₀ Q.1 Q.2 : Fin 3 → ℝ) (l + 2) = 0
          rw [starMap_eq_self hQ hq]
          exact hq
        · change (starMap f₀ x₀ Q.1 Q.2 : Fin 3 → ℝ) l = (starMap f₀ x₀ P.1 P.2 : Fin 3 → ℝ) (k + 1)
          rw [starMap_eq_self hlab hp, starMap_eq_self hQ hq]
          exact h1
        · change (starMap f₀ x₀ Q.1 Q.2 : Fin 3 → ℝ) (l + 1) = (starMap f₀ x₀ P.1 P.2 : Fin 3 → ℝ) k
          rw [starMap_eq_self hlab hp, starMap_eq_self hQ hq]
          exact h2
      · have hQ : starLabel T.side f₀ x₀ Q.1 l = Sum.inr i := hs'.symm.trans hlab
        obtain ⟨jP, hjP, hP⟩ := starLabel_eq_inr_iff.1 hlab
        obtain ⟨jQ, hjQ, hQ⟩ := starLabel_eq_inr_iff.1 hQ
        have key : jP.1 = jQ.1 → k = l → False := fun a b =>
          hne (Prod.ext (hjP.trans ((congrArg Sum.inr (Subtype.ext a)).trans hjQ.symm)) b)
        rcases hP with ⟨a1, rfl⟩ | ⟨a1, rfl⟩ <;> rcases hQ with ⟨b1, rfl⟩ | ⟨b1, rfl⟩
        · exact (key (a1.trans b1.symm) rfl).elim
        · exact starFaceMap_eq_of_inr hjP hjQ a1 b1 hp hq h1 h2
        · exact (starFaceMap_eq_of_inr hjQ hjP b1 a1 hq hp h2.symm h1.symm).symm
        · exact (key (a1.trans b1.symm) rfl).elim

end IdealTriangulation

end Surface
