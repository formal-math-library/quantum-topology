import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarWalk
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CellAdjoints
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.LabelledNerve

/-!
# The adjunction of planar types

Among the types of planar grids the falling step is left adjoint to the rising one. The unit and
the counit are a tent and a dip of one more level, and the triangles are straightened zigzags.

## Main definitions

* `Canon.Bordism.fallingStep`, `Canon.Bordism.risingStep`: the two 1-morphisms.

## Main results

* `Canon.Bordism.isAdjointPair_steps`: the adjunction.
* `Canon.Bordism.hasRightAdjointAt_fallingStep`, `hasLeftAdjointAt_risingStep`: one-sided
  adjointability of the steps.
-/

open CategoryTheory Opposite Simplicial

namespace Canon.Bordism

open MultiSimplicialSpace

variable {r : ℕ}

/-- The entries of a list, then zeros. -/
def seq (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- The index `([a], [0], …, [0])`. -/
abbrev lineIndex (r a : ℕ) : MultiSimplex (r + 2 + 0) :=
  (MultiSimplex.cons (r + 1)).obj (⦋a⦌, MultiSimplex.zero (r + 1))

/-- The index `([a], [b], [0], …, [0])`. -/
abbrev squareIndex (r a b : ℕ) : MultiSimplex (r + 2 + 0) :=
  (MultiSimplex.cons (r + 1)).obj (⦋a⦌, (MultiSimplex.cons r).obj (⦋b⦌, MultiSimplex.zero r))

/-- A walk as an object. -/
noncomputable def pointWalk (r : ℕ) (R μ : ℕ → ℕ) (h : IsWalk 0 0 R μ) :
    Object (n := r + 2) (planarTypes 0 r) :=
  walk (MultiSimplex.zero (r + 2)) R μ h

/-- A walk as a simplex in the first direction. -/
noncomputable def lineWalk (r a : ℕ) (R μ : ℕ → ℕ) (h : IsWalk a 0 R μ) :
    Simplices (n := r + 1) (planarTypes 0 r) a :=
  walk (lineIndex r a) R μ h

/-- A walk as a simplex in the first two directions. -/
noncomputable def squareWalk (r a b : ℕ) (R μ : ℕ → ℕ) (h : IsWalk a b R μ) :
    Simplices (n := r) ((slice (n := r + 1) (planarTypes 0 r)).obj (op ⦋a⦌)) b :=
  walk (squareIndex r a b) R μ h

section maps

variable {a a' b b' : ℕ} {R μ R' μ' : ℕ → ℕ}

theorem degenerate_pointWalk_line {h : IsWalk 0 0 R μ} (h' : IsWalk a 0 R' μ') (d : ℕ)
    (hs : Sends (a := 0) (b := 0) (a' := a) (b' := 0) (fun _ ↦ 0) (fun _ ↦ 0) R μ R' μ' d) :
    degenerate (pointWalk r R μ h) (lineIndex r a) = lineWalk r a R' μ' h' :=
  map_walk (MultiSimplex.toZero (n := r + 2 + 0) (lineIndex r a)) h h' d hs

theorem degenerate_pointWalk_square {h : IsWalk 0 0 R μ} (h' : IsWalk a b R' μ') (d : ℕ)
    (hs : Sends (a := 0) (b := 0) (a' := a) (b' := b) (fun _ ↦ 0) (fun _ ↦ 0) R μ R' μ' d) :
    degenerate (pointWalk r R μ h) (squareIndex r a b) = squareWalk r a b R' μ' h' :=
  map_walk (MultiSimplex.toZero (n := r + 2 + 0) (squareIndex r a b)) h h' d hs

theorem map_lineWalk (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) {h : IsWalk a 0 R μ}
    (h' : IsWalk a' 0 R' μ') (d : ℕ)
    (hs : Sends (a := a) (b := 0) (a' := a') (b' := 0) θ.toOrderHom id R μ R' μ' d) :
    Object.map ((slice (n := r + 1) (planarTypes 0 r)).map θ.op) (lineWalk r a R μ h) =
      lineWalk r a' R' μ' h' :=
  map_walk (v := lineIndex r a) (v' := lineIndex r a') ((MultiSimplex.cons (r + 1)).map (θ, 𝟙 _))
    h h' d hs

theorem horizontal_squareWalk (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) {h : IsWalk a b R μ}
    (h' : IsWalk a' b R' μ') (d : ℕ)
    (hs : Sends (a := a) (b := b) (a' := a') (b' := b) θ.toOrderHom id R μ R' μ' d) :
    Object.map (sliceMap ((slice (n := r + 1) (planarTypes 0 r)).map θ.op) (op ⦋b⦌))
      (squareWalk r a b R μ h) = squareWalk r a' b R' μ' h' :=
  map_walk (v := squareIndex r a b) (v' := squareIndex r a' b) ((MultiSimplex.cons (r + 1)).map
    (θ, 𝟙 ((MultiSimplex.cons r).obj (⦋b⦌, MultiSimplex.zero r)))) h h' d hs

theorem vertical_squareWalk (θ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) {h : IsWalk a b R μ}
    (h' : IsWalk a b' R' μ') (d : ℕ)
    (hs : Sends (a := a) (b := b) (a' := a) (b' := b') id θ.toOrderHom R μ R' μ' d) :
    Object.map ((slice ((slice (n := r + 1) (planarTypes 0 r)).obj (op ⦋a⦌))).map θ.op)
      (squareWalk r a b R μ h) = squareWalk r a b' R' μ' h' :=
  map_walk (v := squareIndex r a b) (v' := squareIndex r a b') ((MultiSimplex.cons (r + 1)).map
    (𝟙 (⦋a⦌ : SimplexCategory), (MultiSimplex.cons r).map (θ, 𝟙 (MultiSimplex.zero r)))) h h' d hs

theorem degenerate_lineWalk {h : IsWalk a 0 R μ} (h' : IsWalk a b R' μ') (d : ℕ)
    (hs : Sends (a := a) (b := 0) (a' := a) (b' := b) id (fun _ ↦ 0) R μ R' μ' d) :
    degenerate (X := (slice (n := r + 1) (planarTypes 0 r)).obj (op ⦋a⦌))
        (lineWalk r a R μ h) ((MultiSimplex.cons r).obj (⦋b⦌, MultiSimplex.zero r)) =
      squareWalk r a b R' μ' h' :=
  map_walk (v := lineIndex r a) (v' := squareIndex r a b) ((MultiSimplex.cons
    (r + 1)).map (𝟙 (⦋a⦌ : SimplexCategory),
    MultiSimplex.toZero ((MultiSimplex.cons r).obj (⦋b⦌, MultiSimplex.zero r)))) h h' d hs

theorem squareWalk_eq_of_monotone {h : IsWalk a b R μ} (h' : IsWalk a b R' μ')
    (hm : ((∀ p < μ a, R p ≤ R (p + 1)) ∧ ∀ p < μ' a, R' p ≤ R' (p + 1)) ∨
      ((∀ p < μ a, R (p + 1) ≤ R p) ∧ ∀ p < μ' a, R' (p + 1) ≤ R' p))
    (hs : ∀ i < a + 1, R (μ i) = 0 ↔ R' (μ' i) = 0) :
    squareWalk r a b R μ h = squareWalk r a b R' μ' h' :=
  walk_eq_of_monotone (v := squareIndex r a b) hm hs

/-- A restricted line made degenerate in the second direction. -/
theorem degenerate_map_lineWalk (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) {h : IsWalk a 0 R μ}
    (h' : IsWalk a' 0 R' μ') (d : ℕ)
    (hs : Sends (a := a) (b := 0) (a' := a') (b' := 0) θ.toOrderHom id R μ R' μ' d) :
    degenerate (X := (slice (n := r + 1) (planarTypes 0 r)).obj (op ⦋a'⦌))
        (Object.map ((slice (n := r + 1) (planarTypes 0 r)).map θ.op) (lineWalk r a R μ h))
        ((MultiSimplex.cons r).obj (⦋0⦌, MultiSimplex.zero r)) =
      squareWalk r a' 0 R' μ' h' :=
  (congrArg (degenerate · _) (map_lineWalk θ h' d hs)).trans
    (degenerate_lineWalk h' 0 ⟨fun _ ↦ rfl, fun p _ _ j ↦ by
      obtain rfl := Fin.fin_one_eq_zero j
      rfl⟩)

end maps

/-- The regions of the zigzag between the two objects. -/
def zigzag : ℕ → ℕ := seq [1, 0, 1, 0, 1]

/-- The object above the graph. -/
noncomputable def upperObject (r : ℕ) : Object (n := r + 2) (planarTypes 0 r) :=
  pointWalk r zigzag (seq [0]) (by decide)

/-- The object below the graph. -/
noncomputable def lowerObject (r : ℕ) : Object (n := r + 2) (planarTypes 0 r) :=
  pointWalk r zigzag (seq [1]) (by decide)

/-- The falling step. -/
noncomputable def fallingStep (r : ℕ) : (Hom (upperObject r) (lowerObject r)).Object :=
  Hom.mkObject (lineWalk r 1 zigzag (seq [0, 1]) (by decide))
    ((map_lineWalk (R' := zigzag) (μ' := seq [0]) _ (by decide) 0 (by decide)).trans
      (degenerate_pointWalk_line _ 0 (by decide)).symm)
    ((map_lineWalk (R' := zigzag) (μ' := seq [1]) _ (by decide) 0 (by decide)).trans
      (degenerate_pointWalk_line _ 0 (by decide)).symm)

/-- The rising step. -/
noncomputable def risingStep (r : ℕ) : (Hom (lowerObject r) (upperObject r)).Object :=
  Hom.mkObject (lineWalk r 1 zigzag (seq [1, 2]) (by decide))
    ((map_lineWalk (R' := zigzag) (μ' := seq [1]) _ (by decide) 0 (by decide)).trans
      (degenerate_pointWalk_line _ 0 (by decide)).symm)
    ((map_lineWalk (R' := zigzag) (μ' := seq [0]) _ (by decide) 2 (by decide)).trans
      (degenerate_pointWalk_line _ 0 (by decide)).symm)

/-- The falling step then the rising one. -/
noncomputable def valleyLoop (r : ℕ) : (Hom (upperObject r) (upperObject r)).Object :=
  Hom.mkObject (lineWalk r 1 zigzag (seq [0, 2]) (by decide))
    ((map_lineWalk (R' := zigzag) (μ' := seq [0]) _ (by decide) 0 (by decide)).trans
      (degenerate_pointWalk_line _ 0 (by decide)).symm)
    ((map_lineWalk (R' := zigzag) (μ' := seq [0]) _ (by decide) 2 (by decide)).trans
      (degenerate_pointWalk_line _ 0 (by decide)).symm)

/-- The rising step then the falling one. -/
noncomputable def hillLoop (r : ℕ) : (Hom (lowerObject r) (lowerObject r)).Object :=
  Hom.mkObject (lineWalk r 1 zigzag (seq [1, 3]) (by decide))
    ((map_lineWalk (R' := zigzag) (μ' := seq [1]) _ (by decide) 0 (by decide)).trans
      (degenerate_pointWalk_line _ 0 (by decide)).symm)
    ((map_lineWalk (R' := zigzag) (μ' := seq [1]) _ (by decide) 2 (by decide)).trans
      (degenerate_pointWalk_line _ 0 (by decide)).symm)

/-- The unit: from the constant loop to the valley, a tent below the upper level. -/
noncomputable def planarUnit (r : ℕ) :
    (Hom (identity (upperObject r)) (valleyLoop r)).Object :=
  Hom.mkObject
    ⟨squareWalk r 1 1 (seq [2, 1, 2]) (seq [0, 2]) (by decide),
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(horizontal_squareWalk (R' := seq [2, 1, 2]) (μ' := seq [0]) _ (by decide) 0
          (by decide)).trans (degenerate_pointWalk_square (a := 0) (b := 1) _ 0 (by decide)).symm,
        (horizontal_squareWalk (R' := seq [2]) (μ' := seq [0]) _ (by decide) 2
          (by decide)).trans (degenerate_pointWalk_square (a := 0) (b := 1) _ 0 (by decide)).symm⟩⟩
    (Subtype.ext <| by
      refine (vertical_squareWalk (R' := seq [1, 1, 1]) (μ' := seq [0, 2])
        (h := (by decide : IsWalk 1 1 (seq [2, 1, 2]) (seq [0, 2]))) _ (by decide) 0
        (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 1 0 (seq [1]) (seq [0, 0])) (Or.inl (by decide))
          (by decide)) ?_)
      exact ((congrArg (degenerate · _) (degenerate_pointWalk_line (a := 1)
        (R := zigzag) (μ := seq [0])
        (h := by decide) (R' := seq [1]) (μ' := seq [0, 0]) (by decide) 0 (by decide))).trans
        (degenerate_lineWalk (b := 0) (R' := seq [1]) (μ' := seq [0, 0]) (by decide) 0
          (by decide))).symm)
    (Subtype.ext <| (vertical_squareWalk
      (h := (by decide : IsWalk 1 1 (seq [2, 1, 2]) (seq [0, 2]))) (R' := zigzag) (μ' := seq [0, 2])
      _
      (by decide) 0
      (by decide)).trans (degenerate_lineWalk
        (h := (by decide : IsWalk 1 0 zigzag (seq [0, 2]))) _ 0 (by decide)).symm)

/-- The counit: from the hill to the constant loop, a dip above the lower level. -/
noncomputable def planarCounit (r : ℕ) :
    (Hom (hillLoop r) (identity (lowerObject r))).Object :=
  Hom.mkObject
    ⟨squareWalk r 1 1 (seq [0, 0, 1, 0]) (seq [1, 3]) (by decide),
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(horizontal_squareWalk (R' := seq [0, 0]) (μ' := seq [1]) _ (by decide) 0
          (by decide)).trans (degenerate_pointWalk_square (a := 0) (b := 1) _ 0 (by decide)).symm,
        (horizontal_squareWalk (R' := seq [0, 0]) (μ' := seq [1]) _ (by decide) 2
          (by decide)).trans (degenerate_pointWalk_square (a := 0) (b := 1) _ 0 (by decide)).symm⟩⟩
    (Subtype.ext <| (vertical_squareWalk
      (h := (by decide : IsWalk 1 1 (seq [0, 0, 1, 0]) (seq [1, 3])))
          (R' := zigzag) (μ' := seq [1, 3])
      _
      (by decide) 0 (by decide)).trans (degenerate_lineWalk
        (h := (by decide : IsWalk 1 0 zigzag (seq [1, 3]))) _ 0 (by decide)).symm)
    (Subtype.ext <| by
      refine (vertical_squareWalk (R' := seq [0, 0, 0, 0]) (μ' := seq [1, 3])
        (h := (by decide : IsWalk 1 1 (seq [0, 0, 1, 0]) (seq [1, 3]))) _ (by decide) 0
        (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 1 0 (seq [0, 0]) (seq [1, 1])) (Or.inl (by decide))
          (by decide)) ?_)
      exact ((congrArg (degenerate · _) (degenerate_pointWalk_line (a := 1)
        (R := zigzag) (μ := seq [1])
        (h := by decide) (R' := seq [0, 0]) (μ' := seq [1, 1]) (by decide) 0 (by decide))).trans
        (degenerate_lineWalk (b := 0) (R' := seq [0, 0]) (μ' := seq [1, 1]) (by decide) 0
          (by decide))).symm)

/-- The falling step is left adjoint to the rising one. -/
theorem isAdjointPair_steps (r : ℕ) : IsAdjointPair (fallingStep r) (risingStep r) := by
  refine ⟨valleyLoop r, hillLoop r, lineWalk r 2 zigzag (seq [0, 1, 2]) (by decide),
    lineWalk r 2 zigzag (seq [1, 2, 3]) (by decide), planarUnit r, planarCounit r,
    ⟨map_lineWalk _ (by decide) 0 (by decide), map_lineWalk _ (by decide) 0 (by decide),
      map_lineWalk _ (by decide) 0 (by decide)⟩,
    ⟨map_lineWalk _ (by decide) 0 (by decide), map_lineWalk _ (by decide) 2 (by decide),
      map_lineWalk _ (by decide) 0 (by decide)⟩,
    ⟨lineWalk r 3 zigzag (seq [0, 1, 2, 3]) (by decide),
      squareWalk r 2 1 (seq [2, 1, 2, 0]) (seq [0, 2, 3]) (by decide),
      squareWalk r 2 1 (seq [2, 0, 1, 0]) (seq [0, 1, 3]) (by decide),
      map_lineWalk _ (by decide) 0 (by decide), map_lineWalk _ (by decide) 0 (by decide),
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    ⟨lineWalk r 3 zigzag (seq [1, 2, 3, 4]) (by decide),
      squareWalk r 2 1 (seq [0, 0, 2, 1, 2]) (seq [1, 2, 4]) (by decide),
      squareWalk r 2 1 (seq [0, 0, 1, 0, 2]) (seq [1, 3, 4]) (by decide),
      map_lineWalk _ (by decide) 0 (by decide), map_lineWalk _ (by decide) 2 (by decide),
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  -- first triangle: the prism with the unit
  · exact horizontal_squareWalk (r := r) (a := 2) (a' := 1) (b := 1)
      (h := by decide) (R := seq [2, 1, 2, 0]) (μ := seq [0, 2, 3])
      (SimplexCategory.δ (2 : Fin 3)) (by decide : IsWalk 1 1 (seq [2, 1, 2]) (seq [0, 2])) 0
      (by decide)
  · exact (horizontal_squareWalk (R' := seq [2, 0]) (μ' := seq [0, 1]) _ (by decide) 2
      (by decide)).trans (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm
  · refine (vertical_squareWalk (R' := seq [1, 1, 1, 0]) (μ' := seq [0, 2, 3]) _ (by decide) 0
      (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 2 0 (seq [1, 0]) (seq [0, 0, 1])) (Or.inr (by decide)) (by decide)) ?_)
    exact (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  · exact (vertical_squareWalk (R' := zigzag) (μ' := seq [0, 2, 3]) _ (by decide) 0
      (by decide)).trans
        (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  -- the prism with the counit
  · exact (horizontal_squareWalk (R' := seq [2, 0]) (μ' := seq [0, 1]) _ (by decide) 0
      (by decide)).trans (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm
  · exact horizontal_squareWalk (r := r) (a := 2) (a' := 1) (b := 1)
      (h := by decide) (R := seq [2, 0, 1, 0]) (μ := seq [0, 1, 3])
      (SimplexCategory.δ (0 : Fin 3)) (by decide : IsWalk 1 1 (seq [0, 0, 1, 0]) (seq [1, 3])) 0
      (by decide)
  · exact (vertical_squareWalk (R' := zigzag) (μ' := seq [0, 1, 3]) _ (by decide) 0
      (by decide)).trans
        (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  · refine (vertical_squareWalk (R' := seq [1, 0, 0, 0]) (μ' := seq [0, 1, 3]) _ (by decide) 0
      (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 2 0 (seq [1, 0]) (seq [0, 1, 1])) (Or.inr (by decide)) (by decide)) ?_)
    exact (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  -- their composite is straightened
  · refine ⟨squareWalk r 1 2 (seq [3, 1, 2, 0]) (seq [0, 3]) (by decide),
      identity (fallingStep r), ?_, ?_, ?_, rfl⟩
    · exact (vertical_squareWalk _ (by decide : IsWalk 1 1 (seq [2, 1, 2, 0]) (seq [0, 3])) 0
        (by decide)).trans (horizontal_squareWalk _ _ 0 (by decide)).symm
    · exact (vertical_squareWalk _ (by decide : IsWalk 1 1 (seq [2, 0, 1, 0]) (seq [0, 3])) 0
        (by decide)).trans (horizontal_squareWalk _ _ 0 (by decide)).symm
    · refine (vertical_squareWalk (R' := seq [2, 1, 1, 0]) (μ' := seq [0, 3]) _ (by decide) 0
        (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 1 1 (seq [2, 0]) (seq [0, 1])) (Or.inr (by decide)) (by decide)) ?_)
      exact (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm
  -- second triangle: the prism with the unit
  · exact (horizontal_squareWalk (R' := seq [0, 0, 2]) (μ' := seq [1, 2]) _ (by decide) 0
      (by decide)).trans (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm
  · exact horizontal_squareWalk (r := r) (a := 2) (a' := 1) (b := 1)
      (h := by decide) (R := seq [0, 0, 2, 1, 2]) (μ := seq [1, 2, 4])
      (SimplexCategory.δ (0 : Fin 3)) (by decide : IsWalk 1 1 (seq [2, 1, 2]) (seq [0, 2])) 2
      (by decide)
  · refine (vertical_squareWalk (R' := seq [0, 0, 1, 1, 1]) (μ' := seq [1, 2, 4]) _ (by decide) 0
      (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 2 0 (seq [0, 0, 1]) (seq [1, 2, 2])) (Or.inl (by decide))
          (by decide)) ?_)
    exact (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  · exact (vertical_squareWalk (R' := zigzag) (μ' := seq [1, 2, 4]) _ (by decide) 0
      (by decide)).trans
        (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  -- the prism with the counit
  · exact horizontal_squareWalk (r := r) (a := 2) (a' := 1) (b := 1)
      (h := by decide) (R := seq [0, 0, 1, 0, 2]) (μ := seq [1, 3, 4])
      (SimplexCategory.δ (2 : Fin 3)) (by decide : IsWalk 1 1 (seq [0, 0, 1, 0]) (seq [1, 3])) 0
      (by decide)
  · exact (horizontal_squareWalk (R' := seq [0, 0, 2]) (μ' := seq [1, 2]) _ (by decide) 2
      (by decide)).trans (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm
  · exact (vertical_squareWalk (R' := zigzag) (μ' := seq [1, 3, 4]) _ (by decide) 0
      (by decide)).trans
        (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  · refine (vertical_squareWalk (R' := seq [0, 0, 0, 0, 1]) (μ' := seq [1, 3, 4]) _ (by decide) 0
      (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 2 0 (seq [0, 0, 1]) (seq [1, 1, 2])) (Or.inl (by decide))
          (by decide)) ?_)
    exact (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  -- their composite is straightened
  · refine ⟨squareWalk r 1 2 (seq [0, 0, 2, 1, 3]) (seq [1, 4]) (by decide),
      identity (risingStep r), ?_, ?_, ?_, rfl⟩
    · exact (vertical_squareWalk _ (by decide : IsWalk 1 1 (seq [0, 0, 2, 1, 2]) (seq [1, 4])) 0
        (by decide)).trans (horizontal_squareWalk _ _ 0 (by decide)).symm
    · exact (vertical_squareWalk _ (by decide : IsWalk 1 1 (seq [0, 0, 1, 0, 2]) (seq [1, 4])) 0
        (by decide)).trans (horizontal_squareWalk _ _ 0 (by decide)).symm
    · refine (vertical_squareWalk (R' := seq [0, 0, 1, 1, 2]) (μ' := seq [1, 4]) _ (by decide) 0
        (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 1 1 (seq [0, 0, 2]) (seq [1, 2])) (Or.inl (by decide))
          (by decide)) ?_)
      exact (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm

/-- The falling step has a right adjoint. -/
theorem hasRightAdjointAt_fallingStep (r : ℕ) :
    HasRightAdjointAt (n := r + 2) 1 (planarTypes 0 r) (fallingStep r).1 :=
  ⟨_, _, fallingStep r, rfl, _, isAdjointPair_steps r⟩

/-- The rising step has a left adjoint. -/
theorem hasLeftAdjointAt_risingStep (r : ℕ) :
    HasLeftAdjointAt (n := r + 2) 1 (planarTypes 0 r) (risingStep r).1 :=
  ⟨_, _, risingStep r, rfl, _, isAdjointPair_steps r⟩

end Canon.Bordism
