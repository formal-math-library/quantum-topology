import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Barycentric
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The cells of the flags of a gluing

Cells are identified by coordinates: inside a tetrahedron a flag is an order of the vertices, and
over a face it is a side of the face with an order of the three corners. The vertices, edges and
faces of the subdivision are the cells of three, two and one numbers.

## Main definitions

* `Canon.TetrahedralGluing.Cell.equivOfModel`;
* `Canon.TetrahedralGluing.cellEquivVertex`, `cellEquivEdge`, `cellEquivFace`: the cells that are
  the simplices of the gluing;
* `Canon.TetrahedralGluing.faceFlag`: the flags over the faces;
* `Canon.TetrahedralGluing.barycentricEdgeEquiv`, `barycentricFaceEquiv`,
  `barycentricVertexEquiv`.
-/

namespace Canon

namespace TetrahedralGluing

variable {T : TetrahedralGluing}

/-- Cells in coordinates: the flags are pairs on whose second entries the moves act by `m`, and
`cl` tells the classes of that action apart, `sec` choosing a member and `W` listing the words
that lead to it. -/
def Cell.equivOfModel {J : Finset (Fin 4)} {D K K₀ : Type} (e : D × K ≃ T.Flag)
    (m : Fin 4 → K → K) (hm : ∀ j ∈ J, ∀ d k, T.move j (e (d, k)) = e (d, m j k))
    (cl : K → K₀) (sec : K₀ → K) (W : List (List (Fin 4))) (hW : ∀ l ∈ W, ∀ j ∈ l, j ∈ J)
    (hcl : ∀ j ∈ J, ∀ k, cl (m j k) = cl k) (hsec : ∀ k₀, cl (sec k₀) = k₀)
    (hconn : ∀ k, ∃ l ∈ W, l.foldr m k = sec (cl k)) : T.Cell J ≃ D × K₀ where
  toFun := Cell.lift (fun x => ((e.symm x).1, cl (e.symm x).2)) fun j hj x => by
    obtain ⟨⟨d, k⟩, rfl⟩ := e.surjective x
    simp [hm j hj, hcl j hj]
  invFun p := T.cell J (e (p.1, sec p.2))
  left_inv := by
    rintro ⟨x⟩
    obtain ⟨⟨d, k⟩, rfl⟩ := e.surjective x
    obtain ⟨l, hl, hlk⟩ := hconn k
    show T.cell J (e ((e.symm (e (d, k))).1, sec (cl (e.symm (e (d, k))).2))) = T.cell J (e (d, k))
    rw [e.symm_apply_apply, ← hlk]
    have hl' := hW l hl
    clear hl hlk
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.foldr_cons, ← hm j (hl' j (by simp)), cell_move T (hl' j (by simp))]
      exact ih fun i hi => hl' i (by simp [hi])
  right_inv p := by
    show ((e.symm (e (p.1, sec p.2))).1, cl (e.symm (e (p.1, sec p.2))).2) = p
    simp [hsec]

/-- The action of a move inside a tetrahedron. -/
def orderMove (j : Fin 4) (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) :=
  π * Equiv.swap j (j + 1)

variable (T)

/-- The cells over `{1, 2}` are the corners of the tetrahedra. -/
def cornerEquiv : T.Cell {1, 2} ≃ T.Tetrahedron × Fin 4 :=
  Cell.equivOfModel (Equiv.refl _) orderMove
    (fun j hj t π => T.move_of_ne (by revert hj; revert j; decide) (t, π))
    (fun π => π 0) (fun v => Equiv.swap 0 v) [[], [1], [2], [1, 2], [2, 1], [1, 2, 1]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The cells over `{0, 1}` are the faces of the tetrahedra. -/
def facetEquiv : T.Cell {0, 1} ≃ T.Tetrahedron × Fin 4 :=
  Cell.equivOfModel (Equiv.refl _) orderMove
    (fun j hj t π => T.move_of_ne (by revert hj; revert j; decide) (t, π))
    (fun π => π 3) (fun v => Equiv.swap 3 v) [[], [0], [1], [0, 1], [1, 0], [0, 1, 0]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The local edge of the first two vertices of an order. -/
def orderEdge (π : Equiv.Perm (Fin 4)) : LocalEdge :=
  ⟨s(π 0, π 1), Sym2.mk_isDiag_iff.not.2 (π.injective.ne (by decide))⟩

/-- The edge of the first two vertices of a flag. -/
def flagEdge (x : T.Flag) : T.Edge := Quot.mk _ (x.1, orderEdge x.2)

theorem flagEdge_move {j : Fin 4} (hj : j ≠ 1) (x : T.Flag) :
    T.flagEdge (T.move j x) = T.flagEdge x := by
  by_cases h : j = 3
  · subst h
    refine (Quot.sound ⟨x.2 3, ?_, ?_, ?_⟩).symm
    · simp [orderEdge, x.2.injective.eq_iff]
    · rw [move_three]
    · rw [move_three]
      rfl
  · rw [move_of_ne T h]
    refine congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext ?_))
    show s(_, _) = s(_, _)
    simp only [Equiv.Perm.mul_apply]
    fin_cases j <;> simp_all [Equiv.swap_apply_def, Sym2.eq_swap]

/-- The vertex first in a flag. -/
def orderVertex (x : T.Flag) : T.Vertex := T.vertex x.1 (x.2 0)

theorem orderVertex_move {j : Fin 4} (hj : j ≠ 0) (x : T.Flag) :
    T.orderVertex (T.move j x) = T.orderVertex x := by
  by_cases h : j = 3
  · subst h
    refine (Quot.sound ⟨x.2 3, x.2.injective.ne (by decide), ?_⟩).symm
    rw [move_three]
    rfl
  · rw [move_of_ne T h]
    refine congrArg (T.vertex x.1) ?_
    simp only [Equiv.Perm.mul_apply]
    fin_cases j <;> simp_all [Equiv.swap_apply_def]

/-- The face opposite the last vertex of a flag. -/
def flagFace (x : T.Flag) : T.Face := T.face (x.1, x.2 3)

theorem flagFace_move {j : Fin 4} (hj : j ≠ 2) (x : T.Flag) :
    T.flagFace (T.move j x) = T.flagFace x := by
  by_cases h : j = 3
  · subst h
    rw [flagFace, partner_move_three]
    exact ((T.face_eq_iff _ _).2 (Or.inr rfl)).symm
  · rw [move_of_ne T h]
    refine congrArg T.face (Prod.ext rfl ?_)
    simp only [Equiv.Perm.mul_apply]
    fin_cases j <;> simp_all [Equiv.swap_apply_def]

/-- An order of the three corners as an order of the vertices with the last kept. -/
def cornerOrder (g : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) :=
  finSuccEquivLast.symm.permCongr (Equiv.optionCongr g)

/-- The action of a move on the flags over a face: a side and an order of its corners. -/
def sideMove (j : Fin 4) (k : Bool × Equiv.Perm (Fin 3)) : Bool × Equiv.Perm (Fin 3) :=
  if j = 3 then (!k.1, k.2) else (k.1, if j = 0 then k.2 * Equiv.swap 0 1 else k.2 * Equiv.swap 1 2)

/-- The flag at one of the two sides of a face. -/
noncomputable def sideFlag (F : T.Face) : Bool → T.Flag
  | false => (F.out.1, Equiv.swap 3 F.out.2)
  | true => T.move 3 (F.out.1, Equiv.swap 3 F.out.2)

theorem flagFace_sideFlag (F : T.Face) (b : Bool) : T.flagFace (T.sideFlag F b) = F := by
  have h : T.flagFace (F.out.1, Equiv.swap 3 F.out.2) = F := by
    rw [flagFace, Equiv.swap_apply_left]
    exact Quot.out_eq F
  cases b
  · exact h
  · exact (T.flagFace_move (by decide) _).trans h

theorem move_three_mul (x : T.Flag) {g : Equiv.Perm (Fin 4)} (hg : g 3 = 3) :
    T.move 3 (x.1, x.2 * g) = ((T.move 3 x).1, (T.move 3 x).2 * g) := by
  simp [move_three, hg, mul_assoc]

/-- The move `0` commutes with the moves `2` and `3`. -/
theorem move_zero_comm {j : Fin 4} (hj : j = 2 ∨ j = 3) (f : T.Flag) :
    T.move 0 (T.move j f) = T.move j (T.move 0 f) := by
  have e : Equiv.swap (2 : Fin 4) 3 * Equiv.swap 0 1 =
      Equiv.swap 0 1 * Equiv.swap 2 3 := by decide
  rcases hj with rfl | rfl
  · simp [move_of_ne, mul_assoc, e]
  · rw [move_of_ne T (show (0 : Fin 4) ≠ 3 by decide) (T.move 3 f),
      move_of_ne T (show (0 : Fin 4) ≠ 3 by decide) f, move_three_mul T f (by decide)]

/-- **The flags over the faces:** a face, a side and an order of the corners. -/
noncomputable def faceFlag : T.Face × (Bool × Equiv.Perm (Fin 3)) ≃ T.Flag :=
  Equiv.ofBijective (fun p => ((T.sideFlag p.1 p.2.1).1,
    (T.sideFlag p.1 p.2.1).2 * cornerOrder p.2.2)) <| by
  have h3 : ∀ g, cornerOrder g 3 = 3 := by decide +kernel
  have hinj : Function.Injective cornerOrder := by decide +kernel
  have hsurj : ∀ π : Equiv.Perm (Fin 4), π 3 = 3 → ∃ g, cornerOrder g = π := by decide +kernel
  constructor
  · rintro ⟨F, b, g⟩ ⟨F', b', g'⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have h := congrArg (· 3) e₂
    simp only [Equiv.Perm.mul_apply, h3] at h
    obtain rfl : F = F' := by
      rw [← T.flagFace_sideFlag F b, ← T.flagFace_sideFlag F' b']
      exact congrArg T.face (Prod.ext e₁ h)
    obtain rfl : b = b' := by
      by_contra hb
      have key : ((T.sideFlag F true).1, (T.sideFlag F true).2 3) ≠
          ((T.sideFlag F false).1, (T.sideFlag F false).2 3) := by
        simp only [sideFlag]
        rw [partner_move_three]
        exact T.partner_ne _
      cases b <;> cases b' <;> first | exact hb rfl | skip
      exacts [key (Prod.ext e₁.symm h.symm), key (Prod.ext e₁ h)]
    obtain rfl : g = g' := hinj (mul_left_cancel e₂)
    rfl
  · rintro ⟨t, π⟩
    have hout : T.face (T.face (t, π 3)).out = T.face (t, π 3) := Quot.out_eq _
    obtain ⟨b, hb⟩ : ∃ b, ((T.sideFlag (T.face (t, π 3)) b).1,
        (T.sideFlag (T.face (t, π 3)) b).2 3) = (t, π 3) := by
      rcases (T.face_eq_iff _ _).1 hout with h | h
      · exact ⟨false, by simp [sideFlag, ← h]⟩
      · exact ⟨true, by simp only [sideFlag]; rw [partner_move_three, Equiv.swap_apply_left, ← h]⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hb
    set x := T.sideFlag (T.face (t, π 3)) b with hx
    obtain ⟨g, hg⟩ := hsurj (x.2⁻¹ * π) (by
      rw [Equiv.Perm.mul_apply, ← h₂, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
    exact ⟨(T.face (t, π 3), b, g), by simp [← hx, h₁, hg]⟩

theorem move_faceFlag {j : Fin 4} (hj : j ≠ 2) (F : T.Face) (k : Bool × Equiv.Perm (Fin 3)) :
    T.move j (T.faceFlag (F, k)) = T.faceFlag (F, sideMove j k) := by
  obtain ⟨b, g⟩ := k
  have h3 : ∀ g, cornerOrder g 3 = 3 := by decide +kernel
  by_cases h : j = 3
  · subst h
    show T.move 3 ((T.sideFlag F b).1, (T.sideFlag F b).2 * cornerOrder g) = _
    rw [move_three_mul T _ (h3 g)]
    cases b
    · rfl
    · simp [faceFlag, sideMove, sideFlag, move_move]
  · rw [move_of_ne T h]
    refine Prod.ext (by simp only [sideMove, if_neg h]; rfl) ?_
    have key : ∀ j : Fin 4, j ≠ 3 → j ≠ 2 → ∀ g, cornerOrder g * Equiv.swap j (j + 1) =
        cornerOrder (if j = 0 then g * Equiv.swap 0 1 else g * Equiv.swap 1 2) := by decide +kernel
    simp only [sideMove, if_neg h]
    show _ * cornerOrder g * _ = _
    rw [mul_assoc, key j h hj g]
    rfl

/-- A chosen order of three corners with a given last one. -/
def lastCorner (w : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap 2 w

/-- The cells over `{1, 3}` are the corners of the faces. -/
noncomputable def faceCornerEquiv : T.Cell {1, 3} ≃ T.Face × Fin 3 :=
  Cell.equivOfModel T.faceFlag sideMove
    (fun j hj => T.move_faceFlag (by revert hj; revert j; decide))
    (fun k => k.2 0) (fun v => (false, Equiv.swap 0 v)) [[], [1], [3], [1, 3]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The cells over `{0, 3}` are the edges of the faces. -/
noncomputable def faceSideEquiv : T.Cell {0, 3} ≃ T.Face × Fin 3 :=
  Cell.equivOfModel T.faceFlag sideMove
    (fun j hj => T.move_faceFlag (by revert hj; revert j; decide))
    (fun k => k.2 2) (fun v => (false, lastCorner v)) [[], [0], [3], [0, 3]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The cells over `{0, 1}` are the sides of the faces. -/
noncomputable def sideEquiv : T.Cell {0, 1} ≃ T.Face × Bool :=
  Cell.equivOfModel T.faceFlag sideMove
    (fun j hj => T.move_faceFlag (by revert hj; revert j; decide))
    (fun k => k.1) (fun b => (b, 1)) [[], [0], [1], [0, 1], [1, 0], [0, 1, 0]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The cells over `{1}` are the corners of the sides of the faces. -/
noncomputable def sideCornerEquiv : T.Cell {1} ≃ T.Face × (Bool × Fin 3) :=
  Cell.equivOfModel T.faceFlag sideMove
    (fun j hj => T.move_faceFlag (by revert hj; revert j; decide))
    (fun k => (k.1, k.2 0)) (fun p => (p.1, Equiv.swap 0 p.2)) [[], [1]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The cells over `{0}` are the edges of the sides of the faces. -/
noncomputable def sideEdgeEquiv : T.Cell {0} ≃ T.Face × (Bool × Fin 3) :=
  Cell.equivOfModel T.faceFlag sideMove
    (fun j hj => T.move_faceFlag (by revert hj; revert j; decide))
    (fun k => (k.1, k.2 2)) (fun p => (p.1, lastCorner p.2)) [[], [0]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An order with given first two vertices. -/
noncomputable def edgeOrder (p : LocalEdge) : Equiv.Perm (Fin 4) :=
  Classical.choose (show ∃ π, orderEdge π = p by revert p; decide +kernel)

theorem orderEdge_edgeOrder (p : LocalEdge) : orderEdge (edgeOrder p) = p :=
  Classical.choose_spec (show ∃ π, orderEdge π = p by revert p; decide +kernel)

/-- The cells over `{0, 2}` are the edges of the tetrahedra. -/
noncomputable def tetEdgeEquiv : T.Cell {0, 2} ≃ T.Tetrahedron × LocalEdge :=
  Cell.equivOfModel (Equiv.refl _) orderMove
    (fun j hj t π => T.move_of_ne (by revert hj; revert j; decide) (t, π))
    orderEdge edgeOrder [[], [0], [2], [0, 2]]
    (by decide) (by decide +kernel) orderEdge_edgeOrder fun π => by
      have : ∀ π π' : Equiv.Perm (Fin 4), orderEdge π = orderEdge π' →
          ∃ l ∈ ([[], [0], [2], [0, 2]] : List (List (Fin 4))), l.foldr orderMove π = π' := by
        decide +kernel
      exact this π _ (orderEdge_edgeOrder _).symm

/-- A cell as a cell of more numbers. -/
def coarsen {J J' : Finset (Fin 4)} (h : J ⊆ J') : T.Cell J → T.Cell J' :=
  Quot.map id fun _ _ ⟨j, hj, e⟩ => ⟨j, h hj, e⟩

theorem coarsen_cell {J J' : Finset (Fin 4)} (h : J ⊆ J') (x : T.Flag) :
    coarsen T h (T.cell J x) = T.cell J' x := rfl

theorem cell_eq_of_orderEdge {t : T.Tetrahedron} {π π' : Equiv.Perm (Fin 4)}
    (h : orderEdge π = orderEdge π') : T.cell {0, 2} (t, π) = T.cell {0, 2} (t, π') :=
  T.tetEdgeEquiv.injective (Prod.ext rfl h)

theorem cell_eq_of_first {t : T.Tetrahedron} {π π' : Equiv.Perm (Fin 4)} (h : π 0 = π' 0) :
    T.cell {1, 2} (t, π) = T.cell {1, 2} (t, π') :=
  T.cornerEquiv.injective (Prod.ext rfl h)

/-- The cells without `1` are the edges. -/
noncomputable def cellEquivEdge : T.Cell {0, 2, 3} ≃ T.Edge where
  toFun := Cell.lift T.flagEdge fun j hj => T.flagEdge_move (by revert hj; revert j; decide)
  invFun := Quot.lift (fun a => T.cell {0, 2, 3} (a.1, edgeOrder a.2)) <| by
    rintro ⟨t, p⟩ ⟨t', p'⟩ ⟨i, hi, rfl, hp⟩
    have : ∀ (p : LocalEdge) (i : Fin 4), i ∉ p.1 →
        ∃ π : Equiv.Perm (Fin 4), orderEdge π = p ∧ π 3 = i := by decide +kernel
    obtain ⟨π, rfl, rfl⟩ := this p i hi
    show T.cell {0, 2, 3} _ = T.cell {0, 2, 3} _
    rw [← coarsen_cell T (J := {0, 2}) (by decide), ← coarsen_cell T (J := {0, 2}) (by decide),
      cell_eq_of_orderEdge T (orderEdge_edgeOrder (orderEdge π)), coarsen_cell, coarsen_cell,
      ← cell_move T (show (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) by decide) (t, π),
      move_three, ← coarsen_cell T (J := {0, 2}) (by decide),
      ← coarsen_cell T (J := {0, 2}) (by decide)]
    refine congrArg (coarsen T _) (cell_eq_of_orderEdge T ?_)
    rw [orderEdge_edgeOrder]
    exact (Subtype.ext hp).symm
  left_inv := by
    rintro ⟨t, π⟩
    exact congrArg (coarsen T (show {0, 2} ⊆ ({0, 2, 3} : Finset (Fin 4)) by decide))
      (cell_eq_of_orderEdge T (orderEdge_edgeOrder _))
  right_inv := by
    rintro ⟨t, p⟩
    exact congrArg (Quot.mk _) (Prod.ext rfl (orderEdge_edgeOrder p))

/-- The cells without `0` are the vertices. -/
def cellEquivVertex : T.Cell {1, 2, 3} ≃ T.Vertex where
  toFun := Cell.lift T.orderVertex fun j hj => T.orderVertex_move (by revert hj; revert j; decide)
  invFun := Quot.lift (fun a => T.cell {1, 2, 3} (a.1, Equiv.swap 0 a.2)) <| by
    rintro ⟨t, v⟩ ⟨t', v'⟩ ⟨i, hi, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have : ∀ v i : Fin 4, i ≠ v → ∃ π : Equiv.Perm (Fin 4), π 0 = v ∧ π 3 = i := by decide +kernel
    obtain ⟨π, rfl, rfl⟩ := this v i hi
    have key : ∀ (t : T.Tetrahedron) (π : Equiv.Perm (Fin 4)),
        T.cell {1, 2, 3} (t, Equiv.swap 0 (π 0)) = T.cell {1, 2, 3} (t, π) := fun t π =>
      congrArg (coarsen T (show {1, 2} ⊆ ({1, 2, 3} : Finset (Fin 4)) by decide))
        (cell_eq_of_first T (Equiv.swap_apply_left _ _))
    show T.cell {1, 2, 3} _ = T.cell {1, 2, 3} _
    rw [key, ← cell_move T (show (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide) (t, π),
      move_three]
    exact (key _ _).symm
  left_inv := by
    rintro ⟨t, π⟩
    exact congrArg (coarsen T (show {1, 2} ⊆ ({1, 2, 3} : Finset (Fin 4)) by decide))
      (cell_eq_of_first T (Equiv.swap_apply_left _ _))
  right_inv := by
    rintro ⟨t, v⟩
    exact congrArg (T.vertex t) (Equiv.swap_apply_left _ _)

/-- The cells over all numbers but the last are the tetrahedra. -/
def cellEquivTetrahedron : T.Cell {0, 1, 2} ≃ T.Tetrahedron :=
  (Cell.equivOfModel (D := T.Tetrahedron) (K₀ := Unit) (Equiv.refl _) orderMove
    (fun j hj t π => T.move_of_ne (by revert hj; revert j; decide) (t, π))
    (fun _ => ()) (fun _ => 1)
    ([0, 1, 0, 2, 1, 0] : List (Fin 4)).sublists
    (by decide) (fun _ _ _ => rfl) (fun _ => rfl) (by decide +kernel)).trans (Equiv.prodPUnit _)

/-- The cells without `2` are the faces. -/
noncomputable def cellEquivFace : T.Cell {0, 1, 3} ≃ T.Face :=
  (Cell.equivOfModel (K₀ := Unit) T.faceFlag sideMove
    (fun j hj => T.move_faceFlag (by revert hj; revert j; decide))
    (fun _ => ()) (fun _ => (false, 1))
    [[], [0], [1], [0, 1], [1, 0], [0, 1, 0], [3], [3, 0], [3, 1], [3, 0, 1], [3, 1, 0],
      [3, 0, 1, 0]]
    (by decide) (fun _ _ _ => rfl) (fun _ => rfl) (by decide +kernel)).trans (Equiv.prodPUnit _)

/-- The edges of the subdivision: two labels and a cell of the other two numbers. -/
def barycentricEdgeEquiv :
    T.barycentric.Edge ≃ Σ p : LocalEdge, T.Cell (Finset.univ.filter (· ∉ p.1)) where
  toFun := Quot.lift (fun a => ⟨a.2, T.cell _ a.1⟩) <| by
    rintro ⟨x, p⟩ ⟨x', p'⟩ ⟨i, hi, rfl, hp⟩
    obtain rfl : p' = p := Subtype.ext (hp.trans (congrFun Sym2.map_id _))
    exact congrArg (Sigma.mk p') (cell_move T (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) x).symm
  invFun a := Quot.lift (fun x => Quot.mk _ (x, a.1)) (fun x _ ⟨j, hj, e⟩ => Quot.sound
    ⟨j, (Finset.mem_filter.1 hj).2, e, (congrFun Sym2.map_id _).symm⟩) a.2
  left_inv := by rintro ⟨x, p⟩; rfl
  right_inv := by rintro ⟨p, ⟨x⟩⟩; rfl

/-- The faces of the subdivision: a label and a pair of flags. -/
def barycentricFaceEquiv : T.barycentric.Face ≃ Σ j : Fin 4, T.Cell {j} where
  toFun := Quot.lift (fun f => ⟨f.2, T.cell _ f.1⟩) <| by
    rintro ⟨x, j⟩ g rfl
    exact congrArg (Sigma.mk j) (cell_move T (Finset.mem_singleton_self j) x).symm
  invFun a := Quot.lift (fun x => T.barycentric.face (x, a.1)) (fun x y ⟨j, hj, e⟩ => by
    obtain rfl := Finset.mem_singleton.1 hj
    exact Quot.sound (Prod.ext e rfl)) a.2
  left_inv := by rintro ⟨x, j⟩; rfl
  right_inv := by rintro ⟨j, ⟨x⟩⟩; rfl

/-- The vertices of the subdivision: a label and a cell of the other numbers. -/
def barycentricVertexEquiv :
    T.barycentric.Vertex ≃ Σ j : Fin 4, T.Cell (Finset.univ.erase j) where
  toFun := Quot.lift (fun a => ⟨a.2, T.cell _ a.1⟩) <| by
    rintro ⟨x, v⟩ ⟨x', v'⟩ ⟨i, hi, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact congrArg (Sigma.mk _) (cell_move T (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩) x).symm
  invFun a := Quot.lift (fun x => T.barycentric.vertex x a.1) (fun x _ ⟨j, hj, e⟩ => Quot.sound
    ⟨j, (Finset.mem_erase.1 hj).1, Prod.ext e rfl⟩) a.2
  left_inv := by rintro ⟨x, v⟩; rfl
  right_inv := by rintro ⟨j, ⟨x⟩⟩; rfl

open Classical in
/-- **The interior vertices of the subdivision** are those of the gluing and the centres of its
edges, faces and tetrahedra. -/
theorem card_interiorVertex_barycentric :
    Nat.card T.barycentric.InteriorVertex =
      Nat.card T.InteriorVertex + Nat.card T.Edge + Nat.card T.Face + Nat.card T.Tetrahedron := by
  have hideal : ∀ x : T.Flag, (T.barycentric.vertex x 0).IsIdeal ↔ (T.orderVertex x).IsIdeal :=
    fun x => (T.barycentric.isIdeal_vertex_iff x 0).trans
      ((and_iff_right rfl).trans (T.isIdeal_vertex_iff x.1 (x.2 0)).symm)
  have hlabel : ∀ (j : Fin 4) (x : T.Flag), j ≠ 0 → ¬(T.barycentric.vertex x j).IsIdeal :=
    fun j x hj h => hj ((T.barycentric.isIdeal_vertex_iff x j).1 h).1
  let P : (Σ j : Fin 4, T.Cell (Finset.univ.erase j)) → Prop :=
    fun a => ¬(T.barycentricVertexEquiv.symm a).IsIdeal
  rw [InteriorVertex, Nat.card_congr ((T.barycentricVertexEquiv.subtypeEquiv (q := P) fun v => by
      simp [P]).trans (⟨fun a => ⟨a.1.1, a.1.2, a.2⟩, fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩, fun _ => rfl,
        fun _ => rfl⟩ : _ ≃ Σ j, {y // P ⟨j, y⟩})), Nat.card_sigma, Fin.sum_univ_four]
  have h0 : Nat.card {y // P ⟨0, y⟩} = Nat.card T.InteriorVertex := by
    rw [InteriorVertex]
    refine Nat.card_congr (((Equiv.cast (congrArg T.Cell (by decide))).trans
      T.cellEquivVertex).subtypeEquiv ?_)
    rintro ⟨x⟩
    exact not_congr (hideal x)
  have hrest : ∀ (j : Fin 4), j ≠ 0 → ∀ (J : Finset (Fin 4)), Finset.univ.erase j = J →
      Nat.card {y // P ⟨j, y⟩} = Nat.card (T.Cell J) := by
    rintro j hj J rfl
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun y =>
      Quot.ind (β := fun y => P ⟨j, y⟩) (fun x => hlabel j x hj) y)
  rw [h0, hrest 1 (by decide) {0, 2, 3} (by decide), hrest 2 (by decide) {0, 1, 3} (by decide),
    hrest 3 (by decide) {0, 1, 2} (by decide), Nat.card_congr T.cellEquivEdge,
    Nat.card_congr T.cellEquivFace, Nat.card_congr T.cellEquivTetrahedron]

end TetrahedralGluing

end Canon
