/-
The small faces of a tangle diagram at which Reidemeister moves are performed.
-/
import Canon.Lemmas.Links3.Tangle.ErasedPiece

/-!
# Small faces

The codes of three small planar diagrams in a disc: a curl, a face with two sides between two
strands, and a triangle of three strands.  Their crossings are the corners of the face, and all
their end points are joined to crossings.  So they are a part of every diagram with such a face.
Pulling the strands of the first two straight gives one arc and two arcs, and a strand may be moved
across the triangle.  All these codes are planar.

## Main definitions

* `Published3.Links.TangleMoves.IsFaceCode`: the code of a face with its corners.
* `Published3.Links.TangleMoves.curlCode`, `bigonCode`, `triangleCode`: the three diagrams.

## Main results

* `Published3.Links.TangleMoves.IsFaceCode.exists_isPiece`: the code of a face is a part of the
  diagram.
* `Published3.Links.TangleMoves.erasesVia_curlCode`, `erasesVia_bigonCode`: the strands pulled
  straight.
* `Published3.Links.TangleMoves.isPlanar_flipTriangle_triangleCode`: the strand moved across the
  triangle.
-/

open TangleB RawPD Diagram

namespace Published3.Links.TangleMoves

variable {a b k l : ℕ}

/-! ### The corners of a face -/

/-- The code `S` consists of the crossings at the corners of a face, and all its end points are
joined to crossings.  The end `1` at the crossing `i` is joined to the end `0` at the crossing
`s i`, and there are no other arcs between crossings. -/
def IsFaceCode (S : RawPD k 0) (s : S.Crossing → S.Crossing) : Prop :=
  (∀ q, ∃ y, S.edge (Sum.inr q) = Sum.inl y) ∧ ∀ y z, S.edge (Sum.inl y) = Sum.inl z ↔
    (y.2 = 1 ∧ z = (s y.1, 0)) ∨ (z.2 = 1 ∧ y = (s z.1, 0))

section IsFaceCode

variable {S : RawPD k 0} {s : S.Crossing → S.Crossing} (hS : IsFaceCode S s)
include hS

/-- **A face of a diagram.**  If the ends `x i` of the diagram `E` are the corners of a face, then
the code of such a face is a part of `E`. -/
theorem IsFaceCode.exists_isPiece {E : RawPD a b} {x : S.Crossing → E.Crossing × ZMod 4}
    (hx : Function.Injective fun i => (x i).1)
    (h : ∀ i, E.edge (Sum.inl (E.rot (x i))) = Sum.inl (x (s i)))
    (ho : ∀ i, S.isOver (i, 0) = E.isOver (x i)) :
    ∃ F, IsPiece E S (fun i => (x i).1) (fun i => (x i).2) F := by
  have h₀ (i : S.Crossing) : (((x i).1, 0 + (x i).2) : E.Crossing × ZMod 4) = x i :=
    Prod.ext rfl (zero_add _)
  have h₁ (i : S.Crossing) : (((x i).1, 1 + (x i).2) : E.Crossing × ZMod 4) = E.rot (x i) :=
    Prod.ext rfl (add_comm _ _)
  refine exists_isPiece_of_edge hx hS.1 ?_ ?_
  · rintro ⟨c, j⟩ ⟨c', j'⟩ hyz
    obtain ⟨rfl, h'⟩ | ⟨rfl, h'⟩ := (hS.2 _ _).1 hyz
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      rw [h₀, h₁, h]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      rw [h₀, h₁, ← h, E.edge_edge]
  · rintro ⟨c, j⟩
    have key : ∀ (j t : ZMod 4) (o o' : Bool),
        (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == o) = (decide (t = 1 ∨ t = 3) == o') →
          (decide (j = 1 ∨ j = 3) == o) = (decide (j + t = 1 ∨ j + t = 3) == o') := by decide
    exact key j (x c).2 _ _ (ho c)

/-- The sides of the face in a code that has the code of the face as its first part. -/
theorem IsFaceCode.edge_beside (T : RawPD l 0) (i : S.Crossing) :
    (beside S T).edge (Sum.inl ((beside S T).rot (Fin.castAdd T.numCrossings i, 0))) =
      Sum.inl (Fin.castAdd T.numCrossings (s i), 0) :=
  (edge_besideEquiv S T (Sum.inl (Sum.inl (i, 1)))).trans
    (congrArg (fun u => besideEquiv S T (Sum.inl u)) ((hS.2 (i, 1) (s i, 0)).2 (Or.inl ⟨rfl, rfl⟩)))

end IsFaceCode

/-! ### A curl -/

/-- The code of a curl: the ends `0` and `1` at the crossing are joined, and the other two are
joined to the end points. -/
def curlCode (o : Bool) : RawPD 2 0 where
  numCrossings := 1
  edge := Sum.elim (fun x => ![Sum.inl (0, 1), Sum.inl (0, 0), Sum.inr (Sum.inl 0),
      Sum.inr (Sum.inl 1)] x.2)
    (Sum.elim (fun i => Sum.inl (0, ![2, 3] i)) Fin.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver _ := o
  loops := 0

/-- A curl is a face with one side. -/
theorem isFaceCode_curlCode (o : Bool) : IsFaceCode (curlCode o) id := by
  revert o
  unfold IsFaceCode
  decide

/-- The code of a curl is planar. -/
theorem isPlanar_curlCode (o : Bool) : (curlCode o).IsPlanar := by
  change (curlCode true).IsPlanar
  decide

/-- A curl pulled straight is a single arc. -/
theorem erasesVia_curlCode (o : Bool) :
    (curlCode o).ErasesVia [(0 : Fin 1)] capCode (fun x => x.elim0) fun _ => 0 :=
  ⟨by revert o; decide, fun x => x.elim0, by revert o; decide, by revert o; decide,
    fun x => x.1.elim0⟩

/-! ### A face with two sides -/

/-- The code of two strands that cross twice, so that the two pieces between the crossings bound a
face: the end `1` at each crossing is joined to the end `0` at the other one, and the other four
ends are joined to the end points.  The strand through the end `0` at the crossing `0` is in front.
-/
def bigonCode : RawPD 4 0 where
  numCrossings := 2
  edge := Sum.elim (fun x => ![![Sum.inl (1, 1), Sum.inl (1, 0), Sum.inr (Sum.inl 0),
      Sum.inr (Sum.inl 1)], ![Sum.inl (0, 1), Sum.inl (0, 0), Sum.inr (Sum.inl 2),
      Sum.inr (Sum.inl 3)]] x.1 x.2)
    (Sum.elim (fun i => Sum.inl (![(0, 2), (0, 3), (1, 2), (1, 3)] i)) Fin.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := ![false, true]
  loops := 0

/-- Between two strands that cross twice lies a face with two sides. -/
theorem isFaceCode_bigonCode : IsFaceCode bigonCode fun i : Fin 2 => (i + 1 : Fin 2) := by
  unfold IsFaceCode
  decide

/-- The code of two strands that cross twice is planar. -/
theorem isPlanar_bigonCode : bigonCode.IsPlanar := by
  refine isPlanar_of_faces (F := Fin 5)
    (Sum.elim (fun x => ![![1, 0, 2, 3], ![2, 0, 1, 4]] x.1 x.2)
      (Sum.elim ![3, 1, 4, 2] Fin.elim0)) (by decide) (by decide) fun z ⟨hz, h⟩ => ?_
  let w (c : Fin 2) (i : Fin 4) : ℤ := z (Sum.inl (c, i))
  have hw (c : Fin 2) : w c 0 + w c 1 + w c 2 + w c 3 = 0 := by
    rw [← Fin.sum_univ_four]
    exact h c
  have h₀ : w 0 1 = -w 1 0 := hz (Sum.inl ((1 : Fin 2), 0))
  have h₁ : w 1 1 = -w 0 0 := hz (Sum.inl ((0 : Fin 2), 0))
  have h₂ := hw 0
  have h₃ := hw 1
  let v : Fin 5 → ℤ := ![0, w 0 0, w 1 0, w 1 0 - w 0 2, w 0 0 - w 1 2]
  have key (c : Fin 2) (i : Fin 4) : w c i =
      v ((![![1, 0, 2, 3], ![2, 0, 1, 4]] : Fin 2 → Fin 4 → Fin 5) c i) -
        v ((![![0, 2, 3, 1], ![0, 1, 4, 2]] : Fin 2 → Fin 4 → Fin 5) c i) := by
    fin_cases c <;> fin_cases i <;> simp [v] <;> omega
  refine ⟨v, fun x => (key x.1 x.2).trans ?_⟩
  congr 2
  revert x
  decide

/-- The code of two arcs without crossings, one inside the other. -/
def twoCapsCode : RawPD 4 0 where
  numCrossings := 0
  edge := Sum.map id (Sum.map Fin.rev id)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := Fin.elim0
  loops := 0

/-- The code of two arcs without crossings is planar. -/
theorem isPlanar_twoCapsCode : twoCapsCode.IsPlanar := by
  decide

/-- Two strands that cross twice, pulled straight, are two arcs without crossings. -/
theorem erasesVia_bigonCode :
    bigonCode.ErasesVia [(0 : Fin 2), (1 : Fin 2)] twoCapsCode (fun x => x.elim0) fun _ => 0 :=
  ⟨by decide, fun x => x.elim0, by decide, by decide, fun x => x.1.elim0⟩

/-! ### A triangle -/

/-- The code of a triangle: three crossings `0`, `1`, `2`, whose other six ends are joined to the
end points.  The corner at the crossing `i` lies between its ends `0` and `1`. -/
def triangleCode (o : Fin 3 → Bool) : RawPD 6 0 where
  numCrossings := 3
  edge := Sum.elim (fun x => ![![Sum.inl (2, 1), Sum.inl (1, 0), Sum.inr (Sum.inl 0),
      Sum.inr (Sum.inl 1)], ![Sum.inl (0, 1), Sum.inl (2, 0), Sum.inr (Sum.inl 4),
      Sum.inr (Sum.inl 5)], ![Sum.inl (1, 1), Sum.inl (0, 0), Sum.inr (Sum.inl 2),
      Sum.inr (Sum.inl 3)]] x.1 x.2)
    (Sum.elim (fun i => Sum.inl (![(0, 2), (0, 3), (2, 2), (2, 3), (1, 2), (1, 3)] i)) Fin.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := o
  loops := 0

/-- A triangle is a face with three sides. -/
theorem isFaceCode_triangleCode (o : Fin 3 → Bool) :
    IsFaceCode (triangleCode o) fun i : Fin 3 => (i + 1 : Fin 3) := by
  change IsFaceCode (triangleCode fun _ => true) fun i : Fin 3 => (i + 1 : Fin 3)
  unfold IsFaceCode
  decide

/-- The code of a triangle is planar. -/
theorem isPlanar_triangleCode (o : Fin 3 → Bool) : (triangleCode o).IsPlanar := by
  change (triangleCode fun _ => true).IsPlanar
  refine isPlanar_of_faces (F := Fin 7)
    (Sum.elim (fun x => ![![1, 0, 2, 4], ![2, 0, 3, 5], ![3, 0, 1, 6]] x.1 x.2)
      (Sum.elim ![4, 1, 6, 3, 5, 2] Fin.elim0)) (by decide) (by decide) fun z ⟨hz, h⟩ => ?_
  let w (c : Fin 3) (i : Fin 4) : ℤ := z (Sum.inl (c, i))
  have hw (c : Fin 3) : w c 0 + w c 1 + w c 2 + w c 3 = 0 := by
    rw [← Fin.sum_univ_four]
    exact h c
  have h₀ : w 0 1 = -w 1 0 := hz (Sum.inl ((1 : Fin 3), 0))
  have h₁ : w 1 1 = -w 2 0 := hz (Sum.inl ((2 : Fin 3), 0))
  have h₂ : w 2 1 = -w 0 0 := hz (Sum.inl ((0 : Fin 3), 0))
  have h₃ := hw 0
  have h₄ := hw 1
  have h₅ := hw 2
  let v : Fin 7 → ℤ :=
    ![0, w 0 0, w 1 0, w 2 0, w 1 0 - w 0 2, w 2 0 - w 1 2, w 0 0 - w 2 2]
  have key (c : Fin 3) (i : Fin 4) : w c i =
      v ((![![1, 0, 2, 4], ![2, 0, 3, 5], ![3, 0, 1, 6]] : Fin 3 → Fin 4 → Fin 7) c i) -
        v ((![![0, 2, 4, 1], ![0, 3, 5, 2], ![0, 1, 6, 3]] : Fin 3 → Fin 4 → Fin 7) c i) := by
    fin_cases c <;> fin_cases i <;> simp [v] <;> omega
  refine ⟨v, fun x => (key x.1 x.2).trans ?_⟩
  congr 2
  revert x
  decide

/-- The code of a triangle with a strand moved across it is planar: the triangle lies on the other
side of the three crossings. -/
theorem isPlanar_flipTriangle_triangleCode (o : Fin 3 → Bool) :
    ((triangleCode o).flipTriangle ((0 : Fin 3), 0) ((1 : Fin 3), 0)
      ((2 : Fin 3), 0)).IsPlanar := by
  change ((triangleCode fun _ => true).flipTriangle ((0 : Fin 3), 0) ((1 : Fin 3), 0)
    ((2 : Fin 3), 0)).IsPlanar
  refine isPlanar_of_hasPotentials _
    ((isPlanar_triangleCode fun _ => true).hasPotentials.of_injective
    (Sum.map (fun x => (x.1, x.2 + 2)) (Sum.map (fun i => i + 3) id)) ?_ ?_ ?_) <;> decide

/-- Moving a strand across a triangle of the first of two codes side by side. -/
theorem flipTriangle_beside_edge {S : RawPD k 0} {T : RawPD l 0}
    (x : Fin 3 → S.Crossing × ZMod 4) :
    ((beside S T).flipTriangle (Fin.castAdd T.numCrossings (x 0).1, (x 0).2)
      (Fin.castAdd T.numCrossings (x 1).1, (x 1).2)
      (Fin.castAdd T.numCrossings (x 2).1, (x 2).2)).edge =
      (beside (S.flipTriangle (x 0) (x 1) (x 2)) T).edge := by
  let τ := (beside S T).trianglePerm (Fin.castAdd T.numCrossings (x 0).1, (x 0).2)
    (Fin.castAdd T.numCrossings (x 1).1, (x 1).2) (Fin.castAdd T.numCrossings (x 2).1, (x 2).2)
  have hτ (u : S.Dart) : τ (besideEquiv S T (Sum.inl u)) =
      besideEquiv S T (Sum.inl (S.trianglePerm (x 0) (x 1) (x 2) u)) :=
    (map_trianglePerm (E := beside S T) (φ := fun u => besideEquiv S T (Sum.inl u))
      ((besideEquiv S T).injective.comp Sum.inl_injective)
      (ψ := fun x => (Fin.castAdd T.numCrossings x.1, x.2)) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (x 0) (x 1) (x 2) u).symm
  have hτ' (u : T.Dart) : τ (besideEquiv S T (Sum.inr u)) = besideEquiv S T (Sum.inr u) :=
    trianglePerm_of_forall_ne (D := beside S T)
      (x := fun i => (Fin.castAdd T.numCrossings (x i).1, (x i).2))
      fun v h => Sum.inr_ne_inl ((besideEquiv S T).injective (h.trans
        (show _ = besideEquiv S T (Sum.inl (Sum.inl ((x v.1).1, (x v.1).2 + v.2))) from rfl)))
  funext d
  obtain ⟨u, rfl⟩ := (besideEquiv S T).surjective d
  refine Eq.trans ?_ (edge_besideEquiv (S.flipTriangle (x 0) (x 1) (x 2)) T u).symm
  rcases u with u | u
  · obtain ⟨u, rfl⟩ := (S.trianglePerm (x 0) (x 1) (x 2)).surjective u
    rw [← hτ]
    refine (congrArg (fun v => τ ((beside S T).edge v)) (τ.symm_apply_apply _)).trans ?_
    refine (congrArg τ (edge_besideEquiv S T (Sum.inl u))).trans ((hτ _).trans ?_)
    exact congrArg
      (fun v => besideEquiv S T (Sum.inl (S.trianglePerm (x 0) (x 1) (x 2) (S.edge v))))
      ((S.trianglePerm (x 0) (x 1) (x 2)).symm_apply_apply u).symm
  · refine (congrArg (fun v => τ ((beside S T).edge v))
      ((Equiv.symm_apply_eq τ).2 (hτ' u).symm)).trans ?_
    exact (congrArg τ (edge_besideEquiv S T (Sum.inr u))).trans (hτ' _)

end Published3.Links.TangleMoves
