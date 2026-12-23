/-
The character of classes given by square roots of maps to the circle along their edges.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.EdgeSigns

/-!
# The character of edges

For each family of circles let a map from its torus to the circle be given.  The signs of their
square roots along the edges of discs, triangles and rectangles multiply where classes are glued, so
they form a character.  Equivalently the sign counts, modulo two, how often the map turns along the
edges, less the differences of its arguments at the vertices.

## Main definitions

* `RefinedNotions.SignedNaturality.edgeCharacter`: the character.
-/

open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace RefinedNotions.SignedNaturality

namespace EdgeSigns

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z v p : X}
  {ga : C(Ta, Circle)} {gb : C(Tb, Circle)} {gc : C(Tc, Circle)} {gd : C(Td, Circle)}

theorem mul_self_mul (a b : ℤˣ) : a * (a * b) = b := by
  rw [← mul_assoc, Int.units_mul_self, one_mul]

theorem discSign_juxtapose (φ : WhitneyClass Ta Tb x y) (ψ : WhitneyClass Ta Tb y z) :
    discSign ga gb (juxtapose φ ψ) = discSign ga gb φ * discSign ga gb ψ := by
  obtain ⟨w, hi, hj⟩ := exists_values (κ := Fin 2) (i := 0) (j := 1) (by decide) ga gb
    ((isEdge_disc true).stop_mem φ) ((isEdge_disc false).stop_mem φ)
  obtain ⟨-, φ, rfl⟩ := exists_lowerDisc_stop (by decide) φ hi hj
  obtain ⟨-, ψ, rfl⟩ := exists_lowerDisc_start (by decide) ψ hi hj
  have h : lowerDisc (juxtapose φ ψ) = juxtapose (lowerDisc φ) (lowerDisc ψ) := by
    obtain ⟨φ⟩ := φ
    obtain ⟨ψ⟩ := ψ
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => apply_ite Prod.fst _ _ _))
  rw [← h, discSign_lowerDisc, discSign_lowerDisc, discSign_lowerDisc]
  simp only [mul_comm, mul_left_comm, mul_assoc, mul_self_mul]

/-! ### Triangles -/

theorem triangleSign_spliceFirst (φ : WhitneyClass Ta Tb x p) (ψ : TriangleClass Ta Tb Tc p y v) :
    triangleSign ga gb gc (spliceFirst φ ψ) =
      discSign ga gb φ * triangleSign ga gb gc ψ := by
  obtain ⟨-, -, -, ψ, rfl⟩ :=
    exists_lowerTriangle (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) ga gb gc ψ
  obtain ⟨-, φ, rfl⟩ := exists_lowerDisc_stop (by decide) φ (isEdge_triangle_right.start_mem ψ)
    (isEdge_triangle_lower.start_mem ψ)
  have h : lowerTriangle (spliceFirst φ ψ) =
      spliceFirst (lowerDisc φ) (lowerTriangle ψ) := by
    obtain ⟨φ⟩ := φ
    obtain ⟨ψ⟩ := ψ
    classical exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
      apply_ite Prod.fst _ _ _))
  rw [← h, triangleSign_lowerTriangle, discSign_lowerDisc, triangleSign_lowerTriangle]
  simp only [mul_comm, mul_left_comm, mul_assoc, mul_self_mul]

theorem triangleSign_spliceSecond (φ : WhitneyClass Tb Tc y p) (ψ : TriangleClass Ta Tb Tc x p v) :
    triangleSign ga gb gc (spliceSecond φ ψ) =
      discSign gb gc φ * triangleSign ga gb gc ψ := by
  obtain ⟨-, -, -, ψ, rfl⟩ :=
    exists_lowerTriangle (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) ga gb gc ψ
  obtain ⟨-, φ, rfl⟩ := exists_lowerDisc_stop (by decide) φ (isEdge_triangle_lower.stop_mem ψ)
    (isEdge_triangle_upper.start_mem ψ)
  have h : lowerTriangle (spliceSecond φ ψ) =
      spliceSecond (lowerDisc φ) (lowerTriangle ψ) := by
    obtain ⟨φ⟩ := φ
    obtain ⟨ψ⟩ := ψ
    classical exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
      apply_ite Prod.fst _ _ _))
  rw [← h, triangleSign_lowerTriangle, discSign_lowerDisc, triangleSign_lowerTriangle]
  simp only [mul_comm, mul_left_comm, mul_assoc, mul_self_mul]

theorem triangleSign_spliceThird (ψ : TriangleClass Ta Tb Tc x y p) (φ : WhitneyClass Ta Tc p v) :
    triangleSign ga gb gc (spliceThird ψ φ) =
      triangleSign ga gb gc ψ * discSign ga gc φ := by
  obtain ⟨-, -, -, ψ, rfl⟩ :=
    exists_lowerTriangle (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) ga gb gc ψ
  obtain ⟨-, φ, rfl⟩ := exists_lowerDisc_start (by decide) φ (isEdge_triangle_right.stop_mem ψ)
    (isEdge_triangle_upper.stop_mem ψ)
  have h : lowerTriangle (spliceThird ψ φ) =
      spliceThird (lowerTriangle ψ) (lowerDisc φ) := by
    obtain ⟨φ⟩ := φ
    obtain ⟨ψ⟩ := ψ
    classical exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
      apply_ite Prod.fst _ _ _))
  rw [← h, triangleSign_lowerTriangle, discSign_lowerDisc, triangleSign_lowerTriangle]
  simp only [mul_left_comm, mul_assoc, mul_self_mul]

/-! ### Rectangles -/

theorem rectangleSign_spliceFirstPair (ψ : TriangleClass Ta Tb Tc x y p)
    (ψ' : TriangleClass Ta Tc Td p z v) :
    rectangleSign ga gb gc gd (spliceFirstPair ψ ψ') =
      triangleSign ga gb gc ψ * triangleSign ga gc gd ψ' := by
  obtain ⟨-, -, -, ψ', rfl⟩ :=
    exists_lowerTriangle (i := (0 : Fin 4)) (j := 2) (k := 3) (by decide) ga gc gd ψ'
  obtain ⟨-, -, ψ, rfl⟩ := exists_lowerTriangle_stop (gb := gb) (j := 1) (by decide) ψ
    (isEdge_triangle_right.start_mem ψ') (isEdge_triangle_lower.start_mem ψ')
  have h : lowerRectangle (spliceFirstPair ψ ψ') =
      spliceFirstPair (lowerTriangle ψ) (lowerTriangle ψ') := by
    obtain ⟨ψ⟩ := ψ
    obtain ⟨ψ'⟩ := ψ'
    classical exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
      apply_ite Prod.fst _ _ _))
  rw [← h, rectangleSign_lowerRectangle, triangleSign_lowerTriangle, triangleSign_lowerTriangle]
  simp only [mul_comm, mul_left_comm, mul_assoc, mul_self_mul]

theorem rectangleSign_spliceSecondPair (ψ : TriangleClass Tb Tc Td y z p)
    (ψ' : TriangleClass Ta Tb Td x p v) :
    rectangleSign ga gb gc gd (spliceSecondPair ψ ψ') =
      triangleSign gb gc gd ψ * triangleSign ga gb gd ψ' := by
  obtain ⟨-, -, -, ψ', rfl⟩ :=
    exists_lowerTriangle (i := (0 : Fin 4)) (j := 1) (k := 3) (by decide) ga gb gd ψ'
  obtain ⟨-, -, ψ, rfl⟩ := exists_lowerTriangle_stop (gb := gc) (j := 2) (by decide) ψ
    (isEdge_triangle_lower.stop_mem ψ') (isEdge_triangle_upper.start_mem ψ')
  have h : lowerRectangle (spliceSecondPair ψ ψ') =
      spliceSecondPair (lowerTriangle ψ) (lowerTriangle ψ') := by
    obtain ⟨ψ⟩ := ψ
    obtain ⟨ψ'⟩ := ψ'
    classical exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
      apply_ite Prod.fst _ _ _))
  rw [← h, rectangleSign_lowerRectangle, triangleSign_lowerTriangle, triangleSign_lowerTriangle]
  simp only [mul_comm, mul_left_comm, mul_assoc, mul_self_mul]

theorem rectangleSign_spliceRectangleFirst (φ : WhitneyClass Ta Tb x p)
    (R : RectangleClass Ta Tb Tc Td p y z v) :
    rectangleSign ga gb gc gd (spliceRectangleFirst φ R) =
      discSign ga gb φ * rectangleSign ga gb gc gd R := by
  obtain ⟨-, -, -, -, R, rfl⟩ := exists_lowerRectangle (i := (0 : Fin 4)) (j := 1) (k := 2) (l := 3)
    (by decide) ga gb gc gd R
  obtain ⟨-, φ, rfl⟩ := exists_lowerDisc_stop (by decide) φ (isEdge_rectangle_right.start_mem R)
    (isEdge_rectangle_lower.start_mem R)
  have h : lowerRectangle (spliceRectangleFirst φ R) =
      spliceRectangleFirst (lowerDisc φ) (lowerRectangle R) := by
    obtain ⟨φ⟩ := φ
    obtain ⟨R⟩ := R
    classical exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
      apply_ite Prod.fst _ _ _))
  rw [← h, rectangleSign_lowerRectangle, discSign_lowerDisc, rectangleSign_lowerRectangle]
  simp only [mul_comm, mul_left_comm, mul_assoc, mul_self_mul]

theorem rectangleSign_spliceRectangleSecond (φ : WhitneyClass Tb Tc y p)
    (R : RectangleClass Ta Tb Tc Td x p z v) :
    rectangleSign ga gb gc gd (spliceRectangleSecond φ R) =
      discSign gb gc φ * rectangleSign ga gb gc gd R := by
  obtain ⟨-, -, -, -, R, rfl⟩ := exists_lowerRectangle (i := (0 : Fin 4)) (j := 1) (k := 2) (l := 3)
    (by decide) ga gb gc gd R
  obtain ⟨-, φ, rfl⟩ := exists_lowerDisc_stop (by decide) φ (isEdge_rectangle_lower.stop_mem R)
    (isEdge_rectangle_middle.start_mem R)
  have h : lowerRectangle (spliceRectangleSecond φ R) =
      spliceRectangleSecond (lowerDisc φ) (lowerRectangle R) := by
    obtain ⟨φ⟩ := φ
    obtain ⟨R⟩ := R
    classical exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
      apply_ite Prod.fst _ _ _))
  rw [← h, rectangleSign_lowerRectangle, discSign_lowerDisc, rectangleSign_lowerRectangle]
  simp only [mul_comm, mul_left_comm, mul_assoc, mul_self_mul]

theorem rectangleSign_spliceRectangleThird (φ : WhitneyClass Tc Td z p)
    (R : RectangleClass Ta Tb Tc Td x y p v) :
    rectangleSign ga gb gc gd (spliceRectangleThird φ R) =
      discSign gc gd φ * rectangleSign ga gb gc gd R := by
  obtain ⟨-, -, -, -, R, rfl⟩ := exists_lowerRectangle (i := (0 : Fin 4)) (j := 1) (k := 2) (l := 3)
    (by decide) ga gb gc gd R
  obtain ⟨-, φ, rfl⟩ := exists_lowerDisc_stop (by decide) φ (isEdge_rectangle_middle.stop_mem R)
    (isEdge_rectangle_upper.start_mem R)
  have h : lowerRectangle (spliceRectangleThird φ R) =
      spliceRectangleThird (lowerDisc φ) (lowerRectangle R) := by
    obtain ⟨φ⟩ := φ
    obtain ⟨R⟩ := R
    classical exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
      apply_ite Prod.fst _ _ _))
  rw [← h, rectangleSign_lowerRectangle, discSign_lowerDisc, rectangleSign_lowerRectangle]
  simp only [mul_comm, mul_left_comm, mul_assoc, mul_self_mul]

theorem rectangleSign_spliceRectangleLast (R : RectangleClass Ta Tb Tc Td x y z p)
    (φ : WhitneyClass Ta Td p v) :
    rectangleSign ga gb gc gd (spliceRectangleLast R φ) =
      rectangleSign ga gb gc gd R * discSign ga gd φ := by
  obtain ⟨-, -, -, -, R, rfl⟩ := exists_lowerRectangle (i := (0 : Fin 4)) (j := 1) (k := 2) (l := 3)
    (by decide) ga gb gc gd R
  obtain ⟨-, φ, rfl⟩ := exists_lowerDisc_start (by decide) φ (isEdge_rectangle_right.stop_mem R)
    (isEdge_rectangle_upper.stop_mem R)
  have h : lowerRectangle (spliceRectangleLast R φ) =
      spliceRectangleLast (lowerRectangle R) (lowerDisc φ) := by
    obtain ⟨φ⟩ := φ
    obtain ⟨R⟩ := R
    classical exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
      apply_ite Prod.fst _ _ _))
  rw [← h, rectangleSign_lowerRectangle, discSign_lowerDisc, rectangleSign_lowerRectangle]
  simp only [mul_left_comm, mul_assoc, mul_self_mul]

end EdgeSigns

/-! ### The character -/

open EdgeSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- The signs of classes from square roots of the maps `g` along their edges. -/
def edgeCharacter (g : ∀ a : Fin d → Circle → S, C(torus (range ∘ a), Circle)) :
    ClassCharacter S d where
  disc φ := discSign (g _) (g _) φ
  triangle ψ := triangleSign (g _) (g _) (g _) ψ
  rectangle R := rectangleSign (g _) (g _) (g _) (g _) R
  disc_juxtapose := discSign_juxtapose
  triangle_first := triangleSign_spliceFirst
  triangle_second := triangleSign_spliceSecond
  triangle_third := triangleSign_spliceThird
  rectangle_upper := rectangleSign_spliceFirstPair
  rectangle_lower := rectangleSign_spliceSecondPair
  rectangle_first := rectangleSign_spliceRectangleFirst
  rectangle_second := rectangleSign_spliceRectangleSecond
  rectangle_third := rectangleSign_spliceRectangleThird
  rectangle_last := rectangleSign_spliceRectangleLast

end RefinedNotions.SignedNaturality
