/-
The quadrilaterals of the four flips of the half Dehn twist.
-/
import Canon.Lemmas.Cluster.FlipQuiver
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistPermutation

/-!
# The quadrilaterals of the four flips of the half Dehn twist

Each of the four pairs of triangles of the half Dehn twist is a flip pair, and the quivers of the
other two triangles of its triangulation do not see the inner vertices of its quadrilateral.

* `QuantumGroup.ClusterRealisation.isFlipPair_firstPair`, …, `isFlipPair_fourthPair`.
* `QuantumGroup.ClusterRealisation.isRest_firstPair`, …, `isRest_fourthPair`.
* `QuantumGroup.ClusterRealisation.twiceMatrix_eq_sum`: the quiver of the twice punctured disc
  is the sum of those of its four triangles.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster FlipSeed

variable {n : ℕ} (hn : 1 ≤ n)

/-- The side of a quadrilateral of two `(n + 1)`-triangulated triangles is at least `2`. -/
theorem two_le_succ (hn : 1 ≤ n) : 2 ≤ n + 1 := Nat.succ_le_succ hn

/-- The amalgamated quiver of one triangle. -/
def triangleQuiver (T : TriangleVertex (n + 1) → TwiceVertex n) :
    Matrix (TwiceVertex n) (TwiceVertex n) ℤ :=
  amalgamate T (triangleMatrix (n + 1))

/-- The quiver of the twice punctured disc is the sum of those of its four triangles. -/
theorem twiceMatrix_eq_sum (n : ℕ) :
    twiceMatrix n = triangleQuiver (initialTriangle n 0) + triangleQuiver (initialTriangle n 1) +
      triangleQuiver (initialTriangle n 2) + triangleQuiver (initialTriangle n 3) := by
  ext a b
  simp only [twiceMatrix, doubleMatrix, triangleQuiver, amalgamate, Matrix.add_apply,
    Matrix.of_apply, Finset.sum_filter, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, ite_self, Finset.sum_const_zero, add_zero, zero_add, discMatrix]
  have key : ∀ g : DiscVertex n → TwiceVertex n,
      (∑ x, if g x = a then ∑ y, if g y = b then
          ∑ i : TriangleVertex (n + 1) × Bool, (if discLabel n i.2 i.1 = x then
            ∑ j : TriangleVertex (n + 1) × Bool, (if discLabel n j.2 j.1 = y then
              Matrix.blockDiagonal (fun _ : Bool => triangleMatrix (n + 1)) i j else 0) else 0)
          else 0 else 0) =
        ∑ s : Bool, ∑ p, if g (discLabel n s p) = a then
          ∑ r, if g (discLabel n s r) = b then triangleMatrix (n + 1) p r else 0 else 0 := by
    intro g
    have push : ∀ (c : TwiceVertex n) (f : TriangleVertex (n + 1) × Bool → ℤ),
        (∑ x, if g x = c then ∑ i, if discLabel n i.2 i.1 = x then f i else 0 else 0) =
          ∑ i, if g (discLabel n i.2 i.1) = c then f i else 0 := by
      intro c f
      simp only [← Finset.sum_filter]
      rw [Finset.sum_fiberwise_eq_sum_filter]
      simp only [Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]
    have comm : ∀ x : DiscVertex n,
        (∑ y, if g y = b then ∑ i : TriangleVertex (n + 1) × Bool, (if discLabel n i.2 i.1 = x then
            ∑ j : TriangleVertex (n + 1) × Bool, (if discLabel n j.2 j.1 = y then
              Matrix.blockDiagonal (fun _ : Bool => triangleMatrix (n + 1)) i j else 0) else 0)
          else 0) =
          ∑ i : TriangleVertex (n + 1) × Bool, if discLabel n i.2 i.1 = x then
            ∑ y, (if g y = b then ∑ j : TriangleVertex (n + 1) × Bool,
              (if discLabel n j.2 j.1 = y then
                Matrix.blockDiagonal (fun _ : Bool => triangleMatrix (n + 1)) i j else 0) else 0)
          else 0 := by
      intro x
      simp only [← Finset.sum_filter]
      exact Finset.sum_comm
    simp only [comm, push]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single s]
    · simp [Matrix.blockDiagonal_apply]
    · intro t _ ht
      simp [Matrix.blockDiagonal_apply, Ne.symm ht]
    · simp
  have key' := fun g => (key g).trans ((Fintype.sum_bool _).trans (add_comm _ _))
  rw [key' fun x => amalgMap n (.inl x), key' fun x => amalgMap n (.inr x)]
  simp only [initialTriangle, Matrix.cons_val, add_assoc]
  congr!

/-! ### The vertices of the triangles along the flips, by their codes -/

/-- The upper triangle of the first flip. -/
theorem code_upper_first (p : TriangleVertex (n + 1)) :
    vertexCode (Flip.upper (firstPair n).1 (firstPair n).2 p) =
      if p.z ≤ p.x then (1, p.x - p.z, p.y + p.z, p.z)
      else if 0 < p.x then (2, p.z - p.x, p.x, p.x + p.y) else (3, p.z, p.y, 0) := by
  have := p.sum_eq; have := p.x_lt; have := p.z_lt
  simp only [firstPair, Flip.upper, TriangleVertex.fromBCA, apply_dite vertexCode, code_initial_one,
    code_initial_two]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The lower triangle of the first flip. -/
theorem code_lower_first (p : TriangleVertex (n + 1)) :
    vertexCode (Flip.lower (firstPair n).1 (firstPair n).2 p) =
      if p.x ≤ p.z then (if 0 < p.x then (1, p.z - p.x, p.x, p.x + p.y) else (0, p.z, p.y, 0))
      else (2, p.x - p.z, p.y + p.z, p.z) := by
  have := p.sum_eq; have := p.x_lt; have := p.z_lt
  simp only [firstPair, Flip.lower, TriangleVertex.fromBCA, apply_dite vertexCode, code_initial_one,
    code_initial_two]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The first triangle of the second flip. -/
theorem code_secondPair_fst (p : TriangleVertex (n + 1)) :
    vertexCode ((secondPair n).1 p) =
      if 0 < p.z then (0, p.y, p.z, p.x) else (1, p.y, p.x, 0) := by
  simp only [secondPair, TriangleVertex.fromCAB, code_initial_zero]
  split_ifs <;> simp [Prod.ext_iff]; omega

/-- The first triangle of the third flip. -/
theorem code_thirdPair_fst (p : TriangleVertex (n + 1)) :
    vertexCode ((thirdPair n).1 p) =
      if 0 < p.z then (3, p.y, p.z, p.x) else (2, p.y, p.x, 0) := by
  simp only [thirdPair, TriangleVertex.fromCAB, code_initial_three]
  split_ifs <;> simp [Prod.ext_iff]; omega

/-- The upper triangle of the second flip. -/
theorem code_upper_second (p : TriangleVertex (n + 1)) :
    vertexCode (Flip.upper (secondPair n).1 (secondPair n).2 p) =
      if p.z ≤ p.x then
        (if p.z < p.x then (0, p.z, p.x - p.z, p.y + p.z) else (1, p.z, p.y + p.z, 0))
      else if p.z - p.x ≤ p.x then (1, p.x - (p.z - p.x), p.y + p.z, p.z - p.x)
      else if 0 < p.x then (2, p.z - p.x - p.x, p.x, p.x + (p.x + p.y))
      else (3, p.z, p.y, 0) := by
  have := p.sum_eq; have := p.x_lt; have := p.z_lt
  rw [Flip.upper]
  simp only [apply_dite vertexCode, code_secondPair_fst]
  rw [show (secondPair n).2 = Flip.upper (firstPair n).1 (firstPair n).2 from rfl]
  simp only [code_upper_first]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The lower triangle of the second flip. -/
theorem code_lower_second (p : TriangleVertex (n + 1)) :
    vertexCode (Flip.lower (secondPair n).1 (secondPair n).2 p) =
      if p.x ≤ p.z then
        (if p.x < p.z then (0, p.x + p.y, p.z - p.x, p.x) else (1, p.x + p.y, p.x, 0))
      else if p.x - p.z ≤ p.y + p.z then (1, p.y + p.z - (p.x - p.z), p.x, p.x - p.z)
      else (2, p.x - p.z - (p.y + p.z), p.y + p.z, p.y + p.z + p.z) := by
  have := p.sum_eq; have := p.x_lt; have := p.z_lt
  rw [Flip.lower]
  simp only [apply_dite vertexCode, code_secondPair_fst]
  rw [show (secondPair n).2 = Flip.upper (firstPair n).1 (firstPair n).2 from rfl]
  simp only [code_upper_first]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The upper triangle of the third flip. -/
theorem code_upper_third (p : TriangleVertex (n + 1)) :
    vertexCode (Flip.upper (thirdPair n).1 (thirdPair n).2 p) =
      if p.z ≤ p.x then
        (if p.z < p.x then (3, p.z, p.x - p.z, p.y + p.z) else (2, p.z, p.y + p.z, 0))
      else if p.x ≤ p.z - p.x then
        (if 0 < p.x then (1, p.z - p.x - p.x, p.x, p.x + (p.x + p.y)) else (0, p.z, p.y, 0))
      else (2, p.x - (p.z - p.x), p.y + p.z, p.z - p.x) := by
  have := p.sum_eq; have := p.x_lt; have := p.z_lt
  rw [Flip.upper]
  simp only [apply_dite vertexCode, code_thirdPair_fst]
  rw [show (thirdPair n).2 = Flip.lower (firstPair n).1 (firstPair n).2 from rfl]
  simp only [code_lower_first]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The lower triangle of the third flip. -/
theorem code_lower_third (p : TriangleVertex (n + 1)) :
    vertexCode (Flip.lower (thirdPair n).1 (thirdPair n).2 p) =
      if p.x ≤ p.z then
        (if p.x < p.z then (3, p.x + p.y, p.z - p.x, p.x) else (2, p.x + p.y, p.x, 0))
      else if p.y + p.z ≤ p.x - p.z then
        (1, p.x - p.z - (p.y + p.z), p.y + p.z, p.y + p.z + p.z)
      else (2, p.y + p.z - (p.x - p.z), p.x, p.x - p.z) := by
  have := p.sum_eq; have := p.x_lt; have := p.z_lt
  rw [Flip.lower]
  simp only [apply_dite vertexCode, code_thirdPair_fst]
  rw [show (thirdPair n).2 = Flip.lower (firstPair n).1 (firstPair n).2 from rfl]
  simp only [code_lower_first]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

/-! ### Flip pairs and their rests -/

/-- Two injective triangles that agree on the diagonal and share only it form a flip pair. -/
theorem isFlipPair_of_code {T₁ T₂ : TriangleVertex (n + 1) → TwiceVertex n}
    (hd : ∀ q r : TriangleVertex (n + 1), q.z = 0 → r.z = 0 → r.x = q.y → T₁ q = T₂ r)
    (h₁ : ∀ p r : TriangleVertex (n + 1), vertexCode (T₁ p) = vertexCode (T₁ r) →
      p.x = r.x ∧ p.y = r.y)
    (h₂ : ∀ p r : TriangleVertex (n + 1), vertexCode (T₂ p) = vertexCode (T₂ r) →
      p.x = r.x ∧ p.y = r.y)
    (h₁₂ : ∀ p r : TriangleVertex (n + 1), vertexCode (T₁ p) = vertexCode (T₂ r) → r.z = 0) :
    IsFlipPair (two_le_succ hn) T₁ T₂ := by
  refine ⟨fun p r hz hx hy => hd p r hz (by have := p.sum_eq; have := r.sum_eq; omega) hx, ?_⟩
  intro u hu w hw h
  simp only [Set.mem_ofPred_eq] at hu hw
  simp only [quadVertex, dif_pos hu, dif_pos hw] at h
  simp only [InQuad] at hu hw
  split_ifs at h
  · have := h₁ _ _ (congrArg vertexCode h)
    simp only at this
    exact Prod.ext (by omega) (by omega)
  · have := h₁₂ _ _ (congrArg vertexCode h)
    simp only at this
    omega
  · have := h₁₂ _ _ (congrArg vertexCode h.symm)
    simp only at this
    omega
  · have := h₂ _ _ (congrArg vertexCode h)
    simp only at this
    exact Prod.ext (by omega) (by omega)

/-- A vertex outside a triangle has a zero row and column in its quiver. -/
theorem triangleQuiver_eq_zero (T : TriangleVertex (n + 1) → TwiceVertex n) {a : TwiceVertex n}
    (ha : ∀ p, T p ≠ a) (b : TwiceVertex n) :
    triangleQuiver T a b = 0 ∧ triangleQuiver T b a = 0 := by
  simp only [triangleQuiver, amalgamate, Matrix.of_apply,
    Finset.filter_false_of_mem fun p _ => ha p, Finset.sum_empty, Finset.sum_const_zero, and_self]

/-- Two triangles that avoid the inner vertices of a quadrilateral form a rest. -/
theorem isRest_of_code {T₁ T₂ S₁ S₂ : TriangleVertex (n + 1) → TwiceVertex n}
    (h₁ : ∀ p q : TriangleVertex (n + 1), 0 < p.x → 0 < p.y →
      vertexCode (S₁ q) ≠ vertexCode (T₁ p) ∧ vertexCode (S₂ q) ≠ vertexCode (T₁ p))
    (h₂ : ∀ p q : TriangleVertex (n + 1), 0 < p.x → 0 < p.y → 0 < p.z →
      vertexCode (S₁ q) ≠ vertexCode (T₂ p) ∧ vertexCode (S₂ q) ≠ vertexCode (T₂ p)) :
    IsRest (two_le_succ hn) T₁ T₂ (triangleQuiver S₁ + triangleQuiver S₂) := by
  intro u hu b
  simp only [IsInner] at hu
  have hq : InQuad ((n + 1 : ℕ) : ℤ) u := by simp only [InQuad]; omega
  have key : ∀ q, S₁ q ≠ quadVertex (two_le_succ hn) T₁ T₂ u ∧
      S₂ q ≠ quadVertex (two_le_succ hn) T₁ T₂ u := by
    intro q
    simp only [quadVertex, dif_pos hq]
    split_ifs
    · refine ⟨fun h => (h₁ _ q ?_ ?_).1 (congrArg vertexCode h),
        fun h => (h₁ _ q ?_ ?_).2 (congrArg vertexCode h)⟩ <;> simp only <;> omega
    · refine ⟨fun h => (h₂ _ q ?_ ?_ ?_).1 (congrArg vertexCode h),
        fun h => (h₂ _ q ?_ ?_ ?_).2 (congrArg vertexCode h)⟩ <;> simp only <;> omega
  obtain ⟨a₁, b₁⟩ := triangleQuiver_eq_zero S₁ (fun q => (key q).1) b
  obtain ⟨a₂, b₂⟩ := triangleQuiver_eq_zero S₂ (fun q => (key q).2) b
  simp only [Matrix.add_apply, a₁, a₂, b₁, b₂, add_zero, and_self]

/-- The two middle triangles form a flip pair. -/
theorem isFlipPair_firstPair :
    IsFlipPair (two_le_succ hn) (firstPair n).1 (firstPair n).2 := by
  refine isFlipPair_of_code hn firstPair_agree ?_ ?_ ?_ <;> intro p r <;>
    have := p.sum_eq <;> have := r.sum_eq <;>
    simp only [firstPair, TriangleVertex.fromBCA, code_initial_one, code_initial_two] <;>
    split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The outer triangles do not see the first quadrilateral. -/
theorem isRest_firstPair :
    IsRest (two_le_succ hn) (firstPair n).1 (firstPair n).2
      (triangleQuiver (initialTriangle n 0) + triangleQuiver (initialTriangle n 3)) := by
  refine isRest_of_code hn ?_ ?_ <;> intro p q hx hy <;> have := p.sum_eq <;> have := q.sum_eq <;>
    simp only [firstPair, TriangleVertex.fromBCA, code_initial_zero, code_initial_one,
      code_initial_two, code_initial_three] <;>
    split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The triangles of the second flip form a flip pair. -/
theorem isFlipPair_secondPair :
    IsFlipPair (two_le_succ hn) (secondPair n).1 (secondPair n).2 := by
  have e : (secondPair n).2 = Flip.upper (firstPair n).1 (firstPair n).2 := rfl
  refine isFlipPair_of_code hn secondPair_agree ?_ ?_ ?_ <;> intro p r <;>
    have := p.sum_eq <;> have := r.sum_eq <;> have := p.x_lt <;> have := r.x_lt <;>
    simp only [e, code_upper_first, code_secondPair_fst] <;>
    split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The other triangles do not see the second quadrilateral. -/
theorem isRest_secondPair :
    IsRest (two_le_succ hn) (secondPair n).1 (secondPair n).2
      (triangleQuiver (initialTriangle n 3) +
        triangleQuiver (Flip.lower (firstPair n).1 (firstPair n).2)) := by
  have e : (secondPair n).2 = Flip.upper (firstPair n).1 (firstPair n).2 := rfl
  refine isRest_of_code hn ?_ ?_ <;> intro p q hx hy <;> have := p.sum_eq <;> have := q.sum_eq <;>
    have := q.z_lt <;>
    simp only [e, code_upper_first, code_lower_first, code_secondPair_fst, code_initial_three] <;>
    split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The triangles of the third flip form a flip pair. -/
theorem isFlipPair_thirdPair :
    IsFlipPair (two_le_succ hn) (thirdPair n).1 (thirdPair n).2 := by
  have e : (thirdPair n).2 = Flip.lower (firstPair n).1 (firstPair n).2 := rfl
  refine isFlipPair_of_code hn thirdPair_agree ?_ ?_ ?_ <;> intro p r <;>
    have := p.sum_eq <;> have := r.sum_eq <;> have := p.x_lt <;> have := r.x_lt <;>
    simp only [e, code_lower_first, code_thirdPair_fst] <;>
    split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The other triangles do not see the third quadrilateral. -/
theorem isRest_thirdPair :
    IsRest (two_le_succ hn) (thirdPair n).1 (thirdPair n).2
      (triangleQuiver (Flip.upper (secondPair n).1 (secondPair n).2) +
        triangleQuiver (Flip.lower (secondPair n).1 (secondPair n).2)) := by
  have e : (thirdPair n).2 = Flip.lower (firstPair n).1 (firstPair n).2 := rfl
  refine isRest_of_code hn ?_ ?_ <;> intro p q hx hy <;> have := p.sum_eq <;> have := q.sum_eq <;>
    have := q.x_lt <;> have := q.z_lt <;>
    simp only [e, code_upper_second, code_lower_second, code_lower_first, code_thirdPair_fst] <;>
    split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The triangles of the fourth flip form a flip pair. -/
theorem isFlipPair_fourthPair :
    IsFlipPair (two_le_succ hn) (fourthPair n).1 (fourthPair n).2 := by
  have e₁ : (fourthPair n).1 = Flip.lower (secondPair n).1 (secondPair n).2 := rfl
  have e₂ : (fourthPair n).2 = Flip.lower (thirdPair n).1 (thirdPair n).2 := rfl
  refine isFlipPair_of_code hn fourthPair_agree ?_ ?_ ?_ <;> intro p r <;>
    have := p.sum_eq <;> have := r.sum_eq <;> have := p.x_lt <;> have := r.x_lt <;>
    simp only [e₁, e₂, code_lower_second, code_lower_third] <;>
    split_ifs <;> simp [Prod.ext_iff] <;> omega

/-- The other triangles do not see the fourth quadrilateral. -/
theorem isRest_fourthPair :
    IsRest (two_le_succ hn) (fourthPair n).1 (fourthPair n).2
      (triangleQuiver (Flip.upper (secondPair n).1 (secondPair n).2) +
        triangleQuiver (Flip.upper (thirdPair n).1 (thirdPair n).2)) := by
  have e₁ : (fourthPair n).1 = Flip.lower (secondPair n).1 (secondPair n).2 := rfl
  have e₂ : (fourthPair n).2 = Flip.lower (thirdPair n).1 (thirdPair n).2 := rfl
  refine isRest_of_code hn ?_ ?_ <;> intro p q hx hy <;> have := p.sum_eq <;> have := q.sum_eq <;>
    have := q.x_lt <;> have := q.z_lt <;>
    simp only [e₁, e₂, code_upper_second, code_upper_third, code_lower_second, code_lower_third] <;>
    split_ifs <;> simp [Prod.ext_iff] <;> omega

end QuantumGroup.ClusterRealisation
