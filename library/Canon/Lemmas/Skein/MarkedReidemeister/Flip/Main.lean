/-
Changing marked corners to the opposite corners by second moves.
-/
import Canon.Lemmas.Diagram.SurfaceDoublePoints
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.Profile
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.Zero

/-!
# The flip lemma

Two marked diagrams on a Hausdorff surface with the same curves, whose marked corners at every
vertex are the same or opposite, are related by second moves
(`Diagram.MarkedDiagram.FlipEquivalent.moveChain`).

At one vertex, in a vertex frame, the first branch is pushed over the second one on the right of
the vertex; this creates two vertices, the left one of which forms with the old vertex a bigon
that a second move removes.  The same two moves backwards, with other marks, end at the old
curves with the opposite corner marked at the vertex.  All four moves add or remove a bigon
whose two vertices have opposite signs, so they are moves of a chain.

## Main results

* `Diagram.MarkedDiagram.IsVertexFrame.moveChain_graft_zero`: the four moves, between grafts.
* `Diagram.MarkedDiagram.exists_moveChain_flip`: the marked corner at one vertex is replaced by
  the opposite corner by a chain of moves.
* `Diagram.MarkedDiagram.FlipEquivalent.moveChain`,
  `Diagram.MarkedDiagram.FlipEquivalent.moveEquivalentVia`: the flip lemma.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

/-- The first profile vanishes outside the interval over which the disc on the right meets its
graph. -/
theorem profileOne_eq_zero_of_notMem {X : ℝ} (hX : X ∉ Ioo (1 / 2 : ℝ) (9 / 2)) :
    profileOne X = 0 := by
  rcases le_or_gt X (1 / 2) with h | h
  · exact profileOne_of_le (by linarith)
  · exact profileOne_of_ge (by linarith [le_of_not_gt fun h' => hX ⟨h, h'⟩])

/-- Over the disc on the right, the graph of the first profile meets the diagonal over `1` and
`3`. -/
theorem profileOne_eq_self_iff_right {X : ℝ} (hX : X ∈ Icc (1 / 2 : ℝ) (9 / 2)) :
    profileOne X = X ↔ X = 1 ∨ X = 3 := by
  rw [profileOne_eq_self_iff]
  constructor
  · rintro (h | h | h)
    · linarith [hX.1]
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Over the disc on the left, the graph of the first profile meets the diagonal over `0` and
`1`. -/
theorem profileOne_eq_self_iff_left {X : ℝ} (hX : X ∈ Icc (-2 : ℝ) 2) :
    profileOne X = X ↔ X = 0 ∨ X = 1 := by
  rw [profileOne_eq_self_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · linarith [hX.2]
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Over the disc on the right, the first axis does not meet the diagonal. -/
theorem zero_ne_of_mem_right : ∀ X ∈ Icc (1 / 2 : ℝ) (9 / 2), (fun _ : ℝ => (0 : ℝ)) X ≠ X :=
  fun X hX h => by
    have h' : (0 : ℝ) = X := h
    linarith [hX.1]

/-- Over the disc on the left, the graph of the second profile does not meet the diagonal. -/
theorem profileTwo_ne_of_mem_left : ∀ X ∈ Icc (-2 : ℝ) 2, profileTwo X ≠ X := fun X hX h => by
  have h' := (profileTwo_eq_self_iff X).1 h
  linarith [hX.2]

/-- The points `1` and `3` lie inside the interval over which the disc on the right meets the
diagonal. -/
theorem ne_of_notMem_right {T : ℝ} (hT : T ∉ Ioo (2 - √(23 / 8 : ℝ)) (2 + √(23 / 8))) :
    T ≠ 1 ∧ T ≠ 3 := by
  have hr := one_lt_sqrt_right
  exact ⟨fun h => hT ⟨by linarith, by linarith⟩, fun h => hT ⟨by linarith, by linarith⟩⟩

/-- The points `0` and `1` lie inside the interval over which the disc on the left meets the
diagonal. -/
theorem ne_of_notMem_left {T : ℝ} (hT : T ∉ Ioo (3 / 4 - √(41 / 16 : ℝ)) (3 / 4 + √(41 / 16))) :
    T ≠ 0 ∧ T ≠ 1 := by
  have hr := lt_sqrt_left
  exact ⟨fun h => hT ⟨by linarith, by linarith⟩, fun h => hT ⟨by linarith, by linarith⟩⟩

/-- The point `1` lies over the disc on the right, on the graph and on the diagonal. -/
theorem one_mem_right :
    (1 : ℝ) ∈ Icc (1 / 2 : ℝ) (9 / 2) ∧ (1 : ℝ) ∈ Icc (2 - √(23 / 8 : ℝ)) (2 + √(23 / 8)) := by
  have hr := one_lt_sqrt_right
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩

/-- The point `3` lies over the disc on the right, on the graph and on the diagonal. -/
theorem three_mem_right :
    (3 : ℝ) ∈ Icc (1 / 2 : ℝ) (9 / 2) ∧ (3 : ℝ) ∈ Icc (2 - √(23 / 8 : ℝ)) (2 + √(23 / 8)) := by
  have hr := one_lt_sqrt_right
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩

/-- The point `0` lies over the disc on the left, on the graph and on the diagonal. -/
theorem zero_mem_left :
    (0 : ℝ) ∈ Icc (-2 : ℝ) 2 ∧ (0 : ℝ) ∈ Icc (3 / 4 - √(41 / 16 : ℝ)) (3 / 4 + √(41 / 16)) := by
  have hr := lt_sqrt_left
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩

/-- The point `1` lies over the disc on the left, on the graph and on the diagonal. -/
theorem one_mem_left :
    (1 : ℝ) ∈ Icc (-2 : ℝ) 2 ∧ (1 : ℝ) ∈ Icc (3 / 4 - √(41 / 16 : ℝ)) (3 / 4 + √(41 / 16)) := by
  have hr := lt_sqrt_left
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  {D : MarkedDiagram J F n} {i j : Fin n} {s₀ t₀ : ℝ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ρ : ℝ}

namespace IsVertexFrame

/-- The first second move of the flip: the first branch is pushed over the second one on the
right of the vertex. -/
theorem isSignedMove2_push (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {A B : Prop} {η : ℝ}
    (hη : η * η = 1) (hη1 : (A ↔ B) ↔ 0 < η) (hη2 : (A ↔ ¬ B) ↔ 0 < η * (1 - 2)) :
    (hf.graft isProfile_zero (fun _ => A) (fun _ => B)).IsSignedMove2
      (hf.graft isProfile_profileOne (fun _ => A) (fun X => X = 1 ↔ ¬ B)) := by
  have e11 : ((1 : ℝ) = 1 ↔ ¬ B) ↔ ¬ B := by norm_num
  have e31 : ((3 : ℝ) = 1 ↔ ¬ B) ↔ B := by norm_num
  have hmB : ∀ T : ℝ, T ∉ Ioo (2 - √(23 / 8 : ℝ)) (2 + √(23 / 8)) →
      ((profileOne T = T ∧ (T = 1 ↔ ¬ B)) ↔ ((0 : ℝ) = T ∧ B)) := fun T hT => by
    obtain ⟨h1, h3⟩ := ne_of_notMem_right hT
    rw [profileOne_eq_self_iff]
    constructor
    · rintro ⟨h0 | h0 | h0, hB⟩
      · exact ⟨h0.symm, by_contra fun hnB => h1 (hB.2 hnB)⟩
      · exact (h1 h0).elim
      · exact (h3 h0).elim
    · rintro ⟨h0, hB⟩
      exact ⟨Or.inl h0.symm, fun h => (h1 h).elim, fun hnB => (hnB hB).elim⟩
  have hover : ∀ X : ℝ, X = 1 ∨ X = 3 →
      ((A ↔ (X = 1 ↔ ¬ B)) ↔ 0 < η * (1 - deriv profileOne X)) := by
    rintro X (rfl | rfl)
    · rw [deriv_profileOne_one, e11]
      exact hη2
    · rw [deriv_profileOne_three, e31, sub_zero, mul_one]
      exact hη1
  have hopp : (A ↔ ((1 : ℝ) = 1 ↔ ¬ B)) ↔ ¬ (A ↔ ((3 : ℝ) = 1 ↔ ¬ B)) := by
    rw [e11, e31]
    by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
  obtain ⟨ε, a, b, a', b', p, q, h⟩ := hf.exists_addsBigon_graft isProfile_zero
    isProfile_profileOne (mA := fun _ => A) (mB := fun _ => B) (mA' := fun _ => A)
    (mB' := fun X => X = 1 ↔ ¬ B) (Xp := 1) (Xq := 3) hη isDiscFor_right_zero
    isDiscFor_right_profileOne (fun _ hX => profileOne_eq_zero_of_notMem hX)
    (fun _ _ _ => Iff.rfl) hmB zero_ne_of_mem_right
    (fun _ hX => profileOne_eq_self_iff_right hX) one_mem_right three_mem_right (by norm_num)
    hover hopp
  exact Or.inl ⟨ε, i, j, a, b, a', b', p, q, h⟩

/-- The second second move of the flip: the bigon between the vertex and the left one of the
two new vertices is removed. -/
theorem isSignedMove2_remove (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {A B : Prop} {η : ℝ}
    (hη : η * η = 1) (hη1 : (A ↔ B) ↔ 0 < η) (hη2 : (A ↔ ¬ B) ↔ 0 < η * (1 - 2)) :
    (hf.graft isProfile_profileOne (fun _ => A) (fun X => X = 1 ↔ ¬ B)).IsSignedMove2
      (hf.graft isProfile_profileTwo (fun _ => A) (fun _ => B)) := by
  have e01 : ((0 : ℝ) = 1 ↔ ¬ B) ↔ B := by norm_num
  have e11 : ((1 : ℝ) = 1 ↔ ¬ B) ↔ ¬ B := by norm_num
  have hmB : ∀ T : ℝ, T ∉ Ioo (3 / 4 - √(41 / 16 : ℝ)) (3 / 4 + √(41 / 16)) →
      ((profileOne T = T ∧ (T = 1 ↔ ¬ B)) ↔ (profileTwo T = T ∧ B)) := fun T hT => by
    obtain ⟨h0, h1⟩ := ne_of_notMem_left hT
    rw [profileOne_eq_self_iff, profileTwo_eq_self_iff]
    constructor
    · rintro ⟨h3 | h3 | h3, hB⟩
      · exact (h0 h3).elim
      · exact (h1 h3).elim
      · exact ⟨h3, by_contra fun hnB => h1 (hB.2 hnB)⟩
    · rintro ⟨h3, hB⟩
      exact ⟨Or.inr (Or.inr h3), fun h => (h1 h).elim, fun hnB => (hnB hB).elim⟩
  have hover : ∀ X : ℝ, X = 0 ∨ X = 1 →
      ((A ↔ (X = 1 ↔ ¬ B)) ↔ 0 < η * (1 - deriv profileOne X)) := by
    rintro X (rfl | rfl)
    · rw [deriv_profileOne_zero, e01, sub_zero, mul_one]
      exact hη1
    · rw [deriv_profileOne_one, e11]
      exact hη2
  have hopp : (A ↔ ((0 : ℝ) = 1 ↔ ¬ B)) ↔ ¬ (A ↔ ((1 : ℝ) = 1 ↔ ¬ B)) := by
    rw [e01, e11]
    by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
  obtain ⟨ε, a, b, a', b', p, q, h⟩ := hf.exists_addsBigon_graft isProfile_profileTwo
    isProfile_profileOne (mA := fun _ => A) (mB := fun _ => B) (mA' := fun _ => A)
    (mB' := fun X => X = 1 ↔ ¬ B) (Xp := 0) (Xq := 1) hη isDiscFor_left_profileTwo
    isDiscFor_left_profileOne (fun _ hX => profileOne_eq_profileTwo hX)
    (fun _ _ _ => Iff.rfl) hmB profileTwo_ne_of_mem_left
    (fun _ hX => profileOne_eq_self_iff_left hX) zero_mem_left one_mem_left (by norm_num)
    hover hopp
  exact Or.inr ⟨ε, i, j, a, b, a', b', p, q, h⟩

/-- The third second move of the flip: the bigon is added again, with the opposite corner marked
at its left vertex, which is the vertex of the frame. -/
theorem isSignedMove2_add (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {A B : Prop} {η : ℝ}
    (hη : η * η = 1) (hη1 : (A ↔ B) ↔ 0 < η) (hη2 : (A ↔ ¬ B) ↔ 0 < η * (1 - 2)) :
    (hf.graft isProfile_profileTwo (fun _ => A) (fun _ => B)).IsSignedMove2
      (hf.graft isProfile_profileOne (fun X => X = 0 ↔ ¬ A) (fun X => X = 3 ↔ B)) := by
  have a00 : ((0 : ℝ) = 0 ↔ ¬ A) ↔ ¬ A := by norm_num
  have a10 : ((1 : ℝ) = 0 ↔ ¬ A) ↔ A := by norm_num
  have a30 : ((3 : ℝ) = 0 ↔ ¬ A) ↔ A := by norm_num
  have b03 : ((0 : ℝ) = 3 ↔ B) ↔ ¬ B := by norm_num
  have b13 : ((1 : ℝ) = 3 ↔ B) ↔ ¬ B := by norm_num
  have hmA : ∀ X : ℝ, X ∉ Ioo (-2 : ℝ) 2 → profileTwo X = X → ((X = 0 ↔ ¬ A) ↔ A) :=
    fun X _ hX => by
      rw [(profileTwo_eq_self_iff X).1 hX]
      exact a30
  have hmB : ∀ T : ℝ, T ∉ Ioo (3 / 4 - √(41 / 16 : ℝ)) (3 / 4 + √(41 / 16)) →
      ((profileOne T = T ∧ (T = 3 ↔ B)) ↔ (profileTwo T = T ∧ B)) := fun T hT => by
    obtain ⟨h0, h1⟩ := ne_of_notMem_left hT
    rw [profileOne_eq_self_iff, profileTwo_eq_self_iff]
    constructor
    · rintro ⟨h3 | h3 | h3, hB⟩
      · exact (h0 h3).elim
      · exact (h1 h3).elim
      · exact ⟨h3, hB.1 h3⟩
    · rintro ⟨h3, hB⟩
      exact ⟨Or.inr (Or.inr h3), fun _ => hB, fun _ => h3⟩
  have hover : ∀ X : ℝ, X = 0 ∨ X = 1 →
      (((X = 0 ↔ ¬ A) ↔ (X = 3 ↔ B)) ↔ 0 < η * (1 - deriv profileOne X)) := by
    rintro X (rfl | rfl)
    · rw [deriv_profileOne_zero, a00, b03, sub_zero, mul_one, not_iff_not]
      exact hη1
    · rw [deriv_profileOne_one, a10, b13]
      exact hη2
  have hopp : (((0 : ℝ) = 0 ↔ ¬ A) ↔ ((0 : ℝ) = 3 ↔ B)) ↔
      ¬ (((1 : ℝ) = 0 ↔ ¬ A) ↔ ((1 : ℝ) = 3 ↔ B)) := by
    rw [a00, b03, a10, b13]
    by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
  obtain ⟨ε, a, b, a', b', p, q, h⟩ := hf.exists_addsBigon_graft isProfile_profileTwo
    isProfile_profileOne (mA := fun _ => A) (mB := fun _ => B) (mA' := fun X => X = 0 ↔ ¬ A)
    (mB' := fun X => X = 3 ↔ B) (Xp := 0) (Xq := 1) hη isDiscFor_left_profileTwo
    isDiscFor_left_profileOne (fun _ hX => profileOne_eq_profileTwo hX) hmA hmB
    profileTwo_ne_of_mem_left (fun _ hX => profileOne_eq_self_iff_left hX) zero_mem_left
    one_mem_left (by norm_num) hover hopp
  exact Or.inl ⟨ε, i, j, a, b, a', b', p, q, h⟩

/-- The fourth second move of the flip: the first branch is pulled back. -/
theorem isSignedMove2_pull (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {A B : Prop} {η : ℝ}
    (hη : η * η = 1) (hη1 : (A ↔ B) ↔ 0 < η) (hη2 : (A ↔ ¬ B) ↔ 0 < η * (1 - 2)) :
    (hf.graft isProfile_profileOne (fun X => X = 0 ↔ ¬ A) (fun X => X = 3 ↔ B)).IsSignedMove2
      (hf.graft isProfile_zero (fun _ => ¬ A) (fun _ => ¬ B)) := by
  have a00 : ((0 : ℝ) = 0 ↔ ¬ A) ↔ ¬ A := by norm_num
  have a10 : ((1 : ℝ) = 0 ↔ ¬ A) ↔ A := by norm_num
  have a30 : ((3 : ℝ) = 0 ↔ ¬ A) ↔ A := by norm_num
  have b13 : ((1 : ℝ) = 3 ↔ B) ↔ ¬ B := by norm_num
  have b33 : ((3 : ℝ) = 3 ↔ B) ↔ B := by norm_num
  have hmA : ∀ X : ℝ, X ∉ Ioo (1 / 2 : ℝ) (9 / 2) → (0 : ℝ) = X → ((X = 0 ↔ ¬ A) ↔ ¬ A) :=
    fun X _ hX => by
      rw [← hX]
      exact a00
  have hmB : ∀ T : ℝ, T ∉ Ioo (2 - √(23 / 8 : ℝ)) (2 + √(23 / 8)) →
      ((profileOne T = T ∧ (T = 3 ↔ B)) ↔ ((0 : ℝ) = T ∧ ¬ B)) := fun T hT => by
    obtain ⟨h1, h3⟩ := ne_of_notMem_right hT
    rw [profileOne_eq_self_iff]
    constructor
    · rintro ⟨h0 | h0 | h0, hB⟩
      · exact ⟨h0.symm, fun hB' => h3 (hB.2 hB')⟩
      · exact (h1 h0).elim
      · exact (h3 h0).elim
    · rintro ⟨h0, hnB⟩
      exact ⟨Or.inl h0.symm, fun h => (h3 h).elim, fun hB' => (hnB hB').elim⟩
  have hover : ∀ X : ℝ, X = 1 ∨ X = 3 →
      (((X = 0 ↔ ¬ A) ↔ (X = 3 ↔ B)) ↔ 0 < η * (1 - deriv profileOne X)) := by
    rintro X (rfl | rfl)
    · rw [deriv_profileOne_one, a10, b13]
      exact hη2
    · rw [deriv_profileOne_three, a30, b33, sub_zero, mul_one]
      exact hη1
  have hopp : (((1 : ℝ) = 0 ↔ ¬ A) ↔ ((1 : ℝ) = 3 ↔ B)) ↔
      ¬ (((3 : ℝ) = 0 ↔ ¬ A) ↔ ((3 : ℝ) = 3 ↔ B)) := by
    rw [a10, b13, a30, b33]
    by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
  obtain ⟨ε, a, b, a', b', p, q, h⟩ := hf.exists_addsBigon_graft isProfile_zero
    isProfile_profileOne (mA := fun _ => ¬ A) (mB := fun _ => ¬ B)
    (mA' := fun X => X = 0 ↔ ¬ A) (mB' := fun X => X = 3 ↔ B) (Xp := 1) (Xq := 3) hη
    isDiscFor_right_zero isDiscFor_right_profileOne
    (fun _ hX => profileOne_eq_zero_of_notMem hX) hmA hmB zero_ne_of_mem_right
    (fun _ hX => profileOne_eq_self_iff_right hX) one_mem_right three_mem_right (by norm_num)
    hover hopp
  exact Or.inr ⟨ε, i, j, a, b, a', b', p, q, h⟩

/-- **The four second moves of the flip.**  In a vertex frame, the diagram with the corner
given by `A` and `B` marked at the vertex is transformed by four second moves into the diagram
with the opposite corner marked. -/
theorem moveChain_graft_zero (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (A B : Prop) :
    (hf.graft isProfile_zero (fun _ => A) (fun _ => B)).MoveChain
      (hf.graft isProfile_zero (fun _ => ¬ A) (fun _ => ¬ B)) := by
  -- the orientation of the disc charts
  obtain ⟨η, hη, hη1, hη2⟩ :
      ∃ η : ℝ, η * η = 1 ∧ ((A ↔ B) ↔ 0 < η) ∧ ((A ↔ ¬ B) ↔ 0 < η * (1 - 2)) := by
    by_cases hAB : (A ↔ B)
    · have h1 : ¬ (A ↔ ¬ B) := by
        by_cases hA : A <;> by_cases hB : B <;> simp_all
      exact ⟨1, by norm_num, by simp [hAB], by simp only [h1, false_iff]; norm_num⟩
    · have h1 : (A ↔ ¬ B) := by
        by_cases hA : A <;> by_cases hB : B <;> simp_all
      exact ⟨-1, by norm_num, by simp only [hAB, false_iff]; norm_num,
        by simp only [h1, true_iff]; norm_num⟩
  exact ((((MoveChain.refl _).move2 (hf.isSignedMove2_push hη hη1 hη2)).move2
    (hf.isSignedMove2_remove hη hη1 hη2)).move2 (hf.isSignedMove2_add hη hη1 hη2)).move2
    (hf.isSignedMove2_pull hη hη1 hη2)

end IsVertexFrame

/-- **The flip of one marked corner.**  On a Hausdorff surface, a chain of second moves
transforms a marked diagram into the diagram with the same curves in which the marked corner at
one given vertex is replaced by the opposite corner, the other marked corners being kept. -/
theorem exists_moveChain_flip [IsManifold J ∞ F] [T2Space F] (D : MarkedDiagram J F n)
    {i j : Fin n} {s₀ t₀ : ℝ} (h : D i s₀ = D j t₀) (hne : ¬ SameParam i j s₀ t₀) :
    ∃ D' : MarkedDiagram J F n, D.MoveChain D' ∧ (∀ k u, D' k u = D k u) ∧
      (∀ k u, D k u = D i s₀ → (D'.IsAhead k u ↔ ¬ D.IsAhead k u)) ∧
      ∀ k u, D k u ≠ D i s₀ → (D'.IsAhead k u ↔ D.IsAhead k u) := by
  obtain ⟨e, ρ, hf⟩ := D.exists_isVertexFrame h hne
  refine ⟨hf.graft isProfile_zero (fun _ => ¬ D.IsAhead i s₀) (fun _ => ¬ D.IsAhead j t₀), ?_,
    fun k u => hf.graft_zero_apply _ _ k u, fun k u hk => hf.graft_zero_isAhead_of_eq hk,
    fun k u hk => hf.graft_zero_isAhead_of_ne hk⟩
  have h1 := hf.moveChain_graft_zero (D.IsAhead i s₀) (D.IsAhead j t₀)
  rwa [hf.graft_zero_eq] at h1

/-- Two marked diagrams with the same curves carry the same marks at the parameters which are
not parameters of a vertex. -/
theorem FlipEquivalent.exists_of_not_iff {D D' : MarkedDiagram J F n} (h : D.FlipEquivalent D')
    {i : Fin n} {s : ℝ} (hs : ¬ (D'.IsAhead i s ↔ D.IsAhead i s)) :
    ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t := by
  by_cases h1 : D.IsAhead i s
  · exact D.isAhead_crossing h1
  · have h2 : D'.IsAhead i s := by
      by_contra h2
      exact hs ⟨fun h3 => (h2 h3).elim, fun h3 => (h1 h3).elim⟩
    obtain ⟨j, t, hjt, hne⟩ := D'.isAhead_crossing h2
    exact ⟨j, t, by rw [← h.1 i s, ← h.1 j t]; exact hjt, hne⟩

/-- The flip lemma, by induction on a finite set of points of the surface which contains the
vertices at which the marked corners differ. -/
theorem FlipEquivalent.moveChain_of_finset [IsManifold J ∞ F] [T2Space F]
    {D' : MarkedDiagram J F n} (S : Finset F) :
    ∀ D : MarkedDiagram J F n, D.FlipEquivalent D' →
      (∀ i s, ¬ (D'.IsAhead i s ↔ D.IsAhead i s) → D i s ∈ S) → D.MoveChain D' := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro D h hS
    have h1 : D = D' := MarkedDiagram.ext (fun i t => (h.1 i t).symm) fun i t => by
      by_contra h2
      exact absurd (hS i t fun h3 => h2 h3.symm) (Finset.notMem_empty _)
    rw [h1]
    exact MoveChain.refl D'
  | insert x S hx ih =>
    intro D h hS
    by_cases hx' : ∃ i s, D i s = x ∧ ¬ (D'.IsAhead i s ↔ D.IsAhead i s)
    · obtain ⟨i, s, rfl, his⟩ := hx'
      obtain ⟨j, t, hjt, hne⟩ := h.exists_of_not_iff his
      obtain ⟨D₁, hchain, hcurve, hflip, hkeep⟩ := D.exists_moveChain_flip hjt hne
      -- the marks of the two diagrams differ at both parameters of the vertex
      have hboth : (D'.IsAhead i s ↔ ¬ D.IsAhead i s) ∧ (D'.IsAhead j t ↔ ¬ D.IsAhead j t) := by
        rcases h.2 i j s t hjt hne with h1 | h1
        · exact (his h1.1).elim
        · exact h1
      have hdiff : ∀ k u, D k u = D i s → (D'.IsAhead k u ↔ ¬ D.IsAhead k u) := by
        intro k u hku
        rcases D.no_triple hku hjt with h1 | h1 | h1
        · rw [D'.isAhead_iff_of_sameParam h1, D.isAhead_iff_of_sameParam h1]
          exact hboth.1
        · exact (hne h1).elim
        · rw [D'.isAhead_iff_of_sameParam h1, D.isAhead_iff_of_sameParam h1]
          exact hboth.2
      refine hchain.trans (ih D₁ ⟨fun k u => (h.1 k u).trans (hcurve k u).symm, ?_⟩ ?_)
      · intro k l u v hkl hne'
        rw [hcurve, hcurve] at hkl
        by_cases hk : D k u = D i s
        · have hl : D l v = D i s := hkl ▸ hk
          exact Or.inl ⟨(hdiff k u hk).trans (hflip k u hk).symm,
            (hdiff l v hl).trans (hflip l v hl).symm⟩
        · have hl : D l v ≠ D i s := fun h' => hk (hkl.trans h')
          rw [hkeep k u hk, hkeep l v hl]
          exact h.2 k l u v hkl hne'
      · intro k u hku
        by_cases hk : D k u = D i s
        · exact (hku ((hdiff k u hk).trans (hflip k u hk).symm)).elim
        · rw [hkeep k u hk] at hku
          rw [hcurve]
          exact (Finset.mem_insert.1 (hS k u hku)).resolve_left hk
    · exact ih D h fun i s his =>
        (Finset.mem_insert.1 (hS i s his)).resolve_left fun h' => hx' ⟨i, s, h', his⟩

/-- **The flip lemma.**  Two marked diagrams on a Hausdorff surface with the same curves, whose
marked corners at every vertex are the same or opposite, are related by a chain of second
moves. -/
theorem FlipEquivalent.moveChain [IsManifold J ∞ F] [T2Space F] {D D' : MarkedDiagram J F n}
    (h : D.FlipEquivalent D') : D.MoveChain D' := by
  have hfin : {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.Finite :=
    finite_doublePoints_of_contMDiff Real.two_pi_pos (fun i => (D.contMDiff i).of_le (by simp))
      D.periodic D.mfderiv_ne_zero' fun _ _ _ _ h hne => D.transversal h hne
  refine FlipEquivalent.moveChain_of_finset hfin.toFinset D h fun i s his => ?_
  obtain ⟨j, t, hjt, hne⟩ := h.exists_of_not_iff his
  exact hfin.mem_toFinset.2 ⟨i, j, s, t, rfl, hjt.symm, hne⟩

/-- The flip lemma for the equivalence generated by isotopies and moves: two marked diagrams on
a Hausdorff surface with the same curves, whose marked corners at every vertex are the same or
opposite, are related by moves, each component staying in place. -/
theorem FlipEquivalent.moveEquivalentVia [IsManifold J ∞ F] [T2Space F]
    {D D' : MarkedDiagram J F n} (h : D.FlipEquivalent D') :
    D.MoveEquivalentVia (Equiv.refl (Fin n)) D' :=
  h.moveChain.moveEquivalentVia

end MarkedDiagram

end Diagram
