import Canon.QuantumGroup.ClusterRealisation.HalfTwist.Mutations
import Mathlib.Data.Fintype.EquivFin

/-!
# The permutation of the half twist

The triangles after the four flips agree along the glued sides as the initial ones do, and they
contain every vertex, so exactly one permutation of the vertices carries each initial triangle to
its image.

## Main results

* `exists_isHalfTwistPermutation`, `isHalfTwistPermutation_unique`: this permutation.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster

variable {n : ℕ}

/-- A flip keeps all vertices. -/
theorem range_subset_flip {I : Type*} (T₁ T₂ : TriangleVertex (n + 1) → I)
    (hd : ∀ q r : TriangleVertex (n + 1), q.z = 0 → r.z = 0 → r.x = q.y → T₁ q = T₂ r) :
    (∀ q, (∃ p, Flip.upper T₁ T₂ p = T₁ q) ∨ ∃ p, Flip.lower T₁ T₂ p = T₁ q) ∧
      ∀ q, (∃ p, Flip.upper T₁ T₂ p = T₂ q) ∨ ∃ p, Flip.lower T₁ T₂ p = T₂ q := by
  have main : ∀ q, (∃ p, Flip.upper T₁ T₂ p = T₁ q) ∨ ∃ p, Flip.lower T₁ T₂ p = T₁ q := by
    intro q
    have := q.sum_eq
    have := q.x_lt
    have := q.y_lt
    have := q.z_lt
    by_cases h : q.y ≤ q.x
    · refine Or.inl ⟨.of (q.z + q.y) (q.x - q.y) q.y (by omega), ?_⟩
      rw [Flip.upper, dif_pos (show q.y ≤ q.z + q.y by omega)]
      congr 1
      ext <;> simp only <;> omega
    · refine Or.inr ⟨.of q.x (q.y - q.x) (q.x + q.z) (by omega), ?_⟩
      rw [Flip.lower, dif_pos (show q.x ≤ q.x + q.z by omega)]
      congr 1
      ext <;> simp only <;> omega
  refine ⟨main, fun q => ?_⟩
  have := q.sum_eq
  have := q.x_lt
  have := q.y_lt
  have := q.z_lt
  rcases Nat.eq_zero_or_pos q.z with hz | hz
  · rw [← hd (.of q.y q.x 0 (by omega)) q rfl hz rfl]
    exact main _
  by_cases h : q.x ≤ q.y
  · refine Or.inl ⟨.of q.x (q.y - q.x) (q.x + q.z) (by omega), ?_⟩
    rw [Flip.upper, dif_neg (show ¬ q.x + q.z ≤ q.x by omega)]
    congr 1
    ext <;> simp only <;> omega
  · refine Or.inr ⟨.of (q.y + q.z) (q.x - q.y) q.y (by omega), ?_⟩
    rw [Flip.lower, dif_neg (show ¬ q.y + q.z ≤ q.y by omega)]
    congr 1
    ext <;> simp only <;> omega

/-- The triangle of the initial triangulation of a vertex. -/
def vertexTriangle : DiscVertex n ⊕ DiscVertex n → Fin 4
  | .inl a => if a.side then 1 else 0
  | .inr a => if a.side then 3 else 2

/-- The point of a vertex in its triangle. -/
def vertexPoint : DiscVertex n ⊕ DiscVertex n → TriangleVertex (n + 1)
  | .inl a => a.point
  | .inr a => a.point

/-- A vertex by the number of its triangle and its coordinates. -/
def vertexCode (a : TwiceVertex n) : ℕ × ℕ × ℕ × ℕ :=
  ((vertexTriangle a.val : ℕ), (vertexPoint a.val).x, (vertexPoint a.val).y, (vertexPoint a.val).z)

/-- The code determines the vertex. -/
theorem vertexCode_injective : Function.Injective (vertexCode (n := n)) := by
  rintro ⟨⟨s, p, hp⟩ | ⟨s, p, hp⟩, ha⟩ ⟨⟨s', p', hp'⟩ | ⟨s', p', hp'⟩, ha'⟩ h <;>
    cases s <;> cases s' <;>
    simp [vertexCode, vertexTriangle, vertexPoint, Prod.ext_iff, TwiceVertex.ext_iff,
      DiscVertex.ext_iff, TriangleVertex.ext_iff] at h ⊢ <;> omega

/-- The code of a vertex of an initial triangle. -/
theorem code_initial_zero (p : TriangleVertex (n + 1)) :
    vertexCode (initialTriangle n 0 p) =
      if 0 < p.y then (0, p.x, p.y, p.z) else (1, p.x, p.z, p.y) := by
  by_cases h : 0 < p.y <;>
    simp [vertexCode, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h]

/-- The code of a vertex of an initial triangle. -/
theorem code_initial_one (p : TriangleVertex (n + 1)) :
    vertexCode (initialTriangle n 1 p) =
      if 0 < p.y then (1, p.x, p.y, p.z) else (0, p.x, p.z, p.y) := by
  by_cases h : 0 < p.y <;>
    simp [vertexCode, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h]

/-- The code of a vertex of an initial triangle. -/
theorem code_initial_two (p : TriangleVertex (n + 1)) :
    vertexCode (initialTriangle n 2 p) =
      if p.x = 0 then (1, 0, p.z, p.y) else if 0 < p.y then (2, p.x, p.y, p.z)
      else (3, p.x, p.z, p.y) := by
  have := p.sum_eq
  have := p.z_lt
  by_cases h : 0 < p.y <;> by_cases hx : p.x = 0
  all_goals first
    | (exfalso; omega)
    | simp [vertexCode, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h, hx]

/-- The code of a vertex of an initial triangle. -/
theorem code_initial_three (p : TriangleVertex (n + 1)) :
    vertexCode (initialTriangle n 3 p) =
      if 0 < p.y then (3, p.x, p.y, p.z) else (2, p.x, p.z, p.y) := by
  have := p.sum_eq
  have := p.z_lt
  by_cases h : 0 < p.y
  · simp [vertexCode, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h]
  · simp [vertexCode, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h,
      show ¬ p.x = 0 by omega]

/-- The two triangles of the first flip agree along the diagonal. -/
theorem firstPair_agree (q r : TriangleVertex (n + 1)) (hq : q.z = 0) (hr : r.z = 0)
    (h : r.x = q.y) : (firstPair n).1 q = (firstPair n).2 r := by
  have := q.sum_eq; have := r.sum_eq; have := q.x_lt; have := q.y_lt
  refine vertexCode_injective ?_
  simp only [firstPair, TriangleVertex.fromBCA,
    code_initial_one, code_initial_two]
  simp (disch := omega) only [if_pos]
  simp [Prod.ext_iff]; omega

/-- The two triangles of the second flip agree along the diagonal. -/
theorem secondPair_agree (q r : TriangleVertex (n + 1)) (hq : q.z = 0) (hr : r.z = 0)
    (h : r.x = q.y) : (secondPair n).1 q = (secondPair n).2 r := by
  have := q.sum_eq; have := r.sum_eq; have := q.x_lt; have := q.y_lt
  refine vertexCode_injective ?_
  simp only [secondPair, firstPair, Flip.upper, TriangleVertex.fromBCA, TriangleVertex.fromCAB,
    apply_dite vertexCode,
    code_initial_zero, code_initial_one, code_initial_two]
  simp (disch := omega) only [dif_pos, if_pos, if_neg]
  simp [Prod.ext_iff]; omega

/-- The two triangles of the third flip agree along the diagonal. -/
theorem thirdPair_agree (q r : TriangleVertex (n + 1)) (hq : q.z = 0) (hr : r.z = 0)
    (h : r.x = q.y) : (thirdPair n).1 q = (thirdPair n).2 r := by
  have := q.sum_eq; have := r.sum_eq; have := q.x_lt; have := q.y_lt
  refine vertexCode_injective ?_
  simp only [thirdPair, firstPair, Flip.lower, TriangleVertex.fromBCA, TriangleVertex.fromCAB,
    apply_dite vertexCode,
    code_initial_one, code_initial_two, code_initial_three]
  simp (disch := omega) only [dif_neg, if_pos, if_neg]
  simp [Prod.ext_iff]; omega

/-- The two triangles of the fourth flip agree along the diagonal. -/
theorem fourthPair_agree (q r : TriangleVertex (n + 1)) (hq : q.z = 0) (hr : r.z = 0)
    (h : r.x = q.y) : (fourthPair n).1 q = (fourthPair n).2 r := by
  have := q.sum_eq; have := r.sum_eq; have := q.x_lt; have := q.y_lt
  refine vertexCode_injective ?_
  simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
    TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode,
    code_initial_zero, code_initial_one, code_initial_two, code_initial_three]
  simp (disch := omega) only [dif_neg, if_pos, if_neg]
  (repeat' split) <;> simp [Prod.ext_iff] <;> omega

/-- A gluing of the images of the two triangles of the left disc. -/
theorem twistedTriangle_glue_left (s : Bool) (p r : TriangleVertex (n + 1)) (hp : p.y = 0)
    (hr : r.z = 0) (h : r.y = p.z) :
    twistedTriangle n (if s then 1 else 0) p = twistedTriangle n (if s then 0 else 1) r := by
  have := p.sum_eq; have := r.sum_eq; have := p.x_lt; have := p.z_lt
  refine vertexCode_injective ?_
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true, twistedTriangle, Matrix.cons_val,
    fourthPair, secondPair, thirdPair, firstPair, Flip.upper,
    Flip.lower, TriangleVertex.fromBCA, TriangleVertex.fromCAB,
    apply_dite vertexCode,
    code_initial_zero, code_initial_one, code_initial_two, code_initial_three] <;>
    simp (disch := omega) only [dif_pos, dif_neg, if_pos, if_neg] <;>
    (repeat' split) <;> simp [Prod.ext_iff] <;> omega

/-- A gluing of the images of the two triangles of the right disc. -/
theorem twistedTriangle_glue_right (s : Bool) (p r : TriangleVertex (n + 1)) (hp : p.y = 0)
    (hr : r.z = 0) (h : r.y = p.z) :
    twistedTriangle n (if s then 3 else 2) p = twistedTriangle n (if s then 2 else 3) r := by
  have := p.sum_eq; have := r.sum_eq; have := p.x_lt; have := p.z_lt
  refine vertexCode_injective ?_
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true, twistedTriangle, Matrix.cons_val,
    fourthPair, secondPair, thirdPair, firstPair, Flip.upper,
    Flip.lower, TriangleVertex.fromBCA, TriangleVertex.fromCAB,
    apply_dite vertexCode,
    code_initial_zero, code_initial_one, code_initial_two, code_initial_three] <;>
    simp (disch := omega) only [dif_pos, dif_neg, if_pos, if_neg] <;>
    (repeat' split) <;> simp [Prod.ext_iff] <;> omega

/-- The gluing of the image triangles of the two sides of the common arc. -/
theorem twistedTriangle_glue_arc (p r : TriangleVertex (n + 1)) (hp : p.x = 0) (hr : r.x = 0)
    (h : r.y = p.z) : twistedTriangle n 2 p = twistedTriangle n 1 r := by
  have := p.sum_eq; have := r.sum_eq; have := p.y_lt; have := p.z_lt
  refine vertexCode_injective ?_
  simp only [twistedTriangle, Matrix.cons_val, fourthPair, secondPair, thirdPair, firstPair,
    Flip.upper,
    Flip.lower, TriangleVertex.fromBCA, TriangleVertex.fromCAB,
    apply_dite vertexCode,
    code_initial_zero, code_initial_one, code_initial_two, code_initial_three]
  simp (disch := omega) only [dif_pos, dif_neg, if_pos, if_neg]
  (repeat' split) <;> simp [Prod.ext_iff] <;> omega

/-- A vertex is the vertex of its triangle at its point. -/
theorem initialTriangle_vertex (a : TwiceVertex n) :
    initialTriangle n (vertexTriangle a.val) (vertexPoint a.val) = a := by
  obtain ⟨⟨s, p, hp⟩ | ⟨s, p, hp⟩, ha⟩ := a <;> refine vertexCode_injective ?_ <;> cases s <;>
    simp [vertexTriangle, vertexPoint, code_initial_zero, code_initial_one, code_initial_two,
      code_initial_three, hp] <;> simp [vertexCode, vertexTriangle, vertexPoint]
  intro hx
  exact (ha ⟨rfl, hx⟩).elim

/-- The vertex of the image triangle at the point of a vertex. -/
def halfTwistMap (a : TwiceVertex n) : TwiceVertex n :=
  twistedTriangle n (vertexTriangle a.val) (vertexPoint a.val)

/-- The map carries each initial triangle to its image. -/
theorem halfTwistMap_initialTriangle (t : Fin 4) (p : TriangleVertex (n + 1)) :
    halfTwistMap (initialTriangle n t p) = twistedTriangle n t p := by
  have := p.sum_eq; have := p.x_lt; have := p.z_lt
  fin_cases t
  · by_cases h : 0 < p.y
    · simp [halfTwistMap, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h]
    · simp [halfTwistMap, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h]
      exact (twistedTriangle_glue_left false p _ (by omega) (by simp; omega) rfl).symm
  · by_cases h : 0 < p.y
    · simp [halfTwistMap, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h]
    · simp [halfTwistMap, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h]
      exact (twistedTriangle_glue_left true p _ (by omega) (by simp; omega) rfl).symm
  · by_cases hx : p.x = 0
    · have h : 0 < p.y := by omega
      simp [halfTwistMap, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h, hx]
      exact (twistedTriangle_glue_arc p _ hx rfl rfl).symm
    by_cases h : 0 < p.y
    · simp [halfTwistMap, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h, hx]
    · simp [halfTwistMap, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h, hx]
      exact (twistedTriangle_glue_right false p _ (by omega) (by simp; omega) rfl).symm
  · by_cases h : 0 < p.y
    · simp [halfTwistMap, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h]
    · simp [halfTwistMap, vertexTriangle, vertexPoint, initialTriangle, amalgMap, discLabel, h,
        show ¬ p.x = 0 by omega]
      exact (twistedTriangle_glue_right true p _ (by omega) (by simp; omega) rfl).symm

/-- Every vertex lies in an image triangle. -/
theorem exists_twistedTriangle_eq (a : TwiceVertex n) : ∃ t p, twistedTriangle n t p = a := by
  have hu2 : ∀ p, ∃ t p', twistedTriangle n t p' =
      Flip.upper (secondPair n).1 (secondPair n).2 p :=
    fun p => ⟨0, p.fromBCA, rfl⟩
  have hu3 : ∀ p, ∃ t p', twistedTriangle n t p' =
      Flip.upper (thirdPair n).1 (thirdPair n).2 p :=
    fun p => ⟨3, p.fromBCA, rfl⟩
  have hu4 : ∀ p, ∃ t p', twistedTriangle n t p' =
      Flip.upper (fourthPair n).1 (fourthPair n).2 p :=
    fun p => ⟨1, p.fromCAB, rfl⟩
  have hl4 : ∀ p, ∃ t p', twistedTriangle n t p' =
      Flip.lower (fourthPair n).1 (fourthPair n).2 p :=
    fun p => ⟨2, p.fromCAB, rfl⟩
  obtain ⟨h41, h42⟩ := range_subset_flip _ _ (fourthPair_agree (n := n))
  have f41 : ∀ q, ∃ t p', twistedTriangle n t p' = (fourthPair n).1 q := fun q => by
    rcases h41 q with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rw [← hp]
    exacts [hu4 p, hl4 p]
  have f42 : ∀ q, ∃ t p', twistedTriangle n t p' = (fourthPair n).2 q := fun q => by
    rcases h42 q with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rw [← hp]
    exacts [hu4 p, hl4 p]
  obtain ⟨h21, h22⟩ := range_subset_flip _ _ (secondPair_agree (n := n))
  have f21 : ∀ q, ∃ t p', twistedTriangle n t p' = (secondPair n).1 q := fun q => by
    rcases h21 q with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rw [← hp]
    exacts [hu2 p, f41 p]
  have f22 : ∀ q, ∃ t p', twistedTriangle n t p' = (secondPair n).2 q := fun q => by
    rcases h22 q with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rw [← hp]
    exacts [hu2 p, f41 p]
  obtain ⟨h31, h32⟩ := range_subset_flip _ _ (thirdPair_agree (n := n))
  have f31 : ∀ q, ∃ t p', twistedTriangle n t p' = (thirdPair n).1 q := fun q => by
    rcases h31 q with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rw [← hp]
    exacts [hu3 p, f42 p]
  have f32 : ∀ q, ∃ t p', twistedTriangle n t p' = (thirdPair n).2 q := fun q => by
    rcases h32 q with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rw [← hp]
    exacts [hu3 p, f42 p]
  obtain ⟨h11, h12⟩ := range_subset_flip _ _ (firstPair_agree (n := n))
  have g0 : ∀ q, ∃ t p', twistedTriangle n t p' = initialTriangle n 0 q := fun q => f21 q.fromBCA
  have g3 : ∀ q, ∃ t p', twistedTriangle n t p' = initialTriangle n 3 q := fun q => f31 q.fromBCA
  have g1 : ∀ q, ∃ t p', twistedTriangle n t p' = initialTriangle n 1 q := fun q => by
    rcases h11 q.fromCAB with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
      rw [show initialTriangle n 1 q = (firstPair n).1 q.fromCAB from rfl, ← hp]
    exacts [f22 p, f32 p]
  have g2 : ∀ q, ∃ t p', twistedTriangle n t p' = initialTriangle n 2 q := fun q => by
    rcases h12 q.fromCAB with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
      rw [show initialTriangle n 2 q = (firstPair n).2 q.fromCAB from rfl, ← hp]
    exacts [f22 p, f32 p]
  have key : ∀ t q, ∃ t' p', twistedTriangle n t' p' = initialTriangle n t q := by
    intro t q
    fin_cases t
    exacts [g0 q, g1 q, g2 q, g3 q]
  rw [← initialTriangle_vertex a]
  exact key _ _

/-- **The permutation of the half twist exists.** -/
theorem exists_isHalfTwistPermutation (n : ℕ) :
    ∃ σ : Equiv.Perm (TwiceVertex n), IsHalfTwistPermutation n σ := by
  have hs : Function.Surjective (halfTwistMap (n := n)) := fun a => by
    obtain ⟨t, p, rfl⟩ := exists_twistedTriangle_eq a
    exact ⟨_, halfTwistMap_initialTriangle t p⟩
  exact ⟨Equiv.ofBijective _ (Finite.surjective_iff_bijective.1 hs),
    fun t p => halfTwistMap_initialTriangle t p⟩

/-- Only one permutation is that of the half twist. -/
theorem isHalfTwistPermutation_unique {σ τ : Equiv.Perm (TwiceVertex n)}
    (hσ : IsHalfTwistPermutation n σ) (hτ : IsHalfTwistPermutation n τ) : σ = τ := by
  ext1 a
  rw [← initialTriangle_vertex a, hσ, hτ]

end QuantumGroup.ClusterRealisation
