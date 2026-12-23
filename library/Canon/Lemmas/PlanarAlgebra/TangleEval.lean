import Canon.PlanarAlgebra.Tangle
import Canon.Lemmas.PlanarAlgebra.SliceOperators

/-!
# The tensor evaluation of tangles

Fix a finite set `I` of colours and, for every label of a `k`-box, a matrix indexed by the
colourings of `k` points.  Colour the strings of a tangle in all possible ways, multiply the
entries of the matrices of the boxes, and sum: the result is a matrix between the colourings of
the bottom and of the top end points.  It is computed slice by slice on a list of slices, and
this file shows that it does not depend on the list chosen for a tangle, so that it is defined
on isotopy classes, and that it turns stacking into the product of matrices.
-/

namespace PlanarAlgebraB.Tensor

open WordCalc

universe u

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ → Type u}

/-- A valid list of slices is well formed once the shadings are forgotten. -/
theorem wf_of_valid {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    Wf a w b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    obtain ⟨i, (_ | _) | x⟩ := g
    · exact ⟨h.1, ih h.2⟩
    · exact ⟨h.1, ih h.2⟩
    · exact ⟨h.1.1, ih h.2⟩

/-- An isotopy move on a valid list of slices does not change its operator on the words on
the bottom end points. -/
theorem wordOp_eq_of_step (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {s : Bool}
    {a b : ℕ} {w w' : List (Slice L)} {p : Sigma L → Prop} (h : Step p w w')
    (hw : Valid s a w b) {x : W K I} (hx : x ∈ Deg K I b) : wordOp τ w x = wordOp τ w' x := by
  obtain ⟨u, v, l, l', rfl, rfl, ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ |
    ⟨i, k, y, -, rfl, rfl | rfl⟩⟩ := h
  · exact wordOp_snake_left_mid τ u v i (wf_of_valid hw) hx
  · exact wordOp_snake_right_mid τ u v i (wf_of_valid hw) hx
  · obtain ⟨i, (_ | _) | y⟩ := g <;>
      exact LinearMap.congr_fun (wordOp_exchange_mid τ u v _ t d) x
  · exact LinearMap.congr_fun (wordOp_rotation_mid τ u v i y) x
  · exact wordOp_rotation'_mid τ u v i y (wf_of_valid hw) hx

/-- The tensor evaluation of a tangle: the matrix, between the colourings of its bottom and of
its top end points, of the operator of any of its lists of slices. -/
noncomputable def eval (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {s : Bool} {a b : ℕ} :
    TangleB L s a b → Matrix (Fin a → I) (Fin b → I) K :=
  Quot.lift (fun w => toMat a b (wordOp τ w.1)) fun w _ h =>
    toMat_congr fun _ hx => wordOp_eq_of_step τ h w.2 hx

variable (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- The evaluation of the tangle of a list of slices is the matrix of its operator. -/
theorem eval_ofWord {s : Bool} {a b : ℕ} (w : List (Slice L)) (h : Valid s a w b) :
    eval τ (TangleB.ofWord w h) = toMat a b (wordOp τ w) :=
  rfl

/-- Stacking two tangles multiplies their evaluations. -/
theorem eval_comp {s : Bool} {a b c : ℕ} (T : TangleB L s a b) (T' : TangleB L s b c) :
    eval τ (T.comp T') = eval τ T * eval τ T' := by
  obtain ⟨w, hw⟩ := T
  obtain ⟨w', hw'⟩ := T'
  exact toMat_wordOp_append τ a w (wf_of_valid hw')

/-- The empty tangle evaluates to the identity matrix. -/
theorem eval_one {s : Bool} (k : ℕ) : eval τ (1 : TangleB L s k k) = 1 :=
  toMat_id k

/-- The evaluation is multiplicative on the monoid of tangles with `k` end points on both
edges. -/
theorem eval_mul {s : Bool} {k : ℕ} (T T' : TangleB L s k k) :
    eval τ (T * T') = eval τ T * eval τ T' :=
  eval_comp τ T T'

/-- The tensor evaluation, as a homomorphism from the monoid of tangles with `k` end points on
both edges to the matrices on the colourings of `k` points. -/
noncomputable def evalHom (s : Bool) (k : ℕ) :
    TangleB L s k k →* Matrix (Fin k → I) (Fin k → I) K where
  toFun := eval τ
  map_one' := eval_one τ k
  map_mul' := eval_mul τ

/-- A closed loop between the strings of an identity tangle evaluates to the number of colours
times the identity matrix. -/
theorem eval_loop_at {s : Bool} {m j : ℕ} (hj : j ≤ m)
    (h : Valid (L := L) s m [Slice.cap j, Slice.cup j] m) :
    eval τ (TangleB.ofWord [Slice.cap j, Slice.cup j] h) = (Fintype.card I : K) • 1 := by
  have e : toMat m m (wordOp τ [(j, Sum.inl true), (j, Sum.inl false)]) =
      toMat m m ((Fintype.card I : K) • (LinearMap.id : W K I →ₗ[K] W K I)) :=
    toMat_congr fun x hx => wordOp_loop τ j hj hx
  rw [toMat_smul, toMat_id] at e
  exact e

end PlanarAlgebraB.Tensor
