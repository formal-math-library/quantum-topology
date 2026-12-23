import Canon.Lemmas.Riemannian.Surgery.Harnack.Reaction
import Canon.Published3.Riemannian.CurvatureOperator

/-!
# Curvature operators in the proof of the Harnack inequality

The proof of the Harnack inequality writes a four-tensor as a function of four indices. The official
notions take a family of four indices. With this change of form the quadratic form, the symmetries
and the non-negative operators agree. The product `TensorCalc.wedge` of two bilinear forms is not
symmetric in them; the official Kulkarni–Nomizu product is the sum of the products in the two
orders, so it is twice the product of a form with itself.

## Main results

* `Published3.Links.CurvatureOperator.quadForm_eq`
* `Published3.Links.CurvatureOperator.isOperator_iff`
* `Published3.Links.CurvatureOperator.isNonnegOperator_iff`
* `Published3.Links.CurvatureOperator.kulkarniNomizu_eq`, `kulkarniNomizu_self`
* `Published3.Links.CurvatureOperator.exists_wedge_ne_kulkarniNomizu`
-/

namespace Published3.Links.CurvatureOperator

open Published3.Riemannian

variable {κ : Type*}

/-- A function of four indices as a function of families of four indices. -/
def ofFour {A : Type*} (T : κ → κ → κ → κ → A) (I : Fin 4 → κ) : A := T (I 0) (I 1) (I 2) (I 3)

/-- The quadratic forms agree. -/
theorem quadForm_eq [Fintype κ] (T : κ → κ → κ → κ → ℝ) (U : κ → κ → ℝ) :
    TensorCalc.quadForm T U = curvatureQuadraticForm (ofFour T) (Matrix.of U) :=
  rfl

/-- The symmetries of a curvature operator agree. -/
theorem isOperator_iff {A : Type*} [AddGroup A] (T : κ → κ → κ → κ → A) :
    TensorCalc.IsOperator T ↔ IsCurvatureOperator (ofFour T) := by
  refine ⟨fun h => ⟨fun i j k l => h.antisymm j i k l, fun i j k l => h.pair k l i j⟩, fun h => ?_⟩
  have h1 : ∀ i j k l, T i j k l = -T j i k l := fun i j k l => h.antisymm j i k l
  have h2 : ∀ i j k l, T i j k l = T k l i j := fun i j k l => h.pair_symm k l i j
  exact ⟨h1, fun i j k l => by rw [h2, h1, h2 l k i j], h2⟩

/-- Non-negative curvature operators agree. -/
theorem isNonnegOperator_iff [Fintype κ] (T : κ → κ → κ → κ → ℝ) :
    TensorCalc.IsNonnegOperator T ↔ IsNonnegCurvatureOperator (ofFour T) := by
  constructor
  · exact fun h => ⟨(isOperator_iff T).1 h.toIsOperator, fun φ hφ =>
      h.nonneg φ fun b c => congrFun (congrFun hφ c) b⟩
  · exact fun h => ⟨(isOperator_iff T).2 h.toIsCurvatureOperator, fun U hU =>
      h.nonneg (Matrix.of U) (Matrix.ext fun i j => hU j i)⟩

/-- The official Kulkarni–Nomizu product is the sum of the proof's products in both orders. -/
theorem kulkarniNomizu_eq {A : Type*} [CommRing A] (h k : κ → κ → A) (I : Fin 4 → κ) :
    kulkarniNomizu (Matrix.of h) (Matrix.of k) I =
      ofFour (TensorCalc.wedge h k) I + ofFour (TensorCalc.wedge k h) I := by
  simp only [kulkarniNomizu, ofFour, TensorCalc.wedge, Matrix.of_apply]
  ring

/-- The official product of a form with itself is twice the proof's. -/
theorem kulkarniNomizu_self {A : Type*} [CommRing A] (k : κ → κ → A) (I : Fin 4 → κ) :
    kulkarniNomizu (Matrix.of k) (Matrix.of k) I = 2 * ofFour (TensorCalc.wedge k k) I := by
  rw [kulkarniNomizu_eq, two_mul]

/-- **The two products differ.** For the standard metric of the plane the official product is `2`
where the proof's is `1`. -/
theorem exists_wedge_ne_kulkarniNomizu : ∃ (k : Fin 2 → Fin 2 → ℝ) (I : Fin 4 → Fin 2),
    ofFour (TensorCalc.wedge k k) I = 1 ∧ kulkarniNomizu (Matrix.of k) (Matrix.of k) I = 2 := by
  refine ⟨fun i j => if i = j then 1 else 0, ![0, 1, 1, 0], ?_, ?_⟩
  · simp [ofFour, TensorCalc.wedge]
  · rw [kulkarniNomizu_self]
    simp [ofFour, TensorCalc.wedge]

end Published3.Links.CurvatureOperator
