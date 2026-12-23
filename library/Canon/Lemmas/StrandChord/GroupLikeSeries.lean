/-
Series of chord diagrams on strands whose coproduct is their tensor square.
-/
import Canon.StrandChord.Completion
import Canon.Lemmas.StrandChord.CabledComul
import Canon.Lemmas.StrandChord.ClosuresComul
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.KashiwaraVergne.Friedrichs

/-!
# Series with coproduct equal to their square

The series `X` of chord diagrams on strands with `δ X = X ⊗ X` are closed under products,
inverses, cabling and gluing; the exponentials of multiples of one chord are among them; and
their closures to circles again have this property.

## Main results

* `StrandChord.CompletedChordAlgebra.IsComulSquare.mul`, `.of_mul_eq_one`, `.pull`, `.glue`.
* `StrandChord.CompletedChordAlgebra.isComulSquare_exp`: exponentials of primitive series.
* `StrandChord.CompletedChordAlgebra.isComulSquare_rMatrix`, `isComulSquare_rMatrix_inv`.
* `StrandChord.CompletedChordAlgebra.IsComulSquare.comul_closures`: the closure to circles.
-/

open scoped TensorProduct
open Finset

namespace StrandChord

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The coproduct of a series is its tensor square, degree by degree. -/
def IsComulSquare (X : CompletedChordAlgebra R ι) : Prop :=
  ∀ d, ChordAlgebra.comul R ι (GradedCompletion.component (ChordAlgebra.degreePart R ι) d X) =
    ∑ p ∈ antidiagonal d, GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 X ⊗ₜ[R]
      GradedCompletion.component (ChordAlgebra.degreePart R ι) p.2 X

/-- The coproduct as a map of algebras. -/
noncomputable def comulHom : ChordAlgebra R ι →ₐ[R] ChordAlgebra R ι ⊗[R] ChordAlgebra R ι :=
  AlgHom.ofLinearMap (ChordAlgebra.comul R ι) (ChordAlgebra.comul_one R ι)
    (ChordAlgebra.comul_mul R)

variable (ι) in
/-- The coproduct of a series, term by term, among series in the tensor square. -/
noncomputable def comulSeries : CompletedChordAlgebra R ι →ₐ[R] GradedCompletion
    (fun _ : ℕ => (⊤ : Submodule R (ChordAlgebra R ι ⊗[R] ChordAlgebra R ι))) :=
  GradedCompletion.map (comulHom R) fun _ _ _ => Submodule.mem_top

variable (ι) in
/-- The series `X ⊗ 1`, term by term. -/
noncomputable def leftSeries : CompletedChordAlgebra R ι →ₐ[R] GradedCompletion
    (fun _ : ℕ => (⊤ : Submodule R (ChordAlgebra R ι ⊗[R] ChordAlgebra R ι))) :=
  GradedCompletion.map Algebra.TensorProduct.includeLeft fun _ _ _ => Submodule.mem_top

variable (ι) in
/-- The series `1 ⊗ X`, term by term. -/
noncomputable def rightSeries : CompletedChordAlgebra R ι →ₐ[R] GradedCompletion
    (fun _ : ℕ => (⊤ : Submodule R (ChordAlgebra R ι ⊗[R] ChordAlgebra R ι))) :=
  GradedCompletion.map Algebra.TensorProduct.includeRight fun _ _ _ => Submodule.mem_top

/-- The series `X ⊗ 1` and `1 ⊗ Y` commute. -/
theorem commute_leftSeries_rightSeries (X Y : CompletedChordAlgebra R ι) :
    Commute (leftSeries R ι X) (rightSeries R ι Y) := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun p _ => ?_
  simp only [leftSeries, rightSeries, GradedCompletion.component_map, Prod.fst_swap, Prod.snd_swap,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- A series is the square of itself under the coproduct exactly when `δ X = (X ⊗ 1) (1 ⊗ X)`. -/
theorem isComulSquare_iff {X : CompletedChordAlgebra R ι} :
    IsComulSquare R X ↔ comulSeries R ι X = leftSeries R ι X * rightSeries R ι X := by
  have key : ∀ d, GradedCompletion.component _ d (leftSeries R ι X * rightSeries R ι X) =
      ∑ p ∈ antidiagonal d, GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 X ⊗ₜ[R]
        GradedCompletion.component (ChordAlgebra.degreePart R ι) p.2 X := fun d => by
    rw [GradedCompletion.component_mul]
    refine sum_congr rfl fun p _ => ?_
    simp only [leftSeries, rightSeries, GradedCompletion.component_map,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  constructor
  · intro h
    refine GradedCompletion.ext fun d => ?_
    rw [comulSeries, GradedCompletion.component_map, key]
    exact h d
  · intro h d
    rw [← key, ← h, comulSeries, GradedCompletion.component_map]
    rfl

variable {R} {X Y : CompletedChordAlgebra R ι}

variable (R ι) in
/-- The unit has this property. -/
theorem isComulSquare_one : IsComulSquare R (1 : CompletedChordAlgebra R ι) := by
  rw [isComulSquare_iff, map_one, map_one, map_one, one_mul]

/-- A product of two series with this property has it. -/
theorem IsComulSquare.mul (hX : IsComulSquare R X) (hY : IsComulSquare R Y) :
    IsComulSquare R (X * Y) := by
  rw [isComulSquare_iff] at hX hY ⊢
  rw [map_mul, hX, hY, map_mul, map_mul, mul_assoc, mul_assoc,
    ← mul_assoc (rightSeries R ι X), ← (commute_leftSeries_rightSeries R Y X).eq, mul_assoc]

/-- A product of a list of series with this property has it. -/
theorem IsComulSquare.list_prod {l : List (CompletedChordAlgebra R ι)}
    (h : ∀ Z ∈ l, IsComulSquare R Z) : IsComulSquare R l.prod := by
  induction l with
  | nil => exact isComulSquare_one R ι
  | cons Z l ih =>
    rw [List.prod_cons]
    exact (h Z List.mem_cons_self).mul (ih fun W hW => h W (List.mem_cons_of_mem _ hW))

/-- An inverse of a series with this property has it. -/
theorem IsComulSquare.of_mul_eq_one (hX : IsComulSquare R X) (h : X * Y = 1) (h' : Y * X = 1) :
    IsComulSquare R Y := by
  rw [isComulSquare_iff] at hX ⊢
  have h1 : comulSeries R ι Y * (leftSeries R ι X * rightSeries R ι X) = 1 := by
    rw [← hX, ← map_mul, h', map_one]
  have h2 : (leftSeries R ι X * rightSeries R ι X) *
      (leftSeries R ι Y * rightSeries R ι Y) = 1 := by
    rw [mul_assoc, ← mul_assoc (rightSeries R ι X), ← (commute_leftSeries_rightSeries R Y X).eq,
      mul_assoc, ← map_mul (rightSeries R ι), h, map_one, mul_one, ← map_mul, h, map_one]
  exact left_inv_eq_right_inv h1 h2

/-- A cabled series with this property has it. -/
theorem IsComulSquare.pull [Fintype κ] (hX : IsComulSquare R X) (f : κ → Option ι) :
    IsComulSquare R (CompletedChordAlgebra.pull R f X) := by
  intro d
  simp only [CompletedChordAlgebra.pull, GradedCompletion.component_map]
  rw [ChordAlgebra.comul_pull, hX d, map_sum]
  rfl

/-- A glued series with this property has it. -/
theorem IsComulSquare.glue (hX : IsComulSquare R X) (p : ι → κ × ℕ) (r : ι → Bool) :
    IsComulSquare R (CompletedChordAlgebra.glue R p r X) := by
  intro d
  simp only [component_glue]
  rw [ChordAlgebra.comul_glue, hX d, map_sum]
  rfl

/-- The closure to circles of a series with this property has it, degree by degree. -/
theorem IsComulSquare.comul_closures {k : ℕ} (hX : IsComulSquare R X) (comp : ι → Fin k)
    (o : Fin k → List ι) (d : ℕ) :
    ChordDiagram.comul R k (ChordAlgebra.closures R comp o
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) d X)) =
      ∑ p ∈ antidiagonal d,
        ChordAlgebra.closures R comp o
            (GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 X) ⊗ₜ[R]
          ChordAlgebra.closures R comp o
            (GradedCompletion.component (ChordAlgebra.degreePart R ι) p.2 X) := by
  rw [ChordAlgebra.comul_closures, hX d, map_sum]
  rfl

section Exp

variable [Algebra ℚ R]

/-- The exponential of a series without constant term all of whose terms are primitive has this
property. -/
theorem isComulSquare_exp {x : CompletedChordAlgebra R ι}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 x = 0)
    (hx : ∀ d, ChordAlgebra.comul R ι (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x)
      = GradedCompletion.component (ChordAlgebra.degreePart R ι) d x ⊗ₜ[R] 1 +
        1 ⊗ₜ[R] GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) :
    IsComulSquare R (GradedCompletion.exp x) := by
  have hc := commute_leftSeries_rightSeries R x x
  rw [isComulSquare_iff]
  simp only [comulSeries, leftSeries, rightSeries, GradedCompletion.map_exp] at hc ⊢
  rw [← GradedCompletion.exp_add (by rw [GradedCompletion.component_map, h0, map_zero])
    (by rw [GradedCompletion.component_map, h0, map_zero]) hc]
  congr 1
  refine GradedCompletion.ext fun d => ?_
  rw [map_add, GradedCompletion.component_map, GradedCompletion.component_map,
    GradedCompletion.component_map]
  exact hx d

/-- The exponential of a multiple of one chord has this property. -/
theorem isComulSquare_exp_smul_chord (c : R) (i j : ι) :
    IsComulSquare R (GradedCompletion.exp (c • ofDiagram R (Diagram.chord i j))) := by
  refine isComulSquare_exp ?_ fun d => ?_
  · rw [map_smul, ofDiagram, GradedCompletion.component_ofHomogeneous,
      if_neg (by rw [Diagram.degree_chord]; decide), smul_zero]
  · rw [map_smul, ofDiagram, GradedCompletion.component_ofHomogeneous]
    split_ifs
    · rw [map_smul, ChordAlgebra.comul_of_chord, smul_add, TensorProduct.smul_tmul',
        ← TensorProduct.tmul_smul]
    · rw [smul_zero, map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

/-- The element `exp (u / 2)` of one chord has this property. -/
theorem isComulSquare_rMatrix (i j : ι) : IsComulSquare R (rMatrix R i j).val :=
  isComulSquare_exp_smul_chord (algebraMap ℚ R 2⁻¹) i j

/-- The element `exp (-u / 2)` of one chord has this property. -/
theorem isComulSquare_rMatrix_inv (i j : ι) : IsComulSquare R (rMatrix R i j)⁻¹.val :=
  (isComulSquare_rMatrix i j).of_mul_eq_one (rMatrix R i j).mul_inv (rMatrix R i j).inv_mul

end Exp

end CompletedChordAlgebra

end StrandChord
