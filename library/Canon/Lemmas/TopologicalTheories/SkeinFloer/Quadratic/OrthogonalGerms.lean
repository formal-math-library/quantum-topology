/-
Maps of the nearby fibre of a quadratic function that come from germs of changes of coordinates.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.ComplexOrthogonal
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.ReducedClasses

/-!
# Linear changes of coordinates that keep the quadratic function

Complex matrices act on split vectors; orthogonal ones keep the quadratic function, and one of
them is a reflection in a coordinate hyperplane. Germs are taken on a product of parameters with
a ball of split vectors.

## Main definitions

* `FarTopology.SkeinFloer.germDomain`, `FarTopology.SkeinFloer.splitMulVec`,
  `FarTopology.SkeinFloer.coordinateReflection`.
-/

open AlgebraicTopology Metric Matrix
open scoped RealInnerProductSpace

universe u w

noncomputable section

namespace FarTopology.SkeinFloer

variable {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The domain of germs along `C`: parameters in `C`, vectors in the ball of radius `r`. -/
def germDomain (C : Set Y) (G : Type u) [NormedAddCommGroup G] (r : ℝ) :
    Set (Y × (G × G)) :=
  {p | p.1 ∈ C ∧ splitNormSq p.2 < r ^ 2}

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- A point of the cover lies over the domain of germs. -/
theorem mem_germDomain {C : Set Y} {r : ℝ} (p : quadraticCover C G r) :
    ((p.1.1, p.1.2.1) : Y × (G × G)) ∈ germDomain C G r :=
  ⟨p.2.1, p.2.2.1⟩

variable {C C' : Set Y} {r r' : ℝ}

section Matrix

variable {ι : Type} [Fintype ι]

/-- The complex vector of a pair of real ones. -/
def splitVector (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) : ℂ := ⟨z.1 i, z.2 i⟩

/-- The action of a complex matrix on pairs of real vectors read as complex ones. -/
def splitMulVec (P : Matrix ι ι ℂ) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (WithLp.toLp 2 fun i => (P.mulVec (splitVector z) i).re,
    WithLp.toLp 2 fun i => (P.mulVec (splitVector z) i).im)

/-- The action is the product with the vector. -/
theorem splitVector_splitMulVec (P : Matrix ι ι ℂ) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    splitVector (splitMulVec P z) = P.mulVec (splitVector z) :=
  rfl

/-- The quadratic function is the sum of the squares of the coordinates. -/
theorem splitSquare_eq_sum (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    splitSquare z = ∑ i, splitVector z i ^ 2 := by
  apply Complex.ext
  · simp only [splitSquare, EuclideanSpace.real_norm_sq_eq, Complex.re_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [splitVector, sq]
  · simp only [splitSquare, PiLp.inner_apply, Complex.im_sum, splitVector, sq, Complex.mul_im,
      Finset.mul_sum, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- An orthogonal matrix keeps the quadratic function. -/
theorem splitSquare_splitMulVec [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : P ∈ complexOrthogonalSet ι) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    splitSquare (splitMulVec P z) = splitSquare z := by
  have h : ∀ v : ι → ℂ, ∑ i, v i ^ 2 = v ⬝ᵥ v := fun v => by simp [dotProduct, sq]
  rw [splitSquare_eq_sum, splitSquare_eq_sum, splitVector_splitMulVec, h, h, dotProduct_mulVec,
    ← mulVec_transpose, mulVec_mulVec, show Pᵀ * P = 1 from hP, one_mulVec]

/-- The identity matrix acts as the identity. -/
theorem splitMulVec_one [DecidableEq ι] (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    splitMulVec 1 z = z :=
  Prod.ext (PiLp.ext fun i => by simp [splitMulVec, splitVector])
    (PiLp.ext fun i => by simp [splitMulVec, splitVector])

/-- The action is jointly continuous. -/
theorem continuous_splitMulVec : Continuous fun q : Matrix ι ι ℂ ×
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) => splitMulVec q.1 q.2 := by
  have hv : Continuous fun q : Matrix ι ι ℂ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) =>
      splitVector q.2 := by
    refine continuous_pi fun i => ?_
    have := (Complex.equivRealProdCLM.symm.continuous.comp
      (((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp (continuous_fst.comp
        continuous_snd)).prodMk
      ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp (continuous_snd.comp continuous_snd))) :
      Continuous fun q : Matrix ι ι ℂ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) => _)
    exact this
  have hm : Continuous fun q : Matrix ι ι ℂ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) =>
      q.1.mulVec (splitVector q.2) := continuous_fst.matrix_mulVec hv
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    Complex.continuous_re.comp ((continuous_apply i).comp hm))).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      Complex.continuous_im.comp ((continuous_apply i).comp hm)))

end Matrix

section Action

variable {R : Type w} [CommRing R] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {d : ℕ}

/-- The reflection in the first coordinate hyperplane. -/
def coordinateReflection (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  diagonal fun i => if i = 0 then -1 else 1

/-- The reflection is orthogonal, an involution, of determinant minus one. -/
theorem coordinateReflection_spec (d : ℕ) :
    coordinateReflection d ∈ complexOrthogonalSet (Fin (d + 1)) ∧
      coordinateReflection d * coordinateReflection d = 1 ∧ (coordinateReflection d).det = -1 := by
  have h : coordinateReflection d * coordinateReflection d = 1 := by
    rw [coordinateReflection, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => by split_ifs <;> norm_num)
  refine ⟨?_, h, ?_⟩
  · change (coordinateReflection d)ᵀ * coordinateReflection d = 1
    rwa [coordinateReflection, diagonal_transpose]
  · rw [coordinateReflection, det_diagonal, Finset.prod_ite_eq']
    simp

/-- The matrix of the reflection reflects real and imaginary parts in the hyperplane orthogonal
to the first basis vector. -/
theorem splitMulVec_coordinateReflection
    (z : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))) :
    splitMulVec (coordinateReflection d) z =
      (z.1 - (2 * ⟪EuclideanSpace.single 0 1, z.1⟫) • EuclideanSpace.single 0 1,
        z.2 - (2 * ⟪EuclideanSpace.single 0 1, z.2⟫) • EuclideanSpace.single 0 1) := by
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;>
  · simp only [splitMulVec, coordinateReflection, mulVec_diagonal, splitVector,
      EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h; simp; ring
    · simp

end Action

end FarTopology.SkeinFloer
