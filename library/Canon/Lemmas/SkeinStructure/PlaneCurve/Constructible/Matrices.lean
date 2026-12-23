/-
Algebraic sets and regular maps of complex matrices in real coordinates.
-/
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Rational
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Matrices in real coordinates

A complex polynomial in real variables is a pair of real polynomials, so equations between
complex matrices are algebraic in the real coordinates, as is the set of projectors of given
dimension.  The rank is at most `r` exactly when the minors of size `r + 1` vanish.

## Main results

* `SkeinStructure.Constructible.rank_le_iff_det_submatrix_eq_zero`: rank loci by minors.
* `SkeinStructure.Constructible.isAlgebraic_grassmannianSet`: the Grassmannian in projector
  coordinates is algebraic.
-/

open Set MvPolynomial Matrix Module.Grassmannian
open scoped ComplexOrder

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type}

/-- The real and the imaginary part of a complex polynomial in real variables are polynomials. -/
theorem exists_parts (Q : MvPolynomial σ ℂ) :
    ∃ P : Bool → MvPolynomial σ ℝ, ∀ x : σ → ℝ,
      eval (fun i => (x i : ℂ)) Q = ⟨eval x (P false), eval x (P true)⟩ := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨fun b => C (if b then a.im else a.re), fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨P', hP'⟩ := hq
    exact ⟨fun b => P b + P' b, fun x => by simp [hP, hP', Complex.ext_iff]⟩
  | mul_X p i hp =>
    obtain ⟨P, hP⟩ := hp
    exact ⟨fun b => P b * X i, fun x => by simp [hP, Complex.ext_iff]⟩

/-- Finitely many complex equations in real variables define an algebraic set. -/
theorem isAlgebraic_setOf_forall_eval_eq_zero {ι : Type*} [Fintype ι]
    (Q : ι → MvPolynomial σ ℂ) :
    IsAlgebraic {x : σ → ℝ | ∀ i, eval (fun j => (x j : ℂ)) (Q i) = 0} := by
  choose P hP using fun i => exists_parts (Q i)
  have h := IsAlgebraic.iInter_finset Finset.univ
    (A := fun i => {x | eval x (P i false) = 0} ∩ {x | eval x (P i true) = 0})
    fun i _ => IsAlgebraic.inter ⟨_, rfl⟩ ⟨_, rfl⟩
  convert h using 1
  ext x
  simp [hP, Complex.ext_iff]

/-- A matrix of rank at least `r` has `r` linearly independent rows. -/
theorem exists_linearIndependent_rows {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m n K) {r : ℕ} (h : r ≤ A.rank) :
    ∃ f : Fin r → m, LinearIndependent K (A.submatrix f id).row := by
  obtain ⟨g, hg, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (range A.row)
  choose f hf using hg
  rw [Matrix.rank_eq_finrank_span_row] at h
  refine ⟨f ∘ Fin.castLE h, ?_⟩
  have hrow : (A.submatrix (f ∘ Fin.castLE h) id).row = g ∘ Fin.castLE h :=
    funext fun i => hf (Fin.castLE h i)
  rw [hrow]
  exact hli.comp _ (Fin.castLE_injective h)

/-- The rank is at most `r` exactly when all minors of size `r + 1` vanish. -/
theorem rank_le_iff_det_submatrix_eq_zero {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m n K) (r : ℕ) :
    A.rank ≤ r ↔ ∀ (f : Fin (r + 1) → m) (g : Fin (r + 1) → n), (A.submatrix f g).det = 0 := by
  refine ⟨fun h f g => ?_, fun h => ?_⟩
  · by_contra hne
    have h' := ((A.submatrix f g).rank_of_det_ne_zero hne).symm.trans_le
      ((A.rank_submatrix_le f g).trans h)
    simp at h'
  · by_contra hlt
    obtain ⟨f, hf⟩ := exists_linearIndependent_rows A (r := r + 1) (not_le.1 hlt)
    have hrank : (A.submatrix f id)ᵀ.rank = r + 1 := by
      rw [Matrix.rank_transpose, hf.rank_matrix, Fintype.card_fin]
    obtain ⟨g, hg⟩ := exists_linearIndependent_rows _ hrank.ge
    have hu := (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_rows_iff_isUnit.1 hg)
    refine hu.ne_zero ?_
    rw [← h f g, ← Matrix.det_transpose (A.submatrix f g)]
    rfl

/-- The complex matrix with the real coordinates `x`. -/
def toMatrix {ι κ : Type} (x : ι × κ × Bool → ℝ) : Matrix ι κ ℂ :=
  fun i k => ⟨x (i, k, false), x (i, k, true)⟩

/-- The matrix of complex polynomials whose value at `x` is `toMatrix x`. -/
def genericMatrix (ι κ : Type) : Matrix ι κ (MvPolynomial (ι × κ × Bool) ℂ) :=
  Matrix.of fun i k => X (i, k, false) + C Complex.I * X (i, k, true)

/-- The generic matrix at a point is the matrix of the point. -/
theorem map_genericMatrix {ι κ : Type} (x : ι × κ × Bool → ℝ) :
    (genericMatrix ι κ).map (eval fun t => (x t : ℂ)) = toMatrix x := by
  ext i k
  simp [genericMatrix, toMatrix, Complex.ext_iff]

/-- The matrix of complex polynomials whose value at `x` is the adjoint of `toMatrix x`. -/
def genericAdjoint (ι κ : Type) : Matrix κ ι (MvPolynomial (ι × κ × Bool) ℂ) :=
  Matrix.of fun k i => X (i, k, false) - C Complex.I * X (i, k, true)

/-- The generic adjoint at a point is the adjoint of the matrix of the point. -/
theorem map_genericAdjoint {ι κ : Type} (x : ι × κ × Bool → ℝ) :
    (genericAdjoint ι κ).map (eval fun t => (x t : ℂ)) = (toMatrix x)ᴴ := by
  ext k i
  simp [genericAdjoint, toMatrix, Complex.ext_iff]

/-- The orthogonal projectors of rank `c`, in real coordinates. -/
def grassmannianSet (n c : ℕ) : Set (Fin n × Fin n × Bool → ℝ) :=
  toMatrix ⁻¹' Module.Grassmannian.projectorSet n c

/-- The Grassmannian in projector coordinates is algebraic. -/
theorem isAlgebraic_grassmannianSet (n c : ℕ) : IsAlgebraic (grassmannianSet n c) := by
  set G := genericMatrix (Fin n) (Fin n)
  set H := genericAdjoint (Fin n) (Fin n)
  let E : (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Unit → MvPolynomial (Fin n × Fin n × Bool) ℂ :=
    Sum.elim (fun t => (G * G - G) t.1 t.2)
      (Sum.elim (fun t => (H - G) t.1 t.2) fun _ => G.trace - C (c : ℂ))
  convert isAlgebraic_setOf_forall_eval_eq_zero E using 1
  ext x
  have hG := map_genericMatrix x
  have hH := map_genericAdjoint x
  simp only [grassmannianSet, mem_preimage, mem_ofPred_eq, Sum.forall, E, Sum.elim_inl,
    Sum.elim_inr, Prod.forall, forall_const, Matrix.sub_apply, map_sub, sub_eq_zero, eval_C,
    AddMonoidHom.map_trace (eval fun t => (x t : ℂ)) G]
  simp only [← Matrix.map_apply (f := eval fun t => (x t : ℂ)), Matrix.map_mul, G, H, hG, hH,
    ← Matrix.ext_iff]

end SkeinStructure.Constructible

end
