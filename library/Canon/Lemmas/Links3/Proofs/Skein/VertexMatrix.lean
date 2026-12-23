import Canon.Lemmas.Links3.SLnSkein.VertexTensor
import Canon.Lemmas.SLnSkein.VertexMorphism

/-!
# The matrix of an `n`-valent vertex

In the category of strands coloured by the vector representation of quantum `sl(n)` a source of `n`
strands is the row `SLnSkein.vertexOutMat`, with one entry for every word of `n` letters. The
entries are the coordinates of the official tensor `Published3.SLnVector.vertexTensor` of the
vertex. A sink is the column `SLnSkein.vertexInMat` with these entries times a unit.
-/

open CategoryTheory

namespace Published3.Links.VertexMatrix

variable {R : Type*} [CommRing R] {n : ℕ} (v : Rˣ)

/-- The weight of a vertex with a given word at its ends is the coordinate of the tensor of the
vertex at this word. -/
theorem vertexOut_eq (w : Fin n → Fin n) :
    SLnSkein.vertexOut v w =
      (WordCoordinates.wordBasis R n n).repr (SLnVector.vertexTensor v n) w := by
  have hs : QuantumGroup.FRT.signCoeff (v ^ (2 * n)) w = ∑ σ : Equiv.Perm (Fin n),
      if id ∘ σ = w then (-(((v ^ (2 * n))⁻¹ : Rˣ) : R)) ^ QuantumGroup.inversions σ else 0 := by
    by_cases hw : Function.Injective w
    · refine (QuantumGroup.FRT.signCoeff_of_injective _ hw).trans (Eq.symm ?_)
      refine (Finset.sum_eq_single (Equiv.ofBijective w (Finite.injective_iff_bijective.1 hw))
        (fun σ _ hσ => if_neg fun h => hσ (Equiv.ext (congrFun h)))
        fun h => absurd (Finset.mem_univ _) h).trans (if_pos rfl)
    · refine (QuantumGroup.FRT.signCoeff_of_not_injective _ hw).trans (Eq.symm ?_)
      exact Finset.sum_eq_zero fun σ _ => if_neg fun h : id ∘ σ = w => hw (h ▸ σ.injective)
  have hc : SLnSkein.vertexConst n v = (v ^ (n.choose 2 * (2 * n + 1)))⁻¹ := by
    have h : (n : ℤ) * (1 - n) / 2 = -(n.choose 2 : ℤ) := by
      refine Int.ediv_eq_of_eq_mul_left two_ne_zero ?_
      have h2 : n.choose 2 * 2 = n * (n - 1) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
      cases n with
      | zero => rfl
      | succ m =>
        have h3 := congrArg (Nat.cast (R := ℤ)) h2
        push_cast [Nat.add_sub_cancel] at h3 ⊢
        linarith
    rw [SLnSkein.vertexConst, h, neg_mul, zpow_neg]
    exact_mod_cast rfl
  rw [SLnVector.vertexTensor_eq, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    QAntisymmetric.repr_wedge, ← hs, SLnSkein.vertexOut, hc, SLnSkein.qParam, Nat.choose_two_right,
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- **The matrix of a vertex.** The entries of a source of strands are the coordinates of the tensor
of the vertex: the entry for the letters `w 0, …, w (n - 1)` at the strands, from the highest to the
lowest, is the coefficient of `e_(w 0) ⊗ ⋯ ⊗ e_(w (n - 1))`. -/
theorem vertexOutMat_eq (x : Bool) : SLnSkein.vertexOutMat v x = fun _ q =>
    (WordCoordinates.wordBasis R n n).repr (SLnVector.vertexTensor v n)
      (SLnSkein.powStates v x n q) :=
  funext fun _ => funext fun _ => vertexOut_eq v _

/-- The entries of a sink of strands are the same coordinates times the product of the constants of
the wall. -/
theorem vertexInMat_eq (x : Bool) : SLnSkein.vertexInMat v x = fun p _ =>
    (∏ i : Fin n, (SLnSkein.wallConst v i : R)) *
      (WordCoordinates.wordBasis R n n).repr (SLnVector.vertexTensor v n)
        (SLnSkein.powStates v x n p) :=
  funext fun _ => funext fun _ => congrArg _ (vertexOut_eq v _)

end Published3.Links.VertexMatrix
