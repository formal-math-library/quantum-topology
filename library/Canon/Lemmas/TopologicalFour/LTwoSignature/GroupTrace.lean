/-
The trace of the operators on `ℓ²(Γ)ⁿ` that commute with the left translations.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.RegularOperator
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# The trace on the commutant of the left translations

For a group `Γ`, the sum over `j` of the diagonal values at the basis vectors at `(1, j)` is a
trace on the operators on `ℓ²(Γ)ⁿ` that commute with the left translations: an entry of such an
operator depends on the quotient of its two group elements only.
-/

open GroupVonNeumann

noncomputable section

namespace TopologicalFour.LTwo

/-- The matrix entries of a composite are the sums of the products of the entries. -/
theorem hasSum_inner_delta_mul {α : Type*} (A B : GroupL2 α →L[ℂ] GroupL2 α) (p q : α) :
    HasSum (fun r => A (delta r) p * B (delta q) r) ((A * B) (delta q) p) := by
  rw [mul_apply_eq_comp, ← inner_delta_left p (A (B (delta q))),
    ← ContinuousLinearMap.adjoint_inner_left]
  refine (lp.hasSum_inner (𝕜 := ℂ) (ContinuousLinearMap.adjoint A (delta p))
    (B (delta q))).congr_fun fun r => ?_
  rw [RCLike.inner_apply', ← inner_delta_left p (A (delta r)),
    ← inner_delta_left r (ContinuousLinearMap.adjoint A (delta p)), inner_conj_symm,
    ContinuousLinearMap.adjoint_inner_left]

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- The left translations of `ℓ²(Γ)ⁿ`, as bounded operators. -/
def translations (Γ : Type*) [Group Γ] (n : ℕ) :
    Set (GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n)) :=
  Set.range fun g : Γ =>
    ((translate (n := n) g).toContinuousLinearEquiv :
      GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n))

/-- The coordinates of a translate. -/
theorem translate_apply (g h : Γ) (i : Fin n) (f : GroupL2 (Γ × Fin n)) :
    translate g f (h, i) = f (g⁻¹ * h, i) := by
  show f (((Equiv.mulLeft g).prodCongr (Equiv.refl (Fin n))).symm (h, i)) = _
  simp

/-- An entry of an operator commuting with the translations depends on the quotient of the two
group elements only. -/
theorem apply_delta_mul_left {X : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n)}
    (hX : X ∈ StarSubalgebra.centralizer ℂ (translations Γ n)) (i j : Fin n) (g h k : Γ) :
    X (delta (k * h, j)) (k * g, i) = X (delta (h, j)) (g, i) := by
  rw [StarSubalgebra.mem_centralizer_iff] at hX
  have := congrArg (fun Z => Z (delta (h, j)) (k * g, i)) (hX _ ⟨k, rfl⟩).1
  simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, translate_delta, translate_apply,
    inv_mul_cancel_left] at this
  exact this.symm

/-- The sum of the diagonal values at the identity is a trace on the operators commuting with the
translations. -/
theorem sum_inner_delta_mul_comm (A : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n))
    (hA : A ∈ StarSubalgebra.centralizer ℂ (translations Γ n))
    (B : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n))
    (hB : B ∈ StarSubalgebra.centralizer ℂ (translations Γ n)) :
    ∑ j, inner ℂ (delta ((1 : Γ), j)) ((A * B) (delta ((1 : Γ), j))) =
      ∑ j, inner ℂ (delta ((1 : Γ), j)) ((B * A) (delta ((1 : Γ), j))) := by
  have key : ∀ A B : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n), HasSum
      (fun p : Fin n × (Γ × Fin n) => A (delta p.2) (1, p.1) * B (delta (1, p.1)) p.2)
      (∑ j, inner ℂ (delta ((1 : Γ), j)) ((A * B) (delta ((1 : Γ), j)))) := fun A B => by
    have hf : ∀ j, HasSum (fun r => A (delta r) (1, j) * B (delta (1, j)) r)
        (inner ℂ (delta ((1 : Γ), j)) ((A * B) (delta ((1 : Γ), j)))) := fun j => by
      rw [inner_delta_left]; exact hasSum_inner_delta_mul A B _ _
    classical
    refine (hasSum_sum (f := fun j (p : Fin n × (Γ × Fin n)) =>
      if p.1 = j then A (delta p.2) (1, p.1) * B (delta (1, p.1)) p.2 else 0)
      (s := Finset.univ) fun j _ => ?_).congr_fun fun p => by simp
    refine (Function.Injective.hasSum_iff (g := fun r => (j, r))
      (Prod.mk_right_injective j) fun p hp => if_neg fun h => hp ⟨p.2, ?_⟩).1 ?_
    · rw [← h]
    · exact (hf j).congr_fun fun r => if_pos rfl
  let σ : Fin n × (Γ × Fin n) ≃ Fin n × (Γ × Fin n) :=
    { toFun := fun p => (p.2.2, (p.2.1⁻¹, p.1))
      invFun := fun p => (p.2.2, (p.2.1⁻¹, p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine (key A B).unique (((σ.hasSum_iff).2 (key B A)).congr_fun fun p => ?_)
  obtain ⟨i, g, j⟩ := p
  show _ = B (delta (g⁻¹, i)) (1, j) * A (delta (1, j)) (g⁻¹, i)
  rw [← apply_delta_mul_left hB j i 1 g⁻¹ g, ← apply_delta_mul_left hA i j g⁻¹ 1 g,
    mul_inv_cancel, mul_one]
  ring

end TopologicalFour.LTwo

end
