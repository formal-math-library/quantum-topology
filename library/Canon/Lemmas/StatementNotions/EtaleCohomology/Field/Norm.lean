/-
Tsen for algebraic extensions of the function field of a curve.
-/
import Canon.Lemmas.FurtherProofs.CurveTorsor.FunctionFields

/-!
# Norms over algebraic extensions of the function field of a curve

The coefficients of a form over an algebraic extension `L` of the function field of a curve lie in
a finite subextension, which is again the function field of a curve. So forms over `L` in more
variables than their degree have zeros, and norms over `L` are surjective.

## Main results

* `CurveTorsor.exists_ne_zero_eval_eq_zero_of_isAlgebraic`: zeros of forms.
* `CurveTorsor.norm_surjective_of_isAlgebraic`: norms are surjective.
-/

open CurveField CurveTorsor Module MvPolynomial

namespace StatementNotions.CurveTorsor

/-- **Tsen**: over an algebraic extension of the function field of a curve a form in more variables
than its degree has a zero. -/
theorem exists_ne_zero_eval_eq_zero_of_isAlgebraic (k K : Type*) {L σ : Type*} [Field k]
    [IsAlgClosed k] [Field K] [Algebra k K] [IsCurveField k K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [Fintype σ] {F : MvPolynomial σ L} {n : ℕ} (hn : 0 < n)
    (hF : F.IsHomogeneous n) (hcard : n < Fintype.card σ) :
    ∃ x : σ → L, x ≠ 0 ∧ eval x F = 0 := by
  let M := IntermediateField.adjoin K (F.coeffs : Set L)
  have : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let : Algebra k M := ((algebraMap K M).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K M := .of_algebraMap_eq fun _ => rfl
  have := isCurveField_of_finiteDimensional k (K := K) (F := M)
  obtain ⟨F', hF'⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap M L)).2 fun x hx =>
    ⟨⟨x, IntermediateField.subset_adjoin K _ hx⟩, rfl⟩
  obtain ⟨x, hx, hFx⟩ := exists_ne_zero_eval_eq_zero k hn
    (.of_map (algebraMap M L).injective (hF'.symm ▸ hF : (map (algebraMap M L) F').IsHomogeneous n))
    hcard
  refine ⟨fun i => x i, fun h => hx (funext fun i => Subtype.ext (congrFun h i)), ?_⟩
  rw [← hF', eval_map]
  exact (eval₂_comp_left (algebraMap M L) (RingHom.id M) x F').symm.trans
    ((congrArg _ hFx).trans (map_zero _))

/-- **Norms over an algebraic extension of the function field of a curve are surjective.** -/
theorem norm_surjective_of_isAlgebraic (k K : Type*) {L E : Type*} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] [IsCurveField k K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [Field E] [Algebra L E] [FiniteDimensional L E] :
    Function.Surjective (Algebra.norm L : E → L) := fun c => by
  let b := finBasis L E
  obtain ⟨N, hN, hNx⟩ := exists_isHomogeneous_norm b
  rw [Fintype.card_fin] at hN
  have hn : 0 < finrank L E := finrank_pos
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_eval_eq_zero_of_isAlgebraic k K
    (F := rename some N - C c * X none ^ finrank L E) hn
    ((hN.rename_isHomogeneous).sub (isHomogeneous_C_mul_X_pow _ _ _)) (by simp)
  rw [map_sub, eval_rename, hNx, map_mul, eval_C, map_pow, eval_X, sub_eq_zero] at hx0
  set z := ∑ i, (x ∘ some) i • b i
  have hx1 : x none ≠ 0 := fun h => hx <| funext fun i => by
    rw [h, zero_pow hn.ne', mul_zero, Algebra.norm_eq_zero_iff] at hx0
    rcases i with _ | i
    exacts [h, Fintype.linearIndependent_iff.1 b.linearIndependent _ hx0 i]
  refine ⟨algebraMap L E (x none)⁻¹ * z, ?_⟩
  rw [map_mul, hx0, Algebra.norm_algebraMap, inv_pow, mul_comm, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hx1), mul_one]

end StatementNotions.CurveTorsor
