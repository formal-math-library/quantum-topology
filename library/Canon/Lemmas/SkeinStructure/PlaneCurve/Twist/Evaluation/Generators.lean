/-
The type series of a Weierstrass polynomial at the alphabet `1 - A`.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Evaluation.Blocks
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Evaluation.Shrink
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.IdealSets
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Rotation

/-!
# The type series at `1 - A`

When `f` is `y ^ n` at `x = 0`, the operator of `y` on `I / x I` is nilpotent with one block for
each generator of `I`, so the type series at the alphabet `1 - A` sums `(1 - A) ^ g` over the
ideals, `g` the number of generators.

## Main results

* `SkeinStructure.PlaneCurve.oneSubEval_coeff_typeSeries`.
* `SkeinStructure.PlaneCurve.evalSeries_symSeries`: the same sum for the series of symmetric
  functions.
-/

open Set Module Polynomial
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- **The type series at `1 - A`.** -/
theorem oneSubEval_coeff_typeSeries (f : Polynomial (PowerSeries ℂ)) (hf : f.Monic)
    (hd : f.map PowerSeries.constantCoeff = Polynomial.X ^ f.natDegree) (l : ℕ) :
    oneSubEval (PowerSeries.coeff l (typeSeries f)) = subspaceSum (idealSubspaces f l) fun W =>
      (1 - Polynomial.X : Polynomial ℤ) ^ (finrank ℂ W -
        finrank ℂ ↥(W.map (mulX (l + 1) f.natDegree) ⊔
          W.map (mulY f (l + 1) f.natDegree))) := by
  classical
  set n := f.natDegree
  set S := idealSubspaces f l
  -- the pieces: the dimensions of the sums `y ^ k W + x W`
  let R : (Fin (n + 2) → Fin ((l + 1) * n + 1)) → Set (Submodule ℂ (Fin (l + 1) × Fin n → ℂ)) :=
    fun d => {W ∈ S | ∀ k : Fin (n + 2),
      finrank ℂ ↥(W.map (mulY f (l + 1) n ^ (k : ℕ)) ⊔ W.map (mulX (l + 1) n)) = d k}
  let e := (Fintype.equivFin (Fin (n + 2) → Fin ((l + 1) * n + 1))).symm
  let P := fun i => R (e i)
  have hcon : ∀ i, Constructible.IsConstructible (subspaceCoord '' P i) := fun i => by
    have key : ∀ s : Finset (Fin (n + 2)), Constructible.IsConstructible
        (subspaceCoord '' {W ∈ S | ∀ k ∈ s,
          finrank ℂ ↥(W.map (mulY f (l + 1) n ^ (k : ℕ)) ⊔ W.map (mulX (l + 1) n)) = e i k}) := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using isConstructible_idealSubspaces f l
      | insert k s _ ih =>
        convert isConstructible_setOf_finrank_sup_eq ih (mulY f (l + 1) n ^ (k : ℕ))
          (mulX (l + 1) n) (e i k) using 2
        ext W
        simp only [Finset.forall_mem_insert, mem_ofPred_eq]
        tauto
    simpa [P, R] using key Finset.univ
  have hdisj : Pairwise fun i j => Disjoint (P i) (P j) := fun i j hij =>
    disjoint_left.2 fun W hi hj => hij (e.injective (funext fun k =>
      Fin.ext ((hi.2 k).symm.trans (hj.2 k))))
  have hunion : S = ⋃ i, P i := by
    ext W
    refine ⟨fun hW => mem_iUnion.2 ⟨e.symm fun k => ⟨_, Nat.lt_succ_of_le
      ((Submodule.finrank_le (W.map (mulY f (l + 1) n ^ (k : ℕ)) ⊔ W.map (mulX (l + 1) n))).trans
        (by simp))⟩, hW, fun k => by simp⟩, fun hW => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hW
    exact hi.1
  let T : ∀ d : ℕ, End ℂ (Fin d → ℂ) → Dual ℂ (Fin d → ℂ) → MvPolynomial ℕ ℤ :=
    fun _ a _ => blockProd (fun k => complete ℤ k) a
  have hsame : ∀ i, ∀ W ∈ P i, ∀ W' ∈ P i,
      idealValue T f (l + 1) W = idealValue T f (l + 1) W' := by
    intro i W hW W' hW'
    obtain ⟨V, _, _, _, a, ha, hV, hva, hra⟩ := exists_operator_idealValue_blockProd hf hd hW.1
    obtain ⟨V', _, _, _, a', ha', hV', hva', hra'⟩ :=
      exists_operator_idealValue_blockProd hf hd hW'.1
    rw [hva fun k => complete ℤ k, hva' fun k => complete ℤ k]
    refine blockProd_eq_of_finrank_range_eq _ ⟨n, ha⟩ ⟨n, ha'⟩ (hV.trans hV'.symm) fun k => ?_
    by_cases hk : k < n + 2
    · have h₁ := hra k
      have h₂ := hra' k
      rw [hW.2 ⟨k, hk⟩] at h₁
      rw [hW'.2 ⟨k, hk⟩] at h₂
      have h₃ := hW.1.2.2
      have h₄ := hW'.1.2.2
      omega
    · rw [pow_eq_zero_of_le (by omega) ha, pow_eq_zero_of_le (by omega) ha', LinearMap.range_zero,
        LinearMap.range_zero, finrank_bot, finrank_bot]
  let v : _ → MvPolynomial ℕ ℤ := fun i =>
    if h : (P i).Nonempty then idealValue T f (l + 1) h.some else 0
  have hv : ∀ i, ∀ W ∈ P i, idealValue T f (l + 1) W = v i := fun i W hW => by
    rw [show v i = idealValue T f (l + 1) _ from dif_pos ⟨W, hW⟩]
    exact hsame i W hW _ (Set.Nonempty.some_mem _)
  have hvalue : ∀ i, ∀ W ∈ P i, (1 - Polynomial.X : Polynomial ℤ) ^ (finrank ℂ W -
      finrank ℂ ↥(W.map (mulX (l + 1) n) ⊔ W.map (mulY f (l + 1) n))) = oneSubEval (v i) := by
    intro i W hW
    obtain ⟨V, _, _, _, a, ha, hV, hva, hra⟩ := exists_operator_idealValue_blockProd hf hd hW.1
    have h := map_blockProd_eq_pow oneSubEval.toMonoidHom (fun k => complete ℤ k)
      (c := 1 - Polynomial.X) (fun k hk => by
        simp [oneSubEval, complete, hk.ne', not_lt.2 (Int.natCast_nonneg k)]) (a := a) ⟨n, ha⟩
    rw [← hv i W hW, hva fun k => complete ℤ k]
    refine Eq.trans ?_ h.symm
    have h₁ := hra 1
    rw [pow_one, pow_one, sup_comm] at h₁
    change finrank ℂ (LinearMap.range a) + finrank ℂ W =
      n + finrank ℂ ↥(W.map (mulX (l + 1) n) ⊔ W.map (mulY f (l + 1) n)) at h₁
    change finrank ℂ V = n at hV
    congr 1
    omega
  simp only [typeSeries, orbitSeries, PowerSeries.coeff_mk]
  rw [subspaceSum_eq_sum P v hcon hdisj hunion hv,
    subspaceSum_eq_sum P (fun i => oneSubEval (v i)) hcon hdisj hunion hvalue, map_sum]
  simp only [map_zsmul]

/-- **The series of symmetric functions at `(1 - A) / (1 - Q)`** sums `(1 - A) ^ g` over the
ideals of colength `l`, `g` the number of generators. -/
theorem evalSeries_symSeries (f : Polynomial (PowerSeries ℂ)) (hf : f.Monic)
    (hd : f.map PowerSeries.constantCoeff = Polynomial.X ^ f.natDegree) :
    evalSeries (symSeries f) = PowerSeries.mk fun l => subspaceSum (idealSubspaces f l)
      fun W => (1 - Polynomial.X : Polynomial ℤ) ^ (finrank ℂ W -
        finrank ℂ ↥(W.map (mulX (l + 1) f.natDegree) ⊔ W.map (mulY f (l + 1) f.natDegree))) := by
  refine PowerSeries.ext fun l => ?_
  rw [symSeries_eq_shrinkSeries f hf, coeff_evalSeries_shrinkSeries, PowerSeries.coeff_mk,
    oneSubEval_coeff_typeSeries f hf hd l]

end SkeinStructure.PlaneCurve

end
