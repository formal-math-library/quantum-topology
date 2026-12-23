import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.LocusFamily
import Canon.Lemmas.SymplecticKhovanov.Potential.CriticalPoints

/-!
# Critical points of a potential on the fibres and the double loci

Directions of the slice that are tangent to the orbits are tangent to the fibres of the adjoint
quotient and to the loci of matrices with a two-dimensional eigenspace.  So the critical points of
an asymptotically homogeneous potential on these submanifolds are bounded over compact sets of
eigenvalues.

## Main results

* `SymplecticKhovanov.IsSlicePotential.exists_norm_le_fibreEquation`
* `SymplecticKhovanov.IsSlicePotential.exists_norm_le_locusEquation`
-/

open Set Matrix Polynomial FurtherProofs.SeidelSmith

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ}

/-- The adjoint quotient does not change to first order along the orbits. -/
theorem IsOrbitDirection.coeff_mixedDet {y v : Slice n} (h : IsOrbitDirection y v) (i : ℕ) :
    (mixedDet (blockPolynomial y) (tail v)).coeff i = 0 := by
  rcases n with _ | m
  · have h0 : tail v = 0 := by rw [Subsingleton.elim v 0, map_zero]
    simp [mixedDet, h0]
  obtain ⟨u, hu⟩ := h
  have h1 := Symplectic.NilpotentSlice.hasDerivAt_coeff_charpoly_commutator (sliceMatrix y) u i
  have h2 := ((contDiff_apply_det (lcoeff ℂ i)).differentiable (by simp)
    y).hasFDerivAt.hasLineDerivAt v
  rw [fderiv_apply_det] at h2
  have h3 : ∀ s : ℂ, sliceMatrix (y + s • v) =
      sliceMatrix y + s • (u * sliceMatrix y - sliceMatrix y * u) := fun s => by
    rw [← hu]
    ext p q
    by_cases hq : q.1.val = 0 <;> simp [sliceMatrix, hq]
  have h4 := h2.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    simp only [lcoeff_apply, ← charpoly_sliceMatrix, h3]))
  simpa using h4

/-- The product of a row vector with a matrix of the slice. -/
theorem vecMul_sliceMatrix (y : Slice (n + 1)) (t : Fin (n + 1) × Fin 2 → ℂ) :
    (∀ b, (t ᵥ* sliceMatrix y) (0, b) = ∑ p, t p * y.1 (p.1, p.2, b)) ∧
      ∀ (j : Fin n) b, (t ᵥ* sliceMatrix y) (j.succ, b) = t (j.castSucc, b) := by
  refine ⟨fun b => Finset.sum_congr rfl fun p _ => by simp [sliceMatrix], fun j b => ?_⟩
  refine (Finset.sum_eq_single (j.castSucc, b) (fun p _ hp => ?_) (by simp)).trans
    (by simp [sliceMatrix])
  have h : ¬(p.1.val + 1 = j.succ.val ∧ p.2 = b) := fun h => hp (Prod.ext (Fin.ext (by
    have := h.1
    simp only [Fin.val_succ, add_left_inj] at this
    simpa using this)) h.2)
  simp [sliceMatrix] at h ⊢
  tauto

/-- A row vector that is nearly a left eigenvector for a semisimple double eigenvalue is one. -/
theorem vecMul_eq_smul {y : Slice (n + 1)} {e : ℂ}
    (he : ∀ a b, (blockPolynomial y a b).eval e = 0) {t : Fin (n + 1) × Fin 2 → ℂ}
    (ht : ∀ (j : Fin n) b, t (j.castSucc, b) = e * t (j.succ, b)) :
    t ᵥ* sliceMatrix y = e • t := by
  have h1 : ∀ (i : Fin (n + 1)) b, t (i, b) = e ^ (n - i.val) * t (Fin.last n, b) := fun i b => by
    induction i using Fin.reverseInduction with
    | last => simp
    | cast i ih =>
      rw [ht, ih, ← mul_assoc, ← pow_succ']
      congr 2
      simp
      omega
  funext ⟨j, b⟩
  induction j using Fin.cases with
  | zero =>
    rw [(vecMul_sliceMatrix y t).1, Pi.smul_apply, smul_eq_mul, h1 0 b, Fintype.sum_prod_type,
      Finset.sum_comm]
    have h2 : ∀ a, ∑ i, t (i, a) * y.1 (i, a, b) =
        t (Fin.last n, a) * (if a = b then e ^ (n + 1) else 0) := fun a => by
      have h3 := he a b
      rw [eval_blockPolynomial, sub_eq_zero] at h3
      rw [h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h1 i a, Nat.add_sub_cancel]
      ring
    simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [pow_succ]
    ring
  | succ j => rw [(vecMul_sliceMatrix y t).2, ht, Pi.smul_apply, smul_eq_mul]

/-- Where an eigenvalue is double with two eigenvectors, it stays so to first order along the
orbits. -/
theorem IsOrbitDirection.eval_tail {y v : Slice (n + 1)} (h : IsOrbitDirection y v) {e : ℂ}
    (he : ∀ a b, (blockPolynomial y a b).eval e = 0) (a b : Fin 2) : (tail v a b).eval e = 0 := by
  obtain ⟨u, hu⟩ := h
  let l : Fin (n + 1) × Fin 2 → ℂ := fun p => if p.2 = a then e ^ (n - p.1.val) else 0
  have hl : l ᵥ* sliceMatrix y = e • l := vecMul_eq_smul he fun j c => by
    simp only [l, mul_ite, mul_zero]
    split_ifs
    · rw [← pow_succ']
      congr 1
      simp
      omega
    · rfl
  have h1 : l ᵥ* (sliceMatrix v - sliceMatrix (0 : Slice (n + 1))) =
      (l ᵥ* u) ᵥ* sliceMatrix y - e • (l ᵥ* u) := by
    rw [hu, vecMul_sub, ← vecMul_vecMul, ← vecMul_vecMul, hl, smul_vecMul]
  have h2 : (l ᵥ* u) ᵥ* sliceMatrix y = e • (l ᵥ* u) := vecMul_eq_smul he fun j c => by
    have h3 := congrFun h1 (j.succ, c)
    rw [vecMul_sub, Pi.sub_apply, (vecMul_sliceMatrix v l).2, (vecMul_sliceMatrix 0 l).2, sub_self,
      Pi.sub_apply, (vecMul_sliceMatrix y _).2] at h3
    exact sub_eq_zero.1 h3.symm
  have h3 := congrFun h1 (0, b)
  rw [h2, sub_self, vecMul_sub, Pi.sub_apply, (vecMul_sliceMatrix v l).1,
    (vecMul_sliceMatrix 0 l).1] at h3
  have h4 : (tail v a b).eval e = ∑ i : Fin (n + 1), v.1 (i, a, b) * e ^ (n - i.val) := by
    have h5 : tail v a b = ∑ i : Fin (n + 1), monomial (n + 1 - 1 - i) (v.1 (i, a, b)) := rfl
    rw [h5, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => eval_monomial
  rw [h4]
  simpa [l, Fintype.sum_prod_type, mul_comm] using h3

/-- A continuous complex function is bounded on a compact set, also finitely many are. -/
theorem exists_forall_norm_coeff_le {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {m : ℕ} {f : P → ℕ → ℂ} (hf : ∀ i, Continuous fun p => f p i) :
    ∃ c : ℝ, ∀ p ∈ K, ∀ i < m, ‖f p i‖ ≤ c := by
  choose c hc using fun i => hK.exists_bound_of_continuousOn (hf i).continuousOn
  refine ⟨∑ i ∈ Finset.range m, |c i|, fun p hp i hi =>
    (hc i p hp).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hi)

variable {α : ℝ} {φ : ℕ → ℂ → ℝ}

/-- **The critical points of the potential on the fibres over a compact set are bounded.** -/
theorem IsSlicePotential.exists_norm_le_fibreEquation (h : IsSlicePotential n α φ)
    (hn : 1 ≤ n) {K : Set (Fin (2 * n) → ℂ)} (hK : IsCompact K) :
    ∃ R : ℝ, ∀ μ ∈ K, ∀ y, fibreEquation n (μ, y) = 0 →
      (∀ v, fderiv ℂ (fun y => fibreEquation n (μ, y)) y v = 0 →
        fderiv ℝ (slicePotential n φ) y v = 0) → ‖y‖ ≤ R := by
  obtain ⟨c, hc⟩ := exists_forall_norm_coeff_le hK (m := 2 * n)
    (f := fun μ i => (∏ j, (X - C (centred μ j))).coeff i) fun i =>
      (contDiff_coeff_prod Finset.univ (fun j => contDiff_centred j) i).continuous
  obtain ⟨R, hR⟩ := h.exists_norm_le_of_critical c
  refine ⟨R, fun μ hμ y hy hcrit => hR y (fun i hi => ?_) fun v hv => hcrit v ?_⟩
  · have h1 := (mem_fibre_iff_fibreEquation hn μ y).2 hy
    rw [← fibre_centred hn] at h1
    have h2 : (sliceMatrix y).charpoly = ∏ j, (X - C (centred μ j)) :=
      h1.trans (by simp [sum_centred hn])
    rw [h2]
    exact hc μ hμ i hi
  · have h1 : (fun y => fibreEquation n (μ, y)) = fun y => adjointQuotient n y -
        fun k : Fin (2 * n - 1) => (∏ j, (X - C (centred μ j))).coeff k := rfl
    rw [h1, fderiv_sub_const]
    funext k
    rw [fderiv_adjointQuotient_apply, hv.coeff_mixedDet, neg_zero, Pi.zero_apply]

/-- **The critical points of the potential on the double loci over a compact set are bounded.** -/
theorem IsSlicePotential.exists_norm_le_locusEquation (h : IsSlicePotential (n + 1) α φ)
    {K : Set (ℂ × (Fin (2 * n) → ℂ))} (hK : IsCompact K) :
    ∃ R : ℝ, ∀ p ∈ K, ∀ y, locusEquation n (p, y) = 0 →
      (∀ v, fderiv ℂ (fun y => locusEquation n (p, y)) y v = 0 →
        fderiv ℝ (slicePotential (n + 1) φ) y v = 0) → ‖y‖ ≤ R := by
  obtain ⟨c, hc⟩ := exists_forall_norm_coeff_le hK (m := 2 * (n + 1))
    (f := fun p i => (∏ j, (X - C (locusRoots p j))).coeff i) fun i => by
      refine (contDiff_coeff_prod (𝕜 := ℂ) (m := 0) Finset.univ (fun j => ?_) i).continuous
      rcases j with j | j
      · exact (contDiff_fst.sub contDiff_locusMean).of_le (by simp)
      · exact (((contDiff_apply ℂ ℂ j).comp contDiff_snd).sub contDiff_locusMean).of_le (by simp)
  obtain ⟨R, hR⟩ := h.exists_norm_le_of_critical c
  refine ⟨R, fun p hp y hy hcrit => hR y (fun i hi => ?_) fun v hv => hcrit v ?_⟩
  · rw [((mem_doubleLocus_iff_locusEquation p y).2 hy).1, ← prod_locusRoots]
    exact hc p hp i hi
  · have h1 : fderiv ℂ (fun y => locusEquation n (p, y)) y v =
        fderiv ℂ (locusEquation n) (p, y) (0, v) := by
      have h := (((contDiff_locusEquation n).differentiable (by simp) (p, y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right p y)).fderiv
      exact congrArg (· v) h
    have h2 : locusMean (0 : ℂ × (Fin (2 * n) → ℂ)) = 0 := by simp [locusMean]
    have h3 : ∀ i, locusRoots (0 : ℂ × (Fin (2 * n) → ℂ)) i = 0 := fun i => by
      rcases i with i | i <;> simp [locusRoots, h2]
    rw [h1, fderiv_locusEquation_apply]
    refine Prod.ext (funext fun a => ?_) (funext fun k => ?_)
    · simp [h2, hv.eval_tail fun a b => congrFun (congrArg Prod.fst hy) (a, b)]
    · simp [h3, hv.coeff_mixedDet]

end SymplecticKhovanov
