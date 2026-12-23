import Canon.Lemmas.SharedLemmas.Switch.TrigonometricRMatrix.Tensor
import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Formula
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleCayley
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleChain

/-!
# The tensors of triples

The powers of the step of a triple follow the chains of roots, which are no longer than the
dimension. So the operator of the tensor of a triple is the kernel of the family of the triple.

## Main results

* `SharedLemmas.Trigonometric.tensorOperator_trigonometricRMatrix`: the operator of the tensor.
-/

noncomputable section

open Module TensorProduct LieAlgebra LieAlgebra.BelavinDrinfeld LieAlgebra.IsKilling

namespace SharedLemmas.Trigonometric

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {B : LinearMap.BilinForm ℂ g}

/-- The operator in the second leg of the tensor of a triple is the kernel of the family of the
triple. -/
theorem tensorOperator_trigonometricRMatrix (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
    {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)} {e : Dual ℂ H → g}
    {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target} {E F : Option b.support → g}
    (he : IsNormalisedRootVectors B H e)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
    (hϑ : IsTripleIsomorphism T E F ϑ) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hinv : B.lieInvariant g) {r₀ : H ⊗[ℂ] H} (hr₀ : IsCompatibleCartanPart T r₀) (u : ℂ) :
    B.tensorOperator (TensorProduct.comm ℂ g g (trigonometricRMatrix T e ϑ r₀ u)) =
      loopKernel (extendedPeriod b θ) (heightPart b (extendedPeriod b θ))
        (tripleOperator T e ϑ r₀) u := by
  classical
  obtain ⟨a, ha, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hinv
  -- the vector of a root, and its coefficients along a chain
  have hcoeff : ∀ {n : ℤ} {β : H.root}, β ∈ sourceRootsOfDegree T n →
      ∃ c : Option b.support → ℤ, ∑ o, c o = n ∧ 0 < n ∧
        e ((rootSystem H).root β) ∈ rootSpace H (labelSum b θ c : H → ℂ) ∧
        ∀ k, IsSourceChain T k ((rootSystem H).root β) ↔
          ∀ i < k, ∀ o ∉ T.source, (T.pushCoeff^[i] c) o = 0 := fun {n β} hβ ↦ by
    obtain ⟨c, hnn, hc, hsum, hls, hn, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
    exact ⟨c, hsum, hn, by rw [hls]; exact (he β).1, forall_mapsPow_iff hθ hEF hϑ hc hnn hls⟩
  have hne : ∀ {n : ℤ} (_ : 0 < n) (k : ℕ) {c : Option b.support → ℤ} {x : g},
      (∀ i < k, ∀ o ∉ T.source, (T.pushCoeff^[i] c) o = 0) → ∑ o, c o = n →
      x ∈ rootSpace H (labelSum b θ c : H → ℂ) → (tripleStep T e ϑ n ^ k) x = 0 → x = 0 := by
    intro n hn k
    induction k with
    | zero => exact fun _ _ _ h ↦ h
    | succ k ih =>
      intro c x hc hsum hx h0
      have hc0 := hc 0 k.succ_pos
      obtain ⟨h, hstep, hmem⟩ := tripleStep_apply_sourced hθ he hEF hϑ hs hinv hc0 hsum hn hx
      have h1 := ih (fun i hi ↦ hc (i + 1) (by omega)) ((T.sum_pushCoeff_eq hc0).trans hsum) hmem
        (by rwa [pow_succ] at h0)
      exact congrArg Subtype.val (ϑ.toLinearEquiv.map_eq_zero_iff.1 (Subtype.ext (hstep ▸ h1)) :
        (⟨x, h⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) = 0)
  refine tensorOperator_comm_trigonometricRMatrix T ϑ ha hBκ he r₀
    (isLoopCayley_tripleOperator hθ he hEF hϑ hB hs hinv hr₀) (fun n β hβ k ↦ ?_) (fun k β h ↦ ?_) u
  · obtain ⟨c, hsum, hn, hx, hiff⟩ := hcoeff hβ
    split_ifs with h
    · exact (tripleStep_pow_apply hθ he hEF hϑ hs hinv ((hiff k).1 h) hsum hn hx).1
    · exact tripleStep_pow_apply_eq_zero hθ he hEF hϑ hs hinv (mt (hiff k).2 h) hsum hn hx
  · by_contra hk
    obtain ⟨_, rfl, -, d, hd⟩ := h 0 (by omega)
    obtain ⟨c, hsum, hn, hx, hiff⟩ := hcoeff ((mem_sourceRootsOfDegree_iff T).2 ⟨d, hd, rfl⟩)
    have h0 := hne hn (finrank ℂ g) (fun i hi ↦ (hiff k).1 h i (by omega)) hsum hx
      (by rw [tripleStep_pow_finrank hθ he hEF hϑ hs hinv, LinearMap.zero_apply])
    exact zero_ne_one (α := ℂ) (by rw [← (he β).2, h0, map_zero, LinearMap.zero_apply])

end SharedLemmas.Trigonometric

end
