import Canon.Lemmas.MainEquivalence.Nilpotency.Residue
import Canon.Lemmas.MainEquivalence.Regular.PrincipalTriple
import Canon.Lemmas.MainEquivalence.Regular.TraceCoordinates

/-!
# Commutators of positive root vectors and simple coordinates

A linear form on the tangent vectors of a reductive group that has coefficients at all simple roots,
and only there, is regular nilpotent. So no combination of positive root vectors annihilates it.

## Main results

* `HopfAlgebra.IsReductive.eq_zero_of_sum_commutator`
-/

noncomputable section

open Matrix WithConv

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Commutators for the convolution product give commutators of matrices. -/
theorem WeightRep.tangentMat_eq_of_toConv {X R : Type*} [AddCommGroup X]
    {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n) [CommRing R] [Algebra k R]
    {u v w : tangentSpace k H R}
    (h : toConv v.1 * toConv w.1 - toConv w.1 * toConv v.1 = toConv u.1) :
    V.tangentMat u = V.tangentMat v * V.tangentMat w - V.tangentMat w * V.tangentMat v := by
  have key (v w : tangentSpace k H R) (i j : Fin n) : (toConv v.1 * toConv w.1).ofConv (V.c i j) =
      (V.tangentMat v * V.tangentMat w) i j := by
    rw [LinearMap.convMul_apply, V.isComatrix.1]
    simp [mul_apply, V.tangentMat_apply]
  ext i j
  refine (congrArg (fun f ↦ f.ofConv (V.c i j)) h.symm).trans ?_
  exact congrArg₂ (· - ·) (key v w i j) (key w v i j)

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} {ι Y : Type*} [Fintype ι] [AddCommGroup Λ] [Module.Finite ℤ Λ] [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} {K : Type u} [Field K] [Algebra k K]

/-- **Commutators of positive root vectors.** A combination of positive root vectors is zero if a
linear form with coefficients at all simple roots, and only there, vanishes on its commutators with
all tangent vectors. -/
theorem IsReductive.eq_zero_of_sum_commutator (hG : IsReductive k H) {g a : ι → K}
    (hg : ∀ i, b.height i = 1 → g i ≠ 0) (ha : ∀ i, ¬ b.IsPos i → a i = 0)
    (h : ∀ v : tangentSpace k H k, ∃ (c : Λ →+ K) (x : ι → K),
      toConv (tangentBaseChange (Algebra.ofId k K) v).1 *
        toConv (bigCellTangent D.isRootHom ((0 : Λ →+ K), a)).1 -
          toConv (bigCellTangent D.isRootHom ((0 : Λ →+ K), a)).1 *
            toConv (tangentBaseChange (Algebra.ofId k K) v).1 =
              toConv (bigCellTangent D.isRootHom (c, x)).1 ∧
      ∑ i with b.height i = 1, g i * x i = 0) : a = 0 := by
  classical
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  obtain ⟨κ, hκ, hκ'⟩ := hG.exists_trace_eq_sum (D := D) hV
  let := D.P.indexNeg
  let s (i : ι) : K := if b.height i = -1 then (algebraMap k K (κ (-i)))⁻¹ * g (-i) else 0
  have hs (i : ι) (hi : b.height i = -1) : s i ≠ 0 := by
    rw [show s i = _ from if_pos hi]
    exact mul_ne_zero (by simpa using hκ _)
      (hg _ (by rw [b.height_reflectionPerm_self, hi, neg_neg]))
  have hN : V.tangentMat (bigCellTangent D.isRootHom ((0 : Λ →+ K), s)) = V.lowering b s := by
    rw [V.tangentMat_bigCellTangent, WeightRep.lowering, Finset.sum_filter]
    refine (congrArg (· + _) (by ext; simp [diagonal])).trans ((zero_add _).trans ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : b.height i = -1
    · rw [if_pos hi]
    · rw [if_neg hi, show s i = 0 from if_neg hi, zero_smul]
  have hMa : ∀ r t, V.tangentMat (bigCellTangent D.isRootHom ((0 : Λ →+ K), a)) r t ≠ 0 →
      0 < V.level b r - V.level b t := fun r t h ↦ by
    rw [V.tangentMat_bigCellTangent, Matrix.add_apply, Matrix.sum_apply] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun i ↦ (a i • (V.rootMat i).map (algebraMap k K)) r t) (by
        simpa [diagonal_apply] using h)
    have hi' : b.IsPos i := of_not_not fun h₀ ↦ hi (by simp [ha i h₀])
    rw [V.level_sub_of_rootMat_ne_zero b (p := i) fun h₀ ↦ hi (by simp [h₀])]
    have := b.isPos_iff.1 hi'
    omega
  have hcomm : Commute (V.tangentMat (bigCellTangent D.isRootHom ((0 : Λ →+ K), a)))
      (V.tangentMat (bigCellTangent D.isRootHom ((0 : Λ →+ K), s))) := by
    obtain ⟨z, hz⟩ := WeightRep.exists_tangentMat_eq_commutator V
      (bigCellTangent D.isRootHom ((0 : Λ →+ K), a)) (bigCellTangent D.isRootHom ((0 : Λ →+ K), s))
    suffices z = 0 by
      rw [this, map_zero] at hz
      exact sub_eq_zero.1 hz.symm
    obtain ⟨m, e, f, he⟩ := hG.exists_forall_sum_trace_smul_eq (D := D) hV K
    rw [← he z]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨c, x, hx, hx'⟩ := h (f i)
    have h₁ := hκ' s x c
    have h₂ : ∑ i, algebraMap k K (κ i) * s (D.P.reflectionPerm i i) * x i = 0 := by
      rw [← hx', Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : D.P.reflectionPerm i i = -i := rfl
      by_cases hi' : b.height i = 1
      · have h₃ : b.height (-i) = -1 := by rw [b.height_reflectionPerm_self, hi']
        rw [if_pos hi', hi, show s (-i) = _ from if_pos h₃, neg_neg,
          mul_inv_cancel_left₀ (by simpa using hκ i)]
      · have h₃ : b.height (-i) ≠ -1 := by rw [b.height_reflectionPerm_self]; omega
        rw [if_neg hi', hi, show s (-i) = _ from if_neg h₃, mul_zero, zero_mul]
    rw [h₂, V.tangentMat_eq_of_toConv hx, mul_sub, trace_sub] at h₁
    have key (A B C : Matrix (Fin n) (Fin n) K) :
        (A * (B * C - C * B)).trace = (C * (A * B)).trace - (C * (B * A)).trace := by
      rw [mul_sub, trace_sub, trace_mul_cycle' A B C, trace_mul_cycle' A C B,
        trace_mul_cycle' B A C]
    rw [hz, key, h₁, zero_smul]
  have hM₀ := V.eq_zero_of_commute_lowering hs (fun _ _ _ ↦ congrFun₂ hN _ _) hMa hcomm
  have h₁ := D.bigCellTangent_injective ((V.tangentMat_injective
    (hM₀.trans (map_zero _).symm)).trans (map_zero _).symm)
  exact congrArg Prod.snd h₁

end HopfAlgebra
