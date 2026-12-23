import Canon.Lemmas.Subfactor.BasicConstructionCommutant
import Canon.Lemmas.Subfactor.BasicConstructionIndexOnSpace
import Canon.Lemmas.Subfactor.IndexBridge
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Lemmas.VonNeumann.DominatedTrace

/-!
# The index of the basic construction

Let `N ≤ M` be factors on a Hilbert space `K`, with `Ω` a cyclic vector for `M` whose vector
state is the trace `τ` of `M` (so that `K` is the standard form `L²(M)`), and let `M` have a
finite Pimsner–Popa basis over `N`. The basic construction `P = ⟨M, e⟩`, with `e` the Jones
projection, is the von Neumann algebra of the operators that commute with the right
multiplications by the elements of `N`
(`TracialVector.mem_adjoin_iff_forall_mul_rmul_comm`).

* `VonNeumannAlgebra.IsTrace.map_mul_eq_of_forall_commute`: a trace `σ` of `P` splits at a
  projection `e` of `P` that commutes with a subfactor `N`: `σ (e * n) = σ e * σ n` on `N`.
* `TracialVector.jonesIndex_eq_of_forall_mul_rmul_comm`: when `P` has a trace, the index of `M`
  in `P` is the index of `N` in `M` (Banica, *Principles of operator algebras*,
  Theorem 13.8 (4)). The trace of `P` has the Markov property `σ (e * m) = [M : N]⁻¹ * τ m`
  on `M`, and the index is then given by `Subfactor.jonesIndex_eq_of_markov`.
-/

open scoped InnerProductSpace ComplexOrder ENNReal NNReal

open Subfactor

namespace VonNeumannAlgebra

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N P : VonNeumannAlgebra K} {σ : (K →L[ℂ] K) → ℂ}

/-- **A trace splits at a projection that commutes with a subfactor.** Let `σ` be a trace of
`P`, let `N ≤ P` be a factor and `e` a projection of `P` that commutes with `N`. Then
`σ (e * n) = σ e * σ n` for every `n` in `N`. -/
theorem IsTrace.map_mul_eq_of_forall_commute (hσ : P.IsTrace σ) (hN : N.IsFactorB)
    (hNP : N ≤ P) {e : K →L[ℂ] K} (he : e ∈ P) (hep : IsStarProjection e)
    (hcomm : ∀ n ∈ N, e * n = n * e) {n : K →L[ℂ] K} (hn : n ∈ N) :
    σ (e * n) = σ e * σ n := by
  have key : ∀ q ∈ P, IsStarProjection q → ∀ x ∈ P, 0 ≤ σ (q * (star x * x)) := by
    intro q hq hqp x hx
    have h2 : star (x * q) * (x * q) = q * (star x * x) * q := by
      rw [star_mul, hqp.isSelfAdjoint.star_eq]
      simp only [mul_assoc]
    have h1 : σ (q * (star x * x)) = σ (star (x * q) * (x * q)) := by
      rw [h2, hσ.mul_comm (mul_mem hq (mul_mem (star_mem hx) hx)) hq, ← mul_assoc q q,
        hqp.isIdempotentElem.eq]
    rw [h1]
    exact hσ.star_mul_self_nonneg (mul_mem hx hq)
  let χ : N.toStarSubalgebra →ₗ[ℂ] ℂ :=
    { toFun := fun x => σ (e * (x : K →L[ℂ] K))
      map_add' := fun x y => by
        show σ (e * ((x : K →L[ℂ] K) + (y : K →L[ℂ] K))) = _
        rw [mul_add, hσ.map_add (mul_mem he (hNP x.2)) (mul_mem he (hNP y.2))]
      map_smul' := fun c x => by
        show σ (e * (c • (x : K →L[ℂ] K))) = _
        rw [mul_smul_comm, hσ.map_smul c (mul_mem he (hNP x.2))]
        rfl }
  have hχ : ∀ x y, χ (x * y) = χ (y * x) := by
    intro x y
    show σ (e * ((x : K →L[ℂ] K) * (y : K →L[ℂ] K))) =
      σ (e * ((y : K →L[ℂ] K) * (x : K →L[ℂ] K)))
    rw [← mul_assoc, hσ.mul_comm (mul_mem he (hNP x.2)) (hNP y.2), ← mul_assoc,
      ← hcomm _ y.2, mul_assoc]
  have hpos : ∀ x : N.toStarSubalgebra, ∃ r : ℝ, 0 ≤ r ∧
      r ≤ (σ (star (x : K →L[ℂ] K) * x)).re ∧ χ (star x * x) = r := by
    intro x
    have hxP : (x : K →L[ℂ] K) ∈ P := hNP x.2
    have h1 := key e he hep x hxP
    have h2 := key (1 - e) (sub_mem (one_mem P) he) hep.one_sub x hxP
    have h3 : σ (star (x : K →L[ℂ] K) * x) = σ (e * (star (x : K →L[ℂ] K) * x)) +
        σ ((1 - e) * (star (x : K →L[ℂ] K) * x)) := by
      rw [← hσ.map_add (mul_mem he (mul_mem (star_mem hxP) hxP))
        (mul_mem (sub_mem (one_mem P) he) (mul_mem (star_mem hxP) hxP)), ← add_mul,
        add_sub_cancel, one_mul]
    rw [Complex.nonneg_iff] at h1 h2
    refine ⟨(σ (e * (star (x : K →L[ℂ] K) * x))).re, h1.1, ?_, ?_⟩
    · rw [h3, Complex.add_re]
      linarith [h2.1]
    · show σ (e * (star (x : K →L[ℂ] K) * x)) = _
      exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1.2.symm)
  have h := (hσ.of_le hNP).eq_smul_of_le hN χ hχ hpos ⟨n, hn⟩
  have h1 : χ 1 = σ e := by
    show σ (e * 1) = σ e
    rw [mul_one]
  rw [h1] at h
  exact h

end VonNeumannAlgebra

open VonNeumannAlgebra

namespace TracialVector

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M P : VonNeumannAlgebra K} {Ω : K} {τ σ : (K →L[ℂ] K) → ℂ}

/-- **The index of the basic construction** (Banica, Theorem 13.8 (4), `[C : B] = [B : A]`).
Let `N ≤ M` be factors, `τ` the trace of `M` and `Ω` a cyclic vector for `M` whose vector state
is `τ`, so that the Hilbert space is `L²(M)`; let `M` have a finite Pimsner–Popa basis over `N`.
Let `P` be the basic construction: the von Neumann algebra of the operators that commute with
the right multiplications by the elements of `N`, and let `P` have a trace. Then the index of
`M` in `P` is the index of `N` in `M`. -/
theorem jonesIndex_eq_of_forall_mul_rmul_comm (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hτ : M.IsTrace τ) (hNM : N ≤ M) (hcyc : IsCyclic M Ω) (hΩ : ∀ x ∈ M, ⟪Ω, x Ω⟫_ℂ = τ x)
    {n : ℕ} {b : Fin n → K →L[ℂ] K} (hb : IsQuasiBasis M (traceExpectation N τ) b)
    (hP : ∀ S : K →L[ℂ] K, S ∈ P ↔ ∀ a ∈ N, S * rmul M Ω a = rmul M Ω a * S)
    (hσ : P.IsTrace σ) : jonesIndex M P = jonesIndex N M := by
  have htr : IsTracial M Ω := fun x hx y hy => by
    rw [hΩ _ (mul_mem hx hy), hΩ _ (mul_mem hy hx), hτ.mul_comm hx hy]
  have hbal := htr.isBalanced
  have hE := hτ.isExpectation_traceExpectation hNM
  have hEτ : ∀ x ∈ M, τ (traceExpectation N τ x) = τ x := fun x hx =>
    hτ.traceExpectation_trace hNM hx
  have hEΩ : ∀ x ∈ M, ⟪Ω, traceExpectation N τ x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ := fun x hx => by
    rw [hΩ _ (hE.map_mem' hx), hΩ x hx, hEτ x hx]
  have hK : Nontrivial K := nontrivial_of_isTrace hτ
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hM hE
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : K →L[ℂ] K) := hr
  have hindex : jonesIndex N M = ENNReal.ofReal r :=
    jonesIndex_eq_of_isQuasiBasis_of_isFactor hN hE hτ hEτ hb hr'
  -- the algebra `P` contains `M` and the Jones projection, and is spanned by the `x * e * y`
  have hcomm : ∀ a ∈ N, ∀ x ∈ M, x * rmul M Ω a = rmul M Ω a * x := fun a ha x hx =>
    VonNeumannAlgebra.mem_commutant_iff.mp (rmul_mem_commutant hcyc hbal (hNM ha)) x hx
  have hMP : M ≤ P := fun x hx => (hP x).2 fun a ha => hcomm a ha x hx
  have heP : expProj N Ω ∈ P := (hP _).2 fun a ha => expProj_mul_rmul_comm hcyc htr hNM ha
  have hspan : ∀ S ∈ P, S ∈ Submodule.span ℂ
      {z : K →L[ℂ] K | ∃ x ∈ M, ∃ y ∈ M, z = x * expProj N Ω * y} := fun S hS =>
    (forall_mul_rmul_comm_iff_mem_span hcyc htr hE hEΩ hb).1 ((hP S).1 hS)
  have hστ : ∀ x ∈ M, σ x = τ x := fun x hx => IsTrace.eq_of_isFactor hM hτ (hσ.of_le hMP) hx
  -- the Markov property of the trace of `P`
  have hep := isStarProjection_expProj N Ω
  have heN : ∀ a ∈ N, expProj N Ω * a = a * expProj N Ω := fun a ha =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (expProj_mem_commutant N Ω) a ha).symm
  have hmarkovN : ∀ a ∈ N, σ (expProj N Ω * a) = σ (expProj N Ω) * τ a := fun a ha => by
    rw [hσ.map_mul_eq_of_forall_commute hN (hNM.trans hMP) heP hep heN ha, hστ a (hNM ha)]
  have hmarkov : ∀ m ∈ M, σ (expProj N Ω * m) = σ (expProj N Ω) * τ m := by
    intro m hm
    have h1 : σ (expProj N Ω * m) = σ (expProj N Ω * m * expProj N Ω) := by
      rw [hσ.mul_comm (mul_mem heP (hMP hm)) heP, ← mul_assoc, expProj_mul_self]
    rw [h1, expProj_mul_mul_expProj hE hEΩ hm, ← heN _ (hE.map_mem hm),
      hmarkovN _ (hE.map_mem hm), hEτ m hm]
  have hσe : σ (expProj N Ω) * ((r : ℝ) : ℂ) = 1 := by
    have h1 := sum_mul_expProj_mul_star hcyc hE hEΩ hb
    have h2 : ∀ i, σ (b i * expProj N Ω * star (b i)) =
        σ (expProj N Ω) * τ (b i * star (b i)) := by
      intro i
      have hbi := hb.mem i
      rw [mul_assoc, hσ.mul_comm (hMP hbi) (mul_mem heP (hMP (star_mem hbi))), mul_assoc,
        hmarkov _ (mul_mem (star_mem hbi) hbi), hτ.mul_comm (star_mem hbi) hbi]
    have h3 := congrArg σ h1
    rw [hσ.map_sum _ _ (fun i _ => mul_mem (mul_mem (hMP (hb.mem i)) heP)
      (hMP (star_mem (hb.mem i)))), hσ.map_one, Finset.sum_congr rfl fun i _ => h2 i,
      ← Finset.mul_sum, ← hτ.map_sum _ _ (fun i _ => mul_mem (hb.mem i) (star_mem (hb.mem i))),
      hr', hτ.map_smul _ (one_mem M), hτ.map_one, mul_one] at h3
    exact h3
  have hr0 : (0 : ℝ) < r := by
    refine NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr fun h0 => ?_)
    rw [h0] at hσe
    simp at hσe
  have hσe' : σ (expProj N Ω) = (((r : ℝ) : ℂ))⁻¹ := eq_inv_of_mul_eq_one_left hσe
  -- the index, from the Markov property
  rw [hindex]
  refine Subfactor.jonesIndex_eq_of_markov hM hMP hE hb hep (expProj_mem_commutant N Ω) heP
    (fun x hx => expProj_mul_mul_expProj hE hEΩ hx) (sum_mul_expProj_mul_star hcyc hE hEΩ hb)
    hspan hσ hr0 fun x hx => ?_
  rw [hσ.mul_comm (hMP hx) heP, hmarkov x hx, hσe', hστ x hx, Complex.ofReal_inv]

end TracialVector
