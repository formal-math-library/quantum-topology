import Canon.Analysis.VonNeumannAlgebra.Subfactor.Index
import Canon.Lemmas.Subfactor.CouplingConstant
import Canon.Lemmas.Subfactor.BasicConstructionIndexOnSpace
import Canon.Lemmas.Subfactor.FiniteIndexExpectation
import Canon.Lemmas.Subfactor.StandardFormBasis

/-!
# The coupling constant of `L²(M)` over `N` is the Jones index

For factors `N ≤ M` and a trace `τ` of `M`, an isometry of `L²(M, τ)` into `ℓ²(ℕ) ⊗ L²(N, τ)`
that commutes with `N` gives coordinates of the standard form of `M` over `N`
(`VonNeumannAlgebra.IsModuleEmbedding.exists_isCoordinates`), and a finite Pimsner–Popa basis
gives such an isometry (`VonNeumannAlgebra.exists_isModuleEmbedding_of_isQuasiBasis`). Hence
`VonNeumannAlgebra.subfactorIndex N M = VonNeumannAlgebra.jonesIndex N M`
(`VonNeumannAlgebra.subfactorIndex_eq_jonesIndex_of_isFactor`).
-/

open scoped InnerProductSpace ENNReal
open Subfactor

universe u v

namespace TracialData

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable (D : TracialData H₀)

/-- A linear map on the algebra that preserves the two-norm extends to an isometry of the Hilbert
space of the tracial data. -/
theorem exists_linearIsometry {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (f : D.alg →ₗ[ℂ] K) (hf : ∀ a, ‖f a‖ = ‖D.vec a‖) :
    ∃ W : D.Space →ₗᵢ[ℂ] K, ∀ a, W (D.vec a) = f a := by
  let g : D.Pre →ₗ[ℂ] K :=
    { toFun := fun x => f (D.ofPre x)
      map_add' := fun x y => f.map_add (D.ofPre x) (D.ofPre y)
      map_smul' := fun c x => f.map_smul c (D.ofPre x) }
  let e : D.Pre →ₗ[ℂ] D.Space :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := D.Pre)).toLinearMap
  have hdense : DenseRange e := D.denseRange_vec
  have hnorm : ∀ x : D.Pre, ‖g x‖ ≤ 1 * ‖e x‖ := fun x =>
    (one_mul ‖e x‖).symm ▸ (hf (D.ofPre x)).le
  have hW : ∀ a : D.alg, g.extendOfNorm e (D.vec a) = f a := fun a =>
    LinearMap.extendOfNorm_eq hdense ⟨1, hnorm⟩ (D.toPre a)
  have hiso : ∀ ξ : D.Space, ‖g.extendOfNorm e ξ‖ = ‖ξ‖ := fun ξ =>
    D.denseRange_vec.induction_on ξ (isClosed_eq (by fun_prop) continuous_norm)
      (fun a => by rw [hW, hf])
  exact ⟨⟨(g.extendOfNorm e).toLinearMap, hiso⟩, hW⟩

end TracialData

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- The squared norm of `x` in `L²(M, τ)` is the value of `τ` at `star x * x`. -/
theorem IsTrace.ofReal_norm_vec_sq (hτ : M.IsTrace τ) (x : hτ.tracialData.alg) :
    ((‖hτ.tracialData.vec x‖ ^ 2 : ℝ) : ℂ) =
      τ (star (x : H →L[ℂ] H) * (x : H →L[ℂ] H)) := by
  have h := hτ.tracialData.inner_vec x x
  rw [inner_self_eq_norm_sq_to_K] at h
  push_cast
  exact h

/-- The vector of `x` in `L²(M, τ)` has the norm of `x Ω` in the standard form of `M`. -/
theorem IsTrace.norm_vec_eq (hτ : M.IsTrace τ) {Ξ : lp (fun _ : ℕ => H) 2}
    {L : VonNeumannAlgebra H} (hL : M ≤ L) (hΞ : ∀ x ∈ M, τ x = vecSum Ξ x)
    (x : hτ.tracialData.alg) :
    ‖gnsRep L Ξ (x : H →L[ℂ] H) (gnsVec L Ξ)‖ = ‖hτ.tracialData.vec x‖ := by
  have hx : (x : H →L[ℂ] H) ∈ M := x.2
  have h := inner_gnsRep_gnsVec L Ξ (hL hx) (hL hx)
  rw [← hΞ _ (mul_mem (star_mem hx) hx), ← hτ.ofReal_norm_vec_sq, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖gnsRep L Ξ (x : H →L[ℂ] H) (gnsVec L Ξ)‖ ^ 2 = ‖hτ.tracialData.vec x‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    push_cast
    simpa using h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

/-- The map `x ↦ x Ω` of a subalgebra into the standard form, as an isometry of its `L²` space
that intertwines the actions. -/
theorem IsTrace.exists_gnsIsometry (hτ : N.IsTrace τ) (hNM : N ≤ M)
    {Ξ : lp (fun _ : ℕ => H) 2} (hΞ : ∀ x ∈ N, τ x = vecSum Ξ x) :
    ∃ W : hτ.tracialData.Space →ₗᵢ[ℂ] gnsSpace M Ξ,
      (∀ a : hτ.tracialData.alg, W (hτ.tracialData.vec a) = gnsRep M Ξ a (gnsVec M Ξ)) ∧
      ∀ (a : hτ.tracialData.alg) (η : hτ.tracialData.Space),
        W (hτ.tracialData.rep a η) = gnsRep M Ξ a (W η) := by
  let f : hτ.tracialData.alg →ₗ[ℂ] gnsSpace M Ξ :=
    { toFun := fun a => gnsRep M Ξ (a : H →L[ℂ] H) (gnsVec M Ξ)
      map_add' := fun a b => by
        show gnsRep M Ξ ((a : H →L[ℂ] H) + (b : H →L[ℂ] H)) (gnsVec M Ξ) = _
        rw [gnsRep_add, add_apply]
      map_smul' := fun c a => by
        show gnsRep M Ξ (c • (a : H →L[ℂ] H)) (gnsVec M Ξ) = _
        rw [gnsRep_smul, smul_apply]
        rfl }
  obtain ⟨W, hW⟩ := hτ.tracialData.exists_linearIsometry f (hτ.norm_vec_eq hNM hΞ)
  refine ⟨W, hW, fun a η => ?_⟩
  refine hτ.tracialData.denseRange_vec.induction_on η
    (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  rw [TracialData.rep_vec, hW, hW]
  show gnsRep M Ξ ((a : H →L[ℂ] H) * (b : H →L[ℂ] H)) (gnsVec M Ξ) = _
  rw [gnsRep_mul M Ξ _ (hNM b.2), mul_apply_eq_comp]
  rfl

/-- An isometry of `L²(M, τ)` that commutes with `N` gives coordinates of the standard form of
`M` over the image of `N`, whose total squared norm is the trace of the range projection. -/
theorem IsModuleEmbedding.exists_isCoordinates {hτ : M.IsTrace τ} {hNM : N ≤ M}
    {u : hτ.tracialData.Space →ₗᵢ[ℂ] lp (fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) 2}
    (hu : IsModuleEmbedding hτ hNM u) {Ξ : lp (fun _ : ℕ => H) 2}
    (hΞ : ∀ x ∈ M, τ x = vecSum Ξ x) (hf : ∀ a ∈ M, ampApply Ξ a = 0 → a = 0) :
    ∃ (ξ : ℕ → gnsSpace M Ξ) (c : ℕ → gnsSpace M Ξ → gnsSpace M Ξ),
      TracialVector.IsCoordinates (gnsImage M Ξ N) (gnsVec M Ξ) ξ c ∧
        ∑' n, ‖ξ n‖ₑ ^ 2 = rangeTrace hτ hNM u := by
  have htr : ∀ a ∈ M, ∀ b ∈ M, vecSum Ξ (a * b) = vecSum Ξ (b * a) := fun a ha b hb => by
    rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]
  obtain ⟨W, hWv, hWr⟩ := hτ.exists_gnsIsometry le_rfl hΞ
  obtain ⟨J, hJv, hJr⟩ := (hτ.of_le hNM).exists_gnsIsometry hNM fun x hx => hΞ x (hNM hx)
  have hclosed : IsClosed (Set.range W) :=
    (W.isometry.isUniformInducing.isComplete_range).isClosed
  have hsurj : Function.Surjective W := by
    intro v
    have hsub : {v : gnsSpace M Ξ | ∃ x ∈ M, gnsRep M Ξ x (gnsVec M Ξ) = v} ⊆ Set.range W := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hτ.tracialData.vec ⟨x, hx⟩, hWv ⟨x, hx⟩⟩
    exact closure_minimal hsub hclosed (dense_gnsRep_gnsVec M Ξ v)
  let U : hτ.tracialData.Space ≃ₗᵢ[ℂ] gnsSpace M Ξ := LinearIsometryEquiv.ofSurjective W hsurj
  have hU : ∀ v, U v = W v := fun v => rfl
  let p : ℕ → hτ.tracialData.Space := fun n =>
    ContinuousLinearMap.adjoint u.toContinuousLinearMap (lp.single 2 n (hτ.of_le hNM).tracialData.Ω)
  refine ⟨fun n => U (p n), fun n η => J (u (U.symm η) n), ⟨fun n η a ha => ?_, fun n η => ?_,
    fun η => ?_⟩, tsum_congr fun n => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (mem_gnsImage_iff htr hf hNM).mp ha
    set y := U.symm η
    set kN : (hτ.of_le hNM).tracialData.alg := ⟨k, hk⟩
    set kM : hτ.tracialData.alg := ⟨k, hNM hk⟩
    have hstar : u (hτ.tracialData.rep (star kM) y) n = (hτ.of_le hNM).tracialData.rep (star kN) (u y n) :=
      hu (star k) (star_mem hk) y n
    calc ⟪gnsRep M Ξ k (gnsVec M Ξ), J (u y n)⟫_ℂ
        = ⟪(hτ.of_le hNM).tracialData.vec kN, u y n⟫_ℂ := by
          rw [← J.inner_map_map, hJv kN]
      _ = ⟪(hτ.of_le hNM).tracialData.Ω, (hτ.of_le hNM).tracialData.rep (star kN) (u y n)⟫_ℂ := by
          rw [← (hτ.of_le hNM).tracialData.rep_Ω kN, (hτ.of_le hNM).tracialData.rep_star, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪p n, hτ.tracialData.rep (star kM) y⟫_ℂ := by
          rw [← hstar, ContinuousLinearMap.adjoint_inner_left]
          exact (lp.inner_single_left (𝕜 := ℂ)
            (G := fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) n _ _).symm
      _ = ⟪gnsRep M Ξ k (U (p n)), η⟫_ℂ := by
          rw [hτ.tracialData.rep_star, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right, ← U.inner_map_map, U.apply_symm_apply, hU,
            hU, hWr kM]
  · show TracialVector.expProj _ _ (J (u (U.symm η) n)) = J (u (U.symm η) n)
    refine (hτ.of_le hNM).tracialData.denseRange_vec.induction_on (u (U.symm η) n)
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
    rw [hJv]
    exact TracialVector.expProj_apply_of_mem (gnsRep_mem_gnsImage a.2)
  · rw [show (‖η‖ₑ : ℝ≥0∞) = ‖u (U.symm η)‖ₑ by
        rw [← ofReal_norm, ← ofReal_norm, u.norm_map, LinearIsometryEquiv.norm_map],
      ← TracialVector.tsum_enorm_sq_eq]
    exact tsum_congr fun n => by rw [← ofReal_norm, ← ofReal_norm, J.norm_map]
  · rw [← ofReal_norm, ← ofReal_norm, U.norm_map]

/-- A finite Pimsner–Popa basis of `M` over `N` for the trace-preserving expectation, with
`∑ i, b i * star (b i) = r • 1`, gives an isometry of `L²(M, τ)` that commutes with `N` and whose
range projection has trace `r`. -/
theorem exists_isModuleEmbedding_of_isQuasiBasis (hτ : M.IsTrace τ) (hNM : N ≤ M) {m : ℕ}
    {b : Fin m → H →L[ℂ] H} (hb : IsQuasiBasis M (traceExpectation N τ) b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) :
    ∃ u, IsModuleEmbedding hτ hNM u ∧ rangeTrace hτ hNM u = ENNReal.ofReal r := by
  classical
  set E := traceExpectation N τ with hEdef
  have hE : IsExpectation N M E := hτ.isExpectation_traceExpectation hNM
  let b' : ℕ → H →L[ℂ] H := fun k => if h : k < m then b ⟨k, h⟩ else 0
  have hb'i : ∀ i : Fin m, b' i = b i := fun i => by simp [b', i.2]
  have hb' : ∀ k, b' k ∈ M := fun k => by
    by_cases h : k < m
    · simpa [b', h] using hb.mem ⟨k, h⟩
    · simp [b', h]
  have hexp : ∀ x ∈ M, ∑ k ∈ Finset.range m, b' k * E (star (b' k) * x) = x := fun x hx => by
    rw [← Fin.sum_univ_eq_sum_range (fun k => b' k * E (star (b' k) * x))]
    simp only [hb'i]
    exact hb.expansion hx
  let g : ℕ → hτ.tracialData.alg →ₗ[ℂ] (hτ.of_le hNM).tracialData.Space := fun k =>
    { toFun := fun x => (hτ.of_le hNM).tracialData.vec ⟨E ((x : H →L[ℂ] H) * b' k), hE.map_mem (mul_mem x.2 (hb' k))⟩
      map_add' := fun x y => by
        rw [← (hτ.of_le hNM).tracialData.vec_add]
        congr 1
        apply Subtype.ext
        show E (((x : H →L[ℂ] H) + y) * b' k) = _
        rw [add_mul, hE.map_add (mul_mem x.2 (hb' k)) (mul_mem y.2 (hb' k))]
        rfl
      map_smul' := fun c x => by
        rw [← (hτ.of_le hNM).tracialData.vec_smul]
        congr 1
        apply Subtype.ext
        show E ((c • (x : H →L[ℂ] H)) * b' k) = _
        rw [smul_mul_assoc, hE.map_smul c (mul_mem x.2 (hb' k))]
        rfl }
  let f : hτ.tracialData.alg →ₗ[ℂ] lp (fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) 2 :=
    ∑ k ∈ Finset.range m, (lp.lsingle (𝕜 := ℂ) (E := fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) 2 k).comp (g k)
  have hfx : ∀ x, f x = ∑ k ∈ Finset.range m, lp.single 2 k (g k x) := fun x => by
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  have hfn : ∀ x n, f x n = if n ∈ Finset.range m then g n x else 0 := fun x n => by
    rw [hfx, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_single, Pi.single_apply]
    rw [Finset.sum_ite_eq]
  have hterm : ∀ (x : H →L[ℂ] H) (hx : x ∈ M) (k : ℕ),
      τ (star (E (x * b' k)) * E (x * b' k)) = τ (x * (b' k * E (star (b' k) * star x))) := by
    intro x hx k
    have hxb : x * b' k ∈ M := mul_mem hx (hb' k)
    have hEx : E (x * b' k) ∈ N := hE.map_mem hxb
    have hEst : star (E (x * b' k)) = E (star (b' k) * star x) := by
      rw [← hE.map_star hxb, star_mul]
    rw [hτ.mul_comm (star_mem (hE.le hEx)) (hE.le hEx),
      hτ.traceExpectation_mul hNM hxb (star_mem hEx), hEst, mul_assoc]
  have hnorm : ∀ x, ‖f x‖ = ‖hτ.tracialData.vec x‖ := by
    intro x
    have hx : (x : H →L[ℂ] H) ∈ M := x.2
    have h1 : ‖f x‖ ^ 2 = ∑ k ∈ Finset.range m, ‖g k x‖ ^ 2 := by
      rw [hfx]
      have := lp.norm_sum_single (p := 2) (E := fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) (by norm_num)
        (fun k => g k x) (Finset.range m)
      simpa using this
    have h2 : ((‖f x‖ ^ 2 : ℝ) : ℂ) = ((‖hτ.tracialData.vec x‖ ^ 2 : ℝ) : ℂ) := by
      rw [h1, Complex.ofReal_sum, hτ.ofReal_norm_vec_sq, hτ.mul_comm (star_mem hx) hx]
      conv_rhs => rw [← hexp _ (star_mem hx), Finset.mul_sum]
      rw [hτ.map_sum _ _ fun k _ => mul_mem hx (mul_mem (hb' k)
        (hE.map_mem' (mul_mem (star_mem (hb' k)) (star_mem hx))))]
      exact Finset.sum_congr rfl fun k _ =>
        ((hτ.of_le hNM).ofReal_norm_vec_sq _).trans (hterm x hx k)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective h2)
  obtain ⟨u, hu⟩ := hτ.tracialData.exists_linearIsometry f hnorm
  refine ⟨u, fun a ha η n => ?_, ?_⟩
  · have hcont : Continuous fun η : hτ.tracialData.Space => u η n :=
      ((lp.evalCLM (𝕜 := ℂ) (E := fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) (p := 2) n).continuous).comp
        u.continuous
    refine hτ.tracialData.denseRange_vec.induction_on η
      (isClosed_eq (hcont.comp (by fun_prop)) ((by fun_prop : Continuous _).comp hcont))
      fun x => ?_
    rw [TracialData.rep_vec, hu, hu, hfn, hfn]
    by_cases hn : n ∈ Finset.range m
    · rw [if_pos hn, if_pos hn]
      show (hτ.of_le hNM).tracialData.vec _ = (hτ.of_le hNM).tracialData.rep _ ((hτ.of_le hNM).tracialData.vec _)
      rw [TracialData.rep_vec]
      congr 1
      apply Subtype.ext
      show E (a * (x : H →L[ℂ] H) * b' n) = a * E ((x : H →L[ℂ] H) * b' n)
      rw [mul_assoc, hE.map_mul_left ha (mul_mem x.2 (hb' n))]
    · rw [if_neg hn, if_neg hn, map_zero]
  · have hp : ∀ n, ContinuousLinearMap.adjoint u.toContinuousLinearMap (lp.single 2 n (hτ.of_le hNM).tracialData.Ω) =
        hτ.tracialData.vec ⟨star (b' n), star_mem (hb' n)⟩ := by
      intro n
      refine ext_inner_right ℂ fun η => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      refine hτ.tracialData.denseRange_vec.induction_on η (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
      show ⟪lp.single 2 n (hτ.of_le hNM).tracialData.Ω, u (hτ.tracialData.vec x)⟫_ℂ = _
      rw [lp.inner_single_left, hu, hfn, TracialData.inner_vec]
      have hx : (x : H →L[ℂ] H) ∈ M := x.2
      show _ = τ (star (star (b' n)) * (x : H →L[ℂ] H))
      rw [star_star, hτ.mul_comm (hb' n) hx]
      by_cases hn : n ∈ Finset.range m
      · rw [if_pos hn]
        show ⟪(hτ.of_le hNM).tracialData.Ω, (hτ.of_le hNM).tracialData.vec _⟫_ℂ = _
        rw [TracialData.Ω, TracialData.inner_vec, star_one, one_mul]
        exact hτ.traceExpectation_trace hNM (mul_mem hx (hb' n))
      · rw [if_neg hn, inner_zero_right]
        have : b' n = 0 := by
          simp only [b', Finset.mem_range] at hn ⊢
          simp [hn]
        rw [this, mul_zero, hτ.map_zero]
    have h0 : ∀ n, n ∉ Finset.range m →
        ‖hτ.tracialData.vec ⟨star (b' n), star_mem (hb' n)⟩‖ₑ ^ 2 = 0 := fun n hn => by
      have hb0 : b' n = 0 := by
        simp only [b', Finset.mem_range] at hn ⊢
        simp [hn]
      have hz : (⟨star (b' n), star_mem (hb' n)⟩ : hτ.tracialData.alg) = 0 :=
        Subtype.ext ((congrArg star hb0).trans (star_zero _))
      have hv : hτ.tracialData.vec (0 : hτ.tracialData.alg) = 0 := by simpa using hτ.tracialData.vec_smul 0 (0 : hτ.tracialData.alg)
      rw [hz, hv]
      simp
    unfold rangeTrace
    simp only [hp]
    rw [tsum_eq_sum h0]
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
    congr 1
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum]
    have hsum : ∑ k ∈ Finset.range m, b' k * star (b' k) = (r : ℂ) • (1 : H →L[ℂ] H) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => b' k * star (b' k))]
      simp only [hb'i]
      exact hr
    calc ∑ k ∈ Finset.range m,
          ((‖hτ.tracialData.vec ⟨star (b' k), star_mem (hb' k)⟩‖ ^ 2 : ℝ) : ℂ)
        = ∑ k ∈ Finset.range m, τ (b' k * star (b' k)) :=
          Finset.sum_congr rfl fun k _ => by rw [hτ.ofReal_norm_vec_sq, star_star]
      _ = (r : ℂ) := by
          rw [← hτ.map_sum _ _ fun k _ => mul_mem (hb' k) (star_mem (hb' k)), hsum,
            hτ.map_smul _ (one_mem M), hτ.map_one, mul_one]

/-- An isometry of `L²(M, τ)` that commutes with `N` and has finite trace of its range projection
makes the Jones index finite, for factors `N ≤ M`. -/
theorem IsModuleEmbedding.jonesIndex_ne_top {hτ : M.IsTrace τ} {hNM : N ≤ M}
    {u : hτ.tracialData.Space →ₗᵢ[ℂ] lp (fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) 2}
    (hu : IsModuleEmbedding hτ hNM u) (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hfin : rangeTrace hτ hNM u ≠ ⊤) : jonesIndex N M ≠ ⊤ := by
  obtain ⟨Ξ, hΞ, hf⟩ := hτ.exists_vecSum
  have htr : ∀ a ∈ M, ∀ b ∈ M, vecSum Ξ (a * b) = vecSum Ξ (b * a) := fun a ha b hb => by
    rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]
  have h1 : vecSum Ξ 1 = 1 := by rw [← hΞ 1 (one_mem M), hτ.map_one]
  obtain ⟨ξ, c, hc, hsum⟩ := hu.exists_isCoordinates hΞ hf
  have hNMK : gnsImage M Ξ N ≤ gnsImage M Ξ M := gnsImage_mono hNM
  have hτK := isTrace_gnsImage (M := M) htr hf h1
  have hEK := hτK.isExpectation_traceExpectation hNMK
  obtain ⟨n, bK, hbK⟩ := hc.exists_isQuasiBasis (isFactor_gnsImage_of_le htr hf hNM hN)
    (isFactor_gnsImage htr hf hM) (norm_gnsVec h1) isCyclic_gnsImage (isTracial_gnsImage htr hf)
    hEK (fun x hx => hτK.traceExpectation_trace hNMK hx) (by rw [hsum]; exact hfin)
  choose b hbM hb using fun i => (mem_gnsImage_self_iff htr hf).mp (hbK.mem i)
  have hE := hτ.isExpectation_traceExpectation hNM
  have hquasi : IsQuasiBasis M (traceExpectation N τ) b := by
    refine ⟨hbM, fun x hx => ?_⟩
    have hmem : ∀ i, star (b i) * x ∈ M := fun i => mul_mem (star_mem (hbM i)) hx
    refine eq_of_gnsRep_eq hf
      (sum_mem fun i _ => mul_mem (hbM i) (hE.map_mem' (hmem i))) hx ?_
    rw [gnsRep_sum, ← hbK.expansion (gnsRep_mem_gnsImage hx)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gnsRep_mul M Ξ _ (hE.map_mem' (hmem i)),
      ← traceExpectation_gnsRep hΞ htr hf h1 hE (fun y hy => hτ.traceExpectation_trace hNM hy)
        (hmem i), gnsRep_mul M Ξ _ hx, gnsRep_star, hb i]
  exact hquasi.jonesIndex_ne_top hE (hτ.of_le hNM)

/-- For factors `N ≤ M`, every isometry of `L²(M, τ)` that commutes with `N` has the Jones
index as the trace of its range projection. -/
theorem IsModuleEmbedding.rangeTrace_eq {hτ : M.IsTrace τ} {hNM : N ≤ M}
    {u : hτ.tracialData.Space →ₗᵢ[ℂ] lp (fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) 2}
    (hu : IsModuleEmbedding hτ hNM u) (hN : N.IsFactorB) (hM : M.IsFactorB) :
    rangeTrace hτ hNM u = jonesIndex N M := by
  by_cases h : jonesIndex N M = ⊤
  · by_contra hne
    exact hu.jonesIndex_ne_top hN hM (by rwa [← h]) h
  · obtain ⟨n, b, r, -, hb, hr, hj⟩ := exists_isQuasiBasis_sum_mul_star_eq hN hM hNM hτ h
    obtain ⟨u₀, hu₀, h₀⟩ := exists_isModuleEmbedding_of_isQuasiBasis hτ hNM hb hr
    obtain ⟨Ξ, hΞ, hf⟩ := hτ.exists_vecSum
    obtain ⟨ξ, c, hc, hs⟩ := hu.exists_isCoordinates hΞ hf
    obtain ⟨ζ, d, hd, hs₀⟩ := hu₀.exists_isCoordinates hΞ hf
    have htr : ∀ a ∈ M, ∀ b ∈ M, vecSum Ξ (a * b) = vecSum Ξ (b * a) := fun a ha b hb => by
      rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]
    rw [hj, ← h₀, ← hs, ← hs₀]
    exact hc.tsum_eq hd fun a ha =>
      (isTracial_gnsImage htr hf).isBalanced a (gnsImage_mono hNM ha)

/-- **The coupling constant of `L²(M)` over `N` is the Jones index**, for factors `N ≤ M` with a
trace of `M`. -/
theorem subfactorIndex_eq_jonesIndex_of_isFactor (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hτ₀ : M.IsTrace τ) (hNM : N ≤ M) : subfactorIndex N M = jonesIndex N M := by
  refine le_antisymm ?_ ?_
  · by_cases h : jonesIndex N M = ⊤
    · rw [h]
      exact le_top
    · obtain ⟨n, b, r, -, hb, hr, hj⟩ := exists_isQuasiBasis_sum_mul_star_eq hN hM hNM hτ₀ h
      obtain ⟨u₀, hu₀, h₀⟩ := exists_isModuleEmbedding_of_isQuasiBasis hτ₀ hNM hb hr
      rw [hj, ← h₀]
      exact iInf_le_of_le τ (iInf_le_of_le hτ₀ (iInf_le_of_le hNM
        (iInf_le_of_le u₀ (iInf_le_of_le hu₀ le_rfl))))
  · exact le_iInf fun σ => le_iInf fun hσ => le_iInf fun _ => le_iInf fun u => le_iInf fun hu =>
      (hu.rangeTrace_eq hN hM).ge

end VonNeumannAlgebra
