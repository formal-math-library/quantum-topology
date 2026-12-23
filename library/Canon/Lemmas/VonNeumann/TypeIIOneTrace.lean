import Canon.Lemmas.VonNeumann.FactorTypes
import Canon.Lemmas.VonNeumann.SimpleFactor
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.VonNeumann.TracePositive
import Canon.Lemmas.VonNeumann.UltrastrongDensity
import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Tracial states and normal traces of a factor

Two notions of trace on a von Neumann algebra `M` on `H` are in use: a tracial state
(`VonNeumannAlgebra.IsTracialState`: a linear functional on `M` that is continuous for the weak
operator topology, strictly positive, normalised and tracial) and a trace
(`VonNeumannAlgebra.IsTrace`: a countable sum of vector functionals that is normalised, tracial and
faithful). This file compares them and deduces that the two notions of factor of type II₁ agree on
separable Hilbert spaces.

## Main statements

* `VonNeumannAlgebra.exists_vecSum_eq_sum_inner`: a functional `x ↦ ∑ i < m, ⟪η i, x (ζ i)⟫` that is
  nonnegative on the elements `star a * a` of `M` is, on `M`, a sum of vector functionals
  `x ↦ ⟪ξ n, x (ξ n)⟫`.
* `VonNeumannAlgebra.IsTracialState.exists_sum_inner`: a tracial state is given by finitely many
  pairs of vectors.
* `VonNeumannAlgebra.IsTracialState.exists_isTrace`: every tracial state of `M` is the restriction
  of a trace.
* `VonNeumannAlgebra.IsFactorB.exists_isTracialState_of_isTrace`: on a factor, every trace
  restricts to a tracial state.
* `VonNeumannAlgebra.isTypeIIOne_iff_separableSpace_and_isIIOneFactor`: the factors of type II₁ in
  the sense of `VonNeumannAlgebra.IsTypeIIOne` are the factors of type II₁ in the sense of
  `VonNeumannAlgebra.IsIIOneFactor` that act on a separable Hilbert space.

## Proofs

For the first statement put the vectors side by side in `χ = (η, ζ) ∈ ℓ²(ℕ, H)`. The operator `T₀`
that moves the second block onto the first commutes with the amplifications `a ⊕ a ⊕ ⋯` and
satisfies `⟪a χ, T₀ (b χ)⟫ = ∑ i, ⟪η i, (star a * b) (ζ i)⟫`, so its compression `T` to the closure
of `M χ` is a positive operator commuting with the amplifications of `M`; the vector
`(CFC.sqrt T) χ` gives the sum of vector functionals.

For a trace `τ = ∑ n, ⟪ξ n, · ξ n⟫` of a factor, one vector functional `⟪ξ k, · ξ k⟫` is of the form
`τ (h ·)` with a nonzero `h` in `M` by the Radon–Nikodym lemma, and `1 = ∑ j, a j * h * b j` because
a factor with a trace is algebraically simple; hence `τ x = ∑ j, ⟪star (b j) (ξ k), x (a j (ξ k))⟫`
is continuous for the weak operator topology.
-/

universe u

open scoped InnerProductSpace ComplexOrder Topology

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The orthogonal projection onto a closed subspace commutes with every operator that, together
with its adjoint, maps the subspace into itself. -/
theorem starProjection_mul_eq_mul_starProjection (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {U : H →L[ℂ] H} (h1 : ∀ v ∈ K, U v ∈ K) (h2 : ∀ v ∈ K, star U v ∈ K) :
    K.starProjection * U = U * K.starProjection := by
  ext v
  have hUw : U (v - K.starProjection v) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    exact (Submodule.mem_orthogonal K _).1 (Submodule.sub_starProjection_mem_orthogonal v) _
      (h2 k hk)
  have h3 : K.starProjection (U (v - K.starProjection v)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff K).2 hUw
  have h4 : K.starProjection (U (K.starProjection v)) = U (K.starProjection v) :=
    Submodule.starProjection_eq_self_iff.2 (h1 _ (Submodule.starProjection_apply_mem K v))
  have h5 : U v = U (K.starProjection v) + U (v - K.starProjection v) := by
    rw [← map_add, add_sub_cancel]
  change K.starProjection (U v) = U (K.starProjection v)
  rw [h5, map_add, h3, h4, add_zero]

/-- A positive operator `T` on a Hilbert space has a symmetric square root that commutes with
every operator commuting with `T`. -/
theorem exists_mul_self_eq_of_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hT : 0 ≤ T) :
    ∃ S : E →L[ℂ] E, S * S = T ∧ (∀ v w, ⟪S v, w⟫_ℂ = ⟪v, S w⟫_ℂ) ∧
      ∀ U : E →L[ℂ] E, Commute T U → Commute S U := by
  refine ⟨CFC.sqrt T, CFC.sqrt_mul_sqrt_self T hT, fun v w => ?_, fun U hU => hU.cfcₙ_nnreal _⟩
  have hsa : star (CFC.sqrt T) = CFC.sqrt T := (CFC.sqrt_nonneg T).isSelfAdjoint.star_eq
  conv_lhs => rw [← hsa]
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- A functional `x ↦ ∑ i < m, ⟪η i, x (ζ i)⟫` given by finitely many pairs of vectors that is
nonnegative on the elements `star a * a` of a von Neumann algebra `M` is, on `M`, the vector-sum
functional `x ↦ ∑ n, ⟪Ξ n, x (Ξ n)⟫` of a square-summable sequence `Ξ`. -/
theorem exists_vecSum_eq_sum_inner (M : VonNeumannAlgebra H) (m : ℕ) (η ζ : ℕ → H)
    (hpos : ∀ a ∈ M, 0 ≤ ∑ i ∈ Finset.range m, ⟪η i, (star a * a) (ζ i)⟫_ℂ) :
    ∃ Ξ : lp (fun _ : ℕ => H) 2, ∀ a ∈ M,
      vecSum Ξ a = ∑ i ∈ Finset.range m, ⟪η i, a (ζ i)⟫_ℂ := by
  classical
  -- the sequence `(η 0, …, η (m - 1), ζ 0, …, ζ (m - 1), 0, …)`
  obtain ⟨χ, hχ1, hχ2⟩ : ∃ χ : lp (fun _ : ℕ => H) 2,
      (∀ i, i < m → χ i = η i) ∧ ∀ i, i < m → χ (m + i) = ζ i := by
    have hf : Memℓp (fun n => if n < m then η n else if n < m + m then ζ (n - m) else 0 : ℕ → H)
        2 := by
      refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.range (m + m)) fun n hn => ?_)
      rw [Finset.mem_range] at hn
      rw [if_neg (fun h => hn (by omega)), if_neg hn, norm_zero]
      simp
    refine ⟨⟨_, hf⟩, fun i hi => if_pos hi, fun i hi => ?_⟩
    change (if m + i < m then η (m + i) else if m + i < m + m then ζ (m + i - m) else 0) = ζ i
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  -- the operator that moves the coordinate `m + i` to the coordinate `i`, for `i < m`
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : lp (fun _ : ℕ => H) 2 →L[ℂ] lp (fun _ : ℕ => H) 2,
      ∀ v, T₀ v = ∑ i ∈ Finset.range m, lp.single 2 i (v (m + i)) :=
    ⟨∑ i ∈ Finset.range m, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H) 2 i).comp
      (lp.evalCLM ℂ (fun _ : ℕ => H) 2 (m + i)), fun v => by
        rw [sum_apply]
        rfl⟩
  have hT₀amp : ∀ a : H →L[ℂ] H, T₀ * ampCLM a = ampCLM a * T₀ := by
    intro a
    ext v : 1
    change T₀ (ampCLM a v) = ampCLM a (T₀ v)
    rw [hT₀, hT₀, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Bicommutant.ampCLM_single]
    rfl
  have hform : ∀ a b : H →L[ℂ] H, ⟪ampApply χ a, T₀ (ampApply χ b)⟫_ℂ =
      ∑ i ∈ Finset.range m, ⟪η i, (star a * b) (ζ i)⟫_ℂ := by
    intro a b
    rw [hT₀, inner_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [lp.inner_single_right, ampApply_apply, ampApply_apply, hχ1 i hi, hχ2 i hi,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  -- the compression of `T₀` to the closure of `M χ` is positive
  have hK : ∀ w ∈ gnsSpace M χ, 0 ≤ ⟪w, T₀ w⟫_ℂ := by
    intro w hw
    rw [← SetLike.mem_coe, coe_gnsSpace] at hw
    have hcont : Continuous fun w : lp (fun _ : ℕ => H) 2 => ⟪w, T₀ w⟫_ℂ :=
      continuous_id.inner T₀.continuous
    have hcl : IsClosed {w : lp (fun _ : ℕ => H) 2 | 0 ≤ ⟪w, T₀ w⟫_ℂ} :=
      isClosed_Ici.preimage hcont
    refine closure_minimal ?_ hcl hw
    rintro _ ⟨a, ha, rfl⟩
    change 0 ≤ ⟪ampApply χ a, T₀ (ampApply χ a)⟫_ℂ
    rw [hform]
    exact hpos a ha
  obtain ⟨P, hP⟩ : ∃ P : lp (fun _ : ℕ => H) 2 →L[ℂ] lp (fun _ : ℕ => H) 2,
      P = (gnsSpace M χ).starProjection := ⟨_, rfl⟩
  have hPmem : ∀ v, P v ∈ gnsSpace M χ := fun v => by
    rw [hP]; exact Submodule.starProjection_apply_mem _ v
  have hPfix : ∀ v ∈ gnsSpace M χ, P v = v := fun v hv => by
    rw [hP]; exact Submodule.starProjection_eq_self_iff.2 hv
  have hPsymm : ∀ v w, ⟪P v, w⟫_ℂ = ⟪v, P w⟫_ℂ := fun v w => by
    rw [hP]; exact Submodule.inner_starProjection_left_eq_right _ v w
  have hPamp : ∀ a ∈ M, P * ampCLM a = ampCLM a * P := by
    intro a ha
    have hstar : star (ampCLM a : lp (fun _ : ℕ => H) 2 →L[ℂ] _) = ampCLM (star a) := by
      rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      exact inner_ampCLM_star a
    rw [hP]
    refine starProjection_mul_eq_mul_starProjection _
      (fun v hv => ampCLM_mem_gnsSpace M χ ha hv) fun v hv => ?_
    rw [hstar]
    exact ampCLM_mem_gnsSpace M χ (star_mem ha) hv
  have hTpos : 0 ≤ P * T₀ * P := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro v
    have h := hK (P v) (hPmem v)
    have e : ⟪(P * T₀ * P) v, v⟫_ℂ = (starRingEnd ℂ) ⟪P v, T₀ (P v)⟫_ℂ := by
      change ⟪P (T₀ (P v)), v⟫_ℂ = _
      rw [hPsymm, inner_conj_symm]
    rw [e]
    generalize ⟪P v, T₀ (P v)⟫_ℂ = z at h
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp h
    refine ⟨Complex.ext (by simp) (by simp [← him]), by simpa using hre⟩
  have hTamp : ∀ a ∈ M, Commute (P * T₀ * P) (ampCLM a) := by
    intro a ha
    change P * T₀ * P * ampCLM a = ampCLM a * (P * T₀ * P)
    rw [mul_assoc (P * T₀), hPamp a ha, ← mul_assoc (P * T₀), mul_assoc P T₀, hT₀amp a,
      ← mul_assoc P, hPamp a ha, mul_assoc, mul_assoc, mul_assoc]
  obtain ⟨S, hSS, hSsymm, hScomm⟩ := exists_mul_self_eq_of_nonneg hTpos
  have hSamp : ∀ a ∈ M, S (ampCLM a χ) = ampCLM a (S χ) := fun a ha =>
    congrArg (fun R : lp (fun _ : ℕ => H) 2 →L[ℂ] lp (fun _ : ℕ => H) 2 => R χ)
      (hScomm _ (hTamp a ha)).eq
  have hχmem : χ ∈ gnsSpace M χ := by
    simpa using ampApply_mem_gnsSpace M χ (one_mem M)
  refine ⟨S χ, fun a ha => ?_⟩
  have ha' : ampApply χ a ∈ gnsSpace M χ := ampApply_mem_gnsSpace M χ ha
  calc vecSum (S χ) a = ⟪S χ, ampCLM a (S χ)⟫_ℂ := rfl
    _ = ⟪S χ, S (ampCLM a χ)⟫_ℂ := by rw [hSamp a ha]
    _ = ⟪χ, (S * S) (ampCLM a χ)⟫_ℂ := by rw [hSsymm]; rfl
    _ = ⟪χ, P (T₀ (P (ampApply χ a)))⟫_ℂ := by rw [hSS]; rfl
    _ = ⟪ampApply χ 1, T₀ (ampApply χ a)⟫_ℂ := by
        rw [← hPsymm, hPfix χ hχmem, hPfix _ ha', ampApply_one]
    _ = ∑ i ∈ Finset.range m, ⟪η i, a (ζ i)⟫_ℂ := by rw [hform, star_one, one_mul]

variable {M : VonNeumannAlgebra H}

/-- A tracial state is given by finitely many pairs of vectors: continuity for the weak operator
topology makes it a linear combination of matrix coefficients. -/
theorem IsTracialState.exists_sum_inner {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : M.IsTracialState τ) :
    ∃ (m : ℕ) (η ζ : ℕ → H), ∀ x : M.toStarSubalgebra,
      τ x = ∑ i ∈ Finset.range m, ⟪η i, (x : H →L[ℂ] H) (ζ i)⟫_ℂ := by
  classical
  -- the matrix coefficients `x ↦ y (x v)` as linear functionals on `M`
  let f : H × StrongDual ℂ H → M.toStarSubalgebra →ₗ[ℂ] ℂ := fun p =>
    { toFun := fun x => p.2 ((x : H →L[ℂ] H) p.1)
      map_add' := fun x y => by
        change p.2 (((x : H →L[ℂ] H) + (y : H →L[ℂ] H)) p.1) = _
        rw [add_apply, map_add]
      map_smul' := fun c x => by
        change p.2 ((c • (x : H →L[ℂ] H)) p.1) = _
        rw [smul_apply, map_smul]
        rfl }
  have htop : TopologicalSpace.induced
      (fun x : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)) inferInstance =
      ⨅ p, TopologicalSpace.induced (f p) inferInstance := by
    change TopologicalSpace.induced _ (TopologicalSpace.induced
      (ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H)
      (⨅ p, TopologicalSpace.induced (fun g : H × StrongDual ℂ H → ℂ => g p) inferInstance)) = _
    rw [induced_compose, induced_iInf]
    refine iInf_congr fun p => ?_
    rw [induced_compose]
    rfl
  have hcont : Continuous[⨅ p, TopologicalSpace.induced (f p) inferInstance, inferInstance] τ := by
    rw [← htop]
    exact hτ.continuous_wot
  have hspan := (LinearMap.mem_span_iff_continuous (f := f) τ).2 hcont
  refine Submodule.span_induction
    (p := fun φ _ => ∃ (m : ℕ) (η ζ : ℕ → H), ∀ x : M.toStarSubalgebra,
      φ x = ∑ i ∈ Finset.range m, ⟪η i, (x : H →L[ℂ] H) (ζ i)⟫_ℂ) ?_ ?_ ?_ ?_ hspan
  · rintro _ ⟨p, rfl⟩
    refine ⟨1, fun _ => (InnerProductSpace.toDual ℂ H).symm p.2, fun _ => p.1, fun x => ?_⟩
    rw [Finset.sum_range_one, InnerProductSpace.toDual_symm_apply]
    rfl
  · exact ⟨0, fun _ => 0, fun _ => 0, fun x => by simp⟩
  · rintro φ ψ - - ⟨m, η, ζ, h⟩ ⟨m', η', ζ', h'⟩
    refine ⟨m + m', fun i => if i < m then η i else η' (i - m),
      fun i => if i < m then ζ i else ζ' (i - m), fun x => ?_⟩
    rw [LinearMap.add_apply, h, h', Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [if_pos hi]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [if_neg (show ¬ m + i < m by omega), Nat.add_sub_cancel_left]
  · rintro c φ - ⟨m, η, ζ, h⟩
    refine ⟨m, fun i => (starRingEnd ℂ) c • η i, ζ, fun x => ?_⟩
    rw [LinearMap.smul_apply, h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, starRingEnd_self_apply, smul_eq_mul]

/-- Every tracial state of a von Neumann algebra `M` is the restriction to `M` of a trace in the
sense of `VonNeumannAlgebra.IsTrace`: a countable sum of vector functionals that is normalised,
tracial and faithful on `M`. -/
theorem IsTracialState.exists_isTrace {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : M.IsTracialState τ) :
    ∃ τ' : (H →L[ℂ] H) → ℂ, M.IsTrace τ' ∧ ∀ x : M.toStarSubalgebra, τ' x = τ x := by
  obtain ⟨m, η, ζ, hsum⟩ := hτ.exists_sum_inner
  obtain ⟨Ξ, hΞ⟩ := exists_vecSum_eq_sum_inner M m η ζ fun a ha => by
    have h1 : (0 : H →L[ℂ] H) ≤ star a * a := star_mul_self_nonneg a
    have h := hτ.nonneg (a := ⟨star a * a, mul_mem (star_mem ha) ha⟩) h1
    rw [hsum] at h
    exact h
  have hval : ∀ x : M.toStarSubalgebra, vecSum Ξ (x : H →L[ℂ] H) = τ x := fun x => by
    rw [hΞ _ x.2, hsum]
  refine ⟨vecSum Ξ, ⟨⟨fun n => Ξ n, ?_, fun x _ => vecSum_eq_tsum Ξ x⟩, ?_, ?_, ?_⟩, hval⟩
  · simpa using (lp.memℓp Ξ).summable (by norm_num)
  · exact (hval 1).trans hτ.map_one
  · intro x hx y hy
    exact (hval (⟨x, hx⟩ * ⟨y, hy⟩)).trans
      ((hτ.map_mul_comm ⟨x, hx⟩ ⟨y, hy⟩).trans (hval (⟨y, hy⟩ * ⟨x, hx⟩)).symm)
  · intro x hx h0
    have h1 : τ (star (⟨x, hx⟩ : M.toStarSubalgebra) * ⟨x, hx⟩) = 0 := by
      rw [← hval]
      exact h0
    exact congrArg Subtype.val (hτ.eq_zero_of_star_mul_self h1)

/-- On a factor every trace in the sense of `VonNeumannAlgebra.IsTrace` restricts to a tracial
state: it is continuous for the weak operator topology, not merely a countable sum of vector
functionals. -/
theorem IsFactorB.exists_isTracialState_of_isTrace {τ : (H →L[ℂ] H) → ℂ} (hM : M.IsFactorB)
    (hτ : M.IsTrace τ) :
    ∃ τ' : M.toStarSubalgebra →ₗ[ℂ] ℂ, M.IsTracialState τ' ∧
      ∀ x : M.toStarSubalgebra, τ' x = τ x := by
  classical
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  -- one of the vectors is not zero
  obtain ⟨k, hk⟩ : ∃ k, Ξ k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hΞ 1 (one_mem M)
    rw [hτ.map_one, vecSum_eq_tsum] at h1
    simp [hcon] at h1
  -- its vector functional is `τ (h ·)` with `h` in `M`
  have hζ : ∀ a : H →L[ℂ] H, ⟪(lp.single 2 k (Ξ k) : lp (fun _ : ℕ => H) 2), ampApply Ξ a⟫_ℂ =
      ⟪Ξ k, a (Ξ k)⟫_ℂ := fun a => by
    rw [lp.inner_single_left, ampApply_apply]
  obtain ⟨h, hhM, -, -, hh⟩ := exists_radonNikodym M Ξ (lp.single 2 k (Ξ k))
    (fun a ha b hb => by
      rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]) hΞf
    (fun a _ ha0 => by
      rw [hζ, vecSum_eq_tsum]
      have hnn : ∀ n, 0 ≤ ⟪Ξ n, a (Ξ n)⟫_ℂ := fun n => by
        have h1 := (ContinuousLinearMap.isPositive_iff_complex a).1
          ((ContinuousLinearMap.nonneg_iff_isPositive a).1 ha0) (Ξ n)
        rw [← inner_conj_symm, ← h1.1, Complex.conj_ofReal]
        exact Complex.zero_le_real.mpr h1.2
      have hsum : Summable fun n => ⟪Ξ n, a (Ξ n)⟫_ℂ := by
        have := summable_inner_self_apply (ξ := fun n => Ξ n)
          (by simpa using (lp.memℓp Ξ).summable (by norm_num)) a
        exact this
      exact ⟨hnn k, hsum.le_tsum k fun n _ => hnn n⟩)
  simp only [hζ] at hh
  have hh0 : h ≠ 0 := by
    rintro rfl
    have h1 := hh 1 (one_mem M)
    rw [zero_mul, ← hΞ 0 (zero_mem M), hτ.map_zero, one_apply_eq_self,
      inner_self_eq_zero] at h1
    exact hk h1
  -- the elements `x` of `M` for which `τ (x ·)` is given by finitely many pairs of vectors
  have hone := hM.one_mem_of_isTrace hτ
    {x | x ∈ M ∧ ∃ (m : ℕ) (η ζ : ℕ → H), ∀ y ∈ M,
      τ (x * y) = ∑ i ∈ Finset.range m, ⟪η i, y (ζ i)⟫_ℂ}
    (by
      rintro x ⟨hx, m, η, ζ, hxy⟩ x' ⟨hx', m', η', ζ', hxy'⟩
      refine ⟨add_mem hx hx', m + m', fun i => if i < m then η i else η' (i - m),
        fun i => if i < m then ζ i else ζ' (i - m), fun y hy => ?_⟩
      rw [add_mul, hτ.map_add (mul_mem hx hy) (mul_mem hx' hy), hxy y hy, hxy' y hy,
        Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp only [if_pos hi]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [if_neg (show ¬ m + i < m by omega), Nat.add_sub_cancel_left])
    (by
      rintro b hb x ⟨hx, m, η, ζ, hxy⟩
      refine ⟨mul_mem hb hx, m, η, fun i => b (ζ i), fun y hy => ?_⟩
      rw [mul_assoc, hτ.mul_comm hb (mul_mem hx hy), mul_assoc, hxy _ (mul_mem hy hb)]
      rfl)
    (by
      rintro b hb x ⟨hx, m, η, ζ, hxy⟩
      refine ⟨mul_mem hx hb, m, fun i => star b (η i), ζ, fun y hy => ?_⟩
      rw [mul_assoc, hxy _ (mul_mem hb hy)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left])
    ⟨h, ⟨hhM, 1, fun _ => Ξ k, fun _ => Ξ k, fun y hy => by
      rw [hΞ _ (mul_mem hhM hy), ← hh y hy, Finset.sum_range_one]⟩, hhM, hh0⟩
  obtain ⟨-, m, η, ζ, hval⟩ := hone
  simp only [one_mul] at hval
  refine ⟨{ toFun := fun x => τ x
            map_add' := fun x y => hτ.map_add x.2 y.2
            map_smul' := fun c x => hτ.map_smul c x.2 },
    { continuous_wot := ?_
      pos := fun A hA => ?_
      map_one := hτ.map_one
      map_commutator := fun A B => ?_ }, fun _ => rfl⟩
  · let _ : TopologicalSpace M.toStarSubalgebra := TopologicalSpace.induced
      (fun x : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)) inferInstance
    have h : Continuous fun x : M.toStarSubalgebra =>
        ∑ i ∈ Finset.range m, ⟪η i, (x : H →L[ℂ] H) (ζ i)⟫_ℂ :=
      continuous_finsetSum _ fun i _ => continuous_inner_apply M (ζ i) (η i)
    have hfun : (fun x : M.toStarSubalgebra => τ (x : H →L[ℂ] H)) = fun x : M.toStarSubalgebra =>
        ∑ i ∈ Finset.range m, ⟪η i, (x : H →L[ℂ] H) (ζ i)⟫_ℂ := funext fun x => hval x x.2
    have h' : Continuous fun x : M.toStarSubalgebra => τ (x : H →L[ℂ] H) := hfun ▸ h
    exact h'
  · obtain ⟨b, hb, hb0, hAb⟩ := exists_eq_star_mul_self_of_pos M A.2 hA
    obtain ⟨r, hr, hrb⟩ := hτ.exists_pos_eq_star_mul_self hb hb0
    change 0 < τ (A : H →L[ℂ] H)
    rw [hAb, hrb]
    exact Complex.zero_lt_real.mpr hr
  · change τ ((A : H →L[ℂ] H) * B - B * A) = 0
    rw [hτ.map_sub (mul_mem A.2 B.2) (mul_mem B.2 A.2), hτ.mul_comm A.2 B.2, sub_self]

/-- The two notions of factor of type II₁ agree on separable Hilbert spaces: a von Neumann algebra
is of type II₁ in the sense of `VonNeumannAlgebra.IsTypeIIOne` (a factor of type II on a
separable space with a tracial state) exactly when the Hilbert space is separable and the algebra
is an infinite-dimensional factor with a trace (`VonNeumannAlgebra.IsIIOneFactor`). -/
theorem isTypeIIOne_iff_separableSpace_and_isIIOneFactor :
    M.IsTypeIIOne ↔ TopologicalSpace.SeparableSpace H ∧ M.IsIIOneFactor := by
  rw [isTypeIIOne_iff, isFactor_iff_isFactorB]
  constructor
  · rintro ⟨hs, hM, hinf, τ, hτ⟩
    obtain ⟨τ', hτ', -⟩ := hτ.exists_isTrace
    exact ⟨hs, hM, hinf, τ', hτ'⟩
  · rintro ⟨hs, hM, hinf, τ, hτ⟩
    obtain ⟨τ', hτ', -⟩ := hM.exists_isTracialState_of_isTrace hτ
    exact ⟨hs, hM, hinf, τ', hτ'⟩

end VonNeumannAlgebra
