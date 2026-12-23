import Canon.Lemmas.VonNeumann.Modular.Duality
import Canon.Lemmas.VonNeumann.SpatialTensor.Hilbert
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Real subspaces of tensor products

For a von Neumann algebra `M` with cyclic vector `Ω` let `F` be the real subspace of the vectors
`η` with `⟪a Ω, η⟫` real for every self-adjoint `a` in `M`, and `K` the same for the commutant.
The tensor products of two such pairs still have dense span `K ⊗ K' + i F ⊗ F'`.

## Main results

* `VonNeumannAlgebra.realDual`: the real subspaces.
* `VonNeumannAlgebra.inner_im_eq_zero_of_mem_realDual`: `F` and `K` are mutually dual.
* `ContinuousLinearMap.mem_of_sq_mapsTo`: a positive operator preserves a closed real subspace
  when its square does.
* `VonNeumannAlgebra.eq_zero_of_inner_tensorVector`: the density for tensor products.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

noncomputable section

/-- A positive operator preserves a closed real subspace when its square does. -/
theorem ContinuousLinearMap.mem_of_sq_mapsTo {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : 0 ≤ S) (V : Submodule ℝ H)
    (hV : IsClosed (V : Set H)) (h2 : ∀ k ∈ V, (S ^ 2) k ∈ V) {k : H} (hk : k ∈ V) :
    S k ∈ V := by
  have hp : ∀ (p : Polynomial ℝ) (k : H), k ∈ V → Polynomial.aeval (S ^ 2) p k ∈ V := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact fun k hk => by rw [map_add]; exact V.add_mem (hp k hk) (hq k hk)
    | monomial n r =>
      intro k hk
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_apply]
      refine V.smul_mem r ?_
      induction n generalizing k with
      | zero => simpa using hk
      | succ n ih => rw [pow_succ, mul_apply_eq_comp]; exact ih _ (h2 k hk)
  refine hV.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  set C := ‖S‖ with hC
  set δ := ε / (‖k‖ + 1) with hδ
  obtain ⟨p, hpn⟩ := exists_polynomial_near_of_continuousOn 0 (C ^ 2) Real.sqrt
    Real.continuous_sqrt.continuousOn δ (by positivity)
  have hsa : IsSelfAdjoint S := hS.isSelfAdjoint
  have e1 : Polynomial.aeval (S ^ 2) p = cfc (fun t : ℝ => p.eval (t ^ 2)) S := by
    rw [← cfc_polynomial p (S ^ 2) (hsa.pow 2), ← cfc_pow_id (R := ℝ) S 2 hsa, ← cfc_comp' ..]
  have e2 : ‖Polynomial.aeval (S ^ 2) p - S‖ ≤ δ := by
    conv_lhs => rw [e1]; arg 1; arg 2; rw [← cfc_id' ℝ S hsa]
    rw [← cfc_sub ..]
    refine norm_cfc_le (by positivity) fun t ht => ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hS ht
    have htC : t ≤ C := by
      rw [hC]
      exact (le_abs_self t).trans ((Real.norm_eq_abs t).symm.trans_le
        (spectrum.norm_le_norm_mul_of_mem ht |>.trans (mul_le_of_le_one_right (norm_nonneg _)
          ContinuousLinearMap.norm_id_le)))
    have := hpn (t ^ 2) ⟨sq_nonneg t, pow_le_pow_left₀ ht0 htC 2⟩
    rw [Real.sqrt_sq ht0] at this
    rw [Real.norm_eq_abs]
    exact this.le
  refine ⟨Polynomial.aeval (S ^ 2) p k, hp p k hk, ?_⟩
  rw [dist_eq_norm, norm_sub_rev, ← sub_apply]
  calc ‖(Polynomial.aeval (S ^ 2) p - S) k‖ ≤ δ * ‖k‖ := le_of_opNorm_le _ e2 k
    _ < ε := by
      rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg k]

namespace VonNeumannAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The real subspace of the vectors with real inner product against `a Ω` for every self-adjoint
`a` in `M`. -/
def realDual (M : VonNeumannAlgebra H) (Ω : H) : Submodule ℝ H where
  carrier := {η | ∀ a ∈ M, IsSelfAdjoint a → (⟪a Ω, η⟫_ℂ).im = 0}
  add_mem' {x y} hx hy a ha hs := by
    rw [inner_add_right, Complex.add_im, hx a ha hs, hy a ha hs, add_zero]
  zero_mem' a _ _ := by rw [inner_zero_right, Complex.zero_im]
  smul_mem' r x hx a ha hs := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
    simp [hx a ha hs]

/-- Membership in `realDual`. -/
theorem mem_realDual {M : VonNeumannAlgebra H} {Ω η : H} :
    η ∈ M.realDual Ω ↔ ∀ a ∈ M, IsSelfAdjoint a → (⟪a Ω, η⟫_ℂ).im = 0 := Iff.rfl

/-- `realDual` is closed. -/
theorem isClosed_realDual (M : VonNeumannAlgebra H) (Ω : H) :
    IsClosed (M.realDual Ω : Set H) := by
  have : (M.realDual Ω : Set H) = ⋂ (a : H →L[ℂ] H) (_ : a ∈ M ∧ IsSelfAdjoint a),
      {η | (⟪a Ω, η⟫_ℂ).im = 0} := by
    ext η; simp [mem_realDual]
  rw [this]
  exact isClosed_biInter fun a _ => isClosed_eq (by fun_prop) continuous_const

/-- Self-adjoint elements of the commutant applied to `Ω` lie in `realDual`. -/
theorem apply_mem_realDual {M : VonNeumannAlgebra H} {Ω : H} {b : H →L[ℂ] H}
    (hb : b ∈ M.commutant) (hbs : IsSelfAdjoint b) : b Ω ∈ M.realDual Ω := by
  intro a ha has
  have h : ⟪a Ω, b Ω⟫_ℂ = ⟪b Ω, a Ω⟫_ℂ := by
    calc ⟪a Ω, b Ω⟫_ℂ = ⟪Ω, (star a * b) Ω⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪Ω, (star b * a) Ω⟫_ℂ := by
          rw [has.star_eq, hbs.star_eq, mem_commutant_iff.1 hb a ha]
      _ = ⟪b Ω, a Ω⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
  have h2 := congrArg Complex.im h
  rw [← inner_conj_symm (b Ω) (a Ω), Complex.conj_im] at h2
  linarith

variable {M : VonNeumannAlgebra H} {Ω : H}

/-- For a cyclic vector, `realDual` of `M` and of its commutant are dual. -/
theorem inner_im_eq_zero_of_mem_realDual
    (hd : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M : Set (H →L[ℂ] H)))) {η k : H}
    (hη : η ∈ M.realDual Ω) (hk : k ∈ M.commutant.realDual Ω) : (⟪η, k⟫_ℂ).im = 0 := by
  have hcl : η ∈ closure {v : H | ∃ b ∈ M.commutant, IsSelfAdjoint b ∧ b Ω = v} := by
    refine TomitaTakesaki.mem_closure_selfAdjoint_of_dense hd fun a ha => ?_
    have := hη _ (mul_mem (star_mem ha) ha) (IsSelfAdjoint.star_mul_self a)
    rwa [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left] at this
  refine closure_minimal (t := {x : H | (⟪x, k⟫_ℂ).im = 0}) ?_
    (isClosed_eq (by fun_prop) continuous_const) hcl
  rintro _ ⟨b, hb, hbs, rfl⟩
  exact hk b hb hbs

/-- A vector orthogonal to the self-adjoint elements applied to a cyclic vector is zero. -/
theorem eq_zero_of_inner_selfAdjoint
    (hd : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M : Set (H →L[ℂ] H)))) {η : H}
    (h : ∀ a ∈ M, IsSelfAdjoint a → ⟪a Ω, η⟫_ℂ = 0) : η = 0 := by
  refine ext_inner_left ℂ fun v => ?_
  rw [inner_zero_right]
  refine congrFun (Continuous.ext_on hd (f := fun v => ⟪v, η⟫_ℂ) (g := fun _ => (0 : ℂ))
    (by fun_prop) continuous_const ?_) v
  rintro _ ⟨a, ha, rfl⟩
  have hre : (realPart a : H →L[ℂ] H) ∈ M := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact M.toStarSubalgebra.smul_mem (add_mem ha (star_mem ha)) _
  have him : (imaginaryPart a : H →L[ℂ] H) ∈ M := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact M.toStarSubalgebra.smul_mem (M.toStarSubalgebra.smul_mem (sub_mem ha (star_mem ha)) _) _
  show ⟪a Ω, η⟫_ℂ = 0
  rw [← realPart_add_I_smul_imaginaryPart a, add_apply, smul_apply, inner_add_left,
    inner_smul_left, h _ hre (realPart a).2, h _ him (imaginaryPart a).2, mul_zero, add_zero]

/-- The density for a tensor product of two algebras with cyclic vectors: only `0` is real
orthogonal to the `a Ω ⊗ a' Ω'` and to `i` times the `b Ω ⊗ b' Ω'`, for self-adjoint `a`, `a'` in
the algebras and `b`, `b'` in the commutants. -/
theorem eq_zero_of_inner_tensorVector {N : VonNeumannAlgebra K} {Ω' : K}
    (hd : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M : Set (H →L[ℂ] H))))
    (hd' : Dense ((fun y : K →L[ℂ] K => y Ω') '' (N : Set (K →L[ℂ] K))))
    {v : HilbertTensor H K}
    (hA : ∀ a ∈ M, IsSelfAdjoint a → ∀ a' ∈ N, IsSelfAdjoint a' →
      (⟪tensorVector (a Ω) (a' Ω'), v⟫_ℂ).re = 0)
    (hB : ∀ b ∈ M.commutant, IsSelfAdjoint b → ∀ b' ∈ N.commutant, IsSelfAdjoint b' →
      (⟪tensorVector (b Ω) (b' Ω'), v⟫_ℂ).im = 0) :
    v = 0 := by
  let T : H → K := fun x => ContinuousLinearMap.adjoint (HilbertTensor.tensorCLM x) v
  let T' : K → H := fun y => ContinuousLinearMap.adjoint (HilbertTensor.tensorCLM.flip y) v
  have hT : ∀ x y, ⟪y, T x⟫_ℂ = ⟪tensorVector x y, v⟫_ℂ := fun x y => by
    simp [T, ContinuousLinearMap.adjoint_inner_right]
  have hT' : ∀ x y, ⟪x, T' y⟫_ℂ = ⟪tensorVector x y, v⟫_ℂ := fun x y => by
    simp [T', ContinuousLinearMap.adjoint_inner_right]
  have hTs : ∀ (c : ℂ) x, T (c • x) = starRingEnd ℂ c • T x := fun c x => by
    simp only [T, map_smul, map_smulₛₗ, smul_apply]
  have hTs' : ∀ (c : ℂ) y, T' (c • y) = starRingEnd ℂ c • T' y := fun c y => by
    simp only [T', map_smul, map_smulₛₗ, smul_apply]
  have hTa : ∀ x x', T (x + x') = T x + T x' := fun x x' => by simp [T]
  have hTa' : ∀ y y', T' (y + y') = T' y + T' y' := fun y y' => by simp [T']
  -- the algebra side, extended to the dual subspaces
  have hre : ∀ (z w : ℂ), z.re = 0 → w = z → (-Complex.I * w).im = 0 := by
    rintro z w hz rfl; simp [hz]
  have h1 : ∀ a ∈ M, IsSelfAdjoint a → (-Complex.I) • T (a Ω) ∈ N.realDual Ω' := by
    intro a ha has a' ha' has'
    rw [inner_smul_right]
    exact hre _ _ (hA a ha has a' ha' has') (hT _ _)
  have h2 : ∀ k ∈ N.commutant.realDual Ω', (-Complex.I) • T' k ∈ M.realDual Ω := by
    intro k hk a ha has
    rw [inner_smul_right]
    have h := inner_im_eq_zero_of_mem_realDual hd' (h1 a ha has) hk
    rw [inner_smul_left, ← inner_conj_symm (T (a Ω)) k, hT] at h
    refine hre _ _ ?_ (hT' _ _)
    rw [← Complex.conj_re, inner_conj_symm]
    simpa using h
  have h3 : ∀ k ∈ M.commutant.realDual Ω, (-Complex.I) • T k ∈ N.realDual Ω' := by
    intro k hk a' ha' has'
    rw [inner_smul_right]
    have h := inner_im_eq_zero_of_mem_realDual hd
      (h2 _ (apply_mem_realDual (M := N.commutant)
        (by rwa [commutant_commutant]) has')) hk
    rw [inner_smul_left, ← inner_conj_symm (T' (a' Ω')) k, hT'] at h
    refine hre _ _ ?_ (hT _ _)
    rw [← Complex.conj_re, inner_conj_symm]
    simpa using h
  -- the commutant side
  have h4 : ∀ f ∈ N.realDual Ω', T' f ∈ M.commutant.realDual Ω := by
    intro f hf b hb hbs
    have hk : T (b Ω) ∈ N.commutant.realDual Ω' := fun b' hb' hbs' => by
      rw [hT]; exact hB b hb hbs b' hb' hbs'
    have h := inner_im_eq_zero_of_mem_realDual hd' hf hk
    rw [hT']
    rwa [hT] at h
  -- the positive operator `T' T`
  let S : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun x => T' (T x)
      map_add' := fun x x' => by rw [hTa, hTa']
      map_smul' := fun c x => by rw [hTs, hTs', Complex.conj_conj]; rfl }
    (‖v‖ * ‖v‖) fun x => by
      have hb : ∀ y, ‖T' y‖ ≤ ‖v‖ * ‖y‖ := fun y => by
        refine (ContinuousLinearMap.le_opNorm _ v).trans ?_
        rw [LinearIsometryEquiv.norm_map, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
          simp [mul_comm]
      have hb' : ‖T x‖ ≤ ‖v‖ * ‖x‖ := by
        refine (ContinuousLinearMap.le_opNorm _ v).trans ?_
        rw [LinearIsometryEquiv.norm_map, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => by simp
      exact (hb _).trans (by nlinarith [norm_nonneg v, norm_nonneg (T x)])
  have hSapp : ∀ x, S x = T' (T x) := fun x => rfl
  have hinner : ∀ x, ⟪x, S x⟫_ℂ = ⟪T x, T x⟫_ℂ := fun x => by rw [hSapp, hT', hT]
  have hSpos : 0 ≤ S := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    rw [← inner_conj_symm (S x) x, hinner, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  set V := M.commutant.realDual Ω
  have hiS : ∀ k ∈ V, Complex.I • S k ∈ V := by
    intro k hk
    have := h4 _ (h3 k hk)
    rwa [hTs', map_neg, Complex.conj_I, neg_neg] at this
  have hS2 : ∀ k ∈ V, (S ^ 2) k ∈ V := by
    intro k hk
    have := V.neg_mem (hiS _ (hiS k hk))
    rwa [map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at this
  have hSV : ∀ k ∈ V, S k ∈ V := fun k hk =>
    ContinuousLinearMap.mem_of_sq_mapsTo hSpos V (isClosed_realDual _ _) hS2 hk
  have hS0 : ∀ k ∈ V, S k = 0 := by
    intro k hk
    have hd1 := hSV k hk
    have hd2 := hiS k hk
    have hz : T (S k) = 0 := by
      refine eq_zero_of_inner_selfAdjoint hd' fun a' ha' has' => ?_
      have e1 := h3 _ hd1 a' ha' has'
      have e2 := h3 _ hd2 a' ha' has'
      rw [hTs, Complex.conj_I, smul_smul, inner_smul_right] at e2
      rw [inner_smul_right] at e1
      refine Complex.ext ?_ ?_
      · simpa using e1
      · simpa using e2
    have hSS : ⟪S k, S k⟫_ℂ = 0 := by
      have hsym := ((ContinuousLinearMap.nonneg_iff_isPositive S).1 hSpos).isSymmetric
      rw [show ⟪S k, S k⟫_ℂ = ⟪k, S (S k)⟫_ℂ from hsym k (S k), hSapp (S k), hz]
      simp [T']
    exact inner_self_eq_zero.1 hSS
  have hSz : ∀ x, S x = 0 := by
    intro x
    refine congrFun (Continuous.ext_on hd S.continuous continuous_const ?_) x
    rintro _ ⟨a, ha, rfl⟩
    have hm : ∀ (c : H →L[ℂ] H), c ∈ M → IsSelfAdjoint c → S (c Ω) = 0 := fun c hc hcs =>
      hS0 _ (apply_mem_realDual (M := M.commutant) (by rwa [commutant_commutant]) hcs)
    show S (a Ω) = 0
    rw [← realPart_add_I_smul_imaginaryPart a, add_apply, smul_apply, map_add, map_smul,
      hm _ ?_ (realPart a).2, hm _ ?_ (imaginaryPart a).2, smul_zero, add_zero]
    · rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
      exact M.toStarSubalgebra.smul_mem
        (M.toStarSubalgebra.smul_mem (sub_mem ha (star_mem ha)) _) _
    · rw [realPart_apply_coe, ← Complex.coe_smul]
      exact M.toStarSubalgebra.smul_mem (add_mem ha (star_mem ha)) _
  refine ext_inner_left ℂ fun w => ?_
  rw [inner_zero_right]
  refine congrFun (Continuous.ext_on (HilbertTensor.dense_span (H := H) (K := K))
    (f := fun w => ⟪w, v⟫_ℂ) (g := fun _ => (0 : ℂ)) (by fun_prop) continuous_const
    fun z hz => ?_) w
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    have hTp : T p.1 = 0 := inner_self_eq_zero.1 (by rw [← hinner, hSz, inner_zero_right])
    show ⟪tensorVector p.1 p.2, v⟫_ℂ = 0
    rw [← hT, hTp, inner_zero_right]
  | zero => simp
  | add a b _ _ ha hb => simp [inner_add_left, ha, hb]
  | smul c a _ ha => simp [inner_smul_left, ha]

end VonNeumannAlgebra
