import Canon.Lemmas.VonNeumann.Modular.NaturalCone

/-!
# Uniqueness of the modular conjugation and of the natural cone

Let `Ω` be cyclic and separating for `M`. A conjugation `j` that fixes `Ω`, exchanges `M` with
its commutant and satisfies `⟪a Ω, j (a Ω)⟫ ≥ 0` for self-adjoint `a` in `M` is the modular
conjugation. A self-dual cone containing the vectors `a j a Ω` is then the natural cone.

For the proof, `j` and the modular conjugation `J` both exchange the standard subspace with the
one of the commutant, so the unitary `U = J j` commutes with the modular data and is an
involution; positivity of the two forms leaves no room for the eigenvalue `-1`.

## Main results

* `TomitaTakesaki.IsCyclicSeparating.J_eq_of_positive`: uniqueness of the conjugation.
* `TomitaTakesaki.IsCyclicSeparating.naturalCone_eq_of_selfDual`: uniqueness of the cone.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

namespace TomitaTakesaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An antiunitary operator reverses inner products. -/
theorem inner_map_map_antiunitary {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (j : H ≃ₗᵢ⋆[ℂ] K) (u v : H) : ⟪j u, j v⟫_ℂ = ⟪v, u⟫_ℂ := by
  have hre : ∀ a b : H, (⟪j a, j b⟫_ℂ).re = (⟪a, b⟫_ℂ).re := fun a b => by
    have h1 := @norm_add_sq ℂ K _ _ _ (j a) (j b)
    rw [← map_add, j.norm_map, j.norm_map, j.norm_map, @norm_add_sq ℂ H _ _ _ a b] at h1
    simp only [RCLike.re_to_complex] at h1
    linarith
  refine Complex.ext (by rw [hre, ← inner_conj_symm u v, Complex.conj_re]) ?_
  have h := hre (Complex.I • u) v
  rw [map_smulₛₗ, inner_smul_left, inner_smul_left] at h
  rw [← inner_conj_symm v u, Complex.conj_im]
  simp at h
  linarith

/-- The conjugate `j a j` of an operator by an antiunitary operator. -/
noncomputable def antiConj (j : H ≃ₗᵢ⋆[ℂ] H) (a : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => j (a (j v))
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun c v => by simp [map_smulₛₗ] }
    ‖a‖ fun v => by
      show ‖j (a (j v))‖ ≤ ‖a‖ * ‖v‖
      rw [j.norm_map]
      exact (a.le_opNorm _).trans_eq (by rw [j.norm_map])

/-- The value of the conjugate operator. -/
@[simp]
theorem antiConj_apply (j : H ≃ₗᵢ⋆[ℂ] H) (a : H →L[ℂ] H) (v : H) :
    antiConj j a v = j (a (j v)) := rfl

section SelfDual

variable {C : Set H}

/-- A self-dual set is closed. -/
theorem isClosed_of_selfDual (hC : C = {ξ : H | ∀ η ∈ C, 0 ≤ ⟪ξ, η⟫_ℂ}) : IsClosed C := by
  have h : C = ⋂ η ∈ C, (fun ξ : H => ⟪ξ, η⟫_ℂ) ⁻¹' Set.Ici 0 := by
    ext ξ
    conv_lhs => rw [hC]
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun η => isClosed_iInter fun _ =>
    isClosed_Ici.preimage (continuous_id.inner continuous_const)

/-- A self-dual set is stable under addition. -/
theorem add_mem_of_selfDual (hC : C = {ξ : H | ∀ η ∈ C, 0 ≤ ⟪ξ, η⟫_ℂ}) {x y : H} (hx : x ∈ C)
    (hy : y ∈ C) : x + y ∈ C := by
  rw [hC] at hx hy ⊢
  intro η hη
  rw [inner_add_left]
  exact add_nonneg (hx η hη) (hy η hη)

/-- A self-dual set is stable under nonnegative multiples. -/
theorem smul_mem_of_selfDual (hC : C = {ξ : H | ∀ η ∈ C, 0 ≤ ⟪ξ, η⟫_ℂ}) {t : ℝ} (ht : 0 ≤ t)
    {x : H} (hx : x ∈ C) : t • x ∈ C := by
  rw [hC] at hx ⊢
  intro η hη
  rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
  exact mul_nonneg (Complex.zero_le_real.2 ht) (hx η hη)

/-- A self-dual set is convex. -/
theorem convex_of_selfDual (hC : C = {ξ : H | ∀ η ∈ C, 0 ≤ ⟪ξ, η⟫_ℂ}) : Convex ℝ C :=
  fun _ hx _ hy _ _ ha hb _ =>
    add_mem_of_selfDual hC (smul_mem_of_selfDual hC ha hx) (smul_mem_of_selfDual hC hb hy)

/-- Only zero is orthogonal to a self-dual set. -/
theorem eq_zero_of_inner_selfDual (hC : C = {ξ : H | ∀ η ∈ C, 0 ≤ ⟪ξ, η⟫_ℂ}) {v : H}
    (h : ∀ η ∈ C, ⟪v, η⟫_ℂ = 0) : v = 0 := by
  have hv : v ∈ C := by
    rw [hC]
    exact fun η hη => (h η hη).ge
  exact inner_self_eq_zero.1 (h v hv)

end SelfDual

namespace IsCyclicSeparating

variable [CompleteSpace H] {M : VonNeumannAlgebra H} {Ω : H} (hΩ : IsCyclicSeparating M Ω)
include hΩ

/-- The vector lies in its natural cone. -/
theorem self_mem_naturalCone : Ω ∈ hΩ.naturalCone :=
  hΩ.coneGenerators_subset ⟨1, one_mem M, by simp [hΩ.J_self]⟩

/-- The modular conjugation pairs a vector of the standard subspace nonnegatively with itself. -/
theorem inner_J_self_nonneg {k : H} (hk : k ∈ hΩ.subspace.carrier) :
    0 ≤ ⟪k, hΩ.subspace.J k⟫_ℂ := by
  have hk' : k ∈ closure (selfAdjointOrbit M Ω : Set H) := hk
  refine (isClosed_Ici.preimage (continuous_id.inner hΩ.subspace.J.continuous :
    Continuous fun w : H => ⟪w, hΩ.subspace.J w⟫_ℂ)).closure_subset_iff.2 ?_ hk'
  rintro _ ⟨a, ha, has, rfl⟩
  show 0 ≤ ⟪a Ω, hΩ.subspace.J (a Ω)⟫_ℂ
  rw [inner_isSelfAdjoint has]
  exact hΩ.inner_naturalCone_nonneg hΩ.self_mem_naturalCone
    (hΩ.coneGenerators_subset ⟨a, ha, rfl⟩)

/-- **Uniqueness of the modular conjugation.** -/
theorem J_eq_of_positive (j : H ≃ₗᵢ⋆[ℂ] H) (hjj : ∀ v, j (j v) = v) (hj : j Ω = Ω)
    (hM : ∀ a ∈ M, antiConj j a ∈ M.commutant) (hM' : ∀ b ∈ M.commutant, antiConj j b ∈ M)
    (hpos : ∀ a ∈ M, IsSelfAdjoint a → 0 ≤ ⟪a Ω, j (a Ω)⟫_ℂ) (v : H) :
    j v = hΩ.subspace.J v := by
  set K := hΩ.subspace with hK
  have hsa : ∀ a : H →L[ℂ] H, IsSelfAdjoint a → IsSelfAdjoint (antiConj j a) := by
    intro a ha
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u w
    show ⟪j (a (j u)), w⟫_ℂ = ⟪u, j (a (j w))⟫_ℂ
    conv_lhs => rw [← hjj w, inner_map_map_antiunitary]
    conv_rhs => rw [← hjj u, inner_map_map_antiunitary]
    exact (inner_isSelfAdjoint ha _ _).symm
  have hjK : ∀ k ∈ K.carrier, K.Q (j k) = 0 := by
    intro k hk
    have hk' : k ∈ closure (selfAdjointOrbit M Ω : Set H) := hk
    refine (isClosed_eq (K.Q.continuous.comp j.continuous) continuous_const).closure_subset_iff.2
      ?_ hk'
    rintro _ ⟨a, ha, has, rfl⟩
    have h := hΩ.Q_commutant_apply (hM a ha) (hsa a has)
    rwa [antiConj_apply, hj] at h
  have hjK' : ∀ k, K.Q k = 0 → j k ∈ K.carrier := by
    intro k hk
    have hk' : k ∈ closure (selfAdjointOrbit M.commutant Ω : Set H) :=
      hΩ.mem_commutant_subspace_iff.2 hk
    refine (K.isClosed.preimage j.continuous).closure_subset_iff.2 ?_ hk'
    rintro _ ⟨b, hb, hbs, rfl⟩
    have h := hΩ.apply_mem_subspace (hM' b hb) (hsa b hbs)
    rwa [antiConj_apply, hj] at h
  have hjP : ∀ v, j (K.P v) = j v - K.Q (j v) := by
    intro v
    rw [← hΩ.P_commutant]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (K := hΩ.commutant.subspace.carrier)
      (hΩ.mem_commutant_subspace_iff.2 (hjK _ (K.P_mem v))) fun w hw => ?_).symm
    show (⟪j v - j (K.P v), w⟫_ℂ).re = 0
    rw [← map_sub, ← hjj w, inner_map_map_antiunitary, ← inner_conj_symm, Complex.conj_re]
    exact K.re_inner_sub_P (hjK' w (hΩ.mem_commutant_subspace_iff.1 hw))
  have hjI : ∀ v, j (Complex.I • v) = -(Complex.I • j v) := fun v => by
    rw [map_smulₛₗ, Complex.conj_I, neg_smul]
  have hjQ : ∀ v, j (K.Q v) = j v - K.P (j v) := by
    intro v
    rw [StandardSubspace.Q_apply, hjI, hjP, neg_smul, map_neg, hjI, neg_neg,
      StandardSubspace.Q_smul_I, smul_sub, smul_smul, smul_smul, Complex.I_mul_I]
    module
  have hJQ : ∀ v, K.J (K.Q v) = K.J v - K.P (K.J v) := fun v => by
    have h := congrArg K.J (K.J_P (K.J v))
    rw [K.J_J, K.J_J, map_sub, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq] at h
    exact h
  -- the unitary `J j` commutes with the data
  let U : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun v => K.J (j v)
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun c v => by simp [map_smulₛₗ, K.J_smul] } 1 fun v => by
      show ‖K.J (j v)‖ ≤ 1 * ‖v‖
      rw [K.norm_J, j.norm_map, one_mul]
  have hUval : ∀ v, U v = K.J (j v) := fun _ => rfl
  have hUinner : ∀ u w, ⟪U u, U w⟫_ℂ = ⟪u, w⟫_ℂ := fun u w => by
    rw [hUval, hUval, K.inner_J_J, inner_map_map_antiunitary]
  have hUP : ∀ v, U (K.P v) = K.P (U v) := fun v => by
    rw [hUval, hUval, hjP, map_sub, hJQ, sub_sub_cancel]
  have hUR : ∀ v, U (K.R v) = K.R (U v) := fun v => by
    rw [hUval, hUval, K.R_apply, K.R_apply, map_add, map_add, hjP, hjQ, map_sub, map_sub,
      K.J_P, hJQ]
    abel
  have hUQ : ∀ v, U (K.Q v) = K.Q (U v) := fun v => by
    have h := hUR v
    rw [K.R_apply, map_add, hUP, K.R_apply] at h
    exact add_left_cancel h
  have hUT : ∀ v, U (K.T v) = K.T (U v) := fun v => by
    have hc : Commute K.R U := ContinuousLinearMap.ext fun w => (hUR w).symm
    have h := (hc.cfc ?_ fun z : ℂ => (Real.sqrt (z.re * (2 - z.re)) : ℂ)).eq
    · exact (congrArg (fun A : H →L[ℂ] H => A v) h).symm
    · have hs : star K.R = K.R := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact ((ContinuousLinearMap.eq_adjoint_iff _ _).2 K.inner_R_left).symm
      rw [hs]
      exact hc
  have hUJ : ∀ v, U (K.J v) = K.J (U v) := fun v =>
    K.denseRange_T.induction_on v (isClosed_eq (U.continuous.comp K.J.continuous)
      (K.J.continuous.comp U.continuous)) fun w => by
        rw [K.J_T, hUT, K.J_T, K.D_apply, K.D_apply, map_sub, hUP, hUQ]
  have hj_eq : ∀ v, j v = K.J (U v) := fun v => by rw [hUval, K.J_J]
  have hUU : ∀ v, U (U v) = v := fun v => by
    have h := hjj v
    rw [hj_eq, hj_eq v, hUJ, K.J_J] at h
    exact h
  have hUsym : ∀ u w, ⟪U u, w⟫_ℂ = ⟪u, U w⟫_ℂ := fun u w => by
    conv_lhs => rw [← hUU w, hUinner]
  have hUK : ∀ k ∈ K.carrier, U k ∈ K.carrier := fun k hk =>
    K.P_eq_self_iff.1 (by rw [← hUP, K.P_eq_self_iff.2 hk])
  have hjpos : ∀ k ∈ K.carrier, 0 ≤ ⟪k, j k⟫_ℂ := fun k hk => by
    have hk' : k ∈ closure (selfAdjointOrbit M Ω : Set H) := hk
    refine (isClosed_Ici.preimage (continuous_id.inner j.continuous :
      Continuous fun w : H => ⟪w, j w⟫_ℂ)).closure_subset_iff.2 ?_ hk'
    rintro _ ⟨a, ha, has, rfl⟩
    exact hpos a ha has
  have hzero : ∀ k ∈ K.carrier, U k = -k → ⟪k, K.J k⟫_ℂ = 0 := fun k hk hUk => by
    have h := hjpos k hk
    rw [hj_eq, hUk, map_neg, inner_neg_right] at h
    exact le_antisymm (neg_nonneg.1 h) (hΩ.inner_J_self_nonneg hk)
  have hfix : ∀ l ∈ K.carrier, U l = l := by
    intro l hl
    have hneg : ∀ k : H, U (k - U k) = -(k - U k) := fun k => by rw [map_sub, hUU, neg_sub]
    have hUl : U (K.J (l - U l)) = -K.J (l - U l) := by rw [hUJ, hneg, map_neg]
    have horth : ∀ k ∈ K.carrier, ⟪k, K.J (l - U l)⟫_ℂ = 0 := by
      intro k hk
      have hkm : k - U k ∈ K.carrier := sub_mem hk (hUK k hk)
      have hlm : l - U l ∈ K.carrier := sub_mem hl (hUK l hl)
      have h := hzero _ (add_mem hkm hlm) (by rw [map_add, hneg, hneg, neg_add])
      have hs : ⟪l - U l, K.J (k - U k)⟫_ℂ = ⟪k - U k, K.J (l - U l)⟫_ℂ := by
        rw [← inner_conj_symm, StandardSubspace.inner_J_left, inner_conj_symm]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hzero _ hkm (hneg k),
        hzero _ hlm (hneg l), zero_add, add_zero, hs, inner_sub_left, hUsym, hUl,
        inner_neg_right, sub_neg_eq_add] at h
      linear_combination (1 / 4 : ℂ) * h
    have h0 : K.J (l - U l) = 0 := K.dense_span.eq_zero_of_inner_right (𝕜 := ℂ) fun w hw =>
      Submodule.span_induction (p := fun x _ => ⟪x, K.J (l - U l)⟫_ℂ = 0) horth
        (inner_zero_left _) (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx => by rw [inner_smul_left, hx, mul_zero]) hw
    have := congrArg K.J h0
    rw [K.J_J, map_zero, sub_eq_zero] at this
    exact this.symm
  have hU : U v = v := congrFun (Continuous.ext_on (f := U) (g := id) K.dense_span U.continuous
    continuous_id (LinearMap.eqOn_span (f := U.toLinearMap) (g := LinearMap.id) hfix)) v
  rw [hj_eq, hU]

/-- **Uniqueness of the natural cone.** A self-dual set containing the vectors `a J a Ω` is the
natural cone. -/
theorem naturalCone_eq_of_selfDual {C : Set H} (hC : C = {ξ : H | ∀ η ∈ C, 0 ≤ ⟪ξ, η⟫_ℂ})
    (hgen : ∀ a ∈ M, a (hΩ.subspace.J (a Ω)) ∈ C) : C = hΩ.naturalCone := by
  have hle : hΩ.naturalCone ⊆ C :=
    (isClosed_of_selfDual hC).closure_subset_iff.2 (convexHull_min
      (by rintro _ ⟨a, ha, rfl⟩; exact hgen a ha) (convex_of_selfDual hC))
  refine Set.Subset.antisymm (fun ξ hξ => hΩ.mem_naturalCone_iff.2 fun η hη => ?_) hle
  have h := hξ
  rw [hC] at h
  exact h η (hle hη)

end IsCyclicSeparating

end TomitaTakesaki
