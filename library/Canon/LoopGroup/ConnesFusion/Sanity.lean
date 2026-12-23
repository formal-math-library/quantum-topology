/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LoopGroup.ConnesFusion
import Canon.Lemmas.Analysis.InnerProductSpace.DiagonalPhase
import Canon.Lemmas.Analysis.UnitaryRepresentation.Schur
import Canon.Lemmas.ComplementaryLemmas.LoopGroup.CircleLoops
import Canon.Lemmas.ComplementaryLemmas.LoopGroup.Semicircle
import Canon.Lemmas.ComplementaryLemmas.LoopGroup.TrivialExtension
import Canon.Lemmas.ComplementaryLemmas.LoopGroup.UnitQuaternion
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionCharacter
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Tests of the fusion of positive energy representations

General properties of the fusion (the vacuum square is nonzero, the form is positive, the result
is unique up to a unitary intertwiner), the link with the positive energy representations at a
level, and the fusion of the level-zero vacuum of `SU(2)` with itself.
-/

noncomputable section

namespace LoopGroup.ConnesFusionSanity

open scoped Manifold ContDiff Quaternion InnerProductSpace commutatorElement

open Metric ComplementaryLemmas

section General

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*}
  [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] {E : Type*} [Group E]
  (S : GroupExtension Circle E (LoopGroup I G))
  {H H₀ K F F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
  {π₀ : E →* (H₀ ≃ₗᵢ[ℂ] H₀)} {πH : E →* (H ≃ₗᵢ[ℂ] H)} {πK : E →* (K ≃ₗᵢ[ℂ] K)}

/-- Every element is a lift of a loop supported in the whole circle. -/
theorem supportedLift_univ : supportedLift S Set.univ = ⊤ :=
  eq_top_iff.2 fun _ _ _ hz => absurd trivial hz

/-- Only the central circle lies over the loops supported in the empty set. -/
theorem supportedLift_empty : supportedLift S ∅ = S.inl.range := by
  rw [S.range_inl_eq_ker_rightHom]
  ext e
  rw [MonoidHom.mem_ker]
  refine ⟨fun h => ContMDiffMap.ext fun z => h z (Set.notMem_empty z), fun h z _ => ?_⟩
  rw [h]
  rfl

omit [CompleteSpace H] in
/-- The identity intertwines a representation with itself on every set of loops. -/
theorem id_mem_intertwiners (A : Set Circle) :
    ContinuousLinearMap.id ℂ H ∈ intertwiners S A πH πH :=
  fun _ _ _ => rfl

omit [CompleteSpace H] [CompleteSpace H₀] in
/-- Composition with the loops of the upper semicircle preserves the first intertwiners, so the
extension clause speaks about every pair. -/
theorem exists_comp_mem
    (hc : ∀ g ∈ supportedLift S upperSemicircle, ∀ h ∈ supportedLift S lowerSemicircle, Commute g h)
    {g : E} (hg : g ∈ supportedLift S upperSemicircle)
    (x : intertwiners S lowerSemicircle π₀ πH) :
    ∃ x' : intertwiners S lowerSemicircle π₀ πH,
      ∀ v, (x' : H₀ →L[ℂ] H) v = πH g ((x : H₀ →L[ℂ] H) v) := by
  refine ⟨⟨(πH g).toContinuousLinearEquiv.toContinuousLinearMap.comp (x : H₀ →L[ℂ] H), fun h hh v => ?_⟩,
    fun _ => rfl⟩
  show πH g ((x : H₀ →L[ℂ] H) (π₀ h v)) = πH h (πH g ((x : H₀ →L[ℂ] H) v))
  have e : ∀ (a b : E) (w : H), πH (a * b) w = πH a (πH b w) := fun a b w => by
    rw [map_mul]; rfl
  rw [x.2 h hh v, ← e, ← e, (hc g hg h hh).eq]

omit [CompleteSpace H₀] [CompleteSpace H] [CompleteSpace K] [CompleteSpace F] in
/-- When the lifts of the loops of the two semicircles commute, a representation extends the local
actions exactly when it sends `x ⊗ y` to `(πH g ∘ x) ⊗ y` and `x ⊗ (πK g ∘ y)`. -/
theorem extendsLocalActions_iff
    (hc : ∀ g ∈ supportedLift S upperSemicircle, ∀ h ∈ supportedLift S lowerSemicircle, Commute g h)
    (j : intertwiners S lowerSemicircle π₀ πH →ₗ[ℂ]
      intertwiners S upperSemicircle π₀ πK →ₗ[ℂ] F) (σ : E →* (F ≃ₗᵢ[ℂ] F)) :
    ExtendsLocalActions S j σ ↔
      (∀ g ∈ supportedLift S upperSemicircle, ∀ x x' : intertwiners S lowerSemicircle π₀ πH,
        (∀ v, (x' : H₀ →L[ℂ] H) v = πH g ((x : H₀ →L[ℂ] H) v)) → ∀ y, σ g (j x y) = j x' y) ∧
      ∀ g ∈ supportedLift S lowerSemicircle, ∀ y y' : intertwiners S upperSemicircle π₀ πK,
        (∀ v, (y' : H₀ →L[ℂ] K) v = πK g ((y : H₀ →L[ℂ] K) v)) → ∀ x, σ g (j x y) = j x y' := by
  refine ⟨fun h => ⟨fun g hg x x' hx y => ?_, fun g hg y y' hy x => ?_⟩,
    fun h => ⟨fun g hg x => ?_, fun g hg y => ?_⟩⟩
  · obtain ⟨x₁, h₁, h₂⟩ := h.1 g hg x
    rw [Subtype.ext (ContinuousLinearMap.ext fun v => (hx v).trans (h₁ v).symm) (a1 := x') (a2 := x₁)]
    exact h₂ y
  · obtain ⟨y₁, h₁, h₂⟩ := h.2 g hg y
    rw [Subtype.ext (ContinuousLinearMap.ext fun v => (hy v).trans (h₁ v).symm) (a1 := y') (a2 := y₁)]
    exact h₂ x
  · obtain ⟨x', hx⟩ := exists_comp_mem S hc hg x
    exact ⟨x', hx, h.1 g hg x x' hx⟩
  · refine ⟨⟨(πK g).toContinuousLinearEquiv.toContinuousLinearMap.comp (y : H₀ →L[ℂ] K),
      fun k hk v => ?_⟩, fun v => rfl, h.2 g hg y _ fun v => rfl⟩
    show πK g ((y : H₀ →L[ℂ] K) (π₀ k v)) = πK k (πK g ((y : H₀ →L[ℂ] K) v))
    have e : ∀ (a b : E) (w : K), πK (a * b) w = πK a (πK b w) := fun a b w => by
      rw [map_mul]; rfl
    rw [y.2 k hk v, ← e, ← e, (hc k hk g hg).eq]

omit [CompleteSpace H] in
/-- A line action by the scalars `exp (i a t)` has energy `a` throughout, not `-a`. -/
theorem energySubspace_scalar (a : ℝ) (R : Multiplicative ℝ →* (H ≃ₗᵢ[ℂ] H))
    (h : ∀ (t : ℝ) (v : H), R (Multiplicative.ofAdd t) v = (Circle.exp (a * t) : ℂ) • v) :
    energySubspace R a = ⊤ :=
  eq_top_iff.2 fun v _ t => h t v

variable [TopologicalSpace E] {τ : LoopRotation S}

omit [CompleteSpace H] in
/-- Where a nonzero positive energy representation exists the circle is central. -/
theorem range_inl_le_center [Nontrivial H] (h : IsPositiveEnergyRepresentation τ πH) :
    S.inl.range ≤ Subgroup.center E := by
  rintro _ ⟨z, rfl⟩
  refine Subgroup.mem_center_iff.2 fun e => ?_
  have hk : e * S.inl z * e⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
      MonoidHom.mem_ker.1 (S.range_inl_eq_ker_rightHom ▸ ⟨z, rfl⟩ : S.inl z ∈ S.rightHom.ker),
      mul_one, mul_inv_cancel]
  obtain ⟨w, hw⟩ := hk
  suffices w = z by
    subst this
    exact mul_inv_eq_iff_eq_mul.1 hw.symm
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have e1 : ∀ (a b : E) (x : H), πH (a * b) x = πH a (πH b x) := fun a b x => by rw [map_mul]; rfl
  have e2 : πH (S.inl w) v = (z : ℂ) • v := by
    rw [hw, e1, e1, h.1, map_smul, ← e1, mul_inv_cancel, map_one]
    rfl
  rw [h.1] at e2
  exact Circle.ext (smul_left_injective ℂ hv e2)

variable [IsTopologicalGroup E]

omit [CompleteSpace F] in
/-- The pairing of a fusion is positive semidefinite on simple tensors. -/
theorem re_pairing_nonneg {Ω : H₀}
    {j : intertwiners S lowerSemicircle π₀ πH →ₗ[ℂ]
      intertwiners S upperSemicircle π₀ πK →ₗ[ℂ] F} {σ : E →* (F ≃ₗᵢ[ℂ] F)}
    (h : IsConnesFusion τ πH πK π₀ Ω j σ) (x : intertwiners S lowerSemicircle π₀ πH)
    (y : intertwiners S upperSemicircle π₀ πK) :
    0 ≤ (⟪Ω, ContinuousLinearMap.adjoint (x : H₀ →L[ℂ] H) ((x : H₀ →L[ℂ] H)
      (ContinuousLinearMap.adjoint (y : H₀ →L[ℂ] K) ((y : H₀ →L[ℂ] K) Ω)))⟫_ℂ).re := by
  rw [← h.inner_eq x x y y]
  exact inner_self_nonneg (𝕜 := ℂ)

omit [CompleteSpace F] in
/-- The square of the vacuum contains the unit vector `1 ⊠ 1`, so it is not the zero space. -/
theorem norm_vacuum_square {Ω : H₀}
    {j : intertwiners S lowerSemicircle π₀ π₀ →ₗ[ℂ]
      intertwiners S upperSemicircle π₀ π₀ →ₗ[ℂ] F} {σ : E →* (F ≃ₗᵢ[ℂ] F)}
    (h : IsConnesFusion τ π₀ π₀ π₀ Ω j σ) :
    ‖j ⟨_, id_mem_intertwiners S _⟩ ⟨_, id_mem_intertwiners S _⟩‖ = 1 := by
  have e := h.inner_eq ⟨_, id_mem_intertwiners S _⟩ ⟨_, id_mem_intertwiners S _⟩
    ⟨_, id_mem_intertwiners S _⟩ ⟨_, id_mem_intertwiners S _⟩
  simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K, h.vacuum.2.2.1] at e
  have e' := congrArg (fun c : ℂ => ‖c‖) e
  simp only [norm_pow, RCLike.ofReal_one, one_pow, norm_one, RCLike.norm_ofReal, abs_norm] at e'
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e'

/-- The fusion is unique up to a unitary map intertwining the two representations. -/
theorem exists_equiv {Ω : H₀}
    {j : intertwiners S lowerSemicircle π₀ πH →ₗ[ℂ]
      intertwiners S upperSemicircle π₀ πK →ₗ[ℂ] F} {σ : E →* (F ≃ₗᵢ[ℂ] F)}
    {j' : intertwiners S lowerSemicircle π₀ πH →ₗ[ℂ]
      intertwiners S upperSemicircle π₀ πK →ₗ[ℂ] F'} {σ' : E →* (F' ≃ₗᵢ[ℂ] F')}
    (h : IsConnesFusion τ πH πK π₀ Ω j σ) (h' : IsConnesFusion τ πH πK π₀ Ω j' σ') :
    ∃ U : F ≃ₗᵢ[ℂ] F', (∀ x y, U (j x y) = j' x y) ∧ ∀ e v, U (σ e v) = σ' e (U v) := by
  let P := intertwiners S lowerSemicircle π₀ πH × intertwiners S upperSemicircle π₀ πK
  let a : (P →₀ ℂ) →ₗ[ℂ] F := Finsupp.linearCombination ℂ fun p : P => j p.1 p.2
  let b : (P →₀ ℂ) →ₗ[ℂ] F' := Finsupp.linearCombination ℂ fun p : P => j' p.1 p.2
  have hinner : ∀ c d, ⟪b c, b d⟫_ℂ = ⟪a c, a d⟫_ℂ := fun c d => by
    simp only [a, b, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h.inner_eq, h'.inner_eq]
  have hnorm : ∀ c, ‖b c‖ = ‖a c‖ := fun c => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]
  have ha : DenseRange a := by
    have e := h.dense
    rw [Submodule.dense_iff_topologicalClosure_eq_top.symm] at e
    refine e.mono (SetLike.coe_subset_coe.2 (?_ : _ ≤ LinearMap.range a))
    rw [Submodule.span_le]
    rintro w ⟨x, y, rfl⟩
    exact ⟨Finsupp.single (x, y) 1, by simp [a]⟩
  have hb : DenseRange b := by
    have e := h'.dense
    rw [Submodule.dense_iff_topologicalClosure_eq_top.symm] at e
    refine e.mono (SetLike.coe_subset_coe.2 (?_ : _ ≤ LinearMap.range b))
    rw [Submodule.span_le]
    rintro w ⟨x, y, rfl⟩
    exact ⟨Finsupp.single (x, y) 1, by simp [b]⟩
  let U := (LinearEquiv.refl ℂ (P →₀ ℂ)).extendOfIsometry a b ha hb hnorm
  have hU : ∀ x y, U (j x y) = j' x y := fun x y => by
    have := LinearEquiv.extendOfIsometry_eq (f := LinearEquiv.refl ℂ (P →₀ ℂ)) (e₁ := a) (e₂ := b)
      ha hb hnorm (Finsupp.single (x, y) 1)
    simpa [a, b, U] using this
  let τ : E →* (F' ≃ₗᵢ[ℂ] F') :=
    { toFun := fun e => U.symm.trans ((σ e).trans U)
      map_one' := by ext v; simp
      map_mul' := fun e e' => by ext v; simp }
  refine ⟨U, hU, fun e v => ?_⟩
  have hτ : τ = σ' := by
    refine h'.unique τ ⟨fun z v => ?_, fun v => U.continuous.comp (h.positive.2.1 _), ?_⟩
      ⟨fun g hg x => ?_, fun g hg y => ?_⟩
    · show U (σ (S.inl z) (U.symm v)) = _
      rw [h.positive.1, map_smul, U.apply_symm_apply]
    · obtain ⟨R, hR⟩ := h.positive.2.2
      let R' : Multiplicative ℝ →* (F' ≃ₗᵢ[ℂ] F') :=
        { toFun := fun t => U.symm.trans ((R t).trans U)
          map_one' := by ext v; simp
          map_mul' := fun e e' => by ext v; simp }
      have hsub : ∀ c, energySubspace R' c = (energySubspace R c).map U.toLinearEquiv.toLinearMap :=
        fun c => by
        ext v
        rw [Submodule.mem_map]
        refine ⟨fun hv => ⟨U.symm v, fun t => U.injective ?_, U.apply_symm_apply v⟩, ?_⟩
        · rw [map_smul, U.apply_symm_apply]; exact hv t
        · rintro ⟨w, hw, rfl⟩ t
          show U (R _ (U.symm (U w))) = _
          rw [U.symm_apply_apply, hw t]
          exact map_smul U _ w
      refine ⟨R', fun v => U.continuous.comp (hR.1 _), fun t e v => ?_, fun M => ?_, ?_, ?_⟩
      · show U (R _ (U.symm (U (σ e (U.symm v))))) = U (σ _ (U.symm (U (R _ (U.symm v)))))
        rw [U.symm_apply_apply, U.symm_apply_apply, hR.2.1]
      · have := hR.2.2.1 M
        have e : (⨆ a ≤ M, energySubspace R' a) =
            (⨆ a ≤ M, energySubspace R a).map U.toLinearEquiv.toLinearMap := by
          simp only [Submodule.map_iSup, hsub]
        rw [e]
        infer_instance
      · rw [iSup_congr hsub, ← Submodule.map_iSup]
        rw [← Submodule.dense_iff_topologicalClosure_eq_top, Submodule.map_coe]
        exact U.surjective.denseRange.dense_image U.continuous
          (Submodule.dense_iff_topologicalClosure_eq_top.2 hR.2.2.2.1)
      · obtain ⟨N, hN⟩ := hR.2.2.2.2
        exact ⟨N, fun c hc => by rw [hsub, hN c hc, Submodule.map_bot]⟩
    · obtain ⟨x', hx, he⟩ := h.extends_local.1 g hg x
      refine ⟨x', hx, fun y => ?_⟩
      show U (σ g (U.symm (j' x y))) = j' x' y
      rw [← hU x y, U.symm_apply_apply, he y, hU]
    · obtain ⟨y', hy, he⟩ := h.extends_local.2 g hg y
      refine ⟨y', hy, fun x => ?_⟩
      show U (σ g (U.symm (j' x y))) = j' x y'
      rw [← hU x y, U.symm_apply_apply, he x, hU]
  rw [← hτ]
  show U (σ e v) = U (σ e (U.symm (U v)))
  rw [U.symm_apply_apply]

variable {S}

omit [CompleteSpace H] in
/-- A unitary representation of positive energy at a level has a positive energy structure in the
sense used for the fusion, with the integral energies. -/
theorem isPositiveEnergyRepresentation_of_level {l : ℕ}
    (L : LoopGroup.CentralExtension I G l E) (ρ : L.EnergyExtension →* (H ≃ₗᵢ[ℂ] H))
    (ρ' : L.EnergyExtension →* (H →L[ℂ] H)) (hρ : ∀ e v, ρ' e v = ρ e v)
    (h : L.IsPositiveEnergy ρ') :
    IsPositiveEnergyRepresentation (.ofLevel L) (ρ.comp SemidirectProduct.inl) := by
  let R : Multiplicative ℝ →* (H ≃ₗᵢ[ℂ] H) :=
    ρ.comp (L.energyCircle.comp
      { toFun := fun t => Circle.exp (Multiplicative.toAdd t)
        map_one' := Circle.exp_zero
        map_mul' := fun s t => Circle.exp_add _ _ })
  have hle : ∀ n : ℤ, L.energyEigenspace ρ' n ≤ energySubspace R n := fun n v hv t => by
    simp only [LoopGroup.CentralExtension.energyEigenspace, Submodule.mem_iInf] at hv
    have := hv (Circle.exp t)
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero, hρ] at this
    show ρ (L.energyCircle (Circle.exp t)) v = _
    rw [this, Circle.exp_intCast_mul, Circle.coe_zpow]
  have hge : ∀ (a : ℝ) (v : H), v ∈ energySubspace R a → v ≠ 0 →
      ∃ n : ℤ, a = n ∧ v ∈ L.energyEigenspace ρ' n := by
    intro a v hv h0
    have e := hv (2 * Real.pi)
    have h2 : R (Multiplicative.ofAdd (2 * Real.pi)) v = v := by
      show ρ (L.energyCircle (Circle.exp (2 * Real.pi))) v = v
      rw [Circle.exp_two_pi, map_one, map_one]; rfl
    rw [h2] at e
    have h1 : Circle.exp (a * (2 * Real.pi)) = 1 := by
      by_contra hne
      refine hne (Circle.ext ?_)
      by_contra hne'
      exact h0 (((smul_left_injective ℂ h0).ne hne') (by simpa using e.symm)).elim
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
    refine ⟨n, mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) hn, ?_⟩
    simp only [LoopGroup.CentralExtension.energyEigenspace, Submodule.mem_iInf]
    intro w
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero, hρ]
    have hw := hv w.1.arg
    rw [mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) hn, Circle.exp_intCast_mul,
      Circle.coe_zpow, Circle.exp_arg] at hw
    refine Eq.trans ?_ hw
    show _ = ρ (L.energyCircle (Circle.exp w.1.arg)) v
    rw [Circle.exp_arg]
  refine ⟨fun z v => (hρ _ v).symm.trans (h.representation.1 z v), fun v => ?_,
    R, fun v => ?_, fun t e v => ?_, fun M => ?_, ?_, ?_⟩
  · exact (h.representation.2.comp
      ((continuous_id.prodMk (continuous_const (y := (1 : Circle)))).prodMk
        (continuous_const (y := v)))).congr fun e => hρ _ v
  · exact (h.representation.2.comp
      (((continuous_const (y := (1 : E))).prodMk (map_continuous Circle.exp)).prodMk
        (continuous_const (y := v)))).congr fun t => hρ _ v
  · show ρ _ (ρ _ v) = ρ _ (ρ _ v)
    have e' : L.energyCircle (Circle.exp t) * SemidirectProduct.inl e =
        SemidirectProduct.inl (L.rotation (Circle.exp t) e) * L.energyCircle (Circle.exp t) :=
      SemidirectProduct.ext (by simp [LoopGroup.CentralExtension.energyCircle])
        (by simp [LoopGroup.CentralExtension.energyCircle])
    have := congrArg (fun x => ρ x v) e'
    simpa only [map_mul] using! this
  · obtain ⟨N, hN⟩ := h.eventually_bot
    have := h.finiteDimensional
    refine Submodule.finiteDimensional_of_le (S₂ := ⨆ n : ↥(Finset.Icc N ⌊M⌋),
      L.energyEigenspace ρ' n) (iSup₂_le fun a ha v hv => ?_)
    rcases eq_or_ne v 0 with rfl | h0
    · exact zero_mem _
    obtain ⟨n, rfl, hn⟩ := hge a v hv h0
    refine Submodule.mem_iSup_of_mem ⟨n, ?_⟩ hn
    refine Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 ha⟩
    by_contra! hlt
    exact h0 (by simpa [hN n hlt] using hn)
  · refine eq_top_iff.2 (h.dense.ge.trans (Submodule.topologicalClosure_mono ?_))
    exact iSup_le fun n => (hle n).trans (le_iSup (energySubspace R) (n : ℝ))
  · obtain ⟨N, hN⟩ := h.eventually_bot
    refine ⟨N, fun a ha => (Submodule.eq_bot_iff _).2 fun v hv => ?_⟩
    by_contra h0
    obtain ⟨n, rfl, hn⟩ := hge a v hv h0
    exact h0 (by simpa [hN n (by exact_mod_cast ha)] using hn)

variable (S)

omit [CompleteSpace F] in
/-- Nothing is fused over a discrete group, in which the central circle would be discrete. -/
theorem not_isConnesFusion_of_discreteTopology [DiscreteTopology E] {Ω : H₀}
    {j : intertwiners S lowerSemicircle π₀ πH →ₗ[ℂ]
      intertwiners S upperSemicircle π₀ πK →ₗ[ℂ] F} {σ : E →* (F ≃ₗᵢ[ℂ] F)} :
    ¬ IsConnesFusion τ πH πK π₀ Ω j σ := fun h => by
  have hd : DiscreteTopology Circle :=
    DiscreteTopology.of_continuous_injective h.continuous_inl S.inl_injective
  have hc : Continuous fun t : ℝ => Circle.exp t := map_continuous Circle.exp
  have h1 := PreconnectedSpace.constant inferInstance hc (x := Real.pi) (y := 0)
  exact Circle.exp_pi_ne_one (h1.trans Circle.exp_zero)

omit [CompleteSpace F] in
/-- Over a fusion, elements of the extension which no open set separates lie over one loop. -/
theorem rightHom_eq_of_inseparable [T2Space G] {Ω : H₀}
    {j : intertwiners S lowerSemicircle π₀ πH →ₗ[ℂ]
      intertwiners S upperSemicircle π₀ πK →ₗ[ℂ] F} {σ : E →* (F ≃ₗᵢ[ℂ] F)}
    (h : IsConnesFusion τ πH πK π₀ Ω j σ) {e e' : E} (he : Inseparable e e') :
    S.rightHom e = S.rightHom e' :=
  ContMDiffMap.ext fun z => ((he.prod (Inseparable.refl z)).map h.continuous_eval).eq

section Coefficient

variable {κ : Type*} {L : κ → Type*} [∀ k, NormedAddCommGroup (L k)]
  [∀ k, InnerProductSpace ℂ (L k)] [∀ k, CompleteSpace (L k)] {ρ : ∀ k, E →* (L k ≃ₗᵢ[ℂ] L k)}
  {i j : κ} {Ω : H₀} {p : intertwiners S lowerSemicircle π₀ (ρ i) →ₗ[ℂ]
    intertwiners S upperSemicircle π₀ (ρ j) →ₗ[ℂ] F} {σ : E →* (F ≃ₗᵢ[ℂ] F)} {N : κ → ℕ}

/-- The structure constant at `k` is the dimension of the space of intertwiners from `ρ k` to the
fusion product. -/
theorem finrank_intertwiners_eq (h : IsFusionCoefficient τ ρ i j π₀ Ω p σ N) (k : κ) :
    Module.finrank ℂ ↥(intertwiners S Set.univ (ρ k) σ) = N k := by
  obtain ⟨V, hV, hσ⟩ := h.exists_hilbertSum
  have : Nontrivial (L k) := (h.irreducible k).1
  have e : intertwiners S Set.univ (ρ k) σ = UnitaryRepresentation.intertwiners (ρ k) σ :=
    Submodule.ext fun x => ⟨fun hx e v => hx e (by rw [supportedLift_univ]; trivial) v,
      fun hx e _ v => hx e v⟩
  rw [e]
  exact (UnitaryRepresentation.finrank_intertwiners hV hσ (fun k => (h.irreducible k).2)
    h.eq_of_equiv k).2

/-- The structure constants do not depend on the choice of the fusion product. -/
theorem eq_of_isFusionCoefficient {p' : intertwiners S lowerSemicircle π₀ (ρ i) →ₗ[ℂ]
      intertwiners S upperSemicircle π₀ (ρ j) →ₗ[ℂ] F'} {σ' : E →* (F' ≃ₗᵢ[ℂ] F')} {N' : κ → ℕ}
    (h : IsFusionCoefficient τ ρ i j π₀ Ω p σ N) (h' : IsFusionCoefficient τ ρ i j π₀ Ω p' σ' N') :
    N = N' := by
  obtain ⟨U, -, hU⟩ := exists_equiv S h.fusion h'.fusion
  funext k
  rw [← finrank_intertwiners_eq S h k, ← finrank_intertwiners_eq S h' k]
  have hU' : ∀ e w, U.symm (σ' e w) = σ e (U.symm w) := fun e w => by
    rw [← U.symm_apply_apply (σ e (U.symm w)), hU, U.apply_symm_apply]
  exact LinearEquiv.finrank_eq
    { toFun := fun x => ⟨U.toContinuousLinearEquiv.toContinuousLinearMap.comp x.1, fun g hg v => by
        show U (x.1 (ρ k g v)) = σ' g (U (x.1 v))
        rw [x.2 g hg v, hU]⟩
      invFun := fun x => ⟨U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp x.1,
        fun g hg v => by
          show U.symm (x.1 (ρ k g v)) = σ g (U.symm (x.1 v))
          rw [x.2 g hg v, hU']⟩
      map_add' := fun x y => Subtype.ext (ContinuousLinearMap.ext fun v => map_add U _ _)
      map_smul' := fun c x => Subtype.ext (ContinuousLinearMap.ext fun v => map_smul U c _)
      left_inv := fun x => Subtype.ext (ContinuousLinearMap.ext fun v => U.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (ContinuousLinearMap.ext fun v => U.apply_symm_apply _) }

/-- A family with a zero representation has no structure constants: it is not irreducible. -/
theorem not_isFusionCoefficient_of_subsingleton {k : κ} (hk : Subsingleton (L k)) :
    ¬ IsFusionCoefficient τ ρ i j π₀ Ω p σ N :=
  fun h => not_subsingleton_iff_nontrivial.2 (h.irreducible k).1 hk

end Coefficient

section Phase

variable {S} {π : E →* (ℂ ≃ₗᵢ[ℂ] ℂ)} {χ : E → Circle} (hπ : ∀ e v, π e v = (χ e : ℂ) * v)

include hπ

omit [IsTopologicalGroup E] in
/-- An action on the complex line by a phase which the rotations keep has positive energy, all of it
`0`. -/
theorem isEnergyAction_of_phase (hχ : ∀ w e, χ (τ.rotation w e) = χ e) : IsEnergyAction τ π 1 := by
  refine ⟨fun v => continuous_const, fun t e v => ?_, fun M => inferInstance, ?_, 0, fun a ha => ?_⟩
  · show π e v = π (τ.rotation (Circle.exp t) e) v
    rw [hπ, hπ, hχ]
  · exact eq_top_iff.2 fun v _ => Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem 0 fun t => by simp)
  · refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    by_contra hv0
    have e := hv (Real.pi / a)
    rw [mul_div_cancel₀ _ ha.ne] at e
    simp at e
    exact hv0 (by linear_combination e / 2)

omit [IsTopologicalGroup E] in
/-- The complex line with such an action is a vacuum, with vacuum vector `1`. -/
theorem isVacuumVector_of_phase (hχ : ∀ w e, χ (τ.rotation w e) = χ e) (hc : Continuous χ)
    (hinl : ∀ z, χ (S.inl z) = z) : IsVacuumVector τ π (1 : ℂ) := by
  have hE := isEnergyAction_of_phase hπ hχ
  refine ⟨⟨fun z v => by rw [hπ, hinl, smul_eq_mul], fun v => ?_, 1, hE⟩, ⟨inferInstance,
    fun W _ _ => eq_bot_or_eq_top W⟩, norm_one, fun e _ => ⟨χ e, hπ e 1⟩, 1, 0, hE,
    fun t => by simp, ⟨fun h => ?_, fun b hb => ?_⟩⟩
  · exact ((continuous_subtype_val.comp hc).mul continuous_const).congr fun e => (hπ e v).symm
  · have h1 : (1 : ℂ) ∈ energySubspace (1 : Multiplicative ℝ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) 0 := fun t => by simp
    rw [h] at h1
    exact one_ne_zero ((Submodule.mem_bot ℂ).1 h1)
  · by_contra! hlt
    refine hb ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
    by_contra hv0
    have e := hv (Real.pi / b)
    rw [mul_div_cancel₀ _ hlt.ne] at e
    simp at e
    exact hv0 (by linear_combination e / 2)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- Every map of the complex line intertwines such an action with itself. -/
theorem mem_intertwiners_of_phase (A : Set Circle) (x : ℂ →L[ℂ] ℂ) : x ∈ intertwiners S A π π :=
  fun g _ v => by
    rw [hπ, hπ]
    exact x.map_smul (χ g : ℂ) v

omit [TopologicalSpace E] [IsTopologicalGroup E] hπ in
variable (S π) in
/-- The pairing of two intertwiners of the complex line: the product of their values. -/
def linePairing : intertwiners S lowerSemicircle π π →ₗ[ℂ] intertwiners S upperSemicircle π π →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => (x : ℂ →L[ℂ] ℂ) 1 * (y : ℂ →L[ℂ] ℂ) 1)
    (fun x x' y => by simp [add_mul]) (fun c x y => by simp [mul_assoc])
    (fun x y y' => by simp [mul_add]) (fun c x y => by simp [mul_left_comm])

/-- The vacuum on the complex line fused with itself is that vacuum, if it is determined by the two
local actions. -/
theorem isConnesFusion_of_phase (hG : CompactSpace G) (hS : Continuous S.inl)
    (hev : Continuous fun p : E × Circle => S.rightHom p.1 p.2)
    (hχ : ∀ w e, χ (τ.rotation w e) = χ e) (hc : Continuous χ) (hinl : ∀ z, χ (S.inl z) = z)
    (h : ∀ σ : E →* (ℂ ≃ₗᵢ[ℂ] ℂ), IsPositiveEnergyRepresentation τ σ →
      ExtendsLocalActions S (linePairing S π) σ → σ = π) :
    IsConnesFusion τ π π π (1 : ℂ) (linePairing S π) π := by
  have hv := isVacuumVector_of_phase hπ hχ hc hinl
  have hlin : ∀ (f : ℂ →L[ℂ] ℂ) (v : ℂ), f v = v * f 1 := fun f v => by
    simpa using f.map_smul v 1
  refine
    { compactSpace := hG
      central := range_inl_le_center S hv.1
      continuous_inl := hS
      continuous_eval := hev
      completeSpace := inferInstance
      vacuum := hv
      left_positive := hv.1
      right_positive := hv.1
      inner_eq := fun x₁ x₂ y₁ y₂ => ?_
      dense := eq_top_iff.2 fun v _ => Submodule.le_topologicalClosure _ ?_
      positive := hv.1
      extends_local := ⟨fun g _ x => ⟨(χ g : ℂ) • x, fun v => (hπ g _).symm, fun y => ?_⟩,
        fun g _ y => ⟨(χ g : ℂ) • y, fun v => (hπ g _).symm, fun x => ?_⟩⟩
      unique := h }
  · have hadj : ∀ (f : ℂ →L[ℂ] ℂ) (v : ℂ),
        ContinuousLinearMap.adjoint f v = (starRingEnd ℂ) (f 1) * v := fun f v => by
      have := ContinuousLinearMap.adjoint_inner_right f 1 v
      simpa [RCLike.inner_apply, mul_comm] using this
    rw [hadj, hlin (x₁ : ℂ →L[ℂ] ℂ) (ContinuousLinearMap.adjoint _ _), hadj]
    simp [linePairing, RCLike.inner_apply]
    ring
  · rw [show v = v • (1 : ℂ) by simp]
    exact Submodule.smul_mem _ v (Submodule.subset_span
      ⟨⟨.id ℂ ℂ, mem_intertwiners_of_phase hπ _ _⟩, ⟨.id ℂ ℂ, mem_intertwiners_of_phase hπ _ _⟩,
        by simp [linePairing]⟩)
  · rw [hπ, map_smul]
    rfl
  · rw [hπ, map_smul]
    rfl

omit hπ in
/-- Such a fusion contains the vacuum once. -/
theorem isFusionCoefficient_of_phase {p : intertwiners S lowerSemicircle π π →ₗ[ℂ]
      intertwiners S upperSemicircle π π →ₗ[ℂ] ℂ} (h : IsConnesFusion τ π π π (1 : ℂ) p π) :
    IsFusionCoefficient τ (fun _ : Unit => π) () () π (1 : ℂ) p π 1 where
  positive _ := h.positive
  irreducible _ := h.vacuum.2.1
  eq_of_equiv _ _ _ := rfl
  fusion := h
  exists_hilbertSum := by
    have hs : ∀ q q' : (Σ k : Unit, Fin ((1 : Unit → ℕ) k)), q = q' := fun q q' =>
      Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))
    refine ⟨fun _ => LinearIsometry.id, IsHilbertSum.mk (fun q q' h => absurd (hs q q') h) ?_,
      fun _ _ _ => rfl⟩
    refine le_trans ?_ (Submodule.le_topologicalClosure _)
    exact fun v _ => Submodule.mem_iSup_of_mem ⟨(), (0 : Fin 1)⟩ ⟨v, rfl⟩

end Phase

end General

/-! ### The vacuum of `SU(2)` at level zero -/

open UnitQuaternionLoop

attribute [local instance] Manifold.finrank_real_quaternion_fact
  Manifold.lieGroup_unitSphere_quaternion finrank_real_complex_fact'
  UnitQuaternionLoop.lieGroup_smooth UnitQuaternionLoop.isTopologicalGroup_unitQuat

/-- Over the empty arc of the loop group of `SU(2)` lies only the central circle. -/
theorem supportedLift_empty_levelZero :
    supportedLift splitExtension ∅ = splitExtension.inl.range :=
  supportedLift_empty _

/-- The identity of the scalars intertwines any action with itself over the empty arc. -/
theorem id_mem_intertwiners_levelZero :
    ∀ π : SplitLoop →* (ℂ ≃ₗᵢ[ℂ] ℂ),
      ContinuousLinearMap.id ℂ ℂ ∈ intertwiners splitExtension ∅ π π :=
  fun _ => id_mem_intertwiners _ _

/-- The action of the line on the scalars by `exp (i a t)` has energy `a`. -/
theorem energySubspace_scalar_complex :
    ∀ (a : ℝ) (R : Multiplicative ℝ →* (ℂ ≃ₗᵢ[ℂ] ℂ)),
      (∀ (t : ℝ) (v : ℂ), R (Multiplicative.ofAdd t) v = (Circle.exp (a * t) : ℂ) • v) →
        energySubspace R a = ⊤ :=
  fun a R h => energySubspace_scalar a R h

/-- A loop supported in the upper semicircle is `1` at its two ends. -/
theorem loop_eq_one_of_im_eq_zero {g : SplitLoop}
    (hg : g ∈ supportedLift splitExtension upperSemicircle) {z : Circle} (hz : (z : ℂ).im = 0) :
    g.loop z = 1 :=
  eq_of_im_nonpos g.loop.contMDiff.continuous (fun w hw => hg w (not_le.2 hw)) hz.le

/-- The loops of the two semicircles of the unit quaternions lift to commuting elements. -/
theorem commute_levelZero :
    ∀ g ∈ supportedLift splitExtension upperSemicircle,
      ∀ h ∈ supportedLift splitExtension lowerSemicircle, Commute g h := by
  intro g hg h hh
  refine commute_splitLoop fun z => ?_
  rcases le_total 0 ((z : ℂ).im) with hz | hz
  · rcases hz.lt_or_eq with hz' | hz'
    · have : h.loop z = 1 := hh z fun hl => absurd hl (not_le.2 hz')
      rw [this]
      exact Commute.one_right _
    · suffices g.loop z = 1 by rw [this]; exact Commute.one_left _
      exact loop_eq_one_of_im_eq_zero hg hz'.symm
  · rcases hz.lt_or_eq with hz' | hz'
    · have : g.loop z = 1 := hg z fun hl => absurd hl (not_le.2 hz')
      rw [this]
      exact Commute.one_left _
    · suffices g.loop z = 1 by rw [this]; exact Commute.one_left _
      exact loop_eq_one_of_im_eq_zero hg hz'

/-- The upper semicircle contains `i`, the lower one does not. -/
theorem exp_half_pi_mem :
    Circle.exp (Real.pi / 2) ∈ upperSemicircle ∧ Circle.exp (Real.pi / 2) ∉ lowerSemicircle := by
  simp [upperSemicircle, lowerSemicircle, Circle.coe_exp]

/-- The lower semicircle contains `-i`, the upper one does not. -/
theorem exp_neg_half_pi_mem :
    Circle.exp (-(Real.pi / 2)) ∈ lowerSemicircle ∧
      Circle.exp (-(Real.pi / 2)) ∉ upperSemicircle := by
  simp [upperSemicircle, lowerSemicircle, Circle.coe_exp]

/-- Every map of the scalars intertwines the level-zero vacuum with itself. -/
theorem mem_intertwiners_levelZero (A : Set Circle) (x : ℂ →L[ℂ] ℂ) :
    x ∈ intertwiners splitExtension A phaseAction phaseAction :=
  mem_intertwiners_of_phase phaseAction_apply A x

/-- The level-zero vacuum has positive energy, all of it `0`. -/
theorem isEnergyAction_levelZero : IsEnergyAction unitQuaternionRotation phaseAction 1 :=
  isEnergyAction_of_phase phaseAction_apply fun _ _ => rfl

/-- The vector `1` is a vacuum vector at level zero. -/
theorem isVacuumVector_levelZero : IsVacuumVector unitQuaternionRotation phaseAction (1 : ℂ) :=
  isVacuumVector_of_phase phaseAction_apply (fun _ _ => rfl) SplitLoop.continuous_phase fun _ => rfl

/-- The level-zero vacuum of `SU(2)` fused with itself is that vacuum. -/
theorem isConnesFusion_levelZero :
    IsConnesFusion unitQuaternionRotation phaseAction phaseAction phaseAction (1 : ℂ)
      (linePairing splitExtension phaseAction) phaseAction :=
  isConnesFusion_of_phase phaseAction_apply inferInstance
    UnitQuaternionLoop.isClosedEmbedding_inl.continuous UnitQuaternionLoop.continuous_eval
    (fun _ _ => rfl) SplitLoop.continuous_phase (fun _ => rfl) fun _ hσ _ => eq_phaseAction hσ.1

/-- At level zero the loop group of `SU(2)` has a vacuum whose square under fusion exists. -/
theorem exists_isConnesFusion_levelZero :
    ∃ (π₀ : SplitLoop →* (ℂ ≃ₗᵢ[ℂ] ℂ))
      (j : intertwiners splitExtension lowerSemicircle π₀ π₀ →ₗ[ℂ]
        intertwiners splitExtension upperSemicircle π₀ π₀ →ₗ[ℂ] ℂ)
      (σ : SplitLoop →* (ℂ ≃ₗᵢ[ℂ] ℂ)), IsConnesFusion unitQuaternionRotation π₀ π₀ π₀ (1 : ℂ) j σ :=
  ⟨phaseAction, _, phaseAction, isConnesFusion_levelZero⟩

/-- The fusion of the level-zero vacuum with itself contains the vacuum once. -/
theorem isFusionCoefficient_levelZero :
    IsFusionCoefficient unitQuaternionRotation (fun _ : Unit => phaseAction) () () phaseAction (1 : ℂ)
      (linePairing splitExtension phaseAction) phaseAction 1 :=
  isFusionCoefficient_of_phase isConnesFusion_levelZero

/-- Every count of the vacuum in its square at level zero is one. -/
theorem eq_one_of_isFusionCoefficient_levelZero :
    ∀ (p : intertwiners splitExtension lowerSemicircle phaseAction phaseAction →ₗ[ℂ]
        intertwiners splitExtension upperSemicircle phaseAction phaseAction →ₗ[ℂ] ℂ)
      (σ : SplitLoop →* (ℂ ≃ₗᵢ[ℂ] ℂ)) (N : Unit → ℕ),
      IsFusionCoefficient unitQuaternionRotation (fun _ : Unit => phaseAction) () () phaseAction (1 : ℂ)
        p σ N → N () = 1 :=
  fun _ _ _ h => congrFun (eq_of_isFusionCoefficient splitExtension h isFusionCoefficient_levelZero) ()

/-- A family with a member in which the central circle acts by the inverse scalars has no structure
constants, whether that member is fused or not. -/
theorem not_isFusionCoefficient_of_ne_character :
    ∀ (χ : SplitLoop →* (ℂ ≃ₗᵢ[ℂ] ℂ))
      (p : intertwiners splitExtension lowerSemicircle phaseAction phaseAction →ₗ[ℂ]
        intertwiners splitExtension upperSemicircle phaseAction phaseAction →ₗ[ℂ] ℂ)
      (σ : SplitLoop →* (ℂ ≃ₗᵢ[ℂ] ℂ)) (N : Bool → ℕ),
      (∀ z : Circle, χ (splitExtension.inl z) 1 = ((z⁻¹ : Circle) : ℂ)) →
        ¬ IsFusionCoefficient unitQuaternionRotation (fun b => cond b phaseAction χ) true true phaseAction
          (1 : ℂ) p σ N := by
  intro χ p σ N hχ h
  have e := (hχ (Circle.exp (Real.pi / 2))).symm.trans ((h.positive false).1 _ _)
  have e' := congrArg Complex.im e
  simp [Circle.coe_exp] at e'
  norm_num at e'

/-- At level zero there is a positive energy representation on `ℓ²(ℕ)`, the `n`th coordinate having
energy `n`: the definition does not bound the energies from above. -/
theorem exists_isPositiveEnergyRepresentation_ellTwo :
    ∃ π : SplitLoop →* (DiagonalPhase.EllTwo ≃ₗᵢ[ℂ] DiagonalPhase.EllTwo),
      IsPositiveEnergyRepresentation unitQuaternionRotation π := by
  let π : SplitLoop →* (DiagonalPhase.EllTwo ≃ₗᵢ[ℂ] DiagonalPhase.EllTwo) :=
    DiagonalPhase.diagHom.comp
      { toFun := fun x _ => x.phase
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  let R : Multiplicative ℝ →* (DiagonalPhase.EllTwo ≃ₗᵢ[ℂ] DiagonalPhase.EllTwo) :=
    DiagonalPhase.diagHom.comp
      { toFun := fun t (n : ℕ) => Circle.exp ((n : ℝ) * Multiplicative.toAdd t)
        map_one' := funext fun n => by simp
        map_mul' := fun s t => funext fun n => by simp [mul_add, Circle.exp_add] }
  have hR : ∀ (t : ℝ) (f : DiagonalPhase.EllTwo) (n : ℕ),
      (R (Multiplicative.ofAdd t) f) n = (Circle.exp ((n : ℝ) * t) : ℂ) * f n := fun _ _ _ => rfl
  -- a coordinate of energy other than `a` vanishes
  have hzero : ∀ (a : ℝ) (f : DiagonalPhase.EllTwo), f ∈ energySubspace R a →
      ∀ n : ℕ, (n : ℝ) ≠ a → f n = 0 := by
    intro a f hf n hn
    set t := Real.pi / ((n : ℝ) - a) with ht
    have e := congrArg (fun g : DiagonalPhase.EllTwo => g n) (hf t)
    simp only [hR, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at e
    have hne : Circle.exp ((n : ℝ) * t) ≠ Circle.exp (a * t) := fun h => by
      refine Circle.exp_pi_ne_one ?_
      rw [← mul_div_cancel₀ Real.pi (sub_ne_zero.2 hn), ← ht, sub_mul, Circle.exp_sub, h,
        div_self']
    by_contra h0
    exact hne (Circle.ext (mul_right_cancel₀ h0 e))
  have hsingle : ∀ (m : ℕ) (c : ℂ), lp.single 2 m c ∈ energySubspace R (m : ℝ) := fun m c t => by
    refine lp.ext (funext fun j => ?_)
    rw [hR, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = m
    · subst hj; rfl
    · simp [lp.single_apply, hj]
  refine ⟨π, fun z v => lp.ext (funext fun n => rfl), fun v =>
    DiagonalPhase.continuous_diagIso (u := fun (x : SplitLoop) _ => x.phase)
      (fun _ => SplitLoop.continuous_phase) v,
    R, fun v => DiagonalPhase.continuous_diagIso
      (u := fun t n => Circle.exp ((n : ℝ) * t)) (fun n => by fun_prop) v,
    fun t e v => lp.ext (funext fun n => mul_left_comm _ _ _), fun M => ?_, ?_, 0, fun a ha => ?_⟩
  · have : FiniteDimensional ℂ ↥(Submodule.span ℂ
        ((fun m : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ)) '' Set.Iic ⌊M⌋₊)) :=
      FiniteDimensional.span_of_finite ℂ ((Set.finite_Iic _).image _)
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ ((fun m : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ)) ''
        Set.Iic ⌊M⌋₊)) (h := iSup₂_le fun a ha f hf => ?_)
    have : f = ∑ m ∈ Finset.Iic ⌊M⌋₊, f m • lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ) := by
      refine lp.ext (funext fun j => ?_)
      simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_Iic]
      split_ifs with hj
      · rfl
      · exact hzero a f hf j fun h => hj (Nat.le_floor (h ▸ ha))
    rw [this]
    exact Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨m, Finset.mem_Iic.1 hm, rfl⟩)
  · refine Submodule.eq_top_iff'.2 fun f => ?_
    set T := ⨆ a, energySubspace R a
    refine T.isClosed_topologicalClosure.mem_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) f)
      (Filter.Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ =>
        T.le_topologicalClosure ?_)
    exact Submodule.mem_iSup_of_mem (i : ℝ) (hsingle i (f i))
  · exact (Submodule.eq_bot_iff _).2 fun f hf => lp.ext (funext fun n => hzero a f hf n
      (ha.trans_le n.cast_nonneg).ne')

/-- The zero vector is no vacuum, so nothing is fused over it. -/
theorem not_isConnesFusion_zero_vacuum :
    ∀ (π : SplitLoop →* (ℂ ≃ₗᵢ[ℂ] ℂ))
      (j : intertwiners splitExtension lowerSemicircle π π →ₗ[ℂ]
        intertwiners splitExtension upperSemicircle π π →ₗ[ℂ] PiLp 2 (fun _ : Fin 0 => ℂ))
      (σ : SplitLoop →* (PiLp 2 (fun _ : Fin 0 => ℂ) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 0 => ℂ))),
      ¬ IsConnesFusion unitQuaternionRotation π π π (0 : ℂ) j σ :=
  fun _ _ _ h => zero_ne_one (norm_zero.symm.trans h.vacuum.2.2.1)

/-- No fusion has a left factor in which the central circle acts by another character. -/
theorem not_isConnesFusion_of_ne_character :
    ∀ (π₀ π : SplitLoop →* (ℂ ≃ₗᵢ[ℂ] ℂ))
      (j : intertwiners splitExtension lowerSemicircle π₀ π →ₗ[ℂ]
        intertwiners splitExtension upperSemicircle π₀ π₀ →ₗ[ℂ] PiLp 2 (fun _ : Fin 0 => ℂ))
      (σ : SplitLoop →* (PiLp 2 (fun _ : Fin 0 => ℂ) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 0 => ℂ))),
      (∀ z : Circle, π (splitExtension.inl z) 1 = ((z⁻¹ : Circle) : ℂ)) →
        ¬ IsConnesFusion unitQuaternionRotation π π₀ π₀ (1 : ℂ) j σ := by
  intro π₀ π j σ hπ h
  have e := (hπ (Circle.exp (Real.pi / 2))).symm.trans (h.left_positive.1 _ _)
  have e' := congrArg Complex.im e
  simp [Circle.coe_exp] at e'
  norm_num at e'

/-! ### The vacuum of `U(1)` at level zero -/

/-- A unitary action of the loops of `U(1)` with a phase on the complex line which has positive energy
and is trivial on the loops of the upper semicircle is the action by the phase. -/
theorem eq_phaseAction_of_upperSemicircle
    {σ : PhasedLoop (𝓡 1) Circle →* (ℂ ≃ₗᵢ[ℂ] ℂ)}
    (hσ : IsPositiveEnergyRepresentation (PhasedLoop.loopRotation (𝓡 1) Circle) σ)
    (h : ∀ γ : LoopGroup (𝓡 1) Circle, (∀ z ∉ upperSemicircle, γ z = 1) → σ ⟨γ, 1⟩ 1 = 1) :
    σ = PhasedLoop.phaseAction := by
  have hlin : ∀ (f : ℂ ≃ₗᵢ[ℂ] ℂ) (v : ℂ), f v = v * f 1 := fun f v => by
    simpa using map_smul f v 1
  let N : Subgroup (LoopGroup (𝓡 1) Circle) :=
    (σ.comp
      { toFun := fun γ => (⟨γ, 1⟩ : PhasedLoop (𝓡 1) Circle)
        map_one' := rfl
        map_mul' := fun _ _ => PhasedLoop.ext rfl (mul_one (1 : Circle)).symm }).ker
  have hN : ∀ γ : LoopGroup (𝓡 1) Circle, γ ∈ N ↔ σ ⟨γ, 1⟩ 1 = 1 := fun γ => by
    rw [MonoidHom.mem_ker]
    refine ⟨fun h => congrArg (fun f : ℂ ≃ₗᵢ[ℂ] ℂ => f 1) h, fun h => ?_⟩
    refine LinearIsometryEquiv.ext fun v => ?_
    show σ ⟨γ, 1⟩ v = v
    rw [hlin, h, mul_one]
  have htop : N = ⊤ := by
    refine circleLoops_eq_top N (fun γ hγ => (hN γ).2 (h γ fun z hz => hγ z (not_le.1 hz)))
      fun γ hγ w δ hδ => (hN δ).2 ?_
    obtain ⟨R, hR⟩ := hσ.2.2
    have e := hR.2.1 (w : ℂ).arg ⟨γ, 1⟩ 1
    rw [(hN γ).1 hγ, Circle.exp_arg, hlin (σ _) (R _ 1)] at e
    have e' : (PhasedLoop.loopRotation (𝓡 1) Circle).rotation w ⟨γ, 1⟩ = ⟨δ, 1⟩ :=
      PhasedLoop.ext (ContMDiffMap.ext fun z => (hδ z).symm) rfl
    rw [e'] at e
    exact (mul_right_eq_self₀.1 e.symm).resolve_right fun h0 =>
      one_ne_zero ((R _).injective (h0.trans (map_zero (R _)).symm))
  refine MonoidHom.ext fun x => LinearIsometryEquiv.ext fun v => ?_
  have hx : x = (PhasedLoop.extension (𝓡 1) Circle).inl x.phase * ⟨x.loop, 1⟩ :=
    PhasedLoop.ext (one_mul x.loop).symm (mul_one _).symm
  have h1 : σ ⟨x.loop, 1⟩ v = v := by
    rw [hlin, (hN x.loop).1 (htop ▸ Subgroup.mem_top _), mul_one]
  conv_lhs => rw [hx, map_mul]
  show σ _ (σ _ v) = _
  rw [h1, hσ.1]
  rfl

/-- The value of a loop at one point is no representation of positive energy, though it is a
character trivial on the loops of an arc: it is not compatible with the rotation of loops. -/
theorem not_isPositiveEnergyRepresentation_apply_one :
    ∀ σ : PhasedLoop (𝓡 1) Circle →* (ℂ ≃ₗᵢ[ℂ] ℂ),
      (∀ x, σ x 1 = x.phase * x.loop 1) →
        ¬ IsPositiveEnergyRepresentation (PhasedLoop.loopRotation (𝓡 1) Circle) σ := by
  intro σ h hσ
  obtain ⟨R, hR⟩ := hσ.2.2
  let x : PhasedLoop (𝓡 1) Circle := ⟨⟨fun z => z, contMDiff_id⟩, 1⟩
  have hx : σ x 1 = 1 := (h x).trans (one_mul 1)
  have e := hR.2.1 Real.pi x 1
  have e' := map_smul (σ ((PhasedLoop.loopRotation (𝓡 1) Circle).rotation (Circle.exp Real.pi) x))
    (R (Multiplicative.ofAdd Real.pi) 1) 1
  rw [smul_eq_mul, mul_one, h] at e'
  rw [hx, e'] at e
  have h1 : (1 : ℂ) * ((Circle.exp Real.pi)⁻¹ * 1 : Circle) = 1 :=
    (mul_eq_left₀ fun h0 => one_ne_zero ((R _).injective (h0.trans (map_zero (R _)).symm))).1 e.symm
  rw [one_mul, mul_one] at h1
  exact Circle.exp_pi_ne_one (inv_eq_one.1 (Circle.ext h1))

/-- The level-zero vacuum of `U(1)` fused with itself is that vacuum. -/
theorem isConnesFusion_circle :
    IsConnesFusion (PhasedLoop.loopRotation (𝓡 1) Circle) PhasedLoop.phaseAction
      PhasedLoop.phaseAction PhasedLoop.phaseAction (1 : ℂ)
      (linePairing (PhasedLoop.extension (𝓡 1) Circle) PhasedLoop.phaseAction)
      PhasedLoop.phaseAction := by
  refine isConnesFusion_of_phase PhasedLoop.phaseAction_apply inferInstance
    PhasedLoop.continuous_inl PhasedLoop.continuous_loop_apply (fun _ _ => rfl)
    PhasedLoop.continuous_phase (fun _ => rfl) fun σ hσ h =>
      eq_phaseAction_of_upperSemicircle hσ fun γ hγ => ?_
  obtain ⟨x, hx, hy⟩ := h.1 ⟨γ, 1⟩ hγ ⟨.id ℂ ℂ, fun _ _ _ => rfl⟩
  have e := hy ⟨.id ℂ ℂ, fun _ _ _ => rfl⟩
  have hx1 : (x : ℂ →L[ℂ] ℂ) 1 = 1 := (hx 1).trans (one_mul 1)
  simpa [linePairing, hx1] using e

/-- At level zero the loop group of `U(1)` has a vacuum whose square under fusion exists. -/
theorem exists_isConnesFusion_circle :
    ∃ (π₀ : PhasedLoop (𝓡 1) Circle →* (ℂ ≃ₗᵢ[ℂ] ℂ))
      (j : intertwiners (PhasedLoop.extension (𝓡 1) Circle) lowerSemicircle π₀ π₀ →ₗ[ℂ]
        intertwiners (PhasedLoop.extension (𝓡 1) Circle) upperSemicircle π₀ π₀ →ₗ[ℂ] ℂ)
      (σ : PhasedLoop (𝓡 1) Circle →* (ℂ ≃ₗᵢ[ℂ] ℂ)),
      IsConnesFusion (PhasedLoop.loopRotation (𝓡 1) Circle) π₀ π₀ π₀ (1 : ℂ) j σ :=
  ⟨_, _, _, isConnesFusion_circle⟩

/-- The square of the vacuum of `U(1)` at level zero contains the vacuum once. -/
theorem isFusionCoefficient_circle :
    IsFusionCoefficient (PhasedLoop.loopRotation (𝓡 1) Circle)
      (fun _ : Unit => PhasedLoop.phaseAction) () () PhasedLoop.phaseAction (1 : ℂ)
      (linePairing (PhasedLoop.extension (𝓡 1) Circle) PhasedLoop.phaseAction)
      PhasedLoop.phaseAction 1 :=
  isFusionCoefficient_of_phase isConnesFusion_circle

end LoopGroup.ConnesFusionSanity

end
