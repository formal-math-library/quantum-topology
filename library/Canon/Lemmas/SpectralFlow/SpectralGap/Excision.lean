/-
Excision of the parity of spectral flows in a gap.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Excision
import Canon.Lemmas.SpectralFlow.SpectralGap.Congruence

/-!
# Excision in a gap

The excision of parities for operators with compact resolvent holds when the operators have only
discrete spectrum in a gap about zero, as on manifolds with cylindrical ends: an isometry of the
sum of the spaces carries one change to the other and moves the unchanged pair by a bounded term
which is compact on the domain.  A square of operators then keeps some gap, and two of its edges
are complex linear.

## Main results

* `SpectralFlow.GapResolvent.pairOp`: the gap of a pair.
* `SpectralFlow.GapResolvent.segmentFlow_pairOp`: flows of pairs add.
* `SpectralFlow.GapResolvent.exists_compact_norm_le`: the estimate up to a compact map.
* `SpectralFlow.GapResolvent.denseRange`: the domain is dense.
* `SpectralFlow.GapResolvent.inner_map_eq_of_forall`: symmetry is seen on the domain.
* `SpectralFlow.GapResolvent.negOnePow_segmentFlow_eq_of_swap`: the excision.
-/

open Set AffineMap Module ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.GapResolvent

open CompactResolvent (toPMap pairOp pairOp_apply pairOp_add pairOp_smul)

variable {X X₁ X₂ 𝓗 𝓗₁ 𝓗₂ Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup 𝓗₁] [InnerProductSpace ℝ 𝓗₁] [NormedAddCommGroup 𝓗₂]
  [InnerProductSpace ℝ 𝓗₂] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {j₁ T₁ : X₁ →L[ℝ] 𝓗₁} {j₂ T₂ : X₂ →L[ℝ] 𝓗₂} {j T : X →L[ℝ] 𝓗} {g : ℝ}

/-- A shifted pair is the pair of the shifts. -/
private theorem pairOp_sub_smul (T₁ j₁ : X₁ →L[ℝ] 𝓗₁) (T₂ j₂ : X₂ →L[ℝ] 𝓗₂) (c : ℝ) :
    CompactResolvent.pairOp T₁ T₂ - c • CompactResolvent.pairOp j₁ j₂ =
      CompactResolvent.pairOp (T₁ - c • j₁) (T₂ - c • j₂) :=
  ContinuousLinearMap.ext fun _ => rfl

/-- A pair is injective exactly when both members are. -/
private theorem injective_pairOp_iff {S₁ : X₁ →L[ℝ] 𝓗₁} {S₂ : X₂ →L[ℝ] 𝓗₂} :
    Function.Injective (CompactResolvent.pairOp S₁ S₂) ↔
      Function.Injective S₁ ∧ Function.Injective S₂ := by
  show Function.Injective (WithLp.toLp 2 ∘ Prod.map S₁ S₂) ↔ _
  rw [(WithLp.toLp_injective 2).of_comp_iff, Prod.map_injective]

/-- **A pair of operators in a gap** has that gap. -/
theorem pairOp (h₁ : GapResolvent j₁ T₁ g) (h₂ : GapResolvent j₂ T₂ g) :
    GapResolvent (CompactResolvent.pairOp j₁ j₂) (CompactResolvent.pairOp T₁ T₂) g where
  injective := injective_pairOp_iff.2 ⟨h₁.injective, h₂.injective⟩
  symm a b := by
    simp only [pairOp_apply, WithLp.prod_inner_apply, h₁.symm, h₂.symm]
  bijective_of_injective c hc hinj := by
    rw [pairOp_sub_smul] at hinj ⊢
    exact (WithLp.toLp_bijective 2).comp (Function.Bijective.prodMap
      (h₁.bijective_of_injective c hc (injective_pairOp_iff.1 hinj).1)
      (h₂.bijective_of_injective c hc (injective_pairOp_iff.1 hinj).2))
  finite_kernel c hc := by
    have := h₁.finite_kernel c hc
    have := h₂.finite_kernel c hc
    set k₁ := LinearMap.ker ((T₁ : X₁ →ₗ[ℝ] 𝓗₁) - c • (j₁ : X₁ →ₗ[ℝ] 𝓗₁))
    set k₂ := LinearMap.ker ((T₂ : X₂ →ₗ[ℝ] 𝓗₂) - c • (j₂ : X₂ →ₗ[ℝ] 𝓗₂))
    have := finiteDimensional_prod k₁ k₂
    refine Submodule.finiteDimensional_of_le (S₂ := k₁.prod k₂) fun a ha => ?_
    have ha' := congrArg WithLp.ofLp (LinearMap.mem_ker.1 ha)
    exact ⟨LinearMap.mem_ker.2 (congrArg Prod.fst ha'),
      LinearMap.mem_ker.2 (congrArg Prod.snd ha')⟩
  finite_eigenvalues b hb := ((h₁.finite_eigenvalues b hb).union
      (h₂.finite_eigenvalues b hb)).subset fun μ ⟨hμ, hn⟩ => by
    rw [pairOp_sub_smul, injective_pairOp_iff, not_and_or] at hn
    exact hn.imp (⟨hμ, ·⟩) (⟨hμ, ·⟩)

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace 𝓗₁] [CompleteSpace 𝓗₂]

/-- **Flows of pairs add.** -/
theorem segmentFlow_pairOp {S₁ : Y → X₁ →L[ℝ] 𝓗₁} {S₂ : Y → X₂ →L[ℝ] 𝓗₂} {C : Set Y}
    (hC : Convex ℝ C) (hS₁ : ContinuousOn S₁ C) (hS₂ : ContinuousOn S₂ C) (hg : 0 < g)
    (h₁ : ∀ p ∈ C, GapResolvent j₁ (S₁ p) g) (h₂ : ∀ p ∈ C, GapResolvent j₂ (S₂ p) g)
    {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    segmentFlow (CompactResolvent.pairOp j₁ j₂)
        (fun p => CompactResolvent.pairOp (S₁ p) (S₂ p)) x y =
      segmentFlow j₁ S₁ x y + segmentFlow j₂ S₂ x y := by
  set c : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by simp [c, projIcc_of_mem _ ht]
  have hm : ∀ t, lineMap x y (c t) ∈ C := fun t => hC.lineMap_mem hx hy (projIcc 0 1 _ t).2
  refine segmentFlow_eq (IsSpectralFlow.congr_family
    (D := fun t => toPMap (CompactResolvent.pairOp j₁ j₂)
      (CompactResolvent.pairOp (S₁ (lineMap x y (c t))) (S₂ (lineMap x y (c t)))))
    (fun t ht => by rw [hc t ht]) ?_)
  refine IsSpectralFlow.of_eigenspace_eq_map
    (D := fun t => directSum (toPMap j₁ (S₁ (lineMap x y (c t))))
      (toPMap j₂ (S₂ (lineMap x y (c t)))))
    (WithLp.linearEquiv 2 ℝ (𝓗₁ × 𝓗₂)).symm (fun t μ => ?_)
    (((isSpectralFlow_segmentFlow hC hS₁ hg h₁ hx hy).congr_family
      (D' := fun t => toPMap j₁ (S₁ (lineMap x y (c t)))) fun t ht => by rw [hc t ht]).directSum
      ((isSpectralFlow_segmentFlow hC hS₂ hg h₂ hx hy).congr_family
      (D' := fun t => toPMap j₂ (S₂ (lineMap x y (c t)))) fun t ht => by rw [hc t ht]))
  have h₁' := (h₁ _ (hm t)).injective
  have h₂' := (h₂ _ (hm t)).injective
  rw [eigenspace_directSum, CompactResolvent.eigenspace_toPMap h₁',
    CompactResolvent.eigenspace_toPMap h₂',
    CompactResolvent.eigenspace_toPMap (injective_pairOp_iff.2 ⟨h₁', h₂'⟩)]
  ext v
  simp only [Submodule.mem_map, Submodule.mem_prod, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, sub_eq_zero]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha' := congrArg WithLp.ofLp ha
    exact ⟨(j₁ a.1, j₂ a.2),
      ⟨⟨a.1, congrArg Prod.fst ha', rfl⟩, ⟨a.2, congrArg Prod.snd ha', rfl⟩⟩, rfl⟩
  · rintro ⟨w, ⟨⟨a₁, h1, e1⟩, ⟨a₂, h2, e2⟩⟩, rfl⟩
    refine ⟨(a₁, a₂), ?_, ?_⟩
    · exact congrArg₂ (fun p q => WithLp.toLp 2 (p, q)) h1 h2
    · exact congrArg₂ (fun p q => WithLp.toLp 2 (p, q)) e1 e2

variable [CompleteSpace X] [CompleteSpace 𝓗]

omit [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace 𝓗₁] [CompleteSpace 𝓗₂] in
/-- **The estimate up to a compact map**: off its finite kernel the operator is bounded below. -/
theorem exists_compact_norm_le (h : GapResolvent j T g) (hg : 0 < g) :
    ∃ (K : X →L[ℝ] X) (C : ℝ), IsCompactOperator K ∧ ∀ a, ‖a‖ ≤ C * (‖T a‖ + ‖K a‖) := by
  obtain ⟨hker, hclosed⟩ := h.semiFredholm_add_comp 0 (by simpa using hg)
  rw [ContinuousLinearMap.zero_comp, add_zero] at hker hclosed
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional T.ker
  set X₁ : Submodule ℝ X := p.ker
  have : CompleteSpace X₁ := p.isClosed_ker.completeSpace_coe
  set K : X →L[ℝ] X := T.ker.subtypeL ∘L p
  have hTK : ∀ a, T (K a) = 0 := fun a => (p a).2
  have hmem : ∀ a, a - K a ∈ X₁ := fun a => by
    show p (a - K a) = 0
    rw [map_sub, show p (K a) = p a from hp (p a), sub_self]
  have hinj : Function.Injective (T ∘L X₁.subtypeL) :=
    (injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext (by
      have h1 : p a.1 = ⟨a.1, ha⟩ := hp ⟨a.1, ha⟩
      rw [show p a.1 = 0 from a.2] at h1
      exact (congrArg Subtype.val h1).symm)
  have hrange : Set.range (T ∘L X₁.subtypeL) = (T.range : Set 𝓗) := by
    refine Set.Subset.antisymm (fun _ ⟨a, ha⟩ => ⟨a.1, ha⟩) fun _ ⟨a, ha⟩ => ⟨⟨_, hmem a⟩, ?_⟩
    show T (a - K a) = _
    rw [map_sub, hTK, sub_zero]
    exact ha
  obtain ⟨c, hc⟩ := (T ∘L X₁.subtypeL).antilipschitz_of_injective_of_isClosed_range hinj
    (hrange ▸ hclosed)
  have hKc : IsCompactOperator T.ker.subtypeL := isCompactOperator_of_locallyCompactSpace_rng _
  refine ⟨K, c + 1, hKc.comp_clm p, fun a => ?_⟩
  have h1 : ‖a - K a‖ ≤ c * ‖T (a - K a)‖ :=
    ZeroHomClass.bound_of_antilipschitz (T ∘L X₁.subtypeL) hc ⟨_, hmem a⟩
  rw [map_sub, hTK, sub_zero] at h1
  have h2 := norm_le_norm_sub_add a (K a)
  have h3 : (0 : ℝ) ≤ c := c.coe_nonneg
  nlinarith [norm_nonneg (T a), norm_nonneg (K a)]

omit [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace 𝓗₁] [CompleteSpace 𝓗₂]
  [CompleteSpace X] in
/-- The domain is dense. -/
theorem denseRange (h : GapResolvent j T g) (hg : 0 < g) : DenseRange j := by
  have hbot : (j.range : Submodule ℝ 𝓗)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨c, ⟨hc1, hc2⟩, hinj⟩ :=
      h.exists_injective_Ioo (x := -g) (y := g) le_rfl le_rfl (by linarith)
    obtain ⟨b, rfl⟩ := (h.bijective_of_injective c (abs_lt.2 ⟨hc1, hc2⟩) hinj).2 v
    have hb : ∀ a, ⟪j b, (T - c • j) a⟫ = 0 := fun a => by
      rw [← h.symm_sub_smul]
      exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ a) hv
    obtain ⟨a, ha⟩ := (h.bijective_of_injective c (abs_lt.2 ⟨hc1, hc2⟩) hinj).2 (j b)
    have h0 := hb a
    rw [ha, inner_self_eq_zero] at h0
    rw [h.injective (h0.trans (map_zero j).symm), map_zero]
  have htop := Submodule.topologicalClosure_eq_top_iff.2 hbot
  intro v
  have hv : v ∈ closure (j.range : Set 𝓗) := by
    rw [← Submodule.topologicalClosure_coe, htop]
    trivial
  exact hv

omit [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace 𝓗₁] [CompleteSpace 𝓗₂]
  [CompleteSpace X] in
/-- The domain is dense, so a bounded map which is symmetric on it is symmetric. -/
theorem inner_map_eq_of_forall (h : GapResolvent j T g) (hg : 0 < g) (P : 𝓗 →L[ℝ] 𝓗)
    (hP : ∀ a b, ⟪P (j a), j b⟫ = ⟪j a, P (j b)⟫) (v w : 𝓗) : ⟪P v, w⟫ = ⟪v, P w⟫ := by
  have hdense : DenseRange j := h.denseRange hg
  refine hdense.induction_on₂ (p := fun v w => ⟪P v, w⟫ = ⟪v, P w⟫) ?_ hP v w
  exact isClosed_eq (by fun_prop) (by fun_prop)

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- **Excision in a gap**: an isometry of the sum of the spaces carries the change `C₁` of the
first operator to the change `C₂` of the second, the unchanged pair to itself up to a bounded
term which is compact on the domain, and commuting complex structures into each other.
Then both changes have one parity of spectral flow. -/
theorem negOnePow_segmentFlow_eq_of_swap {A₁ C₁ : X₁ →L[ℝ] 𝓗₁} {A₂ C₂ : X₂ →L[ℝ] 𝓗₂}
    (hg : 0 < g) (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, GapResolvent j₁ (A₁ + t • C₁) g)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, GapResolvent j₂ (A₂ + t • C₂) g)
    (U : WithLp 2 (𝓗₁ × 𝓗₂) ≃ₗᵢ[ℝ] WithLp 2 (𝓗₁ × 𝓗₂)) (UX : (X₁ × X₂) ≃L[ℝ] (X₁ × X₂))
    (hU : ∀ a, CompactResolvent.pairOp j₁ j₂ (UX a) = U (CompactResolvent.pairOp j₁ j₂ a))
    (P : WithLp 2 (𝓗₁ × 𝓗₂) →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂))
    (hPc : IsCompactOperator (P ∘L CompactResolvent.pairOp j₁ j₂))
    (hmove : ∀ a, CompactResolvent.pairOp A₁ A₂ (UX a) =
      U (CompactResolvent.pairOp A₁ A₂ a + P (CompactResolvent.pairOp j₁ j₂ a)))
    (hswap : ∀ a, CompactResolvent.pairOp C₁ (0 : X₂ →L[ℝ] 𝓗₂) (UX a) =
      U (CompactResolvent.pairOp (0 : X₁ →L[ℝ] 𝓗₁) C₂ a))
    (J₁ J₁' : 𝓗₁ →ₗ[ℝ] 𝓗₁) (J₂ J₂' : 𝓗₂ →ₗ[ℝ] 𝓗₂) (JX₁ JX₁' : X₁ → X₁) (JX₂ JX₂' : X₂ → X₂)
    (hJ₁ : ∀ v, J₁ (J₁ v) = -v) (hJ₂ : ∀ v, J₂ (J₂ v) = -v)
    (hJ₂' : ∀ v, J₂' (J₂' v) = -v) (hj₁ : ∀ a, j₁ (JX₁ a) = J₁ (j₁ a))
    (hj₁' : ∀ a, j₁ (JX₁' a) = J₁' (j₁ a)) (hj₂ : ∀ a, j₂ (JX₂ a) = J₂ (j₂ a))
    (hj₂' : ∀ a, j₂ (JX₂' a) = J₂' (j₂ a)) (hA₁ : ∀ a, A₁ (JX₁ a) = J₁ (A₁ a))
    (hA₁' : ∀ a, (A₁ + C₁) (JX₁' a) = J₁' ((A₁ + C₁) a)) (hA₂ : ∀ a, A₂ (JX₂ a) = J₂ (A₂ a))
    (hA₂' : ∀ a, (A₂ + C₂) (JX₂' a) = J₂' ((A₂ + C₂) a))
    (hUJ : ∀ v w, U (WithLp.toLp 2 (J₁ v, J₂ w)) =
      WithLp.toLp 2 (J₁ (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).1,
        J₂ (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).2))
    (hUJ' : ∀ v w, U (WithLp.toLp 2 (J₁ v, J₂' w)) =
      WithLp.toLp 2 (J₁' (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).1,
        J₂ (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).2)) :
    (segmentFlow j₁ (fun t : ℝ => A₁ + t • C₁) 0 1).negOnePow =
      (segmentFlow j₂ (fun t : ℝ => A₂ + t • C₂) 0 1).negOnePow := by
  set jp := CompactResolvent.pairOp j₁ j₂ with hjp
  set D₀ := CompactResolvent.pairOp A₁ A₂ with hD₀
  set K := P ∘L jp with hK
  set Ui : WithLp 2 (𝓗₁ × 𝓗₂) →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂) :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  set cU : (X₁ × X₂ →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂)) → X₁ × X₂ →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂) :=
    fun S => Ui ∘L S ∘L UX.toContinuousLinearMap
  have hcU : ∀ S a, cU S a = U.symm (S (UX a)) := fun S a => rfl
  have hA₁0 : GapResolvent j₁ A₁ g := by simpa using h₁ 0 ⟨le_rfl, zero_le_one⟩
  have hA₂0 : GapResolvent j₂ A₂ g := by simpa using h₂ 0 ⟨le_rfl, zero_le_one⟩
  have hline₁ : ∀ t : ℝ, CompactResolvent.pairOp (A₁ + t • C₁) A₂ =
      D₀ + t • CompactResolvent.pairOp C₁ (0 : X₂ →L[ℝ] 𝓗₂) := fun t => by
    rw [hD₀, ← pairOp_smul, ← pairOp_add, smul_zero, add_zero]
  have hline₂ : ∀ t : ℝ, CompactResolvent.pairOp A₁ (A₂ + t • C₂) =
      D₀ + t • CompactResolvent.pairOp (0 : X₁ →L[ℝ] 𝓗₁) C₂ := fun t => by
    rw [hD₀, ← pairOp_smul, ← pairOp_add, smul_zero, add_zero]
  -- the square
  set G : ℝ × ℝ → X₁ × X₂ →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂) := fun p =>
    CompactResolvent.pairOp A₁ (A₂ + p.1 • C₂) + p.2 • K
  set B : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hB : Convex ℝ B := (convex_Icc 0 1).prod (convex_Icc 0 1)
  have hG : Continuous G := by
    simp only [G, hline₂]
    fun_prop
  have hpair₀ : GapResolvent jp D₀ g := hA₁0.pairOp hA₂0
  have hP : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫ := hpair₀.inner_map_eq_of_forall hg P fun a b => by
    have hPj : ∀ a, P (jp a) = U.symm (D₀ (UX a)) - D₀ a := fun a => by
      rw [hmove, U.symm_apply_apply, add_sub_cancel_left]
    have hsym : ∀ a b, ⟪U.symm (D₀ (UX a)), jp b⟫ = ⟪D₀ (UX a), jp (UX b)⟫ := fun a b => by
      rw [hU, ← U.inner_map_map (U.symm _), U.apply_symm_apply]
    rw [hPj, hPj, inner_sub_left, inner_sub_right, hsym, real_inner_comm _ (jp a), hsym,
      hpair₀.symm, hpair₀.symm, real_inner_comm (jp (UX a))]
  have hpair : ∀ p ∈ B, GapResolvent jp (CompactResolvent.pairOp A₁ (A₂ + p.1 • C₂)) g :=
    fun p hp => hA₁0.pairOp (h₂ p.1 hp.1)
  have hPu : ∀ (u : ℝ) v w, ⟪(u • P) v, w⟫ = ⟪v, (u • P) w⟫ := fun u v w => by
    rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right, hP]
  have hest : ∀ p ∈ B, ∃ (K' : X₁ × X₂ →L[ℝ] (X₁ × X₂) × WithLp 2 (𝓗₁ × 𝓗₂)) (C : ℝ),
      IsCompactOperator K' ∧ ∀ a, ‖a‖ ≤ C * (‖G p a‖ + ‖K' a‖) := fun p hp => by
    obtain ⟨K₀, C, hK₀, hC⟩ := (hpair p hp).exists_compact_norm_le hg
    refine ⟨K₀.prod (p.2 • K), 2 * |C|, ?_, fun a => ?_⟩
    · have hsum := (hK₀.clm_comp (ContinuousLinearMap.inl ℝ _ (WithLp 2 (𝓗₁ × 𝓗₂)))).add
        ((hPc.smul p.2).clm_comp (ContinuousLinearMap.inr ℝ (X₁ × X₂) _))
      exact (congrArg IsCompactOperator (funext fun a => Prod.ext (by simp) (by simp [hK]))).mpr
        hsum
    · have h1 : ‖CompactResolvent.pairOp A₁ (A₂ + p.1 • C₂) a‖ ≤ ‖G p a‖ + ‖(p.2 • K) a‖ := by
        have e : G p a = CompactResolvent.pairOp A₁ (A₂ + p.1 • C₂) a + (p.2 • K) a := rfl
        rw [e]
        exact norm_le_add_norm_add _ _
      have h2 : ‖K₀ a‖ ≤ ‖K₀.prod (p.2 • K) a‖ := le_max_left _ _
      have h3 : ‖(p.2 • K) a‖ ≤ ‖K₀.prod (p.2 • K) a‖ := le_max_right _ _
      refine (hC a).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
      nlinarith [abs_nonneg C, norm_nonneg (G p a)]
  obtain ⟨g', hg', hgap⟩ := exists_forall_of_norm_le (j := jp) (isCompact_Icc.prod isCompact_Icc)
    (hG.continuousOn (s := B)) (injective_pairOp_iff.2 ⟨hA₁0.injective, hA₂0.injective⟩)
    (fun p hp a b => by
      simp only [G, _root_.add_apply, inner_add_left, inner_add_right, (hpair p hp).symm]
      exact congrArg _ (hPu p.2 (jp a) (jp b)))
    (fun p hp => by
      have e : G p = CompactResolvent.pairOp A₁ (A₂ + p.1 • C₂) + (p.2 • P) ∘L jp := by
        rw [ContinuousLinearMap.smul_comp]
      rw [e]
      exact weakRegular_add_comp _ (hPu p.2) ((hpair p hp).weakRegular hg)) hest
  have hedge : ∀ S : X₁ × X₂ →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂), ∀ a,
      S (UX a) = U (cU S a) := fun S a => (U.apply_symm_apply _).symm
  have hD : cU D₀ = D₀ + K := ContinuousLinearMap.ext fun a => U.injective (by
    rw [← hedge]
    exact hmove a)
  have hS : cU (CompactResolvent.pairOp C₁ (0 : X₂ →L[ℝ] 𝓗₂)) =
      CompactResolvent.pairOp (0 : X₁ →L[ℝ] 𝓗₁) C₂ :=
    ContinuousLinearMap.ext fun a => U.injective (by rw [← hedge]; exact hswap a)
  have hcU_add : ∀ S S', cU (S + S') = cU S + cU S' := fun S S' => by
    simp [cU, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have hcU_smul : ∀ (c : ℝ) S, cU (c • S) = c • cU S := fun c S => by
    simp [cU]
  have htop : ∀ t : ℝ, cU (CompactResolvent.pairOp (A₁ + t • C₁) A₂) = G (t, 1) := fun t => by
    rw [hline₁, hcU_add, hcU_smul, hS, hD]
    simp only [G, hline₂, one_smul]
    abel
  have e₁ : segmentFlow j₁ (fun t : ℝ => A₁ + t • C₁) 0 1 = segmentFlow jp G (0, 1) (1, 1) := by
    have h := segmentFlow_pairOp (j₂ := j₂) (S₁ := fun t : ℝ => A₁ + t • C₁)
      (S₂ := fun _ : ℝ => A₂) (convex_Icc (0 : ℝ) 1) (Continuous.continuousOn (by fun_prop))
      continuousOn_const hg h₁ (fun _ _ => hA₂0) (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
    rw [segmentFlow_eq_zero (S := fun _ : ℝ => A₂) (convex_Icc (0 : ℝ) 1) continuousOn_const hg
      (fun _ _ => hA₂0) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ fun _ _ => rfl,
      add_zero] at h
    rw [← h, ← segmentFlow_path_map (F' := fun t => G (t, 1)) hg
      (Continuous.continuousOn (by simp only [hline₁]; fun_prop))
      (fun t ht => (h₁ t ht).pairOp hA₂0)
      (injective_pairOp_iff.2 ⟨hA₁0.injective, hA₂0.injective⟩) U.symm.toLinearEquiv
      UX.symm.toLinearEquiv (fun a => U.injective
        ((hU _).symm.trans (by simp [hjp])))
      (fun t _ a => by
        show G (t, 1) (UX.symm a) = U.symm _
        rw [← htop, hcU, UX.apply_symm_apply])]
    exact segmentFlow_congr jp fun t => congrArg G
      (Prod.ext (by simp [lineMap_apply_module]) (by simp [lineMap_apply_module]))
  have e₂ : segmentFlow j₂ (fun t : ℝ => A₂ + t • C₂) 0 1 = segmentFlow jp G (0, 0) (1, 0) := by
    have h := segmentFlow_pairOp (j₁ := j₁) (S₁ := fun _ : ℝ => A₁)
      (S₂ := fun t : ℝ => A₂ + t • C₂) (convex_Icc (0 : ℝ) 1) continuousOn_const
      (Continuous.continuousOn (by fun_prop)) hg (fun _ _ => hA₁0) h₂ (x := 0) (y := 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [segmentFlow_eq_zero (S := fun _ : ℝ => A₁) (convex_Icc (0 : ℝ) 1) continuousOn_const hg
      (fun _ _ => hA₁0) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ fun _ _ => rfl,
      zero_add] at h
    rw [← h]
    exact segmentFlow_congr jp fun t => by simp [G, lineMap_apply_module]
  -- an edge where all operators commute with one complex structure is even
  have heven : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (J : 𝓗₂ →ₗ[ℝ] 𝓗₂) (JX : X₂ → X₂) (J' : 𝓗₁ →ₗ[ℝ] 𝓗₁)
      (JX' : X₁ → X₁),
      (∀ v, J (J v) = -v) → (∀ a, j₂ (JX a) = J (j₂ a)) → (∀ a, j₁ (JX' a) = J' (j₁ a)) →
      (∀ a, (A₂ + s • C₂) (JX a) = J ((A₂ + s • C₂) a)) →
      (∀ a, (A₁ + s • C₁) (JX' a) = J' ((A₁ + s • C₁) a)) →
      (∀ v w, U (WithLp.toLp 2 (J₁ v, J w)) =
        WithLp.toLp 2 (J' (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).1,
          J₂ (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).2)) →
      Even (segmentFlow jp G (s, 0) (s, 1)) := by
    intro s hs J JX J' JX' hJ hj hj' hA hA' hUs
    set L : WithLp 2 (𝓗₁ × 𝓗₂) →ₗ[ℝ] WithLp 2 (𝓗₁ × 𝓗₂) :=
      (WithLp.linearEquiv 2 ℝ (𝓗₁ × 𝓗₂)).symm.toLinearMap ∘ₗ J₁.prodMap J ∘ₗ
        (WithLp.linearEquiv 2 ℝ (𝓗₁ × 𝓗₂)).toLinearMap
    have hL : ∀ v, L v = WithLp.toLp 2 (J₁ (WithLp.ofLp v).1, J (WithLp.ofLp v).2) := fun _ => rfl
    have hjL : ∀ a, jp (JX₁ a.1, JX a.2) = L (jp a) := fun a => by
      show WithLp.toLp 2 (j₁ (JX₁ a.1), j₂ (JX a.2)) = _
      rw [hj₁, hj]
      rfl
    have hUL : ∀ v, U (L v) =
        WithLp.toLp 2 (J' (WithLp.ofLp (U v)).1, J₂ (WithLp.ofLp (U v)).2) := fun v =>
      hUs (WithLp.ofLp v).1 (WithLp.ofLp v).2
    have hUX : ∀ a, UX (JX₁ a.1, JX a.2) = (JX' (UX a).1, JX₂ (UX a).2) := fun a => by
      refine (injective_pairOp_iff.2 ⟨hA₁0.injective, hA₂0.injective⟩) ?_
      rw [hU, hjL, hUL, ← hU]
      show _ = WithLp.toLp 2 (j₁ (JX' (UX a).1), j₂ (JX₂ (UX a).2))
      rw [hj', hj₂]
      rfl
    have h0 : ∀ a, CompactResolvent.pairOp A₁ (A₂ + s • C₂) (JX₁ a.1, JX a.2) =
        L (CompactResolvent.pairOp A₁ (A₂ + s • C₂) a) := fun a => by
      show WithLp.toLp 2 (A₁ (JX₁ a.1), (A₂ + s • C₂) (JX a.2)) = _
      rw [hA₁, hA]
      rfl
    have h1 : ∀ a, cU (CompactResolvent.pairOp (A₁ + s • C₁) A₂) (JX₁ a.1, JX a.2) =
        L (cU (CompactResolvent.pairOp (A₁ + s • C₁) A₂) a) := fun a => by
      refine U.injective ?_
      rw [← hedge, hUX, hUL, ← hedge]
      show WithLp.toLp 2 ((A₁ + s • C₁) (JX' (UX a).1), A₂ (JX₂ (UX a).2)) = _
      rw [hA', hA₂]
      rfl
    refine GapResolvent.even_segmentFlow hB hG.continuousOn hg' hgap
      (show (s, (0 : ℝ)) ∈ B from ⟨hs, le_rfl, zero_le_one⟩)
      (show (s, (1 : ℝ)) ∈ B from ⟨hs, zero_le_one, le_rfl⟩) L (fun v => ?_)
      (fun a => (JX₁ a.1, JX a.2)) hjL fun t _ a => ?_
    · exact (WithLp.ofLp_injective 2) (Prod.ext (by simp [hL, hJ₁]) (by simp [hL, hJ]))
    · have hl : lineMap (s, (0 : ℝ)) (s, (1 : ℝ)) t = (s, t) := by
        simp [lineMap_apply_module, ← add_mul]
      have hline : G (s, t) = (1 - t) • CompactResolvent.pairOp A₁ (A₂ + s • C₂) +
          t • cU (CompactResolvent.pairOp (A₁ + s • C₁) A₂) := by
        rw [htop]
        simp only [G]
        module
      rw [hl, hline]
      simp only [_root_.add_apply, _root_.smul_apply, map_add, map_smul, h0, h1]
  have ev₀ : Even (segmentFlow jp G (0, 0) (0, 1)) := heven 0 ⟨le_rfl, zero_le_one⟩ J₂ JX₂ J₁ JX₁
    hJ₂ hj₂ hj₁ (by simpa using hA₂) (by simpa using hA₁) hUJ
  have ev₁ : Even (segmentFlow jp G (1, 0) (1, 1)) := heven 1 ⟨zero_le_one, le_rfl⟩ J₂' JX₂' J₁'
    JX₁' hJ₂' hj₂' hj₁' (by simpa using hA₂') (by simpa using hA₁') hUJ'
  have hmem : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → (a, b) ∈ B :=
    fun ha hb => ⟨ha, hb⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsum := (segmentFlow_add hB hG.continuousOn hg' hgap (hmem h00 h00) (hmem h00 h11)
    (hmem h11 h11)).trans (segmentFlow_add hB hG.continuousOn hg' hgap (hmem h00 h00)
    (hmem h11 h00) (hmem h11 h11)).symm
  have h := congrArg Int.negOnePow hsum
  rw [Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_even _ ev₀, Int.negOnePow_even _ ev₁,
    one_mul, mul_one] at h
  rw [e₁, e₂, h]

end SpectralFlow.GapResolvent

end
